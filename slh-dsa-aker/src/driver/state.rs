//! Rollback-guarded driver wrapper around the formally verified `slh_dsa_aker_core::key_state::KeyState`.
//!
//! All policy checks (per-key MAC-abort retirement, dual per-key budgets, OTS c > 0 validation
//! before pinning, prefix uniqueness, WOTS+ root monotonicity) and durability transitions
//! (`apply_commit_outcome`, canonical snapshot serialization, and `recover_state`) are delegated
//! directly to the Charon+Aeneas-verified core.
use crate::driver::net::Abort;
use crate::driver::rollback::{self, AdvanceError};
use slh_dsa_aker_core::durability::{
    apply_commit_outcome, clone_key_state, decode_snapshot, encode_snapshot, CommitOutcome,
    DurabilityError, DurabilityFsm,
};
use slh_dsa_aker_core::key_state::{
    KeyState as CoreKeyState, KeyStateError, PrefixLayout, SigningMode, WotsAddress,
};
use std::sync::Mutex;

pub(crate) type Claim = ((usize, u64, u32), Vec<u8>);

fn map_err(e: KeyStateError) -> Abort {
    match e {
        KeyStateError::KeyRetired => Abort("key retired after repeated MAC check failures"),
        KeyStateError::ModePinned => Abort("key is pinned to another signing mode"),
        KeyStateError::LayoutChanged => Abort("key prefix layout changed"),
        KeyStateError::MissingCachedLayers => {
            Abort("one-time subtrees require at least one cached layer (c > 0)")
        }
        KeyStateError::BudgetExhausted => Abort("per-key signing budget exhausted"),
        KeyStateError::PrefixAlreadyUsed => Abort("prefix already allocated for this key"),
        KeyStateError::WotsRootConflict => Abort("WOTS address already signed another root"),
    }
}

fn map_durability_err(e: DurabilityError) -> Abort {
    match e {
        DurabilityError::RevisionOverflow => Abort("key state revision exhausted"),
        DurabilityError::RollbackDetected => Abort("key state rollback detected"),
        DurabilityError::InvalidMagic
        | DurabilityError::TruncatedSnapshot
        | DurabilityError::TrailingBytes
        | DurabilityError::InvalidModeTag
        | DurabilityError::InvalidLayoutFlag
        | DurabilityError::InvalidRetiredFlag
        | DurabilityError::BudgetOutOfBounds
        | DurabilityError::CountOverflow
        | DurabilityError::RootTooLong => Abort("rollback authority corrupt"),
    }
}

struct Inner {
    fsm: DurabilityFsm,
    core: CoreKeyState,
}

pub(crate) struct GuardedKeyState {
    inner: Mutex<Inner>,
    guard: Option<(rollback::Guard, [u8; 32])>,
}

impl Default for GuardedKeyState {
    fn default() -> Self {
        Self {
            inner: Mutex::new(Inner {
                fsm: DurabilityFsm::new(0),
                core: CoreKeyState::default(),
            }),
            guard: None,
        }
    }
}

impl GuardedKeyState {
    pub(crate) fn bind(guard: rollback::Guard, pk: &[u8], party: u8) -> Result<Self, Abort> {
        let id = rollback::id(pk, party);
        guard.enroll(id)?;
        Ok(Self {
            inner: Mutex::new(Inner {
                fsm: DurabilityFsm::new(0),
                core: CoreKeyState::default(),
            }),
            guard: Some((guard, id)),
        })
    }

    /// Crash/restart recovery: loads the latest persisted `(revision, KeyState)` snapshot from
    /// `guard`, decodes it via the verified canonical codec, and validates `disk_rev >= min_rev`,
    /// retirement flag consistency, and dual budget bounds via `recover_state`.
    #[allow(dead_code)]
    pub(crate) fn reload(
        guard: rollback::Guard,
        id: [u8; 32],
        min_rev: u64,
    ) -> Result<Self, Abort> {
        let bytes = guard.load_state(id)?;
        let (disk_rev, core) = decode_snapshot(&bytes, min_rev).map_err(map_durability_err)?;
        Ok(Self {
            inner: Mutex::new(Inner {
                fsm: DurabilityFsm::new(disk_rev),
                core,
            }),
            guard: Some((guard, id)),
        })
    }

    #[allow(dead_code)]
    pub(crate) fn revision(&self) -> u64 {
        self.inner
            .lock()
            .map(|s| s.fsm.revision)
            .unwrap_or(u64::MAX)
    }

    fn commit_candidate<T>(
        &self,
        persist_on_err: bool,
        f: impl FnOnce(&mut CoreKeyState) -> Result<T, Abort>,
    ) -> Result<T, Abort> {
        let mut s = self.inner.lock().map_err(|_| Abort("key state poisoned"))?;
        let Some((guard, id)) = &self.guard else {
            return Err(Abort("key has no rollback authority"));
        };
        let mut candidate = clone_key_state(&s.core);
        let op_res = f(&mut candidate);
        if op_res.is_err() && !persist_on_err {
            return op_res;
        }
        let next_rev = apply_commit_outcome(s.fsm.revision, CommitOutcome::Durable)
            .ok_or(Abort("key state revision exhausted"))?;
        let snapshot = encode_snapshot(next_rev, &candidate).map_err(map_durability_err)?;
        match guard.commit_state_atomic(*id, s.fsm.revision, &snapshot) {
            Ok(()) => {
                s.fsm.revision = next_rev;
                s.core = candidate;
                op_res
            }
            Err(AdvanceError::CommittedSyncFailed(e)) => {
                // Rename already committed `(next_rev, candidate)` on disk; synchronize in-memory
                // revision and state via `apply_commit_outcome` so a transient `sync_dir` error
                // never bricks the signing key while still failing closed on this operation.
                if let Some(synced_rev) =
                    apply_commit_outcome(s.fsm.revision, CommitOutcome::CommittedSyncFailed)
                {
                    s.fsm.revision = synced_rev;
                    s.core = candidate;
                }
                Err(e)
            }
            Err(AdvanceError::Uncommitted(e)) => {
                if let Some(kept_rev) =
                    apply_commit_outcome(s.fsm.revision, CommitOutcome::Uncommitted)
                {
                    s.fsm.revision = kept_rev;
                }
                Err(e)
            }
        }
    }

    pub(crate) fn begin(
        &self,
        mode: SigningMode,
        layout: Option<(usize, usize)>,
        budget: u64,
    ) -> Result<(), Abort> {
        let core_layout = layout.map(|(l, c)| PrefixLayout { l, c });
        self.commit_candidate(false, |c| {
            c.begin(mode, core_layout, budget).map_err(map_err)
        })
    }

    pub(crate) fn record_mac_abort(&self) -> Result<(), Abort> {
        // Persist even when the 8th MAC abort returns Err(KeyRetired) so retirement survives crash.
        self.commit_candidate(true, |c| c.record_mac_abort().map_err(map_err))
    }

    pub(crate) fn is_retired(&self) -> bool {
        self.inner
            .lock()
            .map(|s| s.core.is_retired())
            .unwrap_or(true)
    }

    pub(crate) fn mac_aborts(&self) -> u64 {
        self.inner
            .lock()
            .map(|s| s.core.mac_aborts)
            .unwrap_or(u64::MAX)
    }

    pub(crate) fn prefix(&self, l: usize, c: usize, pv: u64) -> Result<(), Abort> {
        self.commit_candidate(false, |core| {
            core.register_prefix(l, c, pv).map_err(map_err)
        })
    }

    pub(crate) fn reserve(&self, claims: &[Claim]) -> Result<(), Abort> {
        self.commit_candidate(false, |core| {
            for ((layer, tree, leaf), root) in claims {
                core.reserve_wots(
                    WotsAddress {
                        layer: *layer,
                        tree: *tree,
                        leaf: *leaf,
                    },
                    root,
                )
                .map_err(map_err)?;
            }
            Ok(())
        })
    }
}
