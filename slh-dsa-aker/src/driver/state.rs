//! Rollback-guarded driver wrapper around the formally verified `slh_dsa_aker_core::key_state::KeyState`.
//!
//! All policy checks (per-key MAC-abort retirement, dual per-key budgets, OTS c > 0 validation
//! before pinning, prefix uniqueness, WOTS+ root monotonicity) are delegated directly to the
//! Charon+Aeneas-verified core `KeyState`.
use crate::driver::net::Abort;
use crate::driver::rollback::{self, AdvanceError};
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

struct Inner {
    revision: u64,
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
                revision: 0,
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
                revision: 0,
                core: CoreKeyState::default(),
            }),
            guard: Some((guard, id)),
        })
    }

    fn edit<T>(&self, f: impl FnOnce(&mut CoreKeyState) -> Result<T, Abort>) -> Result<T, Abort> {
        let mut s = self.inner.lock().map_err(|_| Abort("key state poisoned"))?;
        let Some((guard, id)) = &self.guard else {
            return Err(Abort("key has no rollback authority"));
        };
        let next = s
            .revision
            .checked_add(1)
            .ok_or(Abort("key state revision exhausted"))?;
        match guard.advance_atomic(*id, s.revision) {
            Ok(()) => {
                s.revision = next;
                f(&mut s.core)
            }
            Err(AdvanceError::CommittedSyncFailed(e)) => {
                // Rename already committed `next` on disk; keep in-memory revision in step
                // so a transient `sync_dir` error never bricks the signing key, while still
                // failing closed on this operation.
                s.revision = next;
                Err(e)
            }
            Err(AdvanceError::Uncommitted(e)) => Err(e),
        }
    }

    pub(crate) fn begin(
        &self,
        mode: SigningMode,
        layout: Option<(usize, usize)>,
        budget: u64,
    ) -> Result<(), Abort> {
        let core_layout = layout.map(|(l, c)| PrefixLayout { l, c });
        self.edit(|c| c.begin(mode, core_layout, budget).map_err(map_err))
    }

    pub(crate) fn record_mac_abort(&self) -> Result<(), Abort> {
        self.edit(|c| c.record_mac_abort().map_err(map_err))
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
        self.edit(|core| core.register_prefix(l, c, pv).map_err(map_err))
    }

    pub(crate) fn reserve(&self, claims: &[Claim]) -> Result<(), Abort> {
        self.edit(|core| {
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
