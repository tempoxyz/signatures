//! Rollback-guarded driver wrapper around the formally verified `slh_dsa_aker_core::key_state::KeyState`
//! using O(1) append-only WAL persistence.
//!
//! Every key state edit (`begin`, `prefix`, `reserve`, `record_mac_abort`) appends only the
//! fixed-width `WalRecord` frame(s) tagged with strict monotonic revisions and fsyncs the append
//! without cloning `KeyState` or rewriting historical WOTS+ claims. Crash/restart recovery replays
//! the WAL via the Charon+Aeneas-verified `replay_wal` and `apply_wal_record`.
use crate::driver::net::Abort;
use crate::driver::rollback::{self, AdvanceError};
use slh_dsa_aker_core::durability::{
    apply_commit_outcome, apply_wal_record, encode_wal_frame, replay_wal, signing_mode_to_u8,
    validate_wal_record, CommitOutcome, DurabilityError, DurabilityFsm, WalRecord,
    WAL_ERR_BUDGET_EXHAUSTED, WAL_ERR_KEY_RETIRED, WAL_ERR_LAYOUT_CHANGED,
    WAL_ERR_MISSING_CACHED_LAYERS, WAL_ERR_MODE_PINNED, WAL_ERR_PREFIX_ALREADY_USED,
    WAL_ERR_WOTS_ROOT_CONFLICT, WAL_FRAME_LEN,
};
use slh_dsa_aker_core::key_state::{KeyState as CoreKeyState, SigningMode};
use std::sync::Mutex;

pub(crate) type Claim = ((usize, u64, u32), Vec<u8>);

fn map_wal_err(code: u8) -> Abort {
    match code {
        WAL_ERR_KEY_RETIRED => Abort("key retired after repeated MAC check failures"),
        WAL_ERR_MODE_PINNED => Abort("key is pinned to another signing mode"),
        WAL_ERR_LAYOUT_CHANGED => Abort("key prefix layout changed"),
        WAL_ERR_MISSING_CACHED_LAYERS => {
            Abort("one-time subtrees require at least one cached layer (c > 0)")
        }
        WAL_ERR_BUDGET_EXHAUSTED => Abort("per-key signing budget exhausted"),
        WAL_ERR_PREFIX_ALREADY_USED => Abort("prefix already allocated for this key"),
        WAL_ERR_WOTS_ROOT_CONFLICT => Abort("WOTS address already signed another root"),
        _ => Abort("rollback authority corrupt"),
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
        | DurabilityError::RootTooLong
        | DurabilityError::InvalidWalRecord
        | DurabilityError::TruncatedWal
        | DurabilityError::CorruptWal => Abort("rollback authority corrupt"),
    }
}

fn pad_wots_root(root: &[u8]) -> Result<[u8; 32], Abort> {
    if root.len() > 32 {
        return Err(Abort("WOTS root exceeds 32 bytes"));
    }
    let mut out = [0u8; 32];
    out[..root.len()].copy_from_slice(root);
    Ok(out)
}

fn check_batch_wots_conflicts(records: &[WalRecord]) -> Result<(), Abort> {
    for i in 0..records.len() {
        if let WalRecord::WotsClaim {
            layer: l1,
            tree: t1,
            leaf: f1,
            root: r1,
        } = records[i]
        {
            for rec2 in &records[(i + 1)..] {
                if let WalRecord::WotsClaim {
                    layer: l2,
                    tree: t2,
                    leaf: f2,
                    root: r2,
                } = *rec2
                {
                    if l1 == l2 && t1 == t2 && f1 == f2 && r1 != r2 {
                        return Err(map_wal_err(WAL_ERR_WOTS_ROOT_CONFLICT));
                    }
                }
            }
        }
    }
    Ok(())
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

    /// Crash/restart recovery: loads the persisted WAL from `guard` and replays every
    /// `WalRecord` in strict monotonic revision order via `replay_wal` / `apply_wal_record`,
    /// rejecting rollbacks (`final_rev < min_rev`), truncated tails, and corrupt frames.
    #[allow(dead_code)]
    pub(crate) fn reload(
        guard: rollback::Guard,
        id: [u8; 32],
        min_rev: u64,
    ) -> Result<Self, Abort> {
        let bytes = guard.load_state(id)?;
        let (final_rev, core) = replay_wal(&bytes, min_rev).map_err(map_durability_err)?;
        Ok(Self {
            inner: Mutex::new(Inner {
                fsm: DurabilityFsm::new(final_rev),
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

    fn commit_wal_records(
        &self,
        records: &[WalRecord],
        return_retired_err: bool,
    ) -> Result<(), Abort> {
        let mut s = self.inner.lock().map_err(|_| Abort("key state poisoned"))?;
        let Some((guard, id)) = &self.guard else {
            return Err(Abort("key has no rollback authority"));
        };
        if records.is_empty() {
            if s.core.is_retired() {
                return Err(map_wal_err(WAL_ERR_KEY_RETIRED));
            }
            return Ok(());
        }
        for rec in records {
            validate_wal_record(&s.core, rec).map_err(map_wal_err)?;
        }
        check_batch_wots_conflicts(records)?;

        let mut frames = Vec::with_capacity(records.len() * WAL_FRAME_LEN);
        let mut cur_rev = s.fsm.revision;
        for rec in records {
            let next_rev = apply_commit_outcome(cur_rev, CommitOutcome::Durable)
                .ok_or(Abort("key state revision exhausted"))?;
            frames.extend_from_slice(&encode_wal_frame(next_rev, rec));
            cur_rev = next_rev;
        }
        let target_rev = cur_rev;

        match guard.append_wal_atomic(*id, s.fsm.revision, records.len() as u64, &frames) {
            Ok(()) => {
                for rec in records {
                    apply_wal_record(&mut s.core, rec).map_err(map_wal_err)?;
                }
                s.fsm.revision = target_rev;
                if return_retired_err && s.core.is_retired() {
                    Err(map_wal_err(WAL_ERR_KEY_RETIRED))
                } else {
                    Ok(())
                }
            }
            Err(AdvanceError::CommittedSyncFailed(e)) => {
                // WAL frames already landed on disk up to `target_rev`; synchronize in-memory
                // revision and KeyState via `apply_commit_outcome` + `apply_wal_record` so a
                // transient fsync error never bricks the signing key while failing closed now.
                let mut synced = s.fsm.revision;
                for rec in records {
                    if let Some(next) =
                        apply_commit_outcome(synced, CommitOutcome::CommittedSyncFailed)
                    {
                        let _ = apply_wal_record(&mut s.core, rec);
                        synced = next;
                    }
                }
                s.fsm.revision = synced;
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
        if matches!(mode, SigningMode::Standard) && layout.is_some() {
            let s = self.inner.lock().map_err(|_| Abort("key state poisoned"))?;
            if self.guard.is_none() {
                return Err(Abort("key has no rollback authority"));
            }
            if s.core.is_retired() {
                return Err(map_wal_err(WAL_ERR_KEY_RETIRED));
            }
            return Err(map_wal_err(WAL_ERR_MODE_PINNED));
        }
        let (l_u8, c_u8) = match layout {
            None => (0u8, 0u8),
            Some((l, c)) => {
                let lu = u8::try_from(l).map_err(|_| map_wal_err(WAL_ERR_LAYOUT_CHANGED))?;
                let cu = u8::try_from(c).map_err(|_| map_wal_err(WAL_ERR_LAYOUT_CHANGED))?;
                (lu, cu)
            }
        };
        let rec = WalRecord::Begin {
            attempts_delta: 1,
            cand_delta: budget,
            mode: signing_mode_to_u8(mode),
            l: l_u8,
            c: c_u8,
        };
        self.commit_wal_records(&[rec], false)
    }

    pub(crate) fn record_mac_abort(&self) -> Result<(), Abort> {
        // Persist even when the 8th MAC abort retires the key so retirement survives crash.
        self.commit_wal_records(&[WalRecord::MacAbort], true)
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
        let l_u8 = u8::try_from(l).map_err(|_| map_wal_err(WAL_ERR_LAYOUT_CHANGED))?;
        let c_u64 = u64::from(u32::try_from(c).map_err(|_| map_wal_err(WAL_ERR_LAYOUT_CHANGED))?);
        let rec = WalRecord::Prefix {
            l: l_u8,
            pv_lo: pv,
            pv_hi: c_u64,
        };
        self.commit_wal_records(&[rec], false)
    }

    pub(crate) fn reserve(&self, claims: &[Claim]) -> Result<(), Abort> {
        let mut records = Vec::with_capacity(claims.len());
        for ((layer, tree, leaf), root) in claims {
            let layer_u8 = u8::try_from(*layer).map_err(|_| Abort("rollback authority corrupt"))?;
            let padded = pad_wots_root(root)?;
            records.push(WalRecord::WotsClaim {
                layer: layer_u8,
                tree: *tree,
                leaf: *leaf,
                root: padded,
            });
        }
        self.commit_wal_records(&records, false)
    }
}
