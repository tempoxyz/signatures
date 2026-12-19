//! O(1) monotonic epoch counter + `Q_Sign` lifetime cap FSM.
//!
//! Enforces strict monotonicity, single-use epoch consumption (anti-rollback),
//! active-attempt crash fence, lifetime signing budget cap, and irreversible halt.

/// Maximum allowed `Q_Sign` lifetime cap (`2^30`).
pub const MAX_Q_SIGN: u64 = 1073741824;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EpochState {
    pub epoch: u64,
    pub spent_epoch: u64,
    pub max_epochs: u64,
    pub active: bool,
    pub halted: bool,
}

/// Initialize a fresh monotonic epoch state with lifetime cap `max_epochs in [1, MAX_Q_SIGN]`.
pub fn epoch_new(max_epochs: u64) -> Option<EpochState> {
    if max_epochs < 1 || max_epochs > MAX_Q_SIGN {
        return None;
    }
    Some(EpochState {
        epoch: 0,
        spent_epoch: 0,
        max_epochs,
        active: false,
        halted: false,
    })
}

/// Begin a signing attempt (`Sign0`): strictly increments `epoch` and raises the `active` fence.
///
/// Fails closed if halted, another attempt is active, or the `Q_Sign` cap is reached.
pub fn begin_attempt(st: EpochState) -> Option<EpochState> {
    if st.halted || st.active || st.epoch >= st.max_epochs {
        return None;
    }
    Some(EpochState {
        epoch: st.epoch + 1,
        spent_epoch: st.spent_epoch,
        max_epochs: st.max_epochs,
        active: true,
        halted: false,
    })
}

/// Consume an active attempt's epoch (`Sign2` or safe abort): permanently marks `expected_epoch`
/// as spent and clears `active`.
///
/// Fails closed if halted, not active, `expected_epoch == 0`, `st.epoch != expected_epoch`,
/// or `expected_epoch <= st.spent_epoch` (catches any rollback/replay).
pub fn consume_attempt(st: EpochState, expected_epoch: u64) -> Option<EpochState> {
    if st.halted
        || !st.active
        || expected_epoch == 0
        || st.epoch != expected_epoch
        || st.spent_epoch >= expected_epoch
    {
        return None;
    }
    Some(EpochState {
        epoch: st.epoch,
        spent_epoch: expected_epoch,
        max_epochs: st.max_epochs,
        active: false,
        halted: false,
    })
}

/// Check that an `EpochState` satisfies the monotonic epoch invariant:
/// `1 <= max_epochs <= MAX_Q_SIGN`, `spent_epoch <= epoch <= max_epochs`,
/// and `active => spent_epoch < epoch`.
pub fn epoch_state_valid(st: EpochState) -> bool {
    if st.max_epochs < 1 || st.max_epochs > MAX_Q_SIGN {
        return false;
    }
    if st.spent_epoch > st.epoch || st.epoch > st.max_epochs {
        return false;
    }
    if st.active && st.spent_epoch >= st.epoch {
        return false;
    }
    true
}

/// Irreversibly halt the key session.
pub fn halt_state(st: EpochState) -> EpochState {
    EpochState {
        epoch: st.epoch,
        spent_epoch: st.spent_epoch,
        max_epochs: st.max_epochs,
        active: st.active,
        halted: true,
    }
}
