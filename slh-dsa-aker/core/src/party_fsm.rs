//! Sans-I/O protocol state machine for Party.
//!
//! Enforces the critical MAC-before-open invariant: open_auth_step NEVER permits emitting
//! output share payloads while any intermediate Keccak round or open MACs remain unchecked.
//! Whenever has_pending_macs() is true, open_auth_step returns OpenAuthStep::FlushCheckFirst,
//! forcing the driver to flush and verify all pending MACs (and abort on tampering) BEFORE
//! transmitting output shares.

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FsmError {
    SessionAborted,
    UnexpectedChallenge,
    MacCheckFailed,
    PendingMacsUnchecked,
}

impl core::fmt::Debug for FsmError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FsmError::SessionAborted => f.write_str("SessionAborted"),
            FsmError::UnexpectedChallenge => f.write_str("UnexpectedChallenge"),
            FsmError::MacCheckFailed => f.write_str("MacCheckFailed"),
            FsmError::PendingMacsUnchecked => f.write_str("PendingMacsUnchecked"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OpenAuthStep {
    /// Pending intermediate MACs exist: MUST run a full MAC check flush before sending any
    /// output share payload!
    FlushCheckFirst,
    /// All prior MACs have been checked: safe to emit output shares, then follow with check.
    EmitShares,
}

impl core::fmt::Debug for OpenAuthStep {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OpenAuthStep::FlushCheckFirst => f.write_str("FlushCheckFirst"),
            OpenAuthStep::EmitShares => f.write_str("EmitShares"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PartyFsm {
    pub party_id: u8,
    pub prev_own_pending: bool,
    pub next_chal_pending: bool,
    pub acc_dirty: bool,
    pub aborted: bool,
    pub mac_abort_unreported: bool,
}

impl PartyFsm {
    pub fn new(party_id: u8) -> PartyFsm {
        PartyFsm {
            party_id,
            prev_own_pending: false,
            next_chal_pending: false,
            acc_dirty: false,
            aborted: false,
            mac_abort_unreported: false,
        }
    }

    /// True whenever any previously exchanged share batch or MAC accumulator has not yet been
    /// verified by a completed MAC check.
    pub fn has_pending_macs(&self) -> bool {
        self.prev_own_pending || self.next_chal_pending || self.acc_dirty
    }

    pub fn is_aborted(&self) -> bool {
        self.aborted
    }

    pub fn abort(&mut self) {
        self.aborted = true;
    }

    /// Transition for exchange: sends a new share payload (and any pending challenge) and
    /// receives the peer's payload (and optional challenge for our previous batch).
    pub fn on_exchange(&mut self, peer_has_chal: bool) -> Result<(), FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        if peer_has_chal && !self.prev_own_pending {
            self.aborted = true;
            return Err(FsmError::UnexpectedChallenge);
        }
        if peer_has_chal {
            self.acc_dirty = true;
        }
        self.next_chal_pending = false;
        self.prev_own_pending = true;
        Ok(())
    }

    /// Transition for expect: records expected MACs for the peer's most recent share batch
    /// and draws a fresh challenge to send next.
    pub fn on_expect(&mut self) -> Result<(), FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        self.next_chal_pending = true;
        self.acc_dirty = true;
        Ok(())
    }

    /// First phase of check: exchanges final challenge header.
    pub fn on_check_start(&mut self, peer_has_chal: bool) -> Result<(), FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        if peer_has_chal && !self.prev_own_pending {
            self.aborted = true;
            return Err(FsmError::UnexpectedChallenge);
        }
        self.next_chal_pending = false;
        self.prev_own_pending = false;
        Ok(())
    }

    /// Second phase of check: compares MAC accumulators and resets pending flags (or aborts).
    pub fn on_check_finish(&mut self, mac_ok: bool) -> Result<(), FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        self.acc_dirty = false;
        self.prev_own_pending = false;
        self.next_chal_pending = false;
        if !mac_ok {
            self.aborted = true;
            self.mac_abort_unreported = true;
            return Err(FsmError::MacCheckFailed);
        }
        Ok(())
    }

    /// Consume a pending MAC-check abort notification at most once so retrying on an
    /// already-aborted session can never double-count a single MAC failure against
    /// `KeyState::MAX_MAC_ABORTS`.
    pub fn take_unreported_mac_abort(&mut self) -> bool {
        if self.mac_abort_unreported {
            self.mac_abort_unreported = false;
            true
        } else {
            false
        }
    }

    /// MAC-before-open gate for open_auth:
    /// - If the session is aborted, returns Err(FsmError::SessionAborted).
    /// - If has_pending_macs() is true, returns Ok(OpenAuthStep::FlushCheckFirst) and NEVER
    ///   permits emitting output shares until a MAC check flush completes!
    /// - Only when all prior MACs are clean does it return Ok(OpenAuthStep::EmitShares).
    pub fn open_auth_step(&self) -> Result<OpenAuthStep, FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        if self.has_pending_macs() {
            Ok(OpenAuthStep::FlushCheckFirst)
        } else {
            Ok(OpenAuthStep::EmitShares)
        }
    }

    /// Hard assertion guard before emitting output shares in open_auth.
    pub fn open_auth_emit_guard(&self) -> Result<(), FsmError> {
        if self.aborted {
            return Err(FsmError::SessionAborted);
        }
        if self.has_pending_macs() {
            return Err(FsmError::PendingMacsUnchecked);
        }
        Ok(())
    }
}
