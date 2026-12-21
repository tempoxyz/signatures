//! Bounded retry state machine capping consecutive Round-3 combine failures.

/// Maximum consecutive Round-3 combine failures tolerated before aborting.
pub const MAX_CONSECUTIVE_COMBINE_FAILS: u32 = 16;

/// Pure state tracking consecutive Round-3 combine failures in a signing session.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RetryGuard {
    pub consecutive_combine_fails: u32,
    pub max_consecutive: u32,
    pub aborted: bool,
}

/// Construct a fresh `RetryGuard` capped at `MAX_CONSECUTIVE_COMBINE_FAILS = 16`.
pub fn retry_guard_new() -> RetryGuard {
    RetryGuard {
        consecutive_combine_fails: 0,
        max_consecutive: MAX_CONSECUTIVE_COMBINE_FAILS,
        aborted: false,
    }
}

/// Construct a `RetryGuard` with a custom cap in `[1, MAX_CONSECUTIVE_COMBINE_FAILS]`.
pub fn retry_guard_with_max(max_consecutive: u32) -> Option<RetryGuard> {
    if max_consecutive == 0 || max_consecutive > MAX_CONSECUTIVE_COMBINE_FAILS {
        return None;
    }
    Some(RetryGuard {
        consecutive_combine_fails: 0,
        max_consecutive,
        aborted: false,
    })
}

/// Check whether a `RetryGuard` satisfies its runtime invariant.
pub fn retry_guard_valid(g: RetryGuard) -> bool {
    !g.aborted
        && g.max_consecutive >= 1
        && g.max_consecutive <= MAX_CONSECUTIVE_COMBINE_FAILS
        && g.consecutive_combine_fails < g.max_consecutive
}

/// Record a Round-3 combine failure.
///
/// Returns `None` once consecutive failures reach `max_consecutive` (at most 16),
/// forcing the signing loop to abort.
pub fn retry_record_combine_fail(g: RetryGuard) -> Option<RetryGuard> {
    if g.aborted || g.max_consecutive == 0 || g.max_consecutive > MAX_CONSECUTIVE_COMBINE_FAILS {
        return None;
    }
    if g.consecutive_combine_fails >= g.max_consecutive - 1 {
        return None;
    }
    Some(RetryGuard {
        consecutive_combine_fails: g.consecutive_combine_fails + 1,
        max_consecutive: g.max_consecutive,
        aborted: false,
    })
}

/// Record a successful combine, resetting the consecutive failure counter to zero.
pub fn retry_record_combine_ok(g: RetryGuard) -> Option<RetryGuard> {
    if g.aborted || g.max_consecutive == 0 || g.max_consecutive > MAX_CONSECUTIVE_COMBINE_FAILS {
        return None;
    }
    Some(RetryGuard {
        consecutive_combine_fails: 0,
        max_consecutive: g.max_consecutive,
        aborted: false,
    })
}
