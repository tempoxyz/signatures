//! DKG state machine enforcing subset-size and echo invariants:
//! - Rejects unverified singleton / N-of-N DKG (`|I| = N - T + 1 < 2`, i.e. `T >= N` or `N < 2`)
//!   without a trusted dealer or ZKPoK.
//! - Enforces strict round ordering: joint `rho` commit-reveal, joint per-subset seed
//!   commit-reveal among ALL members of `I` (eliminating leader bias), `t_I` reveal, and
//!   final echo verification of BOTH `pk` AND `t0` agreement.

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DkgPhase {
    Init,
    RhoCommitted,
    RhoRevealed,
    SubsetSeedsCommitted,
    SubsetSeedsRevealed,
    TRevealed,
    Completed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DkgState {
    pub level: u32,
    pub n: u32,
    pub t: u32,
    pub phase: DkgPhase,
}

/// Subset-size guard: every RSS share subset `I` has size `N - T + 1 >= 2`.
///
/// Rejects singleton (`N < 2`) and N-of-N (`T == N`) DKG without a trusted dealer or ZKPoK.
pub fn dkg_subset_size_ok(n: u32, t: u32) -> bool {
    n >= 2 && n <= 16 && t >= 1 && t < n
}

/// Supported FIPS 204 ML-DSA security levels.
pub fn dkg_level_ok(level: u32) -> bool {
    if level == 44 {
        true
    } else if level == 65 {
        true
    } else if level == 87 {
        true
    } else {
        false
    }
}

/// Start a new DKG state machine; returns `None` unless `dkg_subset_size_ok(n, t)` and valid level.
pub fn dkg_new(level: u32, n: u32, t: u32) -> Option<DkgState> {
    if !dkg_level_ok(level) {
        return None;
    }
    if !dkg_subset_size_ok(n, t) {
        return None;
    }
    Some(DkgState {
        level,
        n,
        t,
        phase: DkgPhase::Init,
    })
}

/// Round 1 -> Round 2: all `N` parties committed to `rho_i`.
pub fn dkg_advance_rho_cmt(st: DkgState, count: u32) -> Option<DkgState> {
    match st.phase {
        DkgPhase::Init => {
            if count != st.n {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::RhoCommitted,
                })
            }
        }
        _ => None,
    }
}

/// Round 2 -> Round 3: all `N` `rho_i` openings verified against commitments.
pub fn dkg_advance_rho_reveal(st: DkgState, all_verified: bool) -> Option<DkgState> {
    match st.phase {
        DkgPhase::RhoCommitted => {
            if !all_verified {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::RhoRevealed,
                })
            }
        }
        _ => None,
    }
}

/// Round 3 -> Round 4: all members of every subset `I` (`|I| >= 2`) committed to `seed_{I,j}`.
pub fn dkg_advance_subset_seed_cmt(st: DkgState, all_committed: bool) -> Option<DkgState> {
    match st.phase {
        DkgPhase::RhoRevealed => {
            if !all_committed {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::SubsetSeedsCommitted,
                })
            }
        }
        _ => None,
    }
}

/// Round 4 -> Round 5: all members of every subset `I` revealed `seed_{I,j}` and verified
/// commitments so `s_I` is jointly derived without leader bias.
pub fn dkg_advance_subset_seed_reveal(st: DkgState, all_verified: bool) -> Option<DkgState> {
    match st.phase {
        DkgPhase::SubsetSeedsCommitted => {
            if !all_verified {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::SubsetSeedsRevealed,
                })
            }
        }
        _ => None,
    }
}

/// Round 5 -> Round 6: all `t_I` reveals verified against all member commitments and `A s_I = t_I`.
pub fn dkg_advance_t_reveal(st: DkgState, all_verified: bool) -> Option<DkgState> {
    match st.phase {
        DkgPhase::SubsetSeedsRevealed => {
            if !all_verified {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::TRevealed,
                })
            }
        }
        _ => None,
    }
}

/// Round 6 (Echo) -> Completed: requires BOTH `pk` AND `t0` agreement across all `N` parties.
pub fn dkg_advance_echo_verify(st: DkgState, pk_ok: bool, t0_ok: bool) -> Option<DkgState> {
    match st.phase {
        DkgPhase::TRevealed => {
            if !pk_ok || !t0_ok {
                None
            } else {
                Some(DkgState {
                    level: st.level,
                    n: st.n,
                    t: st.t,
                    phase: DkgPhase::Completed,
                })
            }
        }
        _ => None,
    }
}
