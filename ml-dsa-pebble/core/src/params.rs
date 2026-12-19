//! Verified integer parameter table for Pebble and Pebble-ADA.
//!
//! - Zero floating-point operations: every `ln_m_q64` is an exact precomputed integer constant
//!   `floor(ln(M) * 2^64)` verified in Lean.
//! - Pebble-ADA is restricted strictly to ML-DSA-44 (`k = l = 4, sigma_ad = 105424`) because
//!   Weak AD-Binding scales as `R_1^(k*n) / sigma_ad^(l*n)` and fails whenever `k > l`.
//! - `ad_verify_norm_sq_ok` checks the `k`-part residual against `sigma1` (`sigma[1]`).

use crate::gauss::bits_for;

/// Exact `floor(ln(M) * 2^64)` fixed-point constants.
pub const LN_M_44_2_2: u128 = 11447615647226658958; // M = 1.86
pub const LN_M_44_2_3: u128 = 16378702789664960153; // M = 2.43
pub const LN_M_44_3_3: u128 = 12319277520809140032; // M = 1.95
pub const LN_M_65_2_2: u128 = 12786308645202655659; // M = 2.00 (= LN2_Q64)
pub const LN_M_65_2_3: u128 = 18185110112126167754; // M = 2.68
pub const LN_M_65_3_3: u128 = 17907710236970659002; // M = 2.64
pub const LN_M_87_2_2: u128 = 8320876508227942701; // M = 1.57
pub const LN_M_87_2_3: u128 = 11644908908357639633; // M = 1.88
pub const LN_M_87_3_3: u128 = 11447615647226658958; // M = 1.86

pub const LN_M_ADA_44_2_2: u128 = 15682516618107521970; // M = 2.34
pub const LN_M_ADA_44_2_3: u128 = 22135443248144579108; // M = 3.32
pub const LN_M_ADA_44_3_3: u128 = 19189718265742629250; // M = 2.83

/// Maximum allowed Gaussian width (`< 2^20`), keeping `reject::stat` inside `i64`.
pub const MAX_SIGMA: u64 = 1048576;

/// Verified ML-DSA-44 Pebble-ADA tweak width.
pub const ADA_44_SIGMA_AD: u64 = 105424;

/// Pure integer parameter bundle extracted to Lean.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoreParams {
    pub level: u32,
    pub k: u32,
    pub l: u32,
    pub eta: u32,
    pub tau: u32,
    pub beta: u32,
    pub gamma1: u32,
    pub gamma2: u32,
    pub omega: u32,
    pub lambda_bytes: u32,
    pub t: u32,
    pub n: u32,
    pub k_sessions: u32,
    pub sigma0: u64,
    pub sigma1: u64,
    pub ln_m_q64: u128,
    /// `0` for plain Pebble; `> 0` (`105424`) for Pebble-ADA.
    pub sigma_ad: u64,
}

/// Approved Pebble Table 3 parameter factory (zero floats).
pub fn approved_pebble(level: u32, t: u32, n: u32) -> Option<CoreParams> {
    if level == 44 {
        if t == 2 && n == 2 {
            return Some(CoreParams {
                level: 44,
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                beta: 78,
                gamma1: 131072,
                gamma2: 95232,
                omega: 80,
                lambda_bytes: 32,
                t: 2,
                n: 2,
                k_sessions: 2,
                sigma0: 50000,
                sigma1: 12000,
                ln_m_q64: LN_M_44_2_2,
                sigma_ad: 0,
            });
        }
        if t == 2 && n == 3 {
            return Some(CoreParams {
                level: 44,
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                beta: 78,
                gamma1: 131072,
                gamma2: 95232,
                omega: 80,
                lambda_bytes: 32,
                t: 2,
                n: 3,
                k_sessions: 3,
                sigma0: 50000,
                sigma1: 12000,
                ln_m_q64: LN_M_44_2_3,
                sigma_ad: 0,
            });
        }
        if t == 3 && n == 3 {
            return Some(CoreParams {
                level: 44,
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                beta: 78,
                gamma1: 131072,
                gamma2: 95232,
                omega: 80,
                lambda_bytes: 32,
                t: 3,
                n: 3,
                k_sessions: 4,
                sigma0: 50000,
                sigma1: 12000,
                ln_m_q64: LN_M_44_3_3,
                sigma_ad: 0,
            });
        }
        return None;
    }
    if level == 65 {
        if t == 2 && n == 2 {
            return Some(CoreParams {
                level: 65,
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                beta: 196,
                gamma1: 524288,
                gamma2: 261888,
                omega: 55,
                lambda_bytes: 48,
                t: 2,
                n: 2,
                k_sessions: 3,
                sigma0: 200000,
                sigma1: 30000,
                ln_m_q64: LN_M_65_2_2,
                sigma_ad: 0,
            });
        }
        if t == 2 && n == 3 {
            return Some(CoreParams {
                level: 65,
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                beta: 196,
                gamma1: 524288,
                gamma2: 261888,
                omega: 55,
                lambda_bytes: 48,
                t: 2,
                n: 3,
                k_sessions: 5,
                sigma0: 200000,
                sigma1: 30000,
                ln_m_q64: LN_M_65_2_3,
                sigma_ad: 0,
            });
        }
        if t == 3 && n == 3 {
            return Some(CoreParams {
                level: 65,
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                beta: 196,
                gamma1: 524288,
                gamma2: 261888,
                omega: 55,
                lambda_bytes: 48,
                t: 3,
                n: 3,
                k_sessions: 9,
                sigma0: 165000,
                sigma1: 20000,
                ln_m_q64: LN_M_65_3_3,
                sigma_ad: 0,
            });
        }
        return None;
    }
    if level == 87 {
        if t == 2 && n == 2 {
            return Some(CoreParams {
                level: 87,
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                beta: 120,
                gamma1: 524288,
                gamma2: 261888,
                omega: 75,
                lambda_bytes: 64,
                t: 2,
                n: 2,
                k_sessions: 3,
                sigma0: 200000,
                sigma1: 30000,
                ln_m_q64: LN_M_87_2_2,
                sigma_ad: 0,
            });
        }
        if t == 2 && n == 3 {
            return Some(CoreParams {
                level: 87,
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                beta: 120,
                gamma1: 524288,
                gamma2: 261888,
                omega: 75,
                lambda_bytes: 64,
                t: 2,
                n: 3,
                k_sessions: 4,
                sigma0: 200000,
                sigma1: 30000,
                ln_m_q64: LN_M_87_2_3,
                sigma_ad: 0,
            });
        }
        if t == 3 && n == 3 {
            return Some(CoreParams {
                level: 87,
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                beta: 120,
                gamma1: 524288,
                gamma2: 261888,
                omega: 75,
                lambda_bytes: 64,
                t: 3,
                n: 3,
                k_sessions: 6,
                sigma0: 165000,
                sigma1: 20000,
                ln_m_q64: LN_M_87_3_3,
                sigma_ad: 0,
            });
        }
        return None;
    }
    None
}

/// Approved Pebble-ADA parameter factory, STRICTLY restricted to ML-DSA-44 (`k = l = 4`,
/// `sigma_ad = 105424`). Returns `None` for ML-DSA-65 and ML-DSA-87.
pub fn approved_pebble_ada(level: u32, t: u32, n: u32) -> Option<CoreParams> {
    if level != 44 {
        return None;
    }
    if t == 2 && n == 2 {
        return Some(CoreParams {
            level: 44,
            k: 4,
            l: 4,
            eta: 2,
            tau: 39,
            beta: 78,
            gamma1: 131072,
            gamma2: 95232,
            omega: 80,
            lambda_bytes: 32,
            t: 2,
            n: 2,
            k_sessions: 150,
            sigma0: 12000,
            sigma1: 12000,
            ln_m_q64: LN_M_ADA_44_2_2,
            sigma_ad: ADA_44_SIGMA_AD,
        });
    }
    if t == 2 && n == 3 {
        return Some(CoreParams {
            level: 44,
            k: 4,
            l: 4,
            eta: 2,
            tau: 39,
            beta: 78,
            gamma1: 131072,
            gamma2: 95232,
            omega: 80,
            lambda_bytes: 32,
            t: 2,
            n: 3,
            k_sessions: 150,
            sigma0: 12000,
            sigma1: 12000,
            ln_m_q64: LN_M_ADA_44_2_3,
            sigma_ad: ADA_44_SIGMA_AD,
        });
    }
    if t == 3 && n == 3 {
        return Some(CoreParams {
            level: 44,
            k: 4,
            l: 4,
            eta: 2,
            tau: 39,
            beta: 78,
            gamma1: 131072,
            gamma2: 95232,
            omega: 80,
            lambda_bytes: 32,
            t: 3,
            n: 3,
            k_sessions: 150,
            sigma0: 9798,
            sigma1: 9798,
            ln_m_q64: LN_M_ADA_44_3_3,
            sigma_ad: ADA_44_SIGMA_AD,
        });
    }
    None
}

/// Adjust parallel session batch size `K` within `[1, 1024]` while preserving all other fields.
pub fn with_sessions(p: CoreParams, k_sessions: u32) -> Option<CoreParams> {
    if k_sessions < 1 || k_sessions > 1024 {
        return None;
    }
    let mut q = p;
    q.k_sessions = k_sessions;
    Some(q)
}

/// Check that a `CoreParams` satisfies all Lean preconditions.
pub fn params_valid(p: CoreParams) -> bool {
    if p.t < 1 || p.t > p.n || p.n > 16 {
        return false;
    }
    if p.k_sessions < 1 || p.k_sessions > 1024 {
        return false;
    }
    if p.sigma0 < 2 || p.sigma0 >= MAX_SIGMA || p.sigma1 < 2 || p.sigma1 >= MAX_SIGMA {
        return false;
    }
    if p.beta != p.tau * p.eta || p.gamma1 <= p.beta {
        return false;
    }
    if p.sigma_ad != 0 {
        if p.level != 44 || p.k != 4 || p.l != 4 || p.sigma_ad != ADA_44_SIGMA_AD {
            return false;
        }
    }
    true
}

/// Valid Gaussian width for fallible `Gauss::new`.
pub fn valid_sigma(sigma: u64) -> bool {
    sigma >= 2 && sigma < MAX_SIGMA
}

/// Maximum number of RSS shares owned by one party in `(N, T)` (for `N <= 3`, at most 3;
/// generally `<= 1 << n`, here exact for approved `(2,2),(2,3),(3,3)` and safe upper bound).
pub fn max_shares_per_party(n: u32, t: u32) -> u32 {
    if n == 2 && t == 2 {
        1
    } else if n == 2 && t == 3 {
        0
    } else if n == 3 && t == 2 {
        2
    } else if n == 3 && t == 3 {
        1
    } else {
        16
    }
}

/// Exact honest per-party `||z_j||_inf` strict upper bound for Round-3 verification.
///
/// An honest party's `z_j^(0) = y_j^(0) + c * s_j^(0) (+ y' if designated ADA)` ALWAYS has
/// every coefficient strictly below this bound in absolute value.
pub fn per_party_z_bound(p: CoreParams, is_designated: bool) -> i32 {
    let b0 = bits_for(p.sigma0);
    let y_cap = 1i32 << b0;
    let s_cap = (p.beta * max_shares_per_party(p.n, p.t)) as i32;
    let ad_cap = if is_designated && p.sigma_ad > 0 {
        1i32 << bits_for(p.sigma_ad)
    } else {
        0i32
    };
    y_cap + ad_cap + s_cap + 1
}

/// Pebble-ADA Verify-AD residual squared-norm check (uses `sigma1` = `sigma[1]`,
/// the `k`-part width, NOT `sigma0`):
/// `||d||_2^2 <= (0.53)^2 * sigma1^2 * T * k * 256`.
pub fn ad_verify_norm_sq_ok(sq_norm: u128, sigma1: u64, t: u32, k: u32) -> bool {
    if sq_norm > 1000000000000000000000000000000 {
        return false;
    }
    let sp = sigma1 as u128;
    let rhs = 2809u128 * sp * sp * (t as u128) * (k as u128) * 256u128;
    sq_norm * 10000u128 <= rhs
}
