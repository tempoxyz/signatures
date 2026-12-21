//! Constant-time discrete Gaussian trial `D_sigma`, `rho_sigma(x) = exp(-pi x^2 / sigma^2)`.

use crate::fixed::{exp_neg_q64, lt_exp_neg_u256, PI_Q96};

/// `floor(pi * 2^96 / sigma^2)` for `sigma >= 1`.
pub fn coef_q96(sigma: u64) -> u128 {
    let s = sigma as u128;
    PI_Q96 / (s * s)
}

/// Smallest `bits <= 40` such that `2^bits >= 5.585 * sigma` (tail probability `< 2^-141`).
pub fn bits_for(sigma: u64) -> u32 {
    let need = (sigma as u128) * 5585;
    let mut b: u32 = 0;
    while ((1u128 << b) * 1000) < need && b < 40 {
        b += 1;
    }
    b
}

/// One constant-time sampler trial returning `(accepted, x)`.
pub fn trial(coef: u128, bits: u32, cand: u64, u: u64) -> (bool, i64) {
    let m = cand & ((1u64 << bits) - 1);
    let sign = (cand >> bits) & 1;
    let m2 = (m as u128) * (m as u128);
    let a = (m2 * coef) >> 32;
    let e = exp_neg_q64(a);
    let neg_zero = (m == 0) & (sign == 1);
    let ok = (u < e) & !neg_zero;
    let mi = m as i64;
    let si = sign as i64;
    let x = (mi ^ (0i64 - si)) + si;
    (ok, x)
}

/// Extended-precision constant-time sampler trial comparing a 256-bit uniform
/// `(u0, u1, u2, u3)` against `exp(-pi * m^2 / sigma^2)` without 3.76-sigma zero-clipping.
pub fn trial_extended(
    coef: u128,
    bits: u32,
    cand: u64,
    u0: u64,
    u1: u64,
    u2: u64,
    u3: u64,
) -> (bool, i64) {
    let m = cand & ((1u64 << bits) - 1);
    let sign = (cand >> bits) & 1;
    let m2 = (m as u128) * (m as u128);
    let a = (m2 * coef) >> 32;
    let acc = lt_exp_neg_u256(a, u0, u1, u2, u3);
    let neg_zero = (m == 0) & (sign == 1);
    let ok = acc & !neg_zero;
    let mi = m as i64;
    let si = sign as i64;
    let x = (mi ^ (0i64 - si)) + si;
    (ok, x)
}
