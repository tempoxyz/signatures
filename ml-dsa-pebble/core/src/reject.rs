//! Per-party rejection test of Pebble.Sign2 (Alg. 13 lines 8-10).

use crate::fixed::{exp_neg_q64, lt_exp_neg_u256};

/// `X = 2 <z, v> - <v, v>` over centred coefficients.
///
/// Returns `None` if `z.len() != v.len()` instead of silently truncating.
pub fn stat(z: &[i32], v: &[i32]) -> Option<i64> {
    if z.len() != v.len() {
        return None;
    }
    let mut acc: i64 = 0;
    let mut j: usize = 0;
    while j < z.len() {
        let zj = z[j] as i64;
        let vj = v[j] as i64;
        acc = acc + (2 * zj - vj) * vj;
        j += 1;
    }
    Some(acc)
}

/// Signed Q64 exponent `a = floor((coef0 * x0 + coef1 * x1) / 2^32) + ln_m`.
pub fn exponent_q64(coef0: u128, x0: i64, coef1: u128, x1: i64, ln_m: u128) -> i128 {
    let t0 = (coef0 as i128) * (x0 as i128);
    let t1 = (coef1 as i128) * (x1 as i128);
    ((t0 + t1) >> 32) + (ln_m as i128)
}

/// Branchless acceptance: `a <= 0 || u < exp_neg_q64(a)`.
pub fn accept(a: i128, u: u64) -> bool {
    let nonpos = a <= 0;
    let m = 0i128 - (nonpos as i128);
    let ap = (a & !m) as u128;
    let e = exp_neg_q64(ap);
    nonpos | (u < e)
}

/// Extended-precision branchless acceptance using a 256-bit uniform `(u0, u1, u2, u3)`.
pub fn accept_extended(a: i128, u0: u64, u1: u64, u2: u64, u3: u64) -> bool {
    let nonpos = a <= 0;
    let m = 0i128 - (nonpos as i128);
    let ap = (a & !m) as u128;
    let acc = lt_exp_neg_u256(ap, u0, u1, u2, u3);
    nonpos | acc
}
