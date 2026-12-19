//! Q64 fixed-point `exp(-x)` with branchless constant-time operations.

/// `floor(pi * 2^64)`.
pub const PI_Q64: u128 = 57952155664616982739;
/// `floor(pi * 2^96)`.
pub const PI_Q96: u128 = 248902613312231085230521944622;
/// `floor(ln 2 * 2^64)`.
pub const LN2_Q64: u128 = 12786308645202655659;
/// `floor(log2(e) * 2^32)`.
pub const LOG2E_Q32: u128 = 6196328018;
/// `2^64`.
pub const ONE_Q64: u128 = 18446744073709551616;
/// Inputs clamped below `128 * 2^64`.
pub const X_CAP: u128 = 2361183241434822606848;
/// `2^128 - 1`.
pub const ALL_ONES: u128 = 340282366920938463463374607431768211455;

/// Branchless all-ones mask if `b`, else zero.
pub fn mask128(b: bool) -> u128 {
    ALL_ONES * (b as u128)
}

/// Branchless `min(a, b)`.
pub fn min128(a: u128, b: u128) -> u128 {
    let m = mask128(a < b);
    (a & m) | (b & !m)
}

/// Range reduction `x = k * ln 2 + r` with `0 <= r < ln 2`, for `x < X_CAP`.
pub fn reduce(x: u128) -> (u32, u128) {
    let hi = x >> 32;
    let k0 = (hi * LOG2E_Q32) >> 64;
    let base = k0 * LN2_Q64;
    let r0 = x - base;
    let c1 = r0 >= LN2_Q64;
    let r1 = r0 - (LN2_Q64 & mask128(c1));
    let c2 = r1 >= LN2_Q64;
    let r2 = r1 - (LN2_Q64 & mask128(c2));
    let c3 = r2 >= LN2_Q64;
    let r3 = r2 - (LN2_Q64 & mask128(c3));
    let k = (k0 as u32) + (c1 as u32) + (c2 as u32) + (c3 as u32);
    (k, r3)
}

/// `INV_FACT[i] = floor(2^64 / i!)` for `i = 0..=24`.
pub const INV_FACT: [u128; 25] = [
    18446744073709551616,
    18446744073709551616,
    9223372036854775808,
    3074457345618258602,
    768614336404564650,
    153722867280912930,
    25620477880152155,
    3660068268593165,
    457508533574145,
    50834281508238,
    5083428150823,
    462129831893,
    38510819324,
    2962370717,
    211597908,
    14106527,
    881657,
    51862,
    2881,
    151,
    7,
    0,
    0,
    0,
    0,
];

/// Branchless Horner evaluation of `2^64 * exp(-r)` for `r < 2^64` in Q64.
pub fn exp_neg_small(r: u128) -> u128 {
    let mut p: u128 = INV_FACT[24];
    let mut i: usize = 24;
    while i > 0 {
        i -= 1;
        let rp = (r * p) >> 64;
        p = INV_FACT[i] - min128(rp, INV_FACT[i]);
    }
    p
}

/// Branchless `floor(2^64 * exp(-x))`, saturated to `u64::MAX`, for any Q64 input `x`.
pub fn exp_neg_q64(x: u128) -> u64 {
    let xc = min128(x, X_CAP - 1);
    let (k, r) = reduce(xc);
    let e = exp_neg_small(r);
    let sh = min128(k as u128, 127) as u32;
    let v = e >> sh;
    min128(v, 18446744073709551615) as u64
}
