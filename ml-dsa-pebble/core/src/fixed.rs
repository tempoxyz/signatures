//! Q64 fixed-point `exp(-x)` with branchless constant-time operations.

/// `floor(pi * 2^96)`.
pub const PI_Q96: u128 = 248902613312231085230521944622;
/// `floor(ln 2 * 2^64)`.
pub const LN2_Q64: u128 = 12786308645202655659;
/// `floor(log2(e) * 2^32)`.
pub const LOG2E_Q32: u128 = 6196328018;
/// Inputs clamped below `128 * 2^64` for Q64 `exp_neg_q64`.
pub const X_CAP: u128 = 2361183241434822606848;
/// Inputs clamped below `256 * 2^64` for extended-precision `exp_neg_extended`.
pub const X_CAP_EXT: u128 = 4722366482869645213696;
/// `2^128 - 1`.
pub const ALL_ONES: u128 = 340282366920938463463374607431768211455;
/// `2^64 - 1`.
pub const ALL_ONES_64: u64 = 18446744073709551615;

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

/// Branchless 64-bit all-ones mask if `b`, else zero.
pub fn mask64(b: bool) -> u64 {
    ALL_ONES_64 * (b as u64)
}

/// Extended range reduction `x = k * ln 2 + r` with `0 <= r < ln 2`, for `x < X_CAP_EXT = 256 * 2^64`.
pub fn reduce_extended(x: u128) -> (u32, u128) {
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

/// Extended-precision branchless `exp(-x)` returning `(mantissa_q64, shift)` representing
/// `mantissa_q64 * 2^(-(64 + shift))` for any Q64 input `x` (clamped to `X_CAP_EXT - 1`).
///
/// `mantissa_q64` stays strictly positive (`>= 2^64 - LN2_Q64 > 2^62`) across the entire
/// `5.585 * sigma` Gaussian tail (`k <= 141`, `k <= 203`, and all `x < X_CAP_EXT`).
pub fn exp_neg_extended(x: u128) -> (u64, u32) {
    let xc = min128(x, X_CAP_EXT - 1);
    let (k, r) = reduce_extended(xc);
    let e = exp_neg_small(r);
    let mant = min128(e, 18446744073709551615) as u64;
    (mant, k)
}

/// Convert `exp_neg_extended(x)` into a 256-bit big-endian threshold `(t0, t1, t2, t3)`
/// equal to `floor(mantissa_q64 * 2^192 / 2^shift)`, branchlessly.
pub fn exp_neg_u256_threshold(x: u128) -> (u64, u64, u64, u64) {
    let (mant, shift) = exp_neg_extended(x);
    let q = shift >> 6;
    let rem = shift & 63;
    let m128 = mant as u128;
    let hi = (m128 >> rem) as u64;
    let lo = (m128 << (64 - rem)) as u64;
    let m0 = mask64(q == 0);
    let m1 = mask64(q == 1);
    let m2 = mask64(q == 2);
    let m3 = mask64(q == 3);
    let t0 = hi & m0;
    let t1 = (lo & m0) | (hi & m1);
    let t2 = (lo & m1) | (hi & m2);
    let t3 = (lo & m2) | (hi & m3);
    (t0, t1, t2, t3)
}

/// Branchless 256-bit unsigned strict less-than: `(u0, u1, u2, u3) < (t0, t1, t2, t3)`
/// in big-endian 64-bit limb order (`u0` most significant).
pub fn lt_u256(u0: u64, u1: u64, u2: u64, u3: u64, t0: u64, t1: u64, t2: u64, t3: u64) -> bool {
    let lt0 = u0 < t0;
    let eq0 = u0 == t0;
    let lt1 = u1 < t1;
    let eq1 = u1 == t1;
    let lt2 = u2 < t2;
    let eq2 = u2 == t2;
    let lt3 = u3 < t3;
    lt0 | (eq0 & (lt1 | (eq1 & (lt2 | (eq2 & lt3)))))
}

/// Branchless 256-bit Bernoulli trial `u / 2^256 < exp(-x)` using extended-precision `exp_neg`.
pub fn lt_exp_neg_u256(x: u128, u0: u64, u1: u64, u2: u64, u3: u64) -> bool {
    let (t0, t1, t2, t3) = exp_neg_u256_threshold(x);
    lt_u256(u0, u1, u2, u3, t0, t1, t2, t3)
}
