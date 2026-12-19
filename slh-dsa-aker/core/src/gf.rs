//! Branchless `GF(2^64) = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)` arithmetic.
//!
//! All field operations (clmul, reduce, gf_mul, gf_inner, powers) are strictly
//! branchless with respect to secret operands (using arithmetic masks via sel).
use crate::share::sel;

/// Branchless carry-less 64x64 -> 128-bit product (hi, lo).
/// Contains NO secret-dependent branches.
pub fn clmul(a: u64, b: u64) -> (u64, u64) {
    let mut lo: u64 = sel(b, a);
    let mut hi: u64 = 0;
    let mut i: u32 = 1;
    while i < 64 {
        let bit_i = (b >> i) & 1;
        lo ^= sel(bit_i, a << i);
        hi ^= sel(bit_i, a >> (64 - i));
        i += 1;
    }
    (hi, lo)
}

/// Reduce hi*X^64 + lo modulo X^64 + X^4 + X^3 + X + 1.
pub fn reduce(hi: u64, lo: u64) -> u64 {
    let t = hi ^ (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    lo ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4)
}

/// Branchless four-bit Horner multiplication in GF(2^64).
pub fn gf_mul(a: u64, b: u64) -> u64 {
    let a1 = reduce(a >> 63, a << 1);
    let a2 = reduce(a >> 62, a << 2);
    let a3 = reduce(a >> 61, a << 3);

    let mut acc: u64 = 0;
    let mut i: u32 = 64;
    while i >= 4 {
        i -= 4;
        let d = b >> i;
        let digit = sel(d, a) ^ sel(d >> 1, a1) ^ sel(d >> 2, a2) ^ sel(d >> 3, a3);
        acc = reduce(acc >> 60, acc << 4) ^ digit;
    }
    acc
}

/// Reference branchless multiplication via clmul + reduce (mathematically equal to gf_mul).
pub fn gf_mul_clmul(a: u64, b: u64) -> u64 {
    let (hi, lo) = clmul(a, b);
    reduce(hi, lo)
}

/// Inner product `sum_l coef[l] * tag[l]` over `GF(2^64)`.
pub fn gf_inner(coef: &[u64], tag: &[u64]) -> u64 {
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < tag.len() {
        acc ^= gf_mul(coef[i], tag[i]);
        i += 1;
    }
    acc
}

/// Alias kept for API symmetry with the reference crate.
pub fn inner(coef: &[u64], tag: &[u64]) -> u64 {
    gf_inner(coef, tag)
}

/// Powers s^1 .. s^count in GF(2^64).
pub fn powers(s: u64, count: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut x = s;
    let mut i: usize = 0;
    while i < count {
        out.push(x);
        x = gf_mul(x, s);
        i += 1;
    }
    out
}
