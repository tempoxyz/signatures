//! FIPS 204 Algorithms 41, 42, and 45 with 16-wide AVX-512 intrinsics.
//!
//! A 256-coefficient polynomial occupies 16 ZMM registers (`[__m512i; 16]`), so all eight NTT
//! and inverse-NTT layers execute in a single pass in registers without spilling to memory.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    clippy::integer_division_remainder_used,
    reason = "SIMD lane casts and compile-time public twiddle table generation"
)]

use super::{BaseField, NttPolynomial};
use core::arch::x86_64::{
    __m512i, _mm_extract_epi32, _mm_loadu_si128, _mm_madd_epi16, _mm_maddubs_epi16,
    _mm_packus_epi16, _mm_set1_epi16, _mm_set1_epi32, _mm_setr_epi8, _mm_shuffle_epi8,
    _mm_storel_epi64, _mm_test_epi8_mask, _mm512_add_epi32, _mm512_add_epi64, _mm512_and_si512,
    _mm512_castps_si512, _mm512_castsi512_ps, _mm512_cmpeq_epi32_mask, _mm512_cmplt_epi32_mask,
    _mm512_cmplt_epu32_mask, _mm512_cvtepi32_epi8, _mm512_loadu_si512, _mm512_mask_add_epi32,
    _mm512_mask_blend_epi32, _mm512_mask_mov_epi32, _mm512_mask_sub_epi32, _mm512_mul_epi32,
    _mm512_mullo_epi32, _mm512_set_epi32, _mm512_set1_epi32, _mm512_set1_epi64,
    _mm512_setzero_si512, _mm512_shuffle_i32x4, _mm512_shuffle_i64x2, _mm512_shuffle_ps,
    _mm512_srai_epi32, _mm512_srli_epi32, _mm512_srli_epi64, _mm512_storeu_si512, _mm512_sub_epi32,
    _mm512_sub_epi64, _mm512_ternarylogic_epi32, _mm512_unpackhi_epi32, _mm512_unpackhi_epi64,
    _mm512_unpacklo_epi32, _mm512_unpacklo_epi64,
};
use hybrid_array::typenum::Unsigned;
use hybrid_array::{Array, typenum::U256};
use module_lattice::montgomery::MontgomeryField;

type Elem = crate::algebra::Elem;

const Q: i32 = BaseField::MONTGOMERY.q();
const QINV: i32 = 58_728_449; // Q^{-1} mod 2^32

const ZETAS: [i32; 256] = *super::ZETAS.values();
const INVERSE_256: u64 = 8_347_681;

const fn center_mod_q(x: i32) -> i32 {
    let mut r = x % Q;
    if r > (Q - 1) / 2 {
        r -= Q;
    } else if r < -(Q - 1) / 2 {
        r += Q;
    }
    r
}

/// Converts a Montgomery-domain twiddle `z * 2^32 mod q` into a centered standard twiddle in
/// `[-(q-1)/2, (q-1)/2]`.
const fn from_montgomery_centered(z_mont: i32) -> i32 {
    let m = z_mont.wrapping_mul(QINV) as i64;
    let r = ((z_mont as i64 - m * Q as i64) >> 32) as i32;
    center_mod_q(r)
}

/// Shoup quotient multiplier `round(z * 2^32 / q)` for a centered twiddle `z`.
const fn shoup_bar(z: i32) -> i32 {
    let q64 = Q as i64;
    let res = if z >= 0 {
        (((z as i64) << 32) + (q64 / 2)) / q64
    } else {
        -((((-(z as i64)) << 32) + (q64 / 2)) / q64)
    };
    res as i32
}

const fn build_std_zetas() -> ([i32; 256], [i32; 256]) {
    let mut z = [0i32; 256];
    let mut zb = [0i32; 256];
    let mut i = 0;
    while i < 256 {
        let s = from_montgomery_centered(ZETAS[i]);
        z[i] = s;
        zb[i] = shoup_bar(s);
        i += 1;
    }
    (z, zb)
}

const ZETAS_STD_PAIR: ([i32; 256], [i32; 256]) = build_std_zetas();
const ZETAS_STD: [i32; 256] = ZETAS_STD_PAIR.0;
const ZETAS_BAR: [i32; 256] = ZETAS_STD_PAIR.1;

const fn scaling(scale: u64) -> ((i32, i32), (i32, i32)) {
    let zeta = Q as u64 - module_lattice::montgomery::powers::<256>(Q as u64, 1753)[1];
    let last = center_mod_q((zeta * scale % Q as u64) as i32);
    let sc = center_mod_q((scale % Q as u64) as i32);
    ((last, shoup_bar(last)), (sc, shoup_bar(sc)))
}

const SCALING: ((i32, i32), (i32, i32)) = scaling(INVERSE_256);
const SCALING_R: ((i32, i32), (i32, i32)) =
    scaling(INVERSE_256 * BaseField::MONTGOMERY.r_mod_q() as u64 % Q as u64);

#[inline]
#[allow(unsafe_code, reason = "valid slice load")]
#[target_feature(enable = "avx512f")]
fn load16(f: &Array<Elem, U256>, i: usize) -> __m512i {
    const {
        assert!(size_of::<Elem>() == size_of::<i32>());
        assert!(align_of::<Elem>() == align_of::<i32>());
    }
    // SAFETY: `i < 16`, so `16 * i + 16 <= 256`.
    unsafe { _mm512_loadu_si512(f.as_ptr().add(16 * i).cast()) }
}

#[inline]
#[allow(unsafe_code, reason = "valid slice store")]
#[target_feature(enable = "avx512f")]
fn store16(out: &mut Array<Elem, U256>, i: usize, v: __m512i) {
    const {
        assert!(size_of::<Elem>() == size_of::<i32>());
        assert!(align_of::<Elem>() == align_of::<i32>());
    }
    // SAFETY: `i < 16`, so `16 * i + 16 <= 256`.
    unsafe { _mm512_storeu_si512(out.as_mut_ptr().add(16 * i).cast(), v) };
}

/// Maps `(-q, q)` to `[0, q)`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn canonical_centered(a: __m512i) -> __m512i {
    let neg = _mm512_cmplt_epi32_mask(a, _mm512_setzero_si512());
    _mm512_mask_add_epi32(a, neg, a, _mm512_set1_epi32(Q))
}

/// Maps `(-q, 2q)` to `[0, q)`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn canonical(a: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let nonneg = canonical_centered(a);
    let ge_q = _mm512_cmplt_epu32_mask(_mm512_set1_epi32(Q - 1), nonneg);
    _mm512_mask_sub_epi32(nonneg, ge_q, nonneg, q)
}

/// Signed Barrett-like reduction matching `avx2::reduce`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn reduce(a: __m512i) -> __m512i {
    let t = _mm512_srai_epi32::<23>(_mm512_add_epi32(a, _mm512_set1_epi32(1 << 22)));
    _mm512_sub_epi32(a, _mm512_mullo_epi32(t, _mm512_set1_epi32(Q)))
}

/// Combine the high 32 bits of each 64-bit lane in `even_diff` and `odd_diff` into 16
/// interleaved 32-bit lanes using 1-cycle `vpsrlq` + `vpternlogd` (avoiding double-pumped
/// `vpermt2d` on Zen 4).
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn pack_montgomery_halves(even_diff: __m512i, odd_diff: __m512i) -> __m512i {
    let re = _mm512_srli_epi64::<32>(even_diff);
    let hi32 = _mm512_set1_epi64(0xFFFF_FFFF_0000_0000u64 as i64);
    // 0xF8 = A | (B & C): low 32 bits from `re` (whose high 32 bits are 0), high 32 bits from `odd_diff`.
    _mm512_ternarylogic_epi32::<0xF8>(re, odd_diff, hi32)
}

/// Montgomery reduction of 8 even and 8 odd 64-bit signed products to 16 32-bit lanes in `(-q, q)`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn montgomery_reduce(even: __m512i, odd: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let qinv = _mm512_set1_epi32(QINV);
    let me = _mm512_mullo_epi32(even, qinv);
    let mo = _mm512_mullo_epi32(odd, qinv);
    let te = _mm512_mul_epi32(me, q);
    let to = _mm512_mul_epi32(mo, q);
    pack_montgomery_halves(_mm512_sub_epi64(even, te), _mm512_sub_epi64(odd, to))
}

/// 16-wide Shoup/Barrett modular multiply `x * z mod q` where `z` is a centered broadcast
/// twiddle and `z_bar = round(z * 2^32 / q)`. Uses 2 `vpmuldq` + 2 `vpmulld` (vs 4 `vpmuldq`
/// + 1 `vpmulld` for Montgomery).
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn mul_splat(x: __m512i, z: i32, z_bar: i32) -> __m512i {
    let zv = _mm512_set1_epi32(z);
    let zb = _mm512_set1_epi32(z_bar);
    let q = _mm512_set1_epi32(Q);
    let x_odd = _mm512_srli_epi64::<32>(x);
    let pe = _mm512_mul_epi32(x, zb);
    let po = _mm512_mul_epi32(x_odd, zb);
    let qhat = pack_montgomery_halves(pe, po);
    let lo = _mm512_mullo_epi32(x, zv);
    let hi = _mm512_mullo_epi32(qhat, q);
    _mm512_sub_epi32(lo, hi)
}

/// 16-wide Shoup/Barrett modular multiply when adjacent even/odd lanes share the same `zb`
/// (layers 4, 5, 6), avoiding the `zb_odd` shift.
#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn mul_vec_paired(x: __m512i, zv: __m512i, zb: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let x_odd = _mm512_srli_epi64::<32>(x);
    let pe = _mm512_mul_epi32(x, zb);
    let po = _mm512_mul_epi32(x_odd, zb);
    let qhat = pack_montgomery_halves(pe, po);
    let lo = _mm512_mullo_epi32(x, zv);
    let hi = _mm512_mullo_epi32(qhat, q);
    _mm512_sub_epi32(lo, hi)
}

/// 16-wide Shoup/Barrett modular multiply with per-lane factors `zv` and `zb = round(zv * 2^32 / q)`.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul_vec(x: __m512i, zv: __m512i, zb: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let x_odd = _mm512_srli_epi64::<32>(x);
    let zb_odd = _mm512_srli_epi64::<32>(zb);
    let pe = _mm512_mul_epi32(x, zb);
    let po = _mm512_mul_epi32(x_odd, zb_odd);
    let qhat = pack_montgomery_halves(pe, po);
    let lo = _mm512_mullo_epi32(x, zv);
    let hi = _mm512_mullo_epi32(qhat, q);
    _mm512_sub_epi32(lo, hi)
}

/// Forward butterfly with one broadcast twiddle.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    let t = mul_splat(b, z, z_bar);
    (_mm512_add_epi32(a, t), _mm512_sub_epi32(a, t))
}

#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn butterfly_vec_paired(
    a: __m512i,
    b: __m512i,
    zv: __m512i,
    zb: __m512i,
) -> (__m512i, __m512i) {
    let t = mul_vec_paired(b, zv, zb);
    (_mm512_add_epi32(a, t), _mm512_sub_epi32(a, t))
}

#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn butterfly_vec(
    a: __m512i,
    b: __m512i,
    zv: __m512i,
    zb: __m512i,
) -> (__m512i, __m512i) {
    let t = mul_vec(b, zv, zb);
    (_mm512_add_epi32(a, t), _mm512_sub_epi32(a, t))
}

/// Inverse butterfly with one broadcast twiddle.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[must_use]
pub fn inv_butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    (
        _mm512_add_epi32(a, b),
        mul_splat(_mm512_sub_epi32(a, b), z, z_bar),
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn inv_butterfly_vec_paired(
    a: __m512i,
    b: __m512i,
    zv: __m512i,
    zb: __m512i,
) -> (__m512i, __m512i) {
    (
        _mm512_add_epi32(a, b),
        mul_vec_paired(_mm512_sub_epi32(a, b), zv, zb),
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn inv_butterfly_vec(a: __m512i, b: __m512i, zv: __m512i, zb: __m512i) -> (__m512i, __m512i) {
    (
        _mm512_add_epi32(a, b),
        mul_vec(_mm512_sub_epi32(a, b), zv, zb),
    )
}

#[inline]
#[allow(unsafe_code, reason = "valid constant array load")]
#[target_feature(enable = "avx512f")]
fn load_const16(arr: &[i32; 16]) -> __m512i {
    // SAFETY: `arr` is a 16-element `i32` array (64 bytes), valid for an unaligned 512-bit load.
    unsafe { _mm512_loadu_si512(arr.as_ptr().cast()) }
}

#[repr(C)]
struct ShortTables<T = [[i32; 16]; 8]> {
    z4: T,
    z4q: T,
    z5: T,
    z5q: T,
    z6: T,
    z6q: T,
    z7: T,
    z7q: T,
}

const fn build_short_tables(inv: bool) -> ShortTables {
    let mut z4 = [[0i32; 16]; 8];
    let mut z4q = [[0i32; 16]; 8];
    let mut z5 = [[0i32; 16]; 8];
    let mut z5q = [[0i32; 16]; 8];
    let mut z6 = [[0i32; 16]; 8];
    let mut z6q = [[0i32; 16]; 8];
    let mut z7 = [[0i32; 16]; 8];
    let mut z7q = [[0i32; 16]; 8];

    // Lane positions for pair k (covering coeffs 32*k .. 32*k + 32):
    // After step 4 shuffle: lo = [0..7 | 16..23], hi = [8..15 | 24..31]
    //   block indices in layer 4 (16 blocks): 2*k for lanes 0..8, 2*k+1 for lanes 8..16.
    // After step 5 shuffle: a5 = [0..3, 8..11 | 16..19, 24..27]
    //   block indices in layer 5 (32 blocks): [4k, 4k+1, 4k+2, 4k+3] each repeated 4x.
    // After step 6 unpack64: a6 = [0,1, 4,5 | 8,9, 12,13 | 16,17, 20,21 | 24,25, 28,29]
    //   block indices in layer 6 (64 blocks): [8k+0, 8k+1, 8k+2, 8k+3, 8k+4, 8k+5, 8k+6, 8k+7] each repeated 2x.
    // After step 7 permutex2var (even/odd):
    //   a7 = [0, 4, 8, 12, 16, 20, 24, 28, 2, 6, 10, 14, 18, 22, 26, 30]
    //   block indices in layer 7 (128 blocks): 16*k + a7_offset / 2!
    let z4_blk: [usize; 16] = if inv {
        [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1]
    } else {
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    };
    let z5_blk: [usize; 16] = if inv {
        [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
    } else {
        [0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3]
    };
    let z6_blk: [usize; 16] = if inv {
        [0, 0, 4, 4, 1, 1, 5, 5, 2, 2, 6, 6, 3, 3, 7, 7]
    } else {
        [0, 0, 1, 1, 4, 4, 5, 5, 2, 2, 3, 3, 6, 6, 7, 7]
    };
    let z7_blk: [usize; 16] = if inv {
        [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15]
    } else {
        [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15]
    };

    let mut k = 0;
    while k < 8 {
        let mut l = 0;
        while l < 16 {
            let b4 = 2 * k + z4_blk[l];
            let b5 = 4 * k + z5_blk[l];
            let b6 = 8 * k + z6_blk[l];
            let b7 = 16 * k + z7_blk[l];

            let f4 = if inv {
                -ZETAS_STD[31 - b4]
            } else {
                ZETAS_STD[16 + b4]
            };
            let f5 = if inv {
                -ZETAS_STD[63 - b5]
            } else {
                ZETAS_STD[32 + b5]
            };
            let f6 = if inv {
                -ZETAS_STD[127 - b6]
            } else {
                ZETAS_STD[64 + b6]
            };
            let f7 = if inv {
                -ZETAS_STD[255 - b7]
            } else {
                ZETAS_STD[128 + b7]
            };

            z4[k][l] = f4;
            z4q[k][l] = shoup_bar(f4);
            z5[k][l] = f5;
            z5q[k][l] = shoup_bar(f5);
            z6[k][l] = f6;
            z6q[k][l] = shoup_bar(f6);
            z7[k][l] = f7;
            z7q[k][l] = shoup_bar(f7);
            l += 1;
        }
        k += 1;
    }

    ShortTables {
        z4,
        z4q,
        z5,
        z5q,
        z6,
        z6q,
        z7,
        z7q,
    }
}

// Keep the inverse words ZMM-aligned; both paths load them as registers at the point of use.
static FWD_SHORT_WORDS: ShortTables = build_short_tables(false);
static INV_SHORT_WORDS: ShortTables<ShortWords> = {
    let table = build_short_tables(true);
    ShortTables {
        z4: ShortWords(table.z4),
        z4q: ShortWords(table.z4q),
        z5: ShortWords(table.z5),
        z5q: ShortWords(table.z5q),
        z6: ShortWords(table.z6),
        z6q: ShortWords(table.z6q),
        z7: ShortWords(table.z7),
        z7q: ShortWords(table.z7q),
    }
};

/// Pure register-level forward short layers (len = 8, 4, 2, 1) on pair `(a, b)`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
#[must_use]
pub fn fwd_short_pair_with(
    a: __m512i,
    b: __m512i,
    z4: __m512i,
    z4q: __m512i,
    z5: __m512i,
    z5q: __m512i,
    z6: __m512i,
    z6q: __m512i,
    z7: __m512i,
    z7q: __m512i,
) -> (__m512i, __m512i) {
    // Layer 4 (len = 8)
    let lo4 = _mm512_shuffle_i64x2::<0x44>(a, b);
    let hi4 = _mm512_shuffle_i64x2::<0xEE>(a, b);
    let (lo4, hi4) = butterfly_vec_paired(lo4, hi4, z4, z4q);

    // Layer 5 (len = 4)
    let a5 = _mm512_shuffle_i32x4::<0x88>(lo4, hi4);
    let b5 = _mm512_shuffle_i32x4::<0xDD>(lo4, hi4);
    let (a5, b5) = butterfly_vec_paired(a5, b5, z5, z5q);

    // Layer 6 (len = 2)
    let a6 = _mm512_unpacklo_epi64(a5, b5);
    let b6 = _mm512_unpackhi_epi64(a5, b5);
    let (a6, b6) = butterfly_vec_paired(a6, b6, z6, z6q);

    // Layer 7 (len = 1) using 1-cycle in-lane shuffles (no vpermt2d)
    let a7 = _mm512_castps_si512(_mm512_shuffle_ps::<0x88>(
        _mm512_castsi512_ps(a6),
        _mm512_castsi512_ps(b6),
    ));
    let b7 = _mm512_castps_si512(_mm512_shuffle_ps::<0xDD>(
        _mm512_castsi512_ps(a6),
        _mm512_castsi512_ps(b6),
    ));
    let (a7, b7) = butterfly_vec(a7, b7, z7, z7q);

    // Restore sequential memory order [0..15], [16..31] using only 1-cycle shuffles:
    let u0 = _mm512_unpacklo_epi32(a7, b7);
    let u1 = _mm512_unpackhi_epi32(a7, b7);
    let w0 = _mm512_unpacklo_epi64(u0, u1);
    let w1 = _mm512_unpackhi_epi64(u0, u1);
    let t0 = _mm512_shuffle_i32x4::<0x88>(w0, w1);
    let t1 = _mm512_shuffle_i32x4::<0xDD>(w0, w1);
    (
        _mm512_shuffle_i32x4::<0xD8>(t0, t0),
        _mm512_shuffle_i32x4::<0xD8>(t1, t1),
    )
}

/// Runs forward short layers (len = 8, 4, 2, 1) on pair `k` (`a = [0..16]`, `b = [16..32]`).
#[inline]
#[target_feature(enable = "avx512f")]
fn fwd_short_pair(a: __m512i, b: __m512i, k: usize) -> (__m512i, __m512i) {
    fwd_short_pair_with(
        a,
        b,
        load_const16(&FWD_SHORT_WORDS.z4[k]),
        load_const16(&FWD_SHORT_WORDS.z4q[k]),
        load_const16(&FWD_SHORT_WORDS.z5[k]),
        load_const16(&FWD_SHORT_WORDS.z5q[k]),
        load_const16(&FWD_SHORT_WORDS.z6[k]),
        load_const16(&FWD_SHORT_WORDS.z6q[k]),
        load_const16(&FWD_SHORT_WORDS.z7[k]),
        load_const16(&FWD_SHORT_WORDS.z7q[k]),
    )
}

/// Pure register-level inverse short layers (len = 1, 2, 4, 8) on pair `(a, b)`.
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
#[must_use]
pub fn inv_short_pair_with(
    a: __m512i,
    b: __m512i,
    z4: __m512i,
    z4q: __m512i,
    z5: __m512i,
    z5q: __m512i,
    z6: __m512i,
    z6q: __m512i,
    z7: __m512i,
    z7q: __m512i,
) -> (__m512i, __m512i) {
    // Layer 7 (len = 1): split even/odd directly from sequential [0..15], [16..31]
    let a7 = _mm512_castps_si512(_mm512_shuffle_ps::<0x88>(
        _mm512_castsi512_ps(a),
        _mm512_castsi512_ps(b),
    ));
    let b7 = _mm512_castps_si512(_mm512_shuffle_ps::<0xDD>(
        _mm512_castsi512_ps(a),
        _mm512_castsi512_ps(b),
    ));
    let (a7, b7) = inv_butterfly_vec(a7, b7, z7, z7q);

    // Layer 6 (len = 2)
    let r7_lo = _mm512_unpacklo_epi32(a7, b7);
    let r7_hi = _mm512_unpackhi_epi32(a7, b7);
    let a6 = _mm512_unpacklo_epi64(r7_lo, r7_hi);
    let b6 = _mm512_unpackhi_epi64(r7_lo, r7_hi);
    let (a6, b6) = inv_butterfly_vec_paired(a6, b6, z6, z6q);

    // Layer 5 (len = 4)
    let r6_lo = _mm512_unpacklo_epi64(a6, b6);
    let r6_hi = _mm512_unpackhi_epi64(a6, b6);
    let a5 = _mm512_shuffle_i32x4::<0x88>(r6_lo, r6_hi);
    let b5 = _mm512_shuffle_i32x4::<0xDD>(r6_lo, r6_hi);
    let (a5, b5) = inv_butterfly_vec_paired(a5, b5, z5, z5q);

    // Layer 4 (len = 8)
    let lo4 = _mm512_shuffle_i32x4::<0x88>(a5, b5);
    let hi4 = _mm512_shuffle_i32x4::<0xDD>(a5, b5);
    let (lo4, hi4) = inv_butterfly_vec_paired(lo4, hi4, z4, z4q);

    // Restore sequential [0..15], [16..31]
    (
        _mm512_shuffle_i32x4::<0x88>(lo4, hi4),
        _mm512_shuffle_i32x4::<0xDD>(lo4, hi4),
    )
}

/// Two radix-4 passes over 16 registers. Each group is read before any of
/// its four slots is written, so the source can also serve as scratch space.
#[inline]
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn ntt_256_regs<const REDUCE: bool, T>(
    mut v: T,
    source: impl Fn(&T, usize) -> __m512i,
    scratch: impl Fn(&T, usize) -> __m512i,
    store: impl Fn(T, usize, __m512i) -> T,
    z_long: &[i32; 16],
    zb_long: &[i32; 16],
    short_pair: impl Fn(__m512i, __m512i, usize) -> (__m512i, __m512i),
) -> T {
    // Pass 1 (radix-4): Layers 0 (len = 128) and 1 (len = 64)
    let (z0, z0b) = (z_long[1], zb_long[1]);
    let (z1_0, z1_0b) = (z_long[2], zb_long[2]);
    let (z1_1, z1_1b) = (z_long[3], zb_long[3]);
    for i in 0..4 {
        let (s0, s1, s2, s3) = (
            source(&v, i),
            source(&v, i + 4),
            source(&v, i + 8),
            source(&v, i + 12),
        );
        let (v0, v2) = butterfly_splat(s0, s2, z0, z0b);
        let (v1, v3) = butterfly_splat(s1, s3, z0, z0b);
        let (v0, v1) = butterfly_splat(v0, v1, z1_0, z1_0b);
        let (v2, v3) = butterfly_splat(v2, v3, z1_1, z1_1b);
        v = store(v, i, v0);
        v = store(v, i + 4, v1);
        v = store(v, i + 8, v2);
        v = store(v, i + 12, v3);
    }
    // Pass 2 (radix-4): Layers 2..7 + canonical(reduce(_))
    for q in 0..4 {
        let base = 4 * q;
        let (a0, a1, a2, a3) = (
            scratch(&v, base),
            scratch(&v, base + 1),
            scratch(&v, base + 2),
            scratch(&v, base + 3),
        );
        let (z2, z2b) = (z_long[4 + q], zb_long[4 + q]);
        let (a0, a2) = butterfly_splat(a0, a2, z2, z2b);
        let (a1, a3) = butterfly_splat(a1, a3, z2, z2b);

        let k0 = 2 * q;
        let (a0, a1) = butterfly_splat(a0, a1, z_long[8 + k0], zb_long[8 + k0]);
        let (a0, a1) = short_pair(a0, a1, k0);
        let (a0, a1) = if REDUCE {
            (canonical(reduce(a0)), canonical(reduce(a1)))
        } else {
            (a0, a1)
        };

        let k1 = 2 * q + 1;
        let (a2, a3) = butterfly_splat(a2, a3, z_long[8 + k1], zb_long[8 + k1]);
        let (a2, a3) = short_pair(a2, a3, k1);
        let (a2, a3) = if REDUCE {
            (canonical(reduce(a2)), canonical(reduce(a3)))
        } else {
            (a2, a3)
        };

        v = store(v, base, a0);
        v = store(v, base + 1, a1);
        v = store(v, base + 2, a2);
        v = store(v, base + 3, a3);
    }
    v
}

/// Pure register-level 256-coefficient inverse AVX-512 NTT (layers 7..0 + folded scaling).
///
/// # Safety
/// Requires AVX-512F.
#[inline]
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
#[must_use]
pub fn ntt_inverse_256_regs(
    mut v: [__m512i; 16],
    z_long: &[i32; 16],
    zb_long: &[i32; 16],
    z4: &[__m512i; 8],
    z4q: &[__m512i; 8],
    z5: &[__m512i; 8],
    z5q: &[__m512i; 8],
    z6: &[__m512i; 8],
    z6q: &[__m512i; 8],
    z7: &[__m512i; 8],
    z7q: &[__m512i; 8],
    last: i32,
    last_b: i32,
    scale: i32,
    scale_b: i32,
) -> [__m512i; 16] {
    for k in 0..8 {
        (v[2 * k], v[2 * k + 1]) = inv_short_pair_with(
            v[2 * k],
            v[2 * k + 1],
            z4[k],
            z4q[k],
            z5[k],
            z5q[k],
            z6[k],
            z6q[k],
            z7[k],
            z7q[k],
        );
    }
    for b in 0..8 {
        let idx = 15 - b;
        (v[2 * b], v[2 * b + 1]) =
            inv_butterfly_splat(v[2 * b], v[2 * b + 1], -z_long[idx], -zb_long[idx]);
    }
    for b in 0..4 {
        let idx = 7 - b;
        let (z, zb) = (-z_long[idx], -zb_long[idx]);
        for i in 0..2 {
            (v[4 * b + i], v[4 * b + i + 2]) =
                inv_butterfly_splat(v[4 * b + i], v[4 * b + i + 2], z, zb);
        }
    }
    for b in 0..2 {
        let idx = 3 - b;
        let (z, zb) = (-z_long[idx], -zb_long[idx]);
        for i in 0..4 {
            (v[8 * b + i], v[8 * b + i + 4]) =
                inv_butterfly_splat(v[8 * b + i], v[8 * b + i + 4], z, zb);
        }
    }
    for i in 0..8 {
        let (lo, hi) = inv_butterfly_splat(v[i], v[i + 8], last, last_b);
        v[i] = canonical(mul_splat(lo, scale, scale_b));
        v[i + 8] = canonical(hi);
    }
    v
}

/// Algorithm 41: single-pass 16-wide AVX-512 `NTT` from raw pointer `src` into `dst`.
///
/// When `REDUCE` is `false`, skips the final Barrett + canonical reduction (outputs lie in
/// `(-9q, 9q)`, which is exact when feeding directly into `dot_minus_montgomery16` with `L <= 7`).
///
/// # Safety
/// - `src` must be valid for reads of 256 initialized `Elem`s.
/// - `dst` must be valid for writes of 256 `Elem`s.
/// - Either `src` and `dst` must not overlap, or `src == dst` (in-place transform). Partial
///   overlap is forbidden. For `src == dst`, both pointers must be derived from a provenance
///   permitting both reads and writes (e.g., from a single `*mut Elem`, never from a shared `&`
///   reference).
#[inline(never)]
#[allow(unsafe_code, reason = "valid 256-Elem raw pointer read/write")]
#[target_feature(enable = "avx512f")]
pub(crate) unsafe fn ntt_raw_ptr<const REDUCE: bool>(src: *const Elem, dst: *mut Elem) {
    const {
        assert!(size_of::<Elem>() == size_of::<i32>());
        assert!(align_of::<Elem>() == align_of::<i32>());
    }
    let src = src.cast::<__m512i>();
    let dst = dst.cast::<__m512i>();
    ntt_256_regs::<REDUCE, _>(
        (),
        // SAFETY: every index is below 16, each block holds 16 coefficients,
        // and pass 1 reads a complete group before overwriting it in-place.
        |_, i| unsafe { _mm512_loadu_si512(src.add(i)) },
        // SAFETY: pass 1 initialized all sixteen blocks of the destination.
        |_, i| unsafe { _mm512_loadu_si512(dst.cast_const().add(i)) },
        // SAFETY: the destination spans 256 writable coefficients.
        |_, i, block| unsafe { _mm512_storeu_si512(dst.add(i), block) },
        const { ZETAS_STD.first_chunk().expect("16 long twiddles") },
        const { ZETAS_BAR.first_chunk().expect("16 long twiddles") },
        |a, b, k| fwd_short_pair(a, b, k),
    );
}

/// Algorithm 41: single-pass 16-wide AVX-512 `NTT`. Verification can skip
/// the final reduction when the next operation is the fused row product.
#[inline]
#[allow(
    unsafe_code,
    reason = "the array references guarantee the pointer bounds"
)]
#[target_feature(enable = "avx512f")]
pub(crate) fn ntt<const REDUCE: bool>(input: &Array<Elem, U256>, out: &mut Array<Elem, U256>) {
    // SAFETY: the two 256-element arrays are valid and disjoint.
    unsafe { ntt_raw_ptr::<REDUCE>(input.as_ptr(), out.as_mut_ptr()) };
}

/// Apply Algorithm 42 to 16 ZMM vectors (values in `(-q, q)`) and write canonical output.
#[inline]
#[target_feature(enable = "avx512f")]
fn ntt_inverse_regs(
    v: [__m512i; 16],
    ((last, last_b), (scale, scale_b)): ((i32, i32), (i32, i32)),
    mut store: impl FnMut(usize, __m512i),
) {
    let output = ntt_inverse_256_regs(
        v,
        const { ZETAS_STD.first_chunk().expect("16 long twiddles") },
        const { ZETAS_BAR.first_chunk().expect("16 long twiddles") },
        &INV_SHORT_WORDS.z4.registers(),
        &INV_SHORT_WORDS.z4q.registers(),
        &INV_SHORT_WORDS.z5.registers(),
        &INV_SHORT_WORDS.z5q.registers(),
        &INV_SHORT_WORDS.z6.registers(),
        &INV_SHORT_WORDS.z6q.registers(),
        &INV_SHORT_WORDS.z7.registers(),
        &INV_SHORT_WORDS.z7q.registers(),
        last,
        last_b,
        scale,
        scale_b,
    );
    // Spell out the register indices to avoid a full-array copy.
    macro_rules! write_blocks {
        ($($i:literal),*) => { $(store($i, output[$i]);)* };
    }
    write_blocks!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
}

/// Algorithm 42: single-pass 16-wide AVX-512 `NTT^-1`.
#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn ntt_inverse_blocks(
    load: impl Fn(usize) -> __m512i,
    store: impl FnMut(usize, __m512i),
) {
    macro_rules! read_blocks {
        ($($i:literal),*) => { [$(load($i)),*] };
    }
    let blocks = read_blocks!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    ntt_inverse_regs(blocks, SCALING, store);
}

#[target_feature(enable = "avx512f")]
pub(super) fn ntt_inverse(input: &Array<Elem, U256>) -> Array<Elem, U256> {
    let mut out = Array::default();
    ntt_inverse_blocks(|i| load16(input, i), |i, v| store16(&mut out, i, v));
    out
}

/// Accumulate `s = sum_j a[j] * b[j] - (c * d)` for 16 coefficients at chunk `i` and reduce to
/// `s / 2^32 mod q` in `(-q, q)`.
#[inline]
#[target_feature(enable = "avx512f")]
fn dot_minus_montgomery16(
    a: &[NttPolynomial],
    b: &[NttPolynomial],
    minus: Option<(&NttPolynomial, &NttPolynomial)>,
    i: usize,
) -> __m512i {
    let (mut even, mut odd) = (_mm512_setzero_si512(), _mm512_setzero_si512());
    for (a, b) in a.iter().zip(b) {
        let va = load16(&a.0, i);
        let vb = load16(&b.0, i);
        even = _mm512_add_epi64(even, _mm512_mul_epi32(va, vb));
        odd = _mm512_add_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(va), _mm512_srli_epi64::<32>(vb)),
        );
    }
    let Some((c, d)) = minus else {
        return montgomery_reduce(even, odd);
    };
    let vc = load16(&c.0, i);
    let vd = load16(&d.0, i);
    even = _mm512_sub_epi64(even, _mm512_mul_epi32(vc, vd));
    odd = _mm512_sub_epi64(
        odd,
        _mm512_mul_epi32(_mm512_srli_epi64::<32>(vc), _mm512_srli_epi64::<32>(vd)),
    );
    montgomery_reduce(even, odd)
}

/// FIPS 204 Algorithm 45 (16-wide AVX-512).
#[target_feature(enable = "avx512f")]
pub(super) fn dot_minus(
    a: &[NttPolynomial],
    b: &[NttPolynomial],
    minus: Option<(&NttPolynomial, &NttPolynomial)>,
) -> NttPolynomial {
    const R_STD: i32 = center_mod_q(BaseField::MONTGOMERY.r_mod_q() as i32);
    const R_BAR: i32 = shoup_bar(R_STD);
    let mut out = NttPolynomial::default();
    for i in 0..16 {
        let sum = mul_splat(dot_minus_montgomery16(a, b, minus, i), R_STD, R_BAR);
        store16(&mut out.0, i, canonical(sum));
    }
    out
}

/// Fused 16-wide AVX-512 `dot_minus` + single-pass `NTT^-1`.
#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn dot_minus_ntt_inverse(
    a: &[NttPolynomial],
    b: &[NttPolynomial],
    minus: Option<(&NttPolynomial, &NttPolynomial)>,
    out: &mut Array<Elem, U256>,
) {
    // Multiplication by the challenge is a one-term row. Make its length
    // visible to the optimizer before the loop over coefficient blocks.
    let sums: [__m512i; 16] = if a.len() == 1 && b.len() == 1 && minus.is_none() {
        core::array::from_fn(|i| dot_minus_montgomery16(&a[..1], &b[..1], None, i))
    } else {
        core::array::from_fn(|i| dot_minus_montgomery16(a, b, minus, i))
    };
    ntt_inverse_regs(sums, SCALING_R, |i, v| store16(out, i, v));
}

/// Read one vector from four-byte-aligned polynomial storage, low lane first.
#[inline]
#[target_feature(enable = "avx512f")]
fn load_verify_chunk(x: &[i32; 16]) -> __m512i {
    _mm512_set_epi32(
        x[15], x[14], x[13], x[12], x[11], x[10], x[9], x[8], x[7], x[6], x[5], x[4], x[3], x[2],
        x[1], x[0],
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn dot_minus_montgomery16_col<const L: usize, const OFFSET: usize>(
    a: &[[[i32; 16]; 16]],
    b: &[[[i32; 16]; 16]],
    c: &[[i32; 16]; 16],
    d: &[[i32; 16]; 16],
    base: usize,
) -> __m512i {
    let col = base + OFFSET;
    let mut even = _mm512_setzero_si512();
    let mut odd = _mm512_setzero_si512();
    let mut j = 0;
    while j < L {
        let va = load_verify_chunk(&a[j][col]);
        let vb = load_verify_chunk(&b[j][col]);
        even = _mm512_add_epi64(even, _mm512_mul_epi32(va, vb));
        odd = _mm512_add_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(va), _mm512_srli_epi64::<32>(vb)),
        );
        j += 1;
    }
    let vc = load_verify_chunk(&c[col]);
    let vd = load_verify_chunk(&d[col]);
    even = _mm512_sub_epi64(even, _mm512_mul_epi32(vc, vd));
    odd = _mm512_sub_epi64(
        odd,
        _mm512_mul_epi32(_mm512_srli_epi64::<32>(vc), _mm512_srli_epi64::<32>(vd)),
    );
    montgomery_reduce(even, odd)
}

/// Compute HighBits and apply the public, sparse signature hints to a register.
#[inline]
#[target_feature(enable = "avx512f")]
fn use_hint_16(x: __m512i, hint_mask: u16, is_44: bool) -> __m512i {
    let two_gamma2: i32 = if is_44 { 190_464 } else { 523_776 };
    let gamma2: i32 = if is_44 { 95_232 } else { 261_888 };

    let a1 = _mm512_srli_epi32::<7>(_mm512_add_epi32(x, _mm512_set1_epi32(127)));
    let r1 = if is_44 {
        let t = _mm512_srli_epi32::<24>(_mm512_add_epi32(
            _mm512_mullo_epi32(a1, _mm512_set1_epi32(11_275)),
            _mm512_set1_epi32(1 << 23),
        ));
        let wrap = _mm512_cmplt_epu32_mask(_mm512_set1_epi32(43), t);
        _mm512_mask_mov_epi32(t, wrap, _mm512_setzero_si512())
    } else {
        let t = _mm512_srli_epi32::<22>(_mm512_add_epi32(
            _mm512_mullo_epi32(a1, _mm512_set1_epi32(1025)),
            _mm512_set1_epi32(1 << 21),
        ));
        _mm512_and_si512(t, _mm512_set1_epi32(15))
    };

    if hint_mask == 0 {
        r1
    } else {
        let r0_raw = _mm512_sub_epi32(x, _mm512_mullo_epi32(r1, _mm512_set1_epi32(two_gamma2)));
        let neg_mask = _mm512_cmplt_epi32_mask(r0_raw, _mm512_setzero_si512());
        let r0 = _mm512_mask_add_epi32(r0_raw, neg_mask, r0_raw, _mm512_set1_epi32(Q));
        let up_mask = _mm512_cmplt_epu32_mask(
            _mm512_sub_epi32(r0, _mm512_set1_epi32(1)),
            _mm512_set1_epi32(gamma2),
        );
        if is_44 {
            let r1_up_raw = _mm512_add_epi32(r1, _mm512_set1_epi32(1));
            let r1_up = _mm512_mask_mov_epi32(
                r1_up_raw,
                _mm512_cmpeq_epi32_mask(r1_up_raw, _mm512_set1_epi32(44)),
                _mm512_setzero_si512(),
            );
            let r1_dn = _mm512_mask_mov_epi32(
                _mm512_sub_epi32(r1, _mm512_set1_epi32(1)),
                _mm512_cmpeq_epi32_mask(r1, _mm512_setzero_si512()),
                _mm512_set1_epi32(43),
            );
            let moved = _mm512_mask_blend_epi32(up_mask, r1_dn, r1_up);
            _mm512_mask_mov_epi32(r1, hint_mask, moved)
        } else {
            let delta =
                _mm512_mask_blend_epi32(up_mask, _mm512_set1_epi32(-1), _mm512_set1_epi32(1));
            _mm512_and_si512(
                _mm512_mask_add_epi32(r1, hint_mask, r1, delta),
                _mm512_set1_epi32(15),
            )
        }
    }
}

/// Fused two-pass radix-4 `dot_minus` + `NTT^-1` (`SCALING_R`) + `canonical` + `UseHint`
/// register kernel. The caller supplies the inverse twiddles and folded scaling factors.
///
/// # Safety
///
/// The caller must ensure the CPU supports `avx512f` and that `a.len() <= b.len()`.
#[inline]
#[must_use]
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments, reason = "explicit register inputs")]
pub fn fused_verify_row<const L: usize>(
    a: &[[[i32; 16]; 16]],
    b: &[[[i32; 16]; 16]],
    c: &[[i32; 16]; 16],
    d: &[[i32; 16]; 16],
    h_masks: &[u16; 16],
    is_44: bool,
    z_long: &[i32; 16],
    zb_long: &[i32; 16],
    z4: &[__m512i; 8],
    z4q: &[__m512i; 8],
    z5: &[__m512i; 8],
    z5q: &[__m512i; 8],
    z6: &[__m512i; 8],
    z6q: &[__m512i; 8],
    z7: &[__m512i; 8],
    z7q: &[__m512i; 8],
    last: i32,
    last_b: i32,
    scale: i32,
    scale_b: i32,
) -> [__m512i; 16] {
    let z = _mm512_setzero_si512();
    let mut tmp = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    for q in 0..4 {
        let base = 4 * q;
        let k0 = 2 * q;
        let k1 = 2 * q + 1;

        let x0 = dot_minus_montgomery16_col::<L, 0>(a, b, c, d, base);
        let x1 = dot_minus_montgomery16_col::<L, 1>(a, b, c, d, base);
        let (y0, y1) = inv_short_pair_with(
            x0, x1, z4[k0], z4q[k0], z5[k0], z5q[k0], z6[k0], z6q[k0], z7[k0], z7q[k0],
        );
        let idx0 = 15 - k0;
        let (y0, y1) = inv_butterfly_splat(y0, y1, -z_long[idx0], -zb_long[idx0]);

        let x2 = dot_minus_montgomery16_col::<L, 2>(a, b, c, d, base);
        let x3 = dot_minus_montgomery16_col::<L, 3>(a, b, c, d, base);
        let (y2, y3) = inv_short_pair_with(
            x2, x3, z4[k1], z4q[k1], z5[k1], z5q[k1], z6[k1], z6q[k1], z7[k1], z7q[k1],
        );
        let idx1 = 15 - k1;
        let (y2, y3) = inv_butterfly_splat(y2, y3, -z_long[idx1], -zb_long[idx1]);

        let idx2 = 7 - q;
        let (z2, z2b) = (-z_long[idx2], -zb_long[idx2]);
        let (y0, y2) = inv_butterfly_splat(y0, y2, z2, z2b);
        let (y1, y3) = inv_butterfly_splat(y1, y3, z2, z2b);

        tmp[base] = y0;
        tmp[base + 1] = y1;
        tmp[base + 2] = y2;
        tmp[base + 3] = y3;
    }

    let mut out = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    let (z1_0, z1_0b) = (-z_long[3], -zb_long[3]);
    let (z1_1, z1_1b) = (-z_long[2], -zb_long[2]);
    for i in 0..4 {
        let (t0, t1, t2, t3) = (tmp[i], tmp[i + 4], tmp[i + 8], tmp[i + 12]);
        let (v0, v1) = inv_butterfly_splat(t0, t1, z1_0, z1_0b);
        let (v2, v3) = inv_butterfly_splat(t2, t3, z1_1, z1_1b);

        let (lo0, hi0) = inv_butterfly_splat(v0, v2, last, last_b);
        out[i] = use_hint_16(canonical(mul_splat(lo0, scale, scale_b)), h_masks[i], is_44);
        out[i + 8] = use_hint_16(canonical(hi0), h_masks[i + 8], is_44);

        let (lo1, hi1) = inv_butterfly_splat(v1, v3, last, last_b);
        out[i + 4] = use_hint_16(
            canonical(mul_splat(lo1, scale, scale_b)),
            h_masks[i + 4],
            is_44,
        );
        out[i + 12] = use_hint_16(canonical(hi1), h_masks[i + 12], is_44);
    }
    out
}

/// Encode one register of recovered high bits into its output chunk.
#[inline]
#[allow(
    unsafe_code,
    reason = "bounds checked by caller on 256-coeff polynomial chunks"
)]
#[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vl")]
fn encode_w1_16(w1: __m512i, is_44: bool, chunk: usize, out: &mut [u8]) {
    if is_44 {
        let b16 = _mm512_cvtepi32_epi8(w1);
        let p12 = _mm_maddubs_epi16(b16, _mm_set1_epi16(0x4001));
        let q24 = _mm_madd_epi16(p12, _mm_set1_epi32(0x1000_0001));
        let pack12 = _mm_shuffle_epi8(
            q24,
            _mm_setr_epi8(0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, -1, -1, -1, -1),
        );
        let offset = 12 * chunk;
        // SAFETY: caller asserted `out.len() >= 192` and `chunk < 16`, so `12 * chunk + 12 <= out.len()`.
        unsafe {
            let dst = out.as_mut_ptr().add(offset);
            _mm_storel_epi64(dst.cast(), pack12);
            core::ptr::write_unaligned(
                dst.add(8).cast::<u32>(),
                (_mm_extract_epi32::<2>(pack12) as u32).to_le(),
            );
        }
    } else {
        let b16 = _mm512_cvtepi32_epi8(w1);
        let p8 = _mm_maddubs_epi16(b16, _mm_set1_epi16(0x1001));
        let packed = _mm_packus_epi16(p8, p8);
        let offset = 8 * chunk;
        // SAFETY: caller asserted `out.len() >= 128` and `chunk < 16`, so `8 * chunk + 8 <= out.len()`.
        unsafe {
            _mm_storel_epi64(out.as_mut_ptr().add(offset).cast(), packed);
        }
    }
}

/// Store integer lanes rather than target-specific register constants.
#[repr(align(64))]
struct ShortWords([[i32; 16]; 8]);

impl ShortWords {
    #[inline(always)]
    #[allow(unsafe_code, reason = "all bit patterns are valid SIMD lanes")]
    fn registers(&self) -> [__m512i; 8] {
        // SAFETY: each __m512i is exactly 16 consecutive i32 lanes on x86-64.
        unsafe { core::mem::transmute(self.0) }
    }
}

/// Reborrow the coefficients as 16 contiguous chunks, without strengthening alignment.
#[inline]
#[allow(
    unsafe_code,
    reason = "layout checked below; shared, bit-preserving view"
)]
fn verify_rows(rows: &[NttPolynomial]) -> &[[[i32; 16]; 16]] {
    const {
        assert!(size_of::<Elem>() == size_of::<i32>());
        assert!(align_of::<Elem>() == align_of::<i32>());
        assert!(size_of::<NttPolynomial>() == size_of::<[[i32; 16]; 16]>());
        assert!(align_of::<NttPolynomial>() == align_of::<[[i32; 16]; 16]>());
    }
    // SAFETY: each polynomial is a single array of 256 single-u32 coefficients.
    // The size checks rule out padding; all bit patterns are valid i32 values.
    // The shared view has exactly the input's byte extent, alignment and lifetime.
    unsafe { core::slice::from_raw_parts(rows.as_ptr().cast(), rows.len()) }
}

/// Load a verification row, recover its high bits, and encode the initialized output.
#[inline(never)]
#[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vl")]
pub(crate) fn dot_minus_ntt_inverse_use_hint_encode_w1<
    L: module_lattice::ArraySize,
    TwoGamma2: Unsigned,
>(
    a: &Array<NttPolynomial, L>,
    b: &Array<NttPolynomial, L>,
    c: &NttPolynomial,
    d: &NttPolynomial,
    h: &Array<bool, U256>,
    out: &mut [u8],
) {
    let min_out = if TwoGamma2::U32 == 190_464 { 192 } else { 128 };
    assert!(out.len() >= min_out);

    let masks = core::array::from_fn(|i| {
        // SAFETY: the 16 chunks of 16 one-byte bools exactly cover h.
        #[allow(unsafe_code, reason = "bounded 16-byte hint load")]
        let hints = unsafe { _mm_loadu_si128(h.as_ptr().add(16 * i).cast()) };
        _mm_test_epi8_mask(hints, hints)
    });
    let is_44 = TwoGamma2::U32 == 190_464;
    let ((last, last_b), (scale, scale_b)) = SCALING_R;
    macro_rules! run {
        ($width:literal) => {
            fused_verify_row::<$width>(
                verify_rows(a),
                verify_rows(b),
                &verify_rows(core::slice::from_ref(c))[0],
                &verify_rows(core::slice::from_ref(d))[0],
                &masks,
                is_44,
                const { ZETAS_STD.first_chunk().expect("16 long twiddles") },
                const { ZETAS_BAR.first_chunk().expect("16 long twiddles") },
                &INV_SHORT_WORDS.z4.registers(),
                &INV_SHORT_WORDS.z4q.registers(),
                &INV_SHORT_WORDS.z5.registers(),
                &INV_SHORT_WORDS.z5q.registers(),
                &INV_SHORT_WORDS.z6.registers(),
                &INV_SHORT_WORDS.z6q.registers(),
                &INV_SHORT_WORDS.z7.registers(),
                &INV_SHORT_WORDS.z7q.registers(),
                last,
                last_b,
                scale,
                scale_b,
            )
        };
    }
    let w1 = match L::USIZE {
        4 => run!(4),
        5 => run!(5),
        7 => run!(7),
        _ => unreachable!("FIPS 204 supports L = 4, 5 or 7"),
    };
    for (i, &v) in w1.iter().enumerate() {
        encode_w1_16(v, is_44, i, out);
    }
}

/// Pack a signing polynomial with the same register encoder used by the
/// fused verification kernel.
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
pub(crate) fn encode_w1(w1: &Array<Elem, U256>, out: &mut [u8]) {
    assert!(matches!(out.len(), 128 | 192));
    let is_44 = out.len() == 192;
    for i in 0..16 {
        encode_w1_16(load16(w1, i), is_44, i, out);
    }
}
