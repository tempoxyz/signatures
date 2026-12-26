//! FIPS 204 Algorithms 41, 42, and 45 with 16-wide AVX-512 intrinsics.
//!
//! A 256-coefficient polynomial occupies 16 ZMM registers (`[__m512i; 16]`), so all eight NTT
//! and inverse-NTT layers execute in a single pass in registers without spilling to memory.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "SIMD lane casts between signed and unsigned 32-bit representations"
)]

use super::{BaseField, NttPolynomial};
use core::arch::x86_64::{
    __m512i, _mm512_add_epi32, _mm512_add_epi64, _mm512_and_si512, _mm512_loadu_si512,
    _mm512_mask_blend_epi32, _mm512_mul_epi32, _mm512_mullo_epi32, _mm512_permutex2var_epi32,
    _mm512_set1_epi32, _mm512_setr_epi32, _mm512_setzero_si512, _mm512_shuffle_i32x4,
    _mm512_shuffle_i64x2, _mm512_srai_epi32, _mm512_srli_epi64, _mm512_storeu_si512,
    _mm512_sub_epi32, _mm512_sub_epi64, _mm512_unpackhi_epi64, _mm512_unpacklo_epi64,
};
use hybrid_array::{Array, typenum::U256};
use module_lattice::montgomery::MontgomeryField;

type Elem = crate::algebra::Elem;

const Q: i32 = BaseField::MONTGOMERY.q();
const QINV: i32 = 58_728_449; // Q^{-1} mod 2^32

const ZETAS: [i32; 256] = *super::ZETAS.values();
const INVERSE_256: u64 = 8_347_681;

const fn to_montgomery(x: u64) -> i32 {
    let r = ((x << 32) % Q as u64) as i32;
    if r > (Q - 1) / 2 { r - Q } else { r }
}

const fn scaling(scale: u64) -> (i32, i32) {
    let zeta = Q as u64 - module_lattice::montgomery::powers::<256>(Q as u64, 1753)[1];
    (
        to_montgomery(zeta * scale % Q as u64),
        to_montgomery(scale),
    )
}

const SCALING: (i32, i32) = scaling(INVERSE_256);
const SCALING_R: (i32, i32) =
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
#[inline]
#[target_feature(enable = "avx512f")]
fn canonical(a: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let mask = _mm512_srai_epi32::<31>(a);
    _mm512_add_epi32(a, _mm512_and_si512(q, mask))
}

/// Signed Barrett-like reduction matching `avx2::reduce`.
#[inline]
#[target_feature(enable = "avx512f")]
fn reduce(a: __m512i) -> __m512i {
    let t = _mm512_srai_epi32::<23>(_mm512_add_epi32(a, _mm512_set1_epi32(1 << 22)));
    _mm512_sub_epi32(a, _mm512_mullo_epi32(t, _mm512_set1_epi32(Q)))
}

/// Montgomery reduction of 8 even and 8 odd 64-bit signed products to 16 32-bit lanes in `(-q, q)`.
#[inline]
#[target_feature(enable = "avx512f")]
fn montgomery_reduce(even: __m512i, odd: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let qinv = _mm512_set1_epi32(QINV);
    let me = _mm512_mullo_epi32(even, qinv);
    let mo = _mm512_mullo_epi32(odd, qinv);
    let te = _mm512_mul_epi32(me, q);
    let to = _mm512_mul_epi32(mo, q);
    let re = _mm512_srli_epi64::<32>(_mm512_sub_epi64(even, te));
    let ro = _mm512_sub_epi64(odd, to);
    _mm512_mask_blend_epi32(0xAAAA, re, ro)
}

/// 16-wide Montgomery multiply `x * z / 2^32 mod q` where `z` is a broadcast scalar.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul_splat(x: __m512i, z: i32) -> __m512i {
    let zv = _mm512_set1_epi32(z);
    let zq = _mm512_set1_epi32(z.wrapping_mul(QINV));
    let q = _mm512_set1_epi32(Q);
    let x_odd = _mm512_srli_epi64::<32>(x);
    let pe = _mm512_mul_epi32(x, zv);
    let po = _mm512_mul_epi32(x_odd, zv);
    let m = _mm512_mullo_epi32(x, zq);
    let m_odd = _mm512_srli_epi64::<32>(m);
    let te = _mm512_mul_epi32(m, q);
    let to = _mm512_mul_epi32(m_odd, q);
    let re = _mm512_srli_epi64::<32>(_mm512_sub_epi64(pe, te));
    let ro = _mm512_sub_epi64(po, to);
    _mm512_mask_blend_epi32(0xAAAA, re, ro)
}

/// 16-wide Montgomery multiply `x * zv / 2^32 mod q` with per-lane factors `zv` and `zq = zv * QINV`.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul_vec(x: __m512i, zv: __m512i, zq: __m512i) -> __m512i {
    let q = _mm512_set1_epi32(Q);
    let x_odd = _mm512_srli_epi64::<32>(x);
    let z_odd = _mm512_srli_epi64::<32>(zv);
    let pe = _mm512_mul_epi32(x, zv);
    let po = _mm512_mul_epi32(x_odd, z_odd);
    let m = _mm512_mullo_epi32(x, zq);
    let m_odd = _mm512_srli_epi64::<32>(m);
    let te = _mm512_mul_epi32(m, q);
    let to = _mm512_mul_epi32(m_odd, q);
    let re = _mm512_srli_epi64::<32>(_mm512_sub_epi64(pe, te));
    let ro = _mm512_sub_epi64(po, to);
    _mm512_mask_blend_epi32(0xAAAA, re, ro)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn butterfly_splat(a: __m512i, b: __m512i, z: i32) -> (__m512i, __m512i) {
    let t = mul_splat(b, z);
    (_mm512_add_epi32(a, t), _mm512_sub_epi32(a, t))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn butterfly_vec(a: __m512i, b: __m512i, zv: __m512i, zq: __m512i) -> (__m512i, __m512i) {
    let t = mul_vec(b, zv, zq);
    (_mm512_add_epi32(a, t), _mm512_sub_epi32(a, t))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn inv_butterfly_splat(a: __m512i, b: __m512i, z: i32) -> (__m512i, __m512i) {
    (_mm512_add_epi32(a, b), mul_splat(_mm512_sub_epi32(a, b), z))
}

#[inline]
#[target_feature(enable = "avx512f")]
fn inv_butterfly_vec(a: __m512i, b: __m512i, zv: __m512i, zq: __m512i) -> (__m512i, __m512i) {
    (
        _mm512_add_epi32(a, b),
        mul_vec(_mm512_sub_epi32(a, b), zv, zq),
    )
}

#[inline]
#[allow(unsafe_code, reason = "valid constant array load")]
#[target_feature(enable = "avx512f")]
fn load_const16(arr: &[i32; 16]) -> __m512i {
    unsafe { _mm512_loadu_si512(arr.as_ptr().cast()) }
}

struct ShortTables {
    z4: [[i32; 16]; 8],
    z4q: [[i32; 16]; 8],
    z5: [[i32; 16]; 8],
    z5q: [[i32; 16]; 8],
    z6: [[i32; 16]; 8],
    z6q: [[i32; 16]; 8],
    z7: [[i32; 16]; 8],
    z7q: [[i32; 16]; 8],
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
    let z4_blk: [usize; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1];
    let z5_blk: [usize; 16] = [0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3];
    let z6_blk: [usize; 16] = [0, 0, 1, 1, 4, 4, 5, 5, 2, 2, 3, 3, 6, 6, 7, 7];
    let z7_blk: [usize; 16] = [0, 2, 8, 10, 4, 6, 12, 14, 1, 3, 9, 11, 5, 7, 13, 15];

    let mut k = 0;
    while k < 8 {
        let mut l = 0;
        while l < 16 {
            let b4 = 2 * k + z4_blk[l];
            let b5 = 4 * k + z5_blk[l];
            let b6 = 8 * k + z6_blk[l];
            let b7 = 16 * k + z7_blk[l];

            let f4 = if inv { -ZETAS[31 - b4] } else { ZETAS[16 + b4] };
            let f5 = if inv { -ZETAS[63 - b5] } else { ZETAS[32 + b5] };
            let f6 = if inv { -ZETAS[127 - b6] } else { ZETAS[64 + b6] };
            let f7 = if inv { -ZETAS[255 - b7] } else { ZETAS[128 + b7] };

            z4[k][l] = f4;
            z4q[k][l] = f4.wrapping_mul(QINV);
            z5[k][l] = f5;
            z5q[k][l] = f5.wrapping_mul(QINV);
            z6[k][l] = f6;
            z6q[k][l] = f6.wrapping_mul(QINV);
            z7[k][l] = f7;
            z7q[k][l] = f7.wrapping_mul(QINV);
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

static FWD_SHORT: ShortTables = build_short_tables(false);
static INV_SHORT: ShortTables = build_short_tables(true);

/// Runs forward short layers (len = 8, 4, 2, 1) on pair `k` (`a = [0..16]`, `b = [16..32]`).
#[inline]
#[target_feature(enable = "avx512f")]
fn fwd_short_pair(a: __m512i, b: __m512i, k: usize) -> (__m512i, __m512i) {
    // Layer 4 (len = 8)
    let lo4 = _mm512_shuffle_i64x2::<0x44>(a, b);
    let hi4 = _mm512_shuffle_i64x2::<0xEE>(a, b);
    let (lo4, hi4) = butterfly_vec(
        lo4,
        hi4,
        load_const16(&FWD_SHORT.z4[k]),
        load_const16(&FWD_SHORT.z4q[k]),
    );

    // Layer 5 (len = 4)
    let a5 = _mm512_shuffle_i32x4::<0x88>(lo4, hi4);
    let b5 = _mm512_shuffle_i32x4::<0xDD>(lo4, hi4);
    let (a5, b5) = butterfly_vec(
        a5,
        b5,
        load_const16(&FWD_SHORT.z5[k]),
        load_const16(&FWD_SHORT.z5q[k]),
    );

    // Layer 6 (len = 2)
    let a6 = _mm512_unpacklo_epi64(a5, b5);
    let b6 = _mm512_unpackhi_epi64(a5, b5);
    let (a6, b6) = butterfly_vec(
        a6,
        b6,
        load_const16(&FWD_SHORT.z6[k]),
        load_const16(&FWD_SHORT.z6q[k]),
    );

    // Layer 7 (len = 1)
    let even_idx = _mm512_setr_epi32(
        0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30,
    );
    let odd_idx = _mm512_setr_epi32(
        1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
    );
    let a7 = _mm512_permutex2var_epi32(a6, even_idx, b6);
    let b7 = _mm512_permutex2var_epi32(a6, odd_idx, b6);
    let (a7, b7) = butterfly_vec(
        a7,
        b7,
        load_const16(&FWD_SHORT.z7[k]),
        load_const16(&FWD_SHORT.z7q[k]),
    );

    // Restore exact memory order:
    // a7 holds [0, 4, 8, 12, 16, 20, 24, 28,  2, 6, 10, 14, 18, 22, 26, 30]
    // b7 holds [1, 5, 9, 13, 17, 21, 25, 29,  3, 7, 11, 15, 19, 23, 27, 31]
    let restore_lo = _mm512_setr_epi32(
        0, 16, 8, 24, 1, 17, 9, 25, 4, 20, 12, 28, 5, 21, 13, 29,
    );
    let restore_hi = _mm512_setr_epi32(
        2, 18, 10, 26, 3, 19, 11, 27, 6, 22, 14, 30, 7, 23, 15, 31,
    );
    (
        _mm512_permutex2var_epi32(a7, restore_lo, b7),
        _mm512_permutex2var_epi32(a7, restore_hi, b7),
    )
}

/// Runs inverse short layers (len = 1, 2, 4, 8) on pair `k` (`a = [0..16]`, `b = [16..32]`).
#[inline]
#[target_feature(enable = "avx512f")]
fn inv_short_pair(a: __m512i, b: __m512i, k: usize) -> (__m512i, __m512i) {
    // Pack into a7/b7 order directly from memory order [0..15], [16..31]:
    // a7 = [0, 4, 8, 12, 16, 20, 24, 28,  2, 6, 10, 14, 18, 22, 26, 30]
    // b7 = [1, 5, 9, 13, 17, 21, 25, 29,  3, 7, 11, 15, 19, 23, 27, 31]
    let pack_even = _mm512_setr_epi32(
        0, 4, 16, 20, 8, 12, 24, 28, 2, 6, 18, 22, 10, 14, 26, 30,
    );
    let pack_odd = _mm512_setr_epi32(
        1, 5, 17, 21, 9, 13, 25, 29, 3, 7, 19, 23, 11, 15, 27, 31,
    );
    let a7 = _mm512_permutex2var_epi32(a, pack_even, b);
    let b7 = _mm512_permutex2var_epi32(a, pack_odd, b);
    let (a7, b7) = inv_butterfly_vec(
        a7,
        b7,
        load_const16(&INV_SHORT.z7[k]),
        load_const16(&INV_SHORT.z7q[k]),
    );

    // Undo layer 7 -> a6, b6:
    // a6 = [0,1, 4,5, 8,9, 12,13, 16,17, 20,21, 24,25, 28,29]
    // b6 = [2,3, 6,7, 10,11, 14,15, 18,19, 22,23, 26,27, 30,31]
    let idx_a6 = _mm512_setr_epi32(
        0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23,
    );
    let idx_b6 = _mm512_setr_epi32(
        8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31,
    );
    let a6 = _mm512_permutex2var_epi32(a7, idx_a6, b7);
    let b6 = _mm512_permutex2var_epi32(a7, idx_b6, b7);
    let (a6, b6) = inv_butterfly_vec(
        a6,
        b6,
        load_const16(&INV_SHORT.z6[k]),
        load_const16(&INV_SHORT.z6q[k]),
    );

    // Undo layer 6 -> a5, b5:
    // a5 = [0..3, 8..11 | 16..19, 24..27] = unpacklo_epi64(a6, b6)
    // b5 = [4..7, 12..15 | 20..23, 28..31] = unpackhi_epi64(a6, b6)
    let a5 = _mm512_unpacklo_epi64(a6, b6);
    let b5 = _mm512_unpackhi_epi64(a6, b6);
    let (a5, b5) = inv_butterfly_vec(
        a5,
        b5,
        load_const16(&INV_SHORT.z5[k]),
        load_const16(&INV_SHORT.z5q[k]),
    );

    // Undo layer 5 -> lo4, hi4:
    let inv5_lo = _mm512_setr_epi32(
        0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23,
    );
    let inv5_hi = _mm512_setr_epi32(
        8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31,
    );
    let lo4 = _mm512_permutex2var_epi32(a5, inv5_lo, b5);
    let hi4 = _mm512_permutex2var_epi32(a5, inv5_hi, b5);
    let (lo4, hi4) = inv_butterfly_vec(
        lo4,
        hi4,
        load_const16(&INV_SHORT.z4[k]),
        load_const16(&INV_SHORT.z4q[k]),
    );

    // Undo layer 4 -> [0..15], [16..31]:
    (
        _mm512_shuffle_i64x2::<0x44>(lo4, hi4),
        _mm512_shuffle_i64x2::<0xEE>(lo4, hi4),
    )
}

/// Algorithm 41: single-pass 16-wide AVX-512 `NTT`.
#[target_feature(enable = "avx512f")]
pub(super) fn ntt(input: &Array<Elem, U256>, out: &mut Array<Elem, U256>) {
    let mut v: [__m512i; 16] = core::array::from_fn(|i| load16(input, i));

    // Layer 0 (len = 128)
    let z = ZETAS[1];
    for i in 0..8 {
        (v[i], v[i + 8]) = butterfly_splat(v[i], v[i + 8], z);
    }

    // Layer 1 (len = 64)
    for b in 0..2 {
        let z = ZETAS[2 + b];
        for i in 0..4 {
            (v[8 * b + i], v[8 * b + i + 4]) = butterfly_splat(v[8 * b + i], v[8 * b + i + 4], z);
        }
    }

    // Layer 2 (len = 32)
    for b in 0..4 {
        let z = ZETAS[4 + b];
        for i in 0..2 {
            (v[4 * b + i], v[4 * b + i + 2]) = butterfly_splat(v[4 * b + i], v[4 * b + i + 2], z);
        }
    }

    // Layer 3 (len = 16)
    for b in 0..8 {
        (v[2 * b], v[2 * b + 1]) = butterfly_splat(v[2 * b], v[2 * b + 1], ZETAS[8 + b]);
    }

    // Layers 4, 5, 6, 7 (len = 8, 4, 2, 1) + reduce & canonical store
    for k in 0..8 {
        let (a, b) = fwd_short_pair(v[2 * k], v[2 * k + 1], k);
        store16(out, 2 * k, canonical(reduce(a)));
        store16(out, 2 * k + 1, canonical(reduce(b)));
    }
}

/// Apply Algorithm 42 to 16 ZMM vectors (values in `(-q, q)`) and write canonical output.
#[inline]
#[target_feature(enable = "avx512f")]
fn ntt_inverse_regs(mut v: [__m512i; 16], scaling: (i32, i32), out: &mut Array<Elem, U256>) {
    // Layers 7, 6, 5, 4 (len = 1, 2, 4, 8)
    for k in 0..8 {
        (v[2 * k], v[2 * k + 1]) = inv_short_pair(v[2 * k], v[2 * k + 1], k);
    }

    // Layer 3 (len = 16)
    for b in 0..8 {
        (v[2 * b], v[2 * b + 1]) = inv_butterfly_splat(v[2 * b], v[2 * b + 1], -ZETAS[15 - b]);
    }

    // Layer 2 (len = 32)
    for b in 0..4 {
        let z = -ZETAS[7 - b];
        for i in 0..2 {
            (v[4 * b + i], v[4 * b + i + 2]) =
                inv_butterfly_splat(v[4 * b + i], v[4 * b + i + 2], z);
        }
    }

    // Layer 1 (len = 64)
    for b in 0..2 {
        let z = -ZETAS[3 - b];
        for i in 0..4 {
            (v[8 * b + i], v[8 * b + i + 4]) =
                inv_butterfly_splat(v[8 * b + i], v[8 * b + i + 4], z);
        }
    }

    // Layer 0 (len = 128) with folded final scaling
    let (last, scale) = scaling;
    for i in 0..8 {
        let (lo, hi) = inv_butterfly_splat(v[i], v[i + 8], last);
        store16(out, i, canonical(mul_splat(lo, scale)));
        store16(out, i + 8, canonical(hi));
    }
}

/// Algorithm 42: single-pass 16-wide AVX-512 `NTT^-1`.
#[target_feature(enable = "avx512f")]
pub(super) fn ntt_inverse(input: &Array<Elem, U256>) -> Array<Elem, U256> {
    let v: [__m512i; 16] = core::array::from_fn(|i| load16(input, i));
    let mut out = Array::default();
    ntt_inverse_regs(v, SCALING, &mut out);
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
    if let Some((c, d)) = minus {
        let vc = load16(&c.0, i);
        let vd = load16(&d.0, i);
        even = _mm512_sub_epi64(even, _mm512_mul_epi32(vc, vd));
        odd = _mm512_sub_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(vc), _mm512_srli_epi64::<32>(vd)),
        );
    }
    montgomery_reduce(even, odd)
}

/// FIPS 204 Algorithm 45 (16-wide AVX-512).
#[target_feature(enable = "avx512f")]
pub(super) fn dot_minus(
    a: &[NttPolynomial],
    b: &[NttPolynomial],
    minus: Option<(&NttPolynomial, &NttPolynomial)>,
) -> NttPolynomial {
    let r2 = BaseField::MONTGOMERY.r2();
    let mut out = NttPolynomial::default();
    for i in 0..16 {
        let sum = mul_splat(dot_minus_montgomery16(a, b, minus, i), r2);
        store16(&mut out.0, i, canonical(sum));
    }
    out
}

/// Fused 16-wide AVX-512 `dot_minus` + single-pass `NTT^-1`.
#[target_feature(enable = "avx512f")]
pub(super) fn dot_minus_ntt_inverse(
    a: &[NttPolynomial],
    b: &[NttPolynomial],
    minus: Option<(&NttPolynomial, &NttPolynomial)>,
    out: &mut Array<Elem, U256>,
) {
    let sums: [__m512i; 16] = core::array::from_fn(|i| dot_minus_montgomery16(a, b, minus, i));
    ntt_inverse_regs(sums, SCALING_R, out);
}
