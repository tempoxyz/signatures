#![no_std]
#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::{
    __m512i, _mm512_add_epi64, _mm512_mul_epi32, _mm512_setzero_si512, _mm512_srli_epi64,
    _mm512_sub_epi64,
};

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_canonical_centered(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_canonical_centered(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_canonical(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_canonical(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_reduce(a: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_reduce(a)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_pack_montgomery_halves(even_diff: __m512i, odd_diff: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_pack_montgomery_halves(even_diff, odd_diff)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_montgomery_reduce(even: __m512i, odd: __m512i) -> __m512i {
    ml_dsa::proof_harness::avx512_montgomery_reduce(even, odd)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_mul_splat(x: __m512i, z: i32, z_bar: i32) -> __m512i {
    ml_dsa::proof_harness::avx512_mul_splat(x, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_butterfly_splat(a, b, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_inv_butterfly_splat(a: __m512i, b: __m512i, z: i32, z_bar: i32) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_inv_butterfly_splat(a, b, z, z_bar)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_fwd_short_pair(
    a: __m512i, b: __m512i,
    z4: __m512i, z4q: __m512i, z5: __m512i, z5q: __m512i,
    z6: __m512i, z6q: __m512i, z7: __m512i, z7q: __m512i,
) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_fwd_short_pair_with(a, b, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_inv_short_pair(
    a: __m512i, b: __m512i,
    z4: __m512i, z4q: __m512i, z5: __m512i, z5q: __m512i,
    z6: __m512i, z6q: __m512i, z7: __m512i, z7q: __m512i,
) -> (__m512i, __m512i) {
    ml_dsa::proof_harness::avx512_inv_short_pair_with(a, b, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_ntt_256(
    v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
) -> [__m512i; 16] {
    ml_dsa::proof_harness::avx512_ntt_256_regs(v, z_long, zb_long, z4, z4q, z5, z5q, z6, z6q, z7, z7q)
}

/// Non-reducing forward AVX-512F 256-coeff NTT matching live `ntt_raw_ptr::<false>`
/// (Pass 1 layers 0..1 + Pass 2 layers 2..7, omitting final `canonical(reduce(_))`).
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments)]
pub fn ml_dsa_avx512_ntt_256_unreduced(
    mut v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
) -> [__m512i; 16] {
    let (z0, z0b) = (z_long[1], zb_long[1]);
    let (z1_0, z1_0b) = (z_long[2], zb_long[2]);
    let (z1_1, z1_1b) = (z_long[3], zb_long[3]);
    for i in 0..4 {
        let (v0, v2) = ml_dsa::proof_harness::avx512_butterfly_splat(v[i], v[i + 8], z0, z0b);
        let (v1, v3) = ml_dsa::proof_harness::avx512_butterfly_splat(v[i + 4], v[i + 12], z0, z0b);
        let (v0, v1) = ml_dsa::proof_harness::avx512_butterfly_splat(v0, v1, z1_0, z1_0b);
        let (v2, v3) = ml_dsa::proof_harness::avx512_butterfly_splat(v2, v3, z1_1, z1_1b);
        v[i] = v0;
        v[i + 4] = v1;
        v[i + 8] = v2;
        v[i + 12] = v3;
    }
    for q in 0..4 {
        let base = 4 * q;
        let (a0, a1, a2, a3) = (v[base], v[base + 1], v[base + 2], v[base + 3]);
        let (z2, z2b) = (z_long[4 + q], zb_long[4 + q]);
        let (a0, a2) = ml_dsa::proof_harness::avx512_butterfly_splat(a0, a2, z2, z2b);
        let (a1, a3) = ml_dsa::proof_harness::avx512_butterfly_splat(a1, a3, z2, z2b);

        let k0 = 2 * q;
        let (a0, a1) = ml_dsa::proof_harness::avx512_butterfly_splat(a0, a1, z_long[8 + k0], zb_long[8 + k0]);
        let (a0, a1) = ml_dsa::proof_harness::avx512_fwd_short_pair_with(
            a0, a1, z4[k0], z4q[k0], z5[k0], z5q[k0], z6[k0], z6q[k0], z7[k0], z7q[k0],
        );

        let k1 = 2 * q + 1;
        let (a2, a3) = ml_dsa::proof_harness::avx512_butterfly_splat(a2, a3, z_long[8 + k1], zb_long[8 + k1]);
        let (a2, a3) = ml_dsa::proof_harness::avx512_fwd_short_pair_with(
            a2, a3, z4[k1], z4q[k1], z5[k1], z5q[k1], z6[k1], z6q[k1], z7[k1], z7q[k1],
        );

        v[base] = a0;
        v[base + 1] = a1;
        v[base + 2] = a2;
        v[base + 3] = a3;
    }
    v
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_ntt_inverse_256(
    v: [__m512i; 16],
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
    last: i32, last_b: i32, scale: i32, scale_b: i32,
) -> [__m512i; 16] {
    ml_dsa::proof_harness::avx512_ntt_inverse_256_regs(
        v, z_long, zb_long, z4, z4q, z5, z5q, z6, z6q, z7, z7q, last, last_b, scale, scale_b,
    )
}

/// 16-lane dot-product minus `c * d` with 64-bit signed accumulation and live
/// `ml_dsa::proof_harness::avx512_montgomery_reduce`, matching the fused kernel’s column operation.
#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_dot_minus_montgomery16(
    a: &[__m512i],
    b: &[__m512i],
    c: __m512i,
    d: __m512i,
) -> __m512i {
    let mut even = _mm512_setzero_si512();
    let mut odd = _mm512_setzero_si512();
    let mut j = 0;
    while j < a.len() {
        let va = a[j];
        let vb = b[j];
        even = _mm512_add_epi64(even, _mm512_mul_epi32(va, vb));
        odd = _mm512_add_epi64(
            odd,
            _mm512_mul_epi32(_mm512_srli_epi64::<32>(va), _mm512_srli_epi64::<32>(vb)),
        );
        j += 1;
    }
    even = _mm512_sub_epi64(even, _mm512_mul_epi32(c, d));
    odd = _mm512_sub_epi64(
        odd,
        _mm512_mul_epi32(_mm512_srli_epi64::<32>(c), _mm512_srli_epi64::<32>(d)),
    );
    ml_dsa::proof_harness::avx512_montgomery_reduce(even, odd)
}

/// Fused two-pass radix-4 `dot_minus` + `NTT^-1` (`SCALING_R`) + `canonical` + `UseHint`
/// register kernel. The caller supplies the inverse twiddles and folded scaling factors.
#[target_feature(enable = "avx512f")]
#[allow(clippy::too_many_arguments, reason = "explicit register and twiddle inputs")]
pub fn extract_verify_row<const L: usize>(
    a: &[[[i32; 16]; 16]],
    b: &[[[i32; 16]; 16]],
    c: &[[i32; 16]; 16],
    d: &[[i32; 16]; 16],
    h_masks: &[u16; 16],
    is_44: bool,
    z_long: &[i32; 16], zb_long: &[i32; 16],
    z4: &[__m512i; 8], z4q: &[__m512i; 8],
    z5: &[__m512i; 8], z5q: &[__m512i; 8],
    z6: &[__m512i; 8], z6q: &[__m512i; 8],
    z7: &[__m512i; 8], z7q: &[__m512i; 8],
    last: i32, last_b: i32, scale: i32, scale_b: i32,
) -> [__m512i; 16] {
    ml_dsa::proof_harness::avx512_fused_verify_row::<L>(
        a, b, c, d, h_masks, is_44, z_long, zb_long, z4, z4q, z5, z5q, z6, z6q, z7, z7q,
        last, last_b, scale, scale_b,
    )
}

#[target_feature(enable = "avx512f")]
pub fn ml_dsa_avx512_transpose_8x8(rows: [__m512i; 8]) -> [__m512i; 8] {
    ml_dsa::proof_harness::avx512_transpose_8x8_regs(rows)
}

pub fn ml_dsa_parallel_shake128_init_8(rho: &[u8; 32], nonces: &[[u8; 2]; 8]) -> [[u64; 8]; 25] {
    ml_dsa::proof_harness::parallel_shake128_init_8_lanes(rho, nonces)
}

pub fn ml_dsa_parallel_shake128_init_1(rho: &[u8; 32], nonce: [u8; 2]) -> [u64; 25] {
    ml_dsa::proof_harness::parallel_shake128_init_1_serial(rho, nonce)
}
