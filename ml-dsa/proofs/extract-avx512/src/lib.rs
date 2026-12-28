#![no_std]
#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::__m512i;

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
