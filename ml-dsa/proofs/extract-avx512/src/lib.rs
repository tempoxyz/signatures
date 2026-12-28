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
