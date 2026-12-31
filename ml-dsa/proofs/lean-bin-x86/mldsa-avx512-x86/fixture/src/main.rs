#![no_std]
#![no_main]

use core::arch::x86_64::{__m512i, _mm512_loadu_si512, _mm512_storeu_si512};
use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

/// 16-wide AVX-512 Shoup Cooley-Tukey butterfly from live `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_shoup_butterfly_avx512(
    a_ptr: *mut i32,
    b_ptr: *mut i32,
    z: i32,
    z_bar: i32,
) {
    let a: __m512i = unsafe { _mm512_loadu_si512(a_ptr.cast()) };
    let b: __m512i = unsafe { _mm512_loadu_si512(b_ptr.cast()) };
    let (out_a, out_b) = ml_dsa::proof_harness::avx512_butterfly_splat(a, b, z, z_bar);
    unsafe {
        _mm512_storeu_si512(a_ptr.cast(), out_a);
        _mm512_storeu_si512(b_ptr.cast(), out_b);
    }
}

/// 16-wide AVX-512 Shoup Gentleman-Sande inverse butterfly from live `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_inv_butterfly_avx512(
    a_ptr: *mut i32,
    b_ptr: *mut i32,
    z: i32,
    z_bar: i32,
) {
    let a: __m512i = unsafe { _mm512_loadu_si512(a_ptr.cast()) };
    let b: __m512i = unsafe { _mm512_loadu_si512(b_ptr.cast()) };
    let (out_a, out_b) = ml_dsa::proof_harness::avx512_inv_butterfly_splat(a, b, z, z_bar);
    unsafe {
        _mm512_storeu_si512(a_ptr.cast(), out_a);
        _mm512_storeu_si512(b_ptr.cast(), out_b);
    }
}

/// 16-wide AVX-512 signed Barrett-like reduction from live `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_reduce_avx512(a_ptr: *mut i32) {
    let a: __m512i = unsafe { _mm512_loadu_si512(a_ptr.cast()) };
    let out = ml_dsa::proof_harness::avx512_reduce(a);
    unsafe {
        _mm512_storeu_si512(a_ptr.cast(), out);
    }
}

/// 16-wide AVX-512 centered canonicalization `(-q, q) -> [0, q)` from live `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_canonical_centered_avx512(a_ptr: *mut i32) {
    let a: __m512i = unsafe { _mm512_loadu_si512(a_ptr.cast()) };
    let out = ml_dsa::proof_harness::avx512_canonical_centered(a);
    unsafe {
        _mm512_storeu_si512(a_ptr.cast(), out);
    }
}

/// Live AVX-512F 8x8 u64 lane-slice transpose from `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_transpose_8x8_avx512(in_ptr: *const u64, out_ptr: *mut u64) {
    unsafe { ml_dsa::proof_harness::avx512_transpose_8x8(in_ptr, out_ptr) };
}

/// Live full 8-layer 256-coefficient forward AVX-512F NTT from `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_ntt_avx512(in_ptr: *const i32, out_ptr: *mut i32) {
    unsafe { ml_dsa::proof_harness::avx512_ntt(in_ptr, out_ptr) };
}

/// Live forward AVX-512F NTT without the final reduction.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_ntt_unreduced_avx512(in_ptr: *const i32, out_ptr: *mut i32) {
    unsafe { ml_dsa::proof_harness::avx512_ntt_raw_unreduced_ptr(in_ptr.cast(), out_ptr.cast()) };
}

/// Live full 8-layer 256-coefficient inverse AVX-512F NTT from `ml_dsa::proof_harness`.
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f")]
pub unsafe extern "C" fn mldsa_ntt_inverse_avx512(in_ptr: *const i32, out_ptr: *mut i32) {
    unsafe { ml_dsa::proof_harness::avx512_ntt_inverse(in_ptr, out_ptr) };
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    loop {}
}

#[used]
static KEEP_SHOUP: unsafe extern "C" fn(*mut i32, *mut i32, i32, i32) = mldsa_shoup_butterfly_avx512;
#[used]
static KEEP_INV: unsafe extern "C" fn(*mut i32, *mut i32, i32, i32) = mldsa_inv_butterfly_avx512;
#[used]
static KEEP_RED: unsafe extern "C" fn(*mut i32) = mldsa_reduce_avx512;
#[used]
static KEEP_CAN: unsafe extern "C" fn(*mut i32) = mldsa_canonical_centered_avx512;
#[used]
static KEEP_TRANS: unsafe extern "C" fn(*const u64, *mut u64) = mldsa_transpose_8x8_avx512;
#[used]
static KEEP_NTT: unsafe extern "C" fn(*const i32, *mut i32) = mldsa_ntt_avx512;
#[used]
static KEEP_NTT_INV: unsafe extern "C" fn(*const i32, *mut i32) = mldsa_ntt_inverse_avx512;
#[used]
static KEEP_NTT_UNREDUCED: unsafe extern "C" fn(*const i32, *mut i32) = mldsa_ntt_unreduced_avx512;
