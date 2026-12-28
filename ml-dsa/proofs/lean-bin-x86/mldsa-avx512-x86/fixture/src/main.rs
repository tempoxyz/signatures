#![no_std]
#![no_main]

use core::arch::x86_64::{
    __m512i, _mm512_add_epi32, _mm512_loadu_si512, _mm512_mul_epi32, _mm512_mullo_epi32,
    _mm512_set1_epi32, _mm512_set1_epi64, _mm512_srli_epi64, _mm512_storeu_si512,
    _mm512_sub_epi32, _mm512_ternarylogic_epi32,
};
use core::panic::PanicInfo;

const Q: i32 = 8_380_417;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

/// 16-wide AVX-512 Shoup Cooley-Tukey butterfly matching `ml-dsa/src/ntt/avx512.rs::butterfly_splat`:
///   a' = a + (b * z - round(b * z_bar / 2^32) * Q)
///   b' = a - (b * z - round(b * z_bar / 2^32) * Q)
/// using 2 `vpmuldq` + 2 `vpmulld` + `vpsrlq` + `vpternlogd::<0xF8>` (zero `vpermt2d`).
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
    let zv = _mm512_set1_epi32(z);
    let zb = _mm512_set1_epi32(z_bar);
    let q = _mm512_set1_epi32(Q);
    let hi32 = _mm512_set1_epi64(0xFFFF_FFFF_0000_0000u64 as i64);

    let b_odd = _mm512_srli_epi64::<32>(b);
    let pe = _mm512_mul_epi32(b, zb);
    let po = _mm512_mul_epi32(b_odd, zb);
    let re = _mm512_srli_epi64::<32>(pe);
    let qhat = _mm512_ternarylogic_epi32::<0xF8>(re, po, hi32);
    let prod = _mm512_sub_epi32(_mm512_mullo_epi32(b, zv), _mm512_mullo_epi32(qhat, q));

    let out_a = _mm512_add_epi32(a, prod);
    let out_b = _mm512_sub_epi32(a, prod);
    unsafe {
        _mm512_storeu_si512(a_ptr.cast(), out_a);
        _mm512_storeu_si512(b_ptr.cast(), out_b);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    loop {}
}

#[used]
static KEEP_SHOUP: unsafe extern "C" fn(*mut i32, *mut i32, i32, i32) = mldsa_shoup_butterfly_avx512;
