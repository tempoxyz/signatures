#![no_std]
#![no_main]

use core::panic::PanicInfo;
use module_lattice::{
    Field,
    montgomery::{self, MontgomeryField, Params},
};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

// Exact ML-DSA base field (FIPS 204, q = 8380417 = 2^23 - 2^13 + 1), matching
// `ml-dsa/src/algebra.rs` and `ml-dsa/src/ntt.rs`.
module_lattice::define_field!(BaseField, u32, u64, u128, 8_380_417);

impl MontgomeryField for BaseField {
    type Lane = i32;
    const MONTGOMERY: Params<i32> = Params::<i32>::new(Self::Q);

    fn reduce(a: i32) -> i32 {
        let t = (a + (1 << 22)) >> 23;
        a - montgomery::wrapping_mul_u32(t.cast_unsigned(), Self::Q).cast_signed()
    }
}

/// ML-DSA Cooley-Tukey NTT butterfly kernel:
/// Given `(u, v, zeta)` in `i32` (with `zeta` in Montgomery form), computes:
///   `t = montgomery_reduce(i64::from(zeta) * i64::from(v))`
///   `out[0] = u.wrapping_add(t)`
///   `out[1] = u.wrapping_sub(t)`
/// and returns `reduce(out[0])`.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_ntt_butterfly(u: i32, v: i32, zeta: i32, out: &mut [i32; 2]) -> i32 {
    let prod = i64::from(zeta).wrapping_mul(i64::from(v));
    let t = montgomery::montgomery_reduce::<BaseField>(prod);
    let hi = u.wrapping_add(t);
    let lo = u.wrapping_sub(t);
    out[0] = hi;
    out[1] = lo;
    BaseField::reduce(hi)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_ntt_entry(u: i32, v: i32, zeta: i32, out: &mut [i32; 2]) -> i32 {
    mldsa_ntt_butterfly(u, v, zeta, out)
}
