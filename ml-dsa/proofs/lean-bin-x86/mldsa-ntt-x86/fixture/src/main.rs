#![no_std]
#![no_main]

use core::panic::PanicInfo;
use ctutils::{CtGt, CtSelect};
use ml_dsa::{KeySizeUser, MlDsa44, MlDsa65, MlDsa87, common::typenum::Unsigned};
use module_lattice::{
    Elem, Field,
    montgomery::{self, MontgomeryField, Params},
};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

// Compile-time binding to the RustCrypto `ml-dsa` crate parameter sets (FIPS 204).
const _: () = {
    assert!(<ml_dsa::VerifyingKey<MlDsa44> as KeySizeUser>::KeySize::USIZE == 1312);
    assert!(<ml_dsa::VerifyingKey<MlDsa65> as KeySizeUser>::KeySize::USIZE == 1952);
    assert!(<ml_dsa::VerifyingKey<MlDsa87> as KeySizeUser>::KeySize::USIZE == 2592);
};

// Exact ML-DSA base field (FIPS 204, q = 8380417 = 2^23 - 2^13 + 1), matching
// `ml-dsa/src/algebra.rs` and `ml-dsa/src/ntt.rs`.
module_lattice::define_field!(BaseField, u32, u64, u128, 8_380_417);

const TWO_GAMMA2_44: u32 = 190_464;
const TWO_GAMMA2_65_87: u32 = 523_776;
const GAMMA2_44: u32 = TWO_GAMMA2_44 / 2;
const GAMMA2_65_87: u32 = TWO_GAMMA2_65_87 / 2;
const POW2D: u32 = 1 << 13;

impl MontgomeryField for BaseField {
    type Lane = i32;
    const MONTGOMERY: Params<i32> = Params::<i32>::new(Self::Q);

    fn reduce(a: i32) -> i32 {
        let t = (a + (1 << 22)) >> 23;
        a - montgomery::wrapping_mul_u32(t.cast_unsigned(), Self::Q).cast_signed()
    }
}

/// 1. ML-DSA Cooley-Tukey NTT butterfly kernel (`ml-dsa/src/ntt.rs`):
/// Given `(u, v, zeta)` in `i32` (with `zeta` in Montgomery form), computes:
///   `t = montgomery_reduce(i64::from(zeta) * i64::from(v))`
///   `out[0] = u.wrapping_add(t)`
///   `out[1] = u.wrapping_sub(t)`
/// and returns `BaseField::reduce(out[0])`.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_butterfly(u: i32, v: i32, zeta: i32, out: &mut [i32; 2]) -> i32 {
    let prod = i64::from(zeta).wrapping_mul(i64::from(v));
    let t = montgomery::montgomery_reduce::<BaseField>(prod);
    let hi = u.wrapping_add(t);
    let lo = u.wrapping_sub(t);
    out[0] = hi;
    out[1] = lo;
    BaseField::reduce(hi)
}

#[inline(always)]
fn high_bits_44_inline(x: u32) -> u32 {
    let a1 = x.wrapping_add(127) >> 7;
    let r1 = montgomery::wrapping_mul_u32(a1, 11_275).wrapping_add(1 << 23) >> 24;
    let wrap = (43u32.wrapping_sub(r1).cast_signed() >> 31).cast_unsigned();
    r1 ^ (wrap & r1)
}

#[inline(always)]
fn high_bits_6587_inline(x: u32) -> u32 {
    let a1 = x.wrapping_add(127) >> 7;
    let r1 = montgomery::wrapping_mul_u32(a1, 1025).wrapping_add(1 << 21) >> 22;
    r1 & 15
}

/// 2. ML-DSA-44 HighBits 32-bit multiply-shift kernel (`ml-dsa/src/algebra.rs:107-132`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_high_bits_44(x: u32) -> u32 {
    high_bits_44_inline(x)
}

/// 3. ML-DSA-65/87 HighBits 32-bit multiply-shift kernel (`ml-dsa/src/algebra.rs:107-132`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_high_bits_6587(x: u32) -> u32 {
    high_bits_6587_inline(x)
}

/// 4. ML-DSA-44 UseHint verifier kernel (`ml-dsa/src/hint.rs:64-76` + `algebra.rs:143-159`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_use_hint_44(h: u32, r: u32) -> u32 {
    let r1 = high_bits_44_inline(r);
    let r0 = r.wrapping_sub(montgomery::wrapping_mul_u32(r1, TWO_GAMMA2_44));
    let neg = (r0.cast_signed() >> 31).cast_unsigned();
    let r0 = r0.wrapping_add(neg & BaseField::Q);
    let hinted = h & 1;
    let up = u32::from(r0.wrapping_sub(1) < GAMMA2_44);
    let moved = r1.wrapping_add(
        montgomery::wrapping_mul_u32(
            hinted,
            up.wrapping_add(montgomery::wrapping_mul_u32(1u32.wrapping_sub(up), 43)),
        ),
    );
    moved.wrapping_sub(montgomery::wrapping_mul_u32(44, u32::from(moved >= 44)))
}

/// 5. ML-DSA-65/87 UseHint verifier kernel (`ml-dsa/src/hint.rs:64-76` + `algebra.rs:143-159`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_use_hint_6587(h: u32, r: u32) -> u32 {
    let r1 = high_bits_6587_inline(r);
    let r0 = r.wrapping_sub(montgomery::wrapping_mul_u32(r1, TWO_GAMMA2_65_87));
    let neg = (r0.cast_signed() >> 31).cast_unsigned();
    let r0 = r0.wrapping_add(neg & BaseField::Q);
    let hinted = h & 1;
    let up = u32::from(r0.wrapping_sub(1) < GAMMA2_65_87);
    let moved = r1.wrapping_add(
        montgomery::wrapping_mul_u32(
            hinted,
            up.wrapping_add(montgomery::wrapping_mul_u32(1u32.wrapping_sub(up), 15)),
        ),
    );
    moved.wrapping_sub(montgomery::wrapping_mul_u32(16, u32::from(moved >= 16)))
}

/// 6. ML-DSA centered reduction `mod_plus_minus<2^13>` (`ml-dsa/src/algebra.rs:233-241`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_mod_plus_minus(x: u32) -> u32 {
    let raw_mod = Elem::<BaseField>::new(x & (POW2D - 1));
    let in_lower_half = !raw_mod.0.ct_gt(&(POW2D >> 1));
    u32::ct_select(
        &(raw_mod - Elem::<BaseField>::new(POW2D)).0,
        &raw_mod.0,
        in_lower_half,
    )
}

/// 7. ML-DSA Power2Round kernel (`ml-dsa/src/algebra.rs:311-325`, D = 13).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_power2round(x: u32) -> u64 {
    const D: u32 = 13;
    let r1 = x.wrapping_add((1 << (D - 1)) - 1) >> D;
    let r0 = x.wrapping_sub(r1 << D);
    let neg = (r0.cast_signed() >> 31).cast_unsigned();
    let r0c = r0.wrapping_add(neg & BaseField::Q);
    (u64::from(r0c) << 32) | u64::from(r1)
}

/// 8. ML-DSA constant-time infinity-norm predicate (`ml-dsa/src/algebra.rs:235-243`).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_norm_reaches(x: u32, bound: u32) -> u32 {
    let upper = BaseField::Q.wrapping_sub(bound).wrapping_add(1);
    bound.wrapping_sub(1).wrapping_sub(x) & x.wrapping_sub(upper)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mldsa_ntt_entry(u: i32, v: i32, zeta: i32, out: &mut [i32; 2]) -> u32 {
    let a = mldsa_butterfly(u, v, zeta, out) as u32;
    let b = mldsa_high_bits_44(a);
    let c = mldsa_high_bits_6587(a);
    let d = mldsa_use_hint_44(u as u32, a);
    let e = mldsa_use_hint_6587(v as u32, a);
    let f = mldsa_mod_plus_minus(a);
    let g = mldsa_power2round(a) as u32;
    let h = mldsa_norm_reaches(a, b);
    a ^ b ^ c ^ d ^ e ^ f ^ g ^ h
}
