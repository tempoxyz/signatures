#![no_std]
#![no_main]

use core::panic::PanicInfo;
use ctutils::CtEq;
use slh_dsa::{Shake128s, SigningKey};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcpy(
    dst: *mut core::ffi::c_void,
    src: *const core::ffi::c_void,
    n: usize,
) -> *mut core::ffi::c_void {
    let d = dst.cast::<u8>();
    let s = src.cast::<u8>();
    let mut i = 0;
    while i < n {
        unsafe { *d.add(i) = *s.add(i) };
        i += 1;
    }
    dst
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn memset(
    dst: *mut core::ffi::c_void,
    c: i32,
    n: usize,
) -> *mut core::ffi::c_void {
    let d = dst.cast::<u8>();
    let mut i = 0;
    while i < n {
        unsafe { *d.add(i) = c as u8 };
        i += 1;
    }
    dst
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcmp(
    a: *const core::ffi::c_void,
    b: *const core::ffi::c_void,
    n: usize,
) -> i32 {
    let pa = a.cast::<u8>();
    let pb = b.cast::<u8>();
    let mut i = 0;
    while i < n {
        let x = unsafe { *pa.add(i) };
        let y = unsafe { *pb.add(i) };
        if x != y {
            return i32::from(x) - i32::from(y);
        }
        i += 1;
    }
    0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn slhdsa_rustcrypto_sk_ct_eq(a: &[u8; 64], b: &[u8; 64]) -> u8 {
    let Ok(ka) = SigningKey::<Shake128s>::try_from(a.as_slice()) else {
        return 0;
    };
    let Ok(kb) = SigningKey::<Shake128s>::try_from(b.as_slice()) else {
        return 0;
    };
    ka.ct_eq(&kb).to_u8()
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn slhdsa_rustcrypto_entry(
    sk_seed: &[u8; 16],
    sk_prf: &[u8; 16],
    pk_seed: &[u8; 16],
    out: &mut [u8; 64],
) -> u8 {
    let sk = SigningKey::<Shake128s>::slh_keygen_internal(sk_seed, sk_prf, pk_seed);
    let bytes = sk.to_bytes();
    out.copy_from_slice(bytes.as_slice());
    slhdsa_rustcrypto_sk_ct_eq(out, out)
}
