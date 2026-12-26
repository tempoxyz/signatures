#![no_std]
#![no_main]

use core::alloc::{GlobalAlloc, Layout};
use core::panic::PanicInfo;

struct NoAlloc;
unsafe impl GlobalAlloc for NoAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: NoAlloc = NoAlloc;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

#[no_mangle]
pub unsafe extern "C" fn memcpy(
    dst: *mut core::ffi::c_void,
    src: *const core::ffi::c_void,
    n: usize,
) -> *mut core::ffi::c_void {
    let d = dst.cast::<u8>();
    let s = src.cast::<u8>();
    let mut i = 0;
    while i < n {
        *d.add(i) = *s.add(i);
        i += 1;
    }
    dst
}

#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void {
    let d = dst.cast::<u8>();
    let mut i = 0;
    while i < n {
        *d.add(i) = c as u8;
        i += 1;
    }
    dst
}

/// One SHA-256 compression of the 64-byte block at `block` into the eight-word state at
/// `state`, through `slhdsa::sha256::compress` (the x86-64 SHA-NI path of the `simd` backend).
#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_pq_sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    *state = slhdsa::sha256::compress(state, block, 0);
}
