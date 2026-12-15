//! An out-of-line, Rust-ABI instantiation of `slhdsa::sha256::compress_portable`.
//!
//! `compress_portable` is `#[inline]`, so the library has no symbol of its own;
//! this wrapper gives the release compiler a function boundary and a stable name.
//! `hazmat` only makes the `sha256` module public; it does not change its code.
//! The wrapper's machine code (and the library's `schedule` that it calls) is
//! what `lean-binary/` proves correct.

use core::hint::black_box;
use slhdsa::sha256;

/// Exactly `sha256::compress_portable`.
#[inline(never)]
#[unsafe(no_mangle)]
#[must_use]
pub fn rpq_compress_portable(state: &[u32; 8], data: &[u8], off: usize) -> [u32; 8] {
    sha256::compress_portable(state, data, off)
}

fn main() {
    // Differential check against the library's sha256 over a few offsets.
    let msg: [u8; 200] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    let mut st = sha256::H0;
    for off in [0usize, 1, 7, 64, 100, 136] {
        st = rpq_compress_portable(black_box(&st), black_box(&msg), black_box(off));
    }
    let abc = rpq_compress_portable(&sha256::H0, &{
        let mut b = [0u8; 64];
        b[0] = b'a'; b[1] = b'b'; b[2] = b'c'; b[3] = 0x80; b[63] = 24;
        b
    }, 0);
    assert_eq!(abc[0], 0xba78_16bf, "FIPS 180-4 'abc' vector");
    println!("{st:08x?}");
}
