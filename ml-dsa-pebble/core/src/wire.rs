//! Canonical exact-length 23-bit little-endian wire packing for `Z_q` coefficients.

use crate::checks::Q;

/// Byte length of `count` packed 23-bit coefficients (`count` multiple of 8).
pub fn packed_len(count: usize) -> usize {
    count / 8 * 23
}

/// Pack `v` (each `< 2^23`, `len` multiple of 8) into 23-bit little-endian fields.
pub fn pack23(v: &[u32]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut acc: u64 = 0;
    let mut nb: u32 = 0;
    let mut j: usize = 0;
    while j < v.len() {
        acc = acc | (((v[j] & 0x7fffff) as u64) << nb);
        nb += 23;
        while nb >= 8 {
            out.push((acc & 0xff) as u8);
            acc = acc >> 8;
            nb -= 8;
        }
        j += 1;
    }
    out
}

/// Canonical inverse of `pack23`: returns `None` unless `count % 8 == 0`,
/// `b.len() == packed_len(count)`, and every decoded coefficient is `< Q`.
pub fn unpack23(b: &[u8], count: usize) -> Option<Vec<u32>> {
    if count % 8 != 0 || b.len() != packed_len(count) {
        return None;
    }
    let mut out: Vec<u32> = Vec::new();
    let mut acc: u64 = 0;
    let mut nb: u32 = 0;
    let mut i: usize = 0;
    while out.len() < count {
        while nb < 23 {
            acc = acc | ((b[i] as u64) << nb);
            i += 1;
            nb += 8;
        }
        let x = (acc & 0x7fffff) as u32;
        if x >= Q {
            return None;
        }
        out.push(x);
        acc = acc >> 23;
        nb -= 23;
    }
    Some(out)
}
