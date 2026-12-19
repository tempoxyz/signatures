//! FIPS 205 §4 encodings (toInt, toByte, base_2b), WOTS+ digits, digest split, and lane conversions.
use crate::params::{leaf_bytes, len1, len2, md_bytes, tree_bytes, Params, LG_W, W};

pub fn zeros(n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i: usize = 0;
    while i < n {
        v.push(0u8);
        i += 1;
    }
    v
}

pub fn extend(v: &mut Vec<u8>, s: &[u8]) {
    let mut i: usize = 0;
    while i < s.len() {
        v.push(s[i]);
        i += 1;
    }
}

pub fn to_int(x: &[u8], len: usize) -> u64 {
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < len {
        total = (total << 8) | (x[i] as u64);
        i += 1;
    }
    total
}

pub fn to_byte(x: u64, len: usize) -> Vec<u8> {
    let mut out = zeros(len);
    let mut total = x;
    let mut i: usize = 0;
    while i < len {
        out[len - 1 - i] = (total & 0xff) as u8;
        total = if i < 7 { total >> 8 } else { 0 };
        i += 1;
    }
    out
}

pub fn base_2b(x: &[u8], b: usize, out_len: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut inp: usize = 0;
    let mut bits: usize = 0;
    let mut total: u64 = 0;
    let mut o: usize = 0;
    while o < out_len {
        while bits < b {
            total = ((total << 8) | (x[inp] as u64)) & 0xffff_ffff;
            inp += 1;
            bits += 8;
        }
        bits -= b;
        out.push(((total >> bits) & ((1u64 << b) - 1)) as u32);
        o += 1;
    }
    out
}

pub fn wots_digits(p: &Params, m: &[u8]) -> Vec<u32> {
    let mut msg = base_2b(m, LG_W, len1(p));
    let mut csum: u64 = 0;
    let mut i: usize = 0;
    while i < len1(p) {
        csum += (W as u64) - 1 - (msg[i] as u64);
        i += 1;
    }
    csum <<= 4;
    let cb = to_byte(csum, 2);
    let tail = base_2b(&cb, LG_W, len2(p));
    let mut j: usize = 0;
    while j < tail.len() {
        msg.push(tail[j]);
        j += 1;
    }
    msg
}

pub fn split_digest(p: &Params, digest: &[u8]) -> (Vec<u8>, u64, u32) {
    let mb = md_bytes(p);
    let tb = tree_bytes(p);
    let lb = leaf_bytes(p);
    let mut md = Vec::new();
    let mut i: usize = 0;
    while i < mb {
        md.push(digest[i]);
        i += 1;
    }
    let tree_bits = p.h - p.hp;
    let t = to_int(&digest[mb..mb + tb], tb);
    let idx_tree = if tree_bits >= 64 {
        t
    } else {
        t & ((1u64 << tree_bits) - 1)
    };
    let l = to_int(&digest[mb + tb..mb + tb + lb], lb);
    let idx_leaf = (l & ((1u64 << p.hp) - 1)) as u32;
    (md, idx_tree, idx_leaf)
}

pub fn bytes_to_lanes(b: &[u8], count: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < count {
        let mut v: u64 = 0;
        let mut j: usize = 0;
        while j < 8 {
            v |= (b[8 * i + j] as u64) << (8 * j);
            j += 1;
        }
        out.push(v);
        i += 1;
    }
    out
}

pub fn lanes_to_bytes(l: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < l.len() {
        let mut j: usize = 0;
        while j < 8 {
            out.push((l[i] >> (8 * j)) as u8);
            j += 1;
        }
        i += 1;
    }
    out
}
