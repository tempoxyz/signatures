//! Pure, sans-I/O, Charon+Aeneas-extractable core for Aker two-party SLH-DSA signing.
//!
//! Every function here is deterministic and written in the clean Charon/Aeneas Rust subset
//! so that protocol invariants (MAC-before-open gating, MAC-abort retirement, 256-bit seeds,
//! prefix bounds, FIPS 205 framing, GF(2^64), and MPC algebra) are formally verified on the
//! extracted Rust source code.
#![allow(clippy::needless_range_loop)]

pub mod adrs;
pub mod durability;
pub mod encode;
pub mod gf;
pub mod keccak;
pub mod key_state;
pub mod mpc_keccak;
pub mod params;
pub mod party_fsm;
pub mod prefix_alloc;
pub mod prep;
pub mod pure_msg;
pub mod randomizer;
pub mod shake;
pub mod share;
pub mod slh_core;

/// `out[i] = a[i] ^ b[i]` for `i < out.len()`.
pub fn xor_into(a: &[u8], b: &[u8], out: &mut [u8]) {
    let mut i: usize = 0;
    while i < out.len() {
        out[i] = a[i] ^ b[i];
        i += 1;
    }
}

/// toInt(d[off .. off + len]) mod 2^bits, for len <= 8 and bits <= 64.
pub fn to_int_mod(d: &[u8], off: usize, len: usize, bits: u32) -> u64 {
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < len {
        t = t * 256 + (d[off + i] as u64);
        i += 1;
    }
    if bits >= 64 {
        t
    } else {
        t % (1u64 << bits)
    }
}

/// idx_tree of a digest: toInt(digest[md_bytes .. md_bytes + tree_bytes]) mod 2^(h - h').
pub fn digest_tree(d: &[u8], md_bytes: usize, tree_bytes: usize, tree_bits: u32) -> u64 {
    to_int_mod(d, md_bytes, tree_bytes, tree_bits)
}

/// idx_leaf of a digest: toInt(digest[md_bytes + tree_bytes .. + leaf_bytes]) mod 2^h'.
pub fn digest_leaf(
    d: &[u8],
    md_bytes: usize,
    tree_bytes: usize,
    leaf_bytes: usize,
    hp: u32,
) -> u64 {
    to_int_mod(d, md_bytes + tree_bytes, leaf_bytes, hp)
}

/// Prefix of a tree index at layer j - 1: t >> ((j - 1) * hp).
pub fn prefix_of(t: u64, j: u32, hp: u32) -> u64 {
    if j == 0 {
        return t;
    }
    let s: u64 = ((j - 1) as u64) * (hp as u64);
    if s >= 64 {
        0
    } else {
        t >> s
    }
}

/// Whether the digest's tree index lies on prefix p.
pub fn matches_prefix(
    d: &[u8],
    md_bytes: usize,
    tree_bytes: usize,
    tree_bits: u32,
    j: u32,
    hp: u32,
    p: u64,
) -> bool {
    prefix_of(digest_tree(d, md_bytes, tree_bytes, tree_bits), j, hp) == p
}

/// `out[off + i] = src[i]` for `i < src.len()`.
pub fn copy_at(src: &[u8], out: &mut [u8], off: usize) {
    let mut i: usize = 0;
    while i < src.len() {
        out[off + i] = src[i];
        i += 1;
    }
}

/// out = r || fors || lower || upper.
pub fn assemble(r: &[u8], fors: &[u8], lower: &[u8], upper: &[u8], out: &mut [u8]) {
    copy_at(r, out, 0);
    copy_at(fors, out, r.len());
    copy_at(lower, out, r.len() + fors.len());
    copy_at(upper, out, r.len() + fors.len() + lower.len());
}
