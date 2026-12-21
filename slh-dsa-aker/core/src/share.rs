//! Authenticated Boolean secret sharing (Tinier / FKOS15 two-party form, MACs in GF(2^64)).
//!
//! A shared bit x = x0 ^ x1 satisfies:
//!   m_i = k_j ^ (x_i ? Delta_j : 0)  for {i, j} = {0, 1}.
//!
//! Lanes implements Zeroize and ZeroizeOnDrop so secret share bits, MACs, and keys
//! are wiped whenever a share is dropped.
use zeroize::{Zeroize, ZeroizeOnDrop};

/// One party's authenticated share of 64*L bits.
#[derive(Clone, PartialEq, Eq)]
pub struct Lanes {
    pub bits: Vec<u64>,
    pub mac: Vec<u64>,
    pub key: Vec<u64>,
}

/// Wipe all secret material inside a Lanes share in place using volatile zeroize.
pub fn zeroize_lanes(s: &mut Lanes) {
    let mut i: usize = 0;
    while i < s.bits.len() {
        s.bits[i].zeroize();
        i += 1;
    }
    let mut j: usize = 0;
    while j < s.mac.len() {
        s.mac[j].zeroize();
        j += 1;
    }
    let mut k: usize = 0;
    while k < s.key.len() {
        s.key[k].zeroize();
        k += 1;
    }
}

impl Zeroize for Lanes {
    fn zeroize(&mut self) {
        zeroize_lanes(self);
    }
}

impl Drop for Lanes {
    fn drop(&mut self) {
        zeroize_lanes(self);
    }
}

impl ZeroizeOnDrop for Lanes {}

pub fn lanes_zero(count: usize) -> Lanes {
    let mut bits = Vec::new();
    let mut mac = Vec::new();
    let mut key = Vec::new();
    let mut i: usize = 0;
    while i < count {
        bits.push(0u64);
        i += 1;
    }
    let mut j: usize = 0;
    while j < 64 * count {
        mac.push(0u64);
        key.push(0u64);
        j += 1;
    }
    Lanes { bits, mac, key }
}

/// Bit z of lane v.
pub fn bit(v: u64, z: usize) -> u64 {
    (v >> z) & 1
}

/// Branchless conditional select: returns delta when b & 1 == 1, else 0.
pub fn sel(b: u64, delta: u64) -> u64 {
    (0u64.wrapping_sub(b & 1)) & delta
}

/// Share of a public constant: party 0 holds bits with zero MACs, party 1 holds zero bits
/// with keys c * Delta_1.
pub fn constant(party: u8, delta: u64, c: &[u64]) -> Lanes {
    let mut s = lanes_zero(c.len());
    let mut l: usize = 0;
    while l < c.len() {
        if party == 0 {
            s.bits[l] = c[l];
        } else {
            let mut z: usize = 0;
            while z < 64 {
                s.key[64 * l + z] = sel(bit(c[l], z), delta);
                z += 1;
            }
        }
        l += 1;
    }
    s
}

/// Local XOR of two authenticated shares.
pub fn xor(a: &Lanes, b: &Lanes) -> Lanes {
    let mut s = lanes_zero(a.bits.len());
    let mut l: usize = 0;
    while l < a.bits.len() {
        s.bits[l] = a.bits[l] ^ b.bits[l];
        l += 1;
    }
    let mut j: usize = 0;
    while j < a.mac.len() {
        s.mac[j] = a.mac[j] ^ b.mac[j];
        s.key[j] = a.key[j] ^ b.key[j];
        j += 1;
    }
    s
}

/// Local XOR of a public constant into an authenticated share.
pub fn xor_const(party: u8, delta: u64, a: &Lanes, c: &[u64]) -> Lanes {
    let cs = constant(party, delta, c);
    xor(a, &cs)
}

/// Lanes [from, from + count) of a share.
pub fn slice(a: &Lanes, from: usize, count: usize) -> Lanes {
    let mut s = lanes_zero(count);
    let mut l: usize = 0;
    while l < count {
        s.bits[l] = a.bits[from + l];
        l += 1;
    }
    let mut j: usize = 0;
    while j < 64 * count {
        s.mac[j] = a.mac[64 * from + j];
        s.key[j] = a.key[64 * from + j];
        j += 1;
    }
    s
}

/// Concatenation of two shares.
pub fn concat(a: &Lanes, b: &Lanes) -> Lanes {
    let mut s = lanes_zero(a.bits.len() + b.bits.len());
    let na = a.bits.len();
    let mut l: usize = 0;
    while l < na {
        s.bits[l] = a.bits[l];
        l += 1;
    }
    let mut l2: usize = 0;
    while l2 < b.bits.len() {
        s.bits[na + l2] = b.bits[l2];
        l2 += 1;
    }
    let mut j: usize = 0;
    while j < a.mac.len() {
        s.mac[j] = a.mac[j];
        s.key[j] = a.key[j];
        j += 1;
    }
    let mut j2: usize = 0;
    while j2 < b.mac.len() {
        s.mac[64 * na + j2] = b.mac[j2];
        s.key[64 * na + j2] = b.key[j2];
        j2 += 1;
    }
    s
}

/// Expected MACs of the other party's bits under this party's keys.
pub fn expected_tags(delta: u64, mine: &Lanes, other_bits: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut l: usize = 0;
    while l < other_bits.len() {
        let mut z: usize = 0;
        while z < 64 {
            out.push(mine.key[64 * l + z] ^ sel(bit(other_bits[l], z), delta));
            z += 1;
        }
        l += 1;
    }
    out
}

/// Reconstruct opened value from both parties' bit shares.
pub fn open_bits(mine: &Lanes, other_bits: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut l: usize = 0;
    while l < other_bits.len() {
        out.push(mine.bits[l] ^ other_bits[l]);
        l += 1;
    }
    out
}

/// Direct unbatched tag equality check (branchless accumulation).
pub fn tags_equal(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u64 = 0;
    let mut i: usize = 0;
    while i < a.len() {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}
