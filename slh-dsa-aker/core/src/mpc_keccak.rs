//! Two-party Beaver-triple Boolean GMW `Keccak-f[1600]` on authenticated shares.
use crate::keccak::{rho_pi, theta_d, PI_SRC, RC, ROT};
use crate::shake::Sponge;
use crate::share::{bit, sel};

/// One party's share of a Keccak state: 25 lanes of bits, 1600 MACs, 1600 keys.
#[derive(Clone, PartialEq, Eq)]
pub struct KState {
    pub bits: [u64; 25],
    pub mac: [u64; 1600],
    pub key: [u64; 1600],
}

/// One party's share of 1600 Beaver triples (a, b, c) with c = a & b.
#[derive(Clone, PartialEq, Eq)]
pub struct Triples {
    pub a: KState,
    pub b: KState,
    pub c: KState,
}

pub fn kstate_zero() -> KState {
    KState {
        bits: [0; 25],
        mac: [0; 1600],
        key: [0; 1600],
    }
}

pub fn linear_tags(t: &[u64; 1600]) -> [u64; 1600] {
    let mut par = [0u64; 320];
    let mut x: usize = 0;
    while x < 5 {
        let mut z: usize = 0;
        while z < 64 {
            par[64 * x + z] = t[64 * x + z]
                ^ t[64 * (x + 5) + z]
                ^ t[64 * (x + 10) + z]
                ^ t[64 * (x + 15) + z]
                ^ t[64 * (x + 20) + z];
            z += 1;
        }
        x += 1;
    }
    let mut dd = [0u64; 320];
    let mut x2: usize = 0;
    while x2 < 5 {
        let mut z: usize = 0;
        while z < 64 {
            dd[64 * x2 + z] =
                par[64 * ((x2 + 4) % 5) + z] ^ par[64 * ((x2 + 1) % 5) + (z + 63) % 64];
            z += 1;
        }
        x2 += 1;
    }
    let mut out = [0u64; 1600];
    let mut i: usize = 0;
    while i < 25 {
        let src = PI_SRC[i];
        let r = ROT[src] as usize;
        let mut z: usize = 0;
        while z < r {
            let zs = z + 64 - r;
            out[64 * i + z] = t[64 * src + zs] ^ dd[64 * (src % 5) + zs];
            z += 1;
        }
        let mut z2: usize = r;
        while z2 < 64 {
            let zs = z2 - r;
            out[64 * i + z2] = t[64 * src + zs] ^ dd[64 * (src % 5) + zs];
            z2 += 1;
        }
        i += 1;
    }
    out
}

/// theta, rho, pi on one party's authenticated share.
pub fn linear(s: &KState) -> KState {
    let d = theta_d(&s.bits);
    KState {
        bits: rho_pi(&s.bits, &d),
        mac: linear_tags(&s.mac),
        key: linear_tags(&s.key),
    }
}

pub fn u_lane(i: usize) -> usize {
    i / 5 * 5 + (i + 1) % 5
}

pub fn v_lane(i: usize) -> usize {
    i / 5 * 5 + (i + 2) % 5
}

/// Shares of `d = (~b[u]) ^ a` and `e = b[v] ^ b` sent by this party.
pub fn open_shares(party: u8, b: &KState, t: &Triples) -> ([u64; 25], [u64; 25]) {
    let flip = if party == 0 { u64::MAX } else { 0 };
    let mut d = [0u64; 25];
    let mut e = [0u64; 25];
    let mut i: usize = 0;
    while i < 25 {
        d[i] = (b.bits[u_lane(i)] ^ flip) ^ t.a.bits[i];
        e[i] = b.bits[v_lane(i)] ^ t.b.bits[i];
        i += 1;
    }
    (d, e)
}

/// This party's MACs on the d and e shares it sent (3200 tags).
pub fn open_macs(b: &KState, t: &Triples) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < 25 {
        let ul = u_lane(i);
        let mut z: usize = 0;
        while z < 64 {
            out.push(b.mac[64 * ul + z] ^ t.a.mac[64 * i + z]);
            z += 1;
        }
        i += 1;
    }
    let mut i2: usize = 0;
    while i2 < 25 {
        let vl = v_lane(i2);
        let mut z: usize = 0;
        while z < 64 {
            out.push(b.mac[64 * vl + z] ^ t.b.mac[64 * i2 + z]);
            z += 1;
        }
        i2 += 1;
    }
    out
}

/// MACs that the peer's d and e shares must carry under this party's keys.
pub fn expected_macs(
    party: u8,
    delta: u64,
    b: &KState,
    t: &Triples,
    od: &[u64; 25],
    oe: &[u64; 25],
) -> Vec<u64> {
    let nk = if party == 1 { delta } else { 0 };
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < 25 {
        let ul = u_lane(i);
        let mut z: usize = 0;
        while z < 64 {
            out.push(b.key[64 * ul + z] ^ nk ^ t.a.key[64 * i + z] ^ sel(bit(od[i], z), delta));
            z += 1;
        }
        i += 1;
    }
    let mut i2: usize = 0;
    while i2 < 25 {
        let vl = v_lane(i2);
        let mut z: usize = 0;
        while z < 64 {
            out.push(b.key[64 * vl + z] ^ t.b.key[64 * i2 + z] ^ sel(bit(oe[i2], z), delta));
            z += 1;
        }
        i2 += 1;
    }
    out
}

#[inline(always)]
fn close_product(adjust: u64, d: u64, e: u64, a: u64, b: u64, c: u64) -> u64 {
    c ^ (d & b) ^ (e & a) ^ (d & e & adjust)
}

/// Single-lane Beaver-triple multiplication output share for Keccak chi.
///
/// Given a valid Beaver triple `c = a & b` and opened masked inputs `d = u ^ a`
/// and `e = v ^ b`, party 0's and party 1's shares reconstruct to `(b0 ^ b1) ^ (u & v)`.
#[inline(always)]
pub fn close_bits(party: u8, b_lane: u64, ta: u64, tb: u64, tc: u64, d: u64, e: u64) -> u64 {
    let de = if party == 0 { d & e } else { 0 };
    let zb = tc ^ (d & tb) ^ (e & ta) ^ de;
    b_lane ^ zb
}

/// Complete chi + iota given opened d and e.
pub fn close(
    party: u8,
    delta: u64,
    b: &KState,
    t: &Triples,
    d: &[u64; 25],
    e: &[u64; 25],
    rc_val: u64,
) -> KState {
    let adjust = if party == 1 { delta } else { 0 };
    let mut out = KState {
        bits: b.bits,
        mac: b.mac,
        key: b.key,
    };
    let mut i: usize = 0;
    while i < 25 {
        out.bits[i] = close_bits(
            party,
            b.bits[i],
            t.a.bits[i],
            t.b.bits[i],
            t.c.bits[i],
            d[i],
            e[i],
        );
        let dl = d[i];
        let el = e[i];
        let mut z: usize = 0;
        while z < 64 {
            let j = 64 * i + z;
            let dm = sel(bit(dl, z), u64::MAX);
            let em = sel(bit(el, z), u64::MAX);
            out.mac[j] ^= close_product(0, dm, em, t.a.mac[j], t.b.mac[j], t.c.mac[j]);
            out.key[j] ^= close_product(adjust, dm, em, t.a.key[j], t.b.key[j], t.c.key[j]);
            z += 1;
        }
        i += 1;
    }
    if party == 0 {
        out.bits[0] ^= rc_val;
    } else {
        let mut z: usize = 0;
        while z < 64 {
            out.key[z] ^= sel(bit(rc_val, z), delta);
            z += 1;
        }
    }
    out
}

pub fn combine(mine: &[u64; 25], other: &[u64; 25]) -> [u64; 25] {
    let mut out = [0u64; 25];
    let mut i: usize = 0;
    while i < 25 {
        out[i] = mine[i] ^ other[i];
        i += 1;
    }
    out
}

/// One full two-party honest Keccak round (for reference evaluation and proofs).
pub fn round2(
    s0: &KState,
    s1: &KState,
    t0: &Triples,
    t1: &Triples,
    delta0: u64,
    delta1: u64,
    rc_val: u64,
) -> (KState, KState) {
    let b0 = linear(s0);
    let b1 = linear(s1);
    let (d0, e0) = open_shares(0, &b0, t0);
    let (d1, e1) = open_shares(1, &b1, t1);
    let d = combine(&d0, &d1);
    let e = combine(&e0, &e1);
    let r0 = close(0, delta0, &b0, t0, &d, &e, rc_val);
    let r1 = close(1, delta1, &b1, t1, &d, &e, rc_val);
    (r0, r1)
}

pub fn rc(r: usize) -> u64 {
    RC[r]
}

pub fn tweak_block(pk_seed: &[u8], ad: &[u8; 32]) -> [u64; 25] {
    let mut s = Sponge::new();
    s.absorb(pk_seed);
    s.absorb(ad);
    let z = crate::encode::zeros(pk_seed.len());
    s.absorb(&z);
    s.padded_lanes()
}

pub fn tweak_state(
    party: u8,
    delta: u64,
    pk_seed: &[u8],
    ad: &[u8; 32],
    xbits: &[u64],
    xmac: &[u64],
    xkey: &[u64],
) -> KState {
    let c = tweak_block(pk_seed, ad);
    let mut s = kstate_zero();
    let mut l: usize = 0;
    while l < 25 {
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
    let off = (pk_seed.len() + 32) / 8;
    let mut k: usize = 0;
    while k < xbits.len() {
        s.bits[off + k] ^= xbits[k];
        let mut z: usize = 0;
        while z < 64 {
            s.mac[64 * (off + k) + z] ^= xmac[64 * k + z];
            s.key[64 * (off + k) + z] ^= xkey[64 * k + z];
            z += 1;
        }
        k += 1;
    }
    s
}
