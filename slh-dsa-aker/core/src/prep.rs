//! Preprocessing functionality F_prep: authenticated Beaver triples and input masks.
use crate::mpc_keccak::{kstate_zero, KState, Triples};
use crate::share::{bit, lanes_zero, sel, Lanes};

pub const TRIPLE_WORDS: usize = 5 * 25 + 6 * 1600;

fn macs(bits: &[u64; 25], keys: &[u64], delta: u64) -> [u64; 1600] {
    let mut out = [0u64; 1600];
    let mut l: usize = 0;
    while l < 25 {
        let mut z: usize = 0;
        while z < 64 {
            out[64 * l + z] = keys[64 * l + z] ^ sel(bit(bits[l], z), delta);
            z += 1;
        }
        l += 1;
    }
    out
}

fn lanes25(w: &[u64], off: usize) -> [u64; 25] {
    let mut out = [0u64; 25];
    let mut i: usize = 0;
    while i < 25 {
        out[i] = w[off + i];
        i += 1;
    }
    out
}

fn tags1600(w: &[u64], off: usize) -> [u64; 1600] {
    let mut out = [0u64; 1600];
    let mut i: usize = 0;
    while i < 1600 {
        out[i] = w[off + i];
        i += 1;
    }
    out
}

pub fn triples_from_words(delta0: u64, delta1: u64, w: &[u64]) -> (Triples, Triples) {
    let a0 = lanes25(w, 0);
    let b0 = lanes25(w, 25);
    let c0 = lanes25(w, 50);
    let a1 = lanes25(w, 75);
    let b1 = lanes25(w, 100);
    let mut c1 = [0u64; 25];
    let mut i: usize = 0;
    while i < 25 {
        c1[i] = ((a0[i] ^ a1[i]) & (b0[i] ^ b1[i])) ^ c0[i];
        i += 1;
    }
    let o: usize = 125;
    let k0a = tags1600(w, o);
    let k0b = tags1600(w, o + 1600);
    let k0c = tags1600(w, o + 3200);
    let k1a = tags1600(w, o + 4800);
    let k1b = tags1600(w, o + 6400);
    let k1c = tags1600(w, o + 8000);
    let p0 = Triples {
        a: KState {
            bits: a0,
            mac: macs(&a0, &k1a, delta1),
            key: k0a,
        },
        b: KState {
            bits: b0,
            mac: macs(&b0, &k1b, delta1),
            key: k0b,
        },
        c: KState {
            bits: c0,
            mac: macs(&c0, &k1c, delta1),
            key: k0c,
        },
    };
    let p1 = Triples {
        a: KState {
            bits: a1,
            mac: macs(&a1, &k0a, delta0),
            key: k1a,
        },
        b: KState {
            bits: b1,
            mac: macs(&b1, &k0b, delta0),
            key: k1b,
        },
        c: KState {
            bits: c1,
            mac: macs(&c1, &k0c, delta0),
            key: k1c,
        },
    };
    (p0, p1)
}

pub fn input_from_words(
    owner: u8,
    delta0: u64,
    delta1: u64,
    x: &[u64],
    w: &[u64],
) -> (Lanes, Lanes) {
    let n = x.len();
    let mut s0 = lanes_zero(n);
    let mut s1 = lanes_zero(n);
    let mut l: usize = 0;
    while l < n {
        let mut z: usize = 0;
        while z < 64 {
            let j = 64 * l + z;
            let k = w[j];
            if owner == 0 {
                s1.key[j] = k;
                s0.mac[j] = k ^ sel(bit(x[l], z), delta1);
                s0.key[j] = w[64 * n + j];
                s1.mac[j] = w[64 * n + j];
            } else {
                s0.key[j] = k;
                s1.mac[j] = k ^ sel(bit(x[l], z), delta0);
                s1.key[j] = w[64 * n + j];
                s0.mac[j] = w[64 * n + j];
            }
            z += 1;
        }
        if owner == 0 {
            s0.bits[l] = x[l];
        } else {
            s1.bits[l] = x[l];
        }
        l += 1;
    }
    (s0, s1)
}

pub fn zero() -> KState {
    kstate_zero()
}
