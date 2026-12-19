//! Strongly typed protocol messages and canonical exact-length wire encodings
//! driving `ml_dsa_pebble_core::wire`.

use crate::fips204::{Poly, bit_pack_centered, bit_unpack_centered};
use crate::poly::{flatten_u, unflatten_u};
use ml_dsa_pebble_core::wire::{pack23, packed_len, unpack23};

pub const CMT_BYTES: usize = 64;
pub const ECHO_BYTES: usize = 32;

/// Round-1 commitment broadcast by a signer (`K` 64-byte commitments `h_{i, kappa}`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Round1Commitment {
    pub commitments: Vec<[u8; CMT_BYTES]>,
}

impl Round1Commitment {
    pub fn to_bytes(&self) -> Vec<u8> {
        enc_cmts(&self.commitments)
    }

    pub fn from_bytes(bytes: &[u8], k_sessions: usize) -> Option<Self> {
        Some(Self {
            commitments: dec_cmts(bytes, k_sessions)?,
        })
    }
}

/// Round-2 commitment opening broadcast by a signer:
/// the 32-byte Round-1 transcript echo digest and `K` revealed vectors `w_{i, kappa}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Round2Opening {
    pub r1_echo: [u8; ECHO_BYTES],
    pub w: Vec<Vec<Poly>>,
}

impl Round2Opening {
    pub fn to_bytes(&self) -> Vec<u8> {
        enc_r2(&self.r1_echo, &self.w)
    }

    pub fn from_bytes(bytes: &[u8], k_sessions: usize, k: usize) -> Option<Self> {
        let (r1_echo, w) = dec_r2(bytes, k_sessions, k)?;
        Some(Self { r1_echo, w })
    }
}

/// Round-3 partial signature broadcast by a signer:
/// `K` optional accepted `z_i^(0)` share vectors (one per parallel session).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialSignature {
    pub shares: Vec<Option<Vec<Poly>>>,
}

impl PartialSignature {
    pub fn to_bytes(&self) -> Vec<u8> {
        enc_z(&self.shares)
    }

    pub fn from_bytes(bytes: &[u8], k_sessions: usize, l: usize) -> Option<Self> {
        Some(Self {
            shares: dec_z(bytes, k_sessions, l)?,
        })
    }
}

/// Completed threshold ML-DSA signature package (FIPS 204 signature + optional Pebble-ADA proof).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignaturePackage {
    pub signature: Vec<u8>,
    pub ad_proof: Option<Vec<u8>>,
}

impl SignaturePackage {
    pub fn signature(&self) -> &[u8] {
        &self.signature
    }

    pub fn ad_proof(&self) -> Option<&[u8]> {
        self.ad_proof.as_deref()
    }
}

/// Round 1: `K` commitments.
pub fn enc_cmts(c: &[[u8; 64]]) -> Vec<u8> {
    c.iter().flat_map(|x| x.iter().copied()).collect()
}

pub fn dec_cmts(b: &[u8], k: usize) -> Option<Vec<[u8; 64]>> {
    if b.len() != k.checked_mul(CMT_BYTES)? {
        return None;
    }
    Some(b.chunks(CMT_BYTES).map(|c| c.try_into().unwrap()).collect())
}

pub fn vec_bytes(polys: usize) -> usize {
    packed_len(polys * 256)
}

pub fn enc_vec(v: &[Poly]) -> Vec<u8> {
    pack23(&flatten_u(v))
}

pub fn dec_vec(b: &[u8], polys: usize) -> Option<Vec<Poly>> {
    Some(unflatten_u(&unpack23(b, polys * 256)?))
}

/// Round 2: 32-byte Round-1 transcript echo digest followed by `K` vectors `w_{i,kappa}`.
pub fn enc_r2(r1_echo: &[u8; 32], w: &[Vec<Poly>]) -> Vec<u8> {
    let mut out =
        Vec::with_capacity(ECHO_BYTES + w.len() * vec_bytes(w.first().map_or(0, Vec::len)));
    out.extend_from_slice(r1_echo);
    for x in w {
        out.extend(enc_vec(x));
    }
    out
}

pub fn dec_r2(b: &[u8], count: usize, polys: usize) -> Option<([u8; 32], Vec<Vec<Poly>>)> {
    let one = vec_bytes(polys);
    let expected = ECHO_BYTES.checked_add(count.checked_mul(one)?)?;
    if b.len() != expected {
        return None;
    }
    let echo: [u8; 32] = b[..ECHO_BYTES].try_into().ok()?;
    let w: Option<Vec<Vec<Poly>>> = b[ECHO_BYTES..]
        .chunks(one)
        .map(|c| dec_vec(c, polys))
        .collect();
    Some((echo, w?))
}

/// Round 3: bitmap of accepted sessions (zero padding bits) followed by accepted `z^(0)` vectors.
pub fn enc_z(z: &[Option<Vec<Poly>>]) -> Vec<u8> {
    let mut out = vec![0u8; z.len().div_ceil(8)];
    for (j, x) in z.iter().enumerate() {
        if x.is_some() {
            out[j / 8] |= 1 << (j % 8);
        }
    }
    for x in z.iter().flatten() {
        out.extend(enc_vec(x));
    }
    out
}

pub fn dec_z(b: &[u8], count: usize, l: usize) -> Option<Vec<Option<Vec<Poly>>>> {
    let bm = count.div_ceil(8);
    if b.len() < bm {
        return None;
    }
    if !count.is_multiple_of(8) && (b[bm - 1] >> (count % 8)) != 0 {
        return None;
    }
    let ones = (0..count)
        .filter(|&j| (b[j / 8] >> (j % 8)) & 1 == 1)
        .count();
    let one = vec_bytes(l);
    if b.len() != bm.checked_add(ones.checked_mul(one)?)? {
        return None;
    }
    let mut off = bm;
    let mut out = Vec::with_capacity(count);
    for j in 0..count {
        if (b[j / 8] >> (j % 8)) & 1 == 1 {
            out.push(Some(dec_vec(&b[off..off + one], l)?));
            off += one;
        } else {
            out.push(None);
        }
    }
    Some(out)
}

pub fn t0_bytes(k: usize) -> usize {
    416 * k
}

pub fn enc_t0(t0: &[Poly]) -> Vec<u8> {
    let mut out = vec![0u8; t0_bytes(t0.len())];
    for (i, p) in t0.iter().enumerate() {
        bit_pack_centered(p, 4096, 13, &mut out[416 * i..416 * (i + 1)]);
    }
    out
}

pub fn dec_t0(b: &[u8], k: usize) -> Option<Vec<Poly>> {
    if b.len() != t0_bytes(k) {
        return None;
    }
    Some(
        (0..k)
            .map(|i| bit_unpack_centered(&b[416 * i..416 * (i + 1)], 4096, 13))
            .collect(),
    )
}

pub fn proof_bytes(k: usize) -> usize {
    vec_bytes(k) + t0_bytes(k)
}

pub fn enc_proof(w_pr: &[Poly], t0: &[Poly]) -> Vec<u8> {
    let mut v = enc_vec(w_pr);
    v.extend(enc_t0(t0));
    v
}

pub fn dec_proof(b: &[u8], k: usize) -> Option<(Vec<Poly>, Vec<Poly>)> {
    if b.len() != proof_bytes(k) {
        return None;
    }
    let (a, c) = b.split_at(vec_bytes(k));
    Some((dec_vec(a, k)?, dec_t0(c, k)?))
}
