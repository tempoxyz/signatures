//! Domain-separated SHAKE256 hashing with full transcript & DKG binding.

use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

pub struct H(Shake256);

impl H {
    pub fn new(domain: &[u8]) -> Self {
        let mut s = Shake256::default();
        s.update(&(domain.len() as u64).to_le_bytes());
        s.update(domain);
        Self(s)
    }

    pub fn field(mut self, x: &[u8]) -> Self {
        self.0.update(&(x.len() as u64).to_le_bytes());
        self.0.update(x);
        self
    }

    pub fn u64(self, x: u64) -> Self {
        self.field(&x.to_le_bytes())
    }

    pub fn out<const L: usize>(self) -> [u8; L] {
        let mut o = [0u8; L];
        self.0.finalize_xof().read(&mut o);
        o
    }
}

/// Signing session id: binds commitments to `(pk, mu, act, attempt, ad)`.
pub fn session_id(
    pk: &[u8],
    mu: &[u8],
    act: u32,
    attempt: &[u8; 32],
    ada: Option<&[u8]>,
) -> [u8; 32] {
    let h = H::new(b"pebble/sid/v2")
        .field(pk)
        .field(mu)
        .u64(act as u64)
        .field(attempt);
    match ada {
        None => h.u64(0).out(),
        Some(ad) => h.u64(1).field(ad).out(),
    }
}

/// Round-1 commitment `H_cmt(pk, sid, i, kappa, w_bytes)` (64 bytes).
pub fn h_cmt(pk: &[u8], sid: &[u8; 32], i: usize, kappa: usize, w_bytes: &[u8]) -> [u8; 64] {
    H::new(b"pebble/cmt/v2")
        .field(pk)
        .field(sid)
        .u64(i as u64)
        .u64(kappa as u64)
        .field(w_bytes)
        .out()
}

/// Round-1 transcript echo digest over `(sid, req, all r1 commitments)`.
pub fn h_r1_echo(
    sid: &[u8; 32],
    act: u32,
    mu: &[u8; 64],
    attempt: &[u8; 32],
    ada: Option<&[u8]>,
    cmts: &[Vec<[u8; 64]>],
) -> [u8; 32] {
    let mut h = H::new(b"pebble/r1-echo/v1")
        .field(sid)
        .u64(act as u64)
        .field(mu)
        .field(attempt);
    h = match ada {
        None => h.u64(0),
        Some(ad) => h.u64(1).field(ad),
    };
    h = h.u64(cmts.len() as u64);
    for party_cmts in cmts {
        h = h.u64(party_cmts.len() as u64);
        for c in party_cmts {
            h = h.field(c);
        }
    }
    h.out()
}

/// Pebble-ADA associated-data hash `H_ad(w_pr, t0, ad, pk)`.
pub fn h_ad(w_pr_bytes: &[u8], t0_bytes: &[u8], ad: &[u8], pk: &[u8]) -> [u8; 64] {
    H::new(b"pebble/ad/v1")
        .field(w_pr_bytes)
        .field(t0_bytes)
        .field(ad)
        .field(pk)
        .out()
}

/// Domain-bound DKG commitment over
/// `(domain, dkg_sid, level, N, T, participants, rho, subset_mask, sender, payload)`.
#[allow(clippy::too_many_arguments)]
pub fn h_dkg_bound(
    domain: &[u8],
    dkg_sid: &[u8; 32],
    level: u32,
    n: u32,
    t: u32,
    participants: u32,
    rho: &[u8; 32],
    subset_mask: u32,
    sender: usize,
    payload: &[u8],
) -> [u8; 32] {
    H::new(b"pebble/dkg-commit/v2")
        .field(domain)
        .field(dkg_sid)
        .u64(level as u64)
        .u64(n as u64)
        .u64(t as u64)
        .u64(participants as u64)
        .field(rho)
        .u64(subset_mask as u64)
        .u64(sender as u64)
        .field(payload)
        .out()
}
