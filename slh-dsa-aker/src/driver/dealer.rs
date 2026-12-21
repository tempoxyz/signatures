//! Per-session preprocessing functionality F_prep with strict per-party MAC-key isolation
//! and zeroization on drop.
//!
//! `Dealer` keeps both parties' MAC keys (`delta`) and master `seed` strictly private.
//! Each party receives only its own opaque `PartyDealer` view (via `Dealer::split` or
//! `Dealer::party_view`), exposing only its own `delta_i` and party-scoped share generation.
use crate::driver::net::Abort;
use crate::driver::prg::Prg;
use shake::digest::{ExtendableOutput, Update};
use shake::Shake256;
use slh_dsa_aker_core::mpc_keccak::{KState, Triples};
use slh_dsa_aker_core::prep::{input_from_words, triples_from_words, TRIPLE_WORDS};
use slh_dsa_aker_core::share::Lanes;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use zeroize::{Zeroize, Zeroizing};

type PendingSlot = Mutex<HashMap<([u8; 32], u8, u64), Triples>>;

struct DealerCore {
    delta: Zeroizing<[u64; 2]>,
    seed: Zeroizing<[u8; 32]>,
    pending: Vec<PendingSlot>,
}

impl Drop for DealerCore {
    fn drop(&mut self) {
        for slot in &self.pending {
            if let Ok(mut map) = slot.lock() {
                for (_, mut t) in map.drain() {
                    zeroize_triples(&mut t);
                }
            }
        }
    }
}

/// Trusted two-party preprocessing dealer.
///
/// Both `delta` keys and the master `seed` are strictly private; parties never hold `Dealer`
/// directly and instead receive an isolated `PartyDealer` via `Dealer::split`.
pub struct Dealer {
    core: Arc<DealerCore>,
}

/// Opaque per-party preprocessing view scoped strictly to a single party ID (`0` or `1`).
///
/// Holds only that party's own MAC key `delta_i` and generates only shares belonging to
/// `self.party_id` — a party can never access `delta[1 - id]` or its peer's triples.
pub struct PartyDealer {
    party_id: u8,
    delta: Zeroizing<u64>,
    core: Arc<DealerCore>,
}

pub(crate) fn zeroize_kstate(s: &mut KState) {
    s.bits.zeroize();
    s.mac.zeroize();
    s.key.zeroize();
}

pub(crate) fn zeroize_triples(t: &mut Triples) {
    zeroize_kstate(&mut t.a);
    zeroize_kstate(&mut t.b);
    zeroize_kstate(&mut t.c);
}

/// One session's preprocessing streams (opaque outside `dealer.rs`, zeroized on drop).
pub struct PrepSession {
    sid: Zeroizing<[u8; 32]>,
    triples: Prg,
    bits: Prg,
}

impl PrepSession {
    pub(crate) fn sid(&self) -> &[u8; 32] {
        &self.sid
    }
}

fn derive(seed: &[u8; 32], sid: &[u8; 32], tag: &[u8]) -> Zeroizing<[u8; 32]> {
    let mut hasher = Shake256::default();
    hasher.update(b"Aker/F_prep/v2");
    hasher.update(seed);
    hasher.update(sid);
    hasher.update(tag);
    let mut out = Zeroizing::new([0u8; 32]);
    hasher.finalize_xof_into(&mut *out);
    out
}

/// Session ID derived from both parties' 128-bit nonces (P0's first) using SHAKE256.
pub fn session_id(n0: &[u64], n1: &[u64]) -> [u8; 32] {
    let mut hasher = Shake256::default();
    hasher.update(b"Aker/sid/v2");
    for w in n0.iter().chain(n1) {
        hasher.update(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    hasher.finalize_xof_into(&mut out);
    out
}

impl DealerCore {
    fn session(&self, sid: [u8; 32]) -> PrepSession {
        let tk = derive(&self.seed, &sid, b"triples");
        let bk = derive(&self.seed, &sid, b"bits");
        PrepSession {
            sid: Zeroizing::new(sid),
            triples: Prg::new(&tk, 1),
            bits: Prg::new(&bk, 2),
        }
    }

    fn end_session(&self, sid: &[u8; 32]) {
        for slot in &self.pending {
            if let Ok(mut map) = slot.lock() {
                map.retain(|k, t| {
                    if &k.0 == sid {
                        zeroize_triples(t);
                        false
                    } else {
                        true
                    }
                });
            }
        }
    }

    fn triples(&self, s: &PrepSession, party: u8, idx: u64) -> Triples {
        let slot = &self.pending[(idx % 256) as usize];
        if let Some(t) = slot.lock().unwrap().remove(&(*s.sid, party, idx)) {
            return t;
        }
        let mut w = Zeroizing::new(vec![0u64; TRIPLE_WORDS]);
        s.triples.fill_at(idx, &mut w);
        let (t0, t1) = triples_from_words(self.delta[0], self.delta[1], &w);
        let (mine, mut theirs) = if party == 0 { (t0, t1) } else { (t1, t0) };
        let mut g = slot.lock().unwrap();
        if let Some(mut dup) = g.remove(&(*s.sid, party, idx)) {
            zeroize_triples(&mut dup);
            zeroize_triples(&mut theirs);
        } else if let Some(mut old) = g.insert((*s.sid, 1 - party, idx), theirs) {
            zeroize_triples(&mut old);
        }
        mine
    }

    fn rand_auth(
        &self,
        s: &PrepSession,
        party: u8,
        owner: u8,
        idx: u64,
        lanes: usize,
    ) -> (Lanes, Zeroizing<Vec<u64>>) {
        let per = 64 * 64 * 2 + 64;
        assert!(lanes <= 64);
        let mut w = Zeroizing::new(vec![0u64; per]);
        s.bits.fill_at(2 * idx + owner as u64, &mut w);
        let r = Zeroizing::new(w[..lanes].to_vec());
        let (s0, s1) = input_from_words(owner, self.delta[0], self.delta[1], &r, &w[64..]);
        let v = Zeroizing::new(if party == owner { r.to_vec() } else { vec![] });
        if party == 0 {
            (s0, v)
        } else {
            (s1, v)
        }
    }
}

impl Dealer {
    fn new(seed: &[u8; 32], delta0: u64, delta1: u64) -> Dealer {
        Dealer {
            core: Arc::new(DealerCore {
                delta: Zeroizing::new([delta0, delta1]),
                seed: Zeroizing::new(*seed),
                pending: (0..256).map(|_| Mutex::new(HashMap::new())).collect(),
            }),
        }
    }

    /// Fresh preprocessing dealer seeded from 256 bits of OS entropy with nonzero GF(2^64) keys.
    pub fn fresh() -> Dealer {
        let mut g = Prg::from_os(0);
        let s = Zeroizing::new(g.seed32());
        let mut nonzero = || loop {
            let d = g.next();
            if d != 0 {
                break d;
            }
        };
        let (mut d0, mut d1) = (nonzero(), nonzero());
        let dealer = Dealer::new(&s, d0, d1);
        d0.zeroize();
        d1.zeroize();
        dealer
    }

    /// Consume the dealer and split it into isolated per-party views `(party0, party1)`.
    pub fn split(self) -> (PartyDealer, PartyDealer) {
        let p0 = PartyDealer {
            party_id: 0,
            delta: Zeroizing::new(self.core.delta[0]),
            core: Arc::clone(&self.core),
        };
        let p1 = PartyDealer {
            party_id: 1,
            delta: Zeroizing::new(self.core.delta[1]),
            core: self.core,
        };
        (p0, p1)
    }

    /// Create an isolated preprocessing view scoped strictly to `id` (`0` or `1`).
    pub fn party_view(&self, id: u8) -> Result<PartyDealer, Abort> {
        if id > 1 {
            return Err(Abort("invalid party id for dealer view"));
        }
        Ok(PartyDealer {
            party_id: id,
            delta: Zeroizing::new(self.core.delta[id as usize]),
            core: Arc::clone(&self.core),
        })
    }
}

impl PartyDealer {
    /// Party identifier (`0` or `1`) this view is permanently bound to.
    pub fn party_id(&self) -> u8 {
        self.party_id
    }

    /// This party's own GF(2^64) MAC key `delta_i`.
    pub fn delta(&self) -> u64 {
        *self.delta
    }

    pub(crate) fn session(&self, sid: [u8; 32]) -> PrepSession {
        self.core.session(sid)
    }

    pub(crate) fn end_session(&self, sid: &[u8; 32]) {
        self.core.end_session(sid)
    }

    pub(crate) fn triples(&self, s: &PrepSession, idx: u64) -> Triples {
        self.core.triples(s, self.party_id, idx)
    }

    pub(crate) fn rand_auth(
        &self,
        s: &PrepSession,
        owner: u8,
        idx: u64,
        lanes: usize,
    ) -> (Lanes, Zeroizing<Vec<u64>>) {
        self.core.rand_auth(s, self.party_id, owner, idx, lanes)
    }
}
