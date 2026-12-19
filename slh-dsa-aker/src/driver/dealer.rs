//! Per-session preprocessing functionality F_prep with zeroization on drop.
use crate::driver::prg::Prg;
use slh_dsa_aker_core::mpc_keccak::Triples;
use slh_dsa_aker_core::prep::{input_from_words, triples_from_words, TRIPLE_WORDS};
use slh_dsa_aker_core::shake::Sponge;
use slh_dsa_aker_core::share::Lanes;
use std::collections::HashMap;
use std::sync::Mutex;
use zeroize::Zeroize;

pub struct Dealer {
    pub delta: [u64; 2],
    seed: [u8; 32],
    pending: Vec<Mutex<HashMap<([u8; 32], u8, u64), Triples>>>,
}

impl Drop for Dealer {
    fn drop(&mut self) {
        self.seed.zeroize();
        self.delta.zeroize();
        for slot in &self.pending {
            if let Ok(mut map) = slot.lock() {
                for (_, mut t) in map.drain() {
                    zeroize_triples(&mut t);
                }
            }
        }
    }
}

pub(crate) fn zeroize_triples(t: &mut Triples) {
    t.a.bits.zeroize();
    t.a.mac.zeroize();
    t.a.key.zeroize();
    t.b.bits.zeroize();
    t.b.mac.zeroize();
    t.b.key.zeroize();
    t.c.bits.zeroize();
    t.c.mac.zeroize();
    t.c.key.zeroize();
}

/// One session's preprocessing streams (zeroized on drop).
pub struct PrepSession {
    pub sid: [u8; 32],
    triples: Prg,
    bits: Prg,
}

impl Drop for PrepSession {
    fn drop(&mut self) {
        self.sid.zeroize();
    }
}

fn derive(seed: &[u8; 32], sid: &[u8; 32], tag: &[u8]) -> [u8; 32] {
    let mut s = Sponge::new();
    s.absorb(b"Aker/F_prep/v2");
    s.absorb(seed);
    s.absorb(sid);
    s.absorb(tag);
    let mut out = [0u8; 32];
    s.finish(&mut out);
    out
}

/// Session ID derived from both parties' 128-bit nonces (P0's first).
pub fn session_id(n0: &[u64], n1: &[u64]) -> [u8; 32] {
    let mut s = Sponge::new();
    s.absorb(b"Aker/sid/v2");
    for w in n0.iter().chain(n1) {
        s.absorb(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    s.finish(&mut out);
    out
}

impl Dealer {
    fn new(seed: &[u8; 32], delta0: u64, delta1: u64) -> Dealer {
        Dealer {
            delta: [delta0, delta1],
            seed: *seed,
            pending: (0..256).map(|_| Mutex::new(HashMap::new())).collect(),
        }
    }

    /// Fresh preprocessing dealer seeded from 256 bits of OS entropy with nonzero GF(2^64) keys.
    pub fn fresh() -> Dealer {
        let mut g = Prg::from_os(0);
        let mut s = g.seed32();
        let mut nonzero = || loop {
            let d = g.next();
            if d != 0 {
                break d;
            }
        };
        let (d0, d1) = (nonzero(), nonzero());
        let d = Dealer::new(&s, d0, d1);
        s.zeroize();
        d
    }

    pub(crate) fn session(&self, sid: [u8; 32]) -> PrepSession {
        let mut tk = derive(&self.seed, &sid, b"triples");
        let mut bk = derive(&self.seed, &sid, b"bits");
        let ps = PrepSession {
            sid,
            triples: Prg::new(&tk, 1),
            bits: Prg::new(&bk, 2),
        };
        tk.zeroize();
        bk.zeroize();
        ps
    }

    pub(crate) fn end_session(&self, sid: &[u8; 32]) {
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

    pub(crate) fn triples(&self, s: &PrepSession, party: u8, idx: u64) -> Triples {
        let slot = &self.pending[(idx % 256) as usize];
        if let Some(t) = slot.lock().unwrap().remove(&(s.sid, party, idx)) {
            return t;
        }
        let mut w = vec![0u64; TRIPLE_WORDS];
        s.triples.fill_at(idx, &mut w);
        let (t0, t1) = triples_from_words(self.delta[0], self.delta[1], &w);
        let (mine, theirs) = if party == 0 { (t0, t1) } else { (t1, t0) };
        let mut g = slot.lock().unwrap();
        if g.remove(&(s.sid, party, idx)).is_none() {
            g.insert((s.sid, 1 - party, idx), theirs);
        }
        mine
    }

    pub(crate) fn rand_auth(
        &self,
        s: &PrepSession,
        party: u8,
        owner: u8,
        idx: u64,
        lanes: usize,
    ) -> (Lanes, Vec<u64>) {
        let per = 64 * 64 * 2 + 64;
        assert!(lanes <= 64);
        let mut w = vec![0u64; per];
        s.bits.fill_at(2 * idx + owner as u64, &mut w);
        let r: Vec<u64> = w[..lanes].to_vec();
        let (s0, s1) = input_from_words(owner, self.delta[0], self.delta[1], &r, &w[64..]);
        w.zeroize();
        let v = if party == owner { r } else { vec![] };
        if party == 0 { (s0, v) } else { (s1, v) }
    }
}
