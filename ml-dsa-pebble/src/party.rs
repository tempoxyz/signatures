//! Single Pebble signer: `Sign0`, `Sign1`, `Sign2`.

use crate::epoch::MonotonicEpochGuard;
use crate::fips204::{
    IPoly, Poly, challenge_hash, expand_a, mat_vec, sample_in_ball, vec_add, vec_high_bits,
    vec_ntt,
};
use crate::gauss::{Gauss, sample_ad};
use crate::hash::{H, h_ad, h_cmt, h_r1_echo, session_id};
use crate::keygen::KeyShare;
use crate::msg::{ECHO_BYTES, dec_cmts, dec_r2, enc_cmts, enc_r2, enc_t0, enc_vec, vec_bytes};
use crate::params::ApprovedParams;
use crate::poly::{
    add_i, flatten_i, mul_small, ntt_of, vec_to_mod, zeroize_ipoly_slice, zeroize_poly_slice,
};
use crate::rng::ZeroizingRng;
use crate::{Abort, Res, abort};
use ml_dsa_pebble_core::checks::ct_eq_32;
use ml_dsa_pebble_core::gauss::coef_q96;
use ml_dsa_pebble_core::reject::{accept, exponent_q64, stat};
use ml_dsa_pebble_core::rss::{recover, valid_act};
use rand::{RngCore, TryRngCore};
use std::sync::Arc;
use zeroize::{Zeroize, ZeroizeOnDrop};

#[derive(Clone, Debug)]
pub struct SignRequest {
    pub act: u32,
    pub mu: [u8; 64],
    pub attempt: [u8; 32],
    pub ad: Option<Vec<u8>>,
}

#[derive(Clone, Debug)]
pub struct SessionView {
    pub ctilde: Vec<u8>,
    pub w: Vec<Poly>,
    pub w_pr: Option<Vec<Poly>>,
}

#[derive(Clone)]
struct Pending {
    req: SignRequest,
    sid: [u8; 32],
    epoch: Option<u64>,
    y: Vec<Vec<IPoly>>,
    w: Vec<Vec<Poly>>,
    own: Vec<[u8; 64]>,
    cmts: Option<Vec<Vec<[u8; 64]>>>,
    r1_echo: Option<[u8; 32]>,
}

impl Zeroize for Pending {
    fn zeroize(&mut self) {
        for yk in self.y.iter_mut() {
            zeroize_ipoly_slice(yk);
        }
        self.y.clear();
        for wk in self.w.iter_mut() {
            zeroize_poly_slice(wk);
        }
        self.w.clear();
        self.sid.zeroize();
        if let Some(ref mut e) = self.r1_echo {
            e.zeroize();
        }
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for Pending {}

pub fn members(act: u32) -> Vec<usize> {
    (0..32).filter(|&i| (act >> i) & 1 == 1).collect()
}

pub struct Party {
    pub(crate) key: KeyShare,
    pub(crate) p: ApprovedParams,
    a_hat: Vec<Poly>,
    rng: ZeroizingRng,
    pending: Option<Pending>,
    guard: Option<Arc<MonotonicEpochGuard>>,
    owner: [u8; 32],
    reseed: bool,
}

impl Party {
    pub(crate) fn new(
        p: ApprovedParams,
        key: KeyShare,
        rng: ZeroizingRng,
        guard: Option<Arc<MonotonicEpochGuard>>,
        reseed: bool,
    ) -> Self {
        let a_hat = expand_a(&key.rho, p.k(), p.l());
        let owner = H::new(b"pebble/guard-owner/v1")
            .field(&key.pk)
            .u64(key.i as u64)
            .out();
        Self {
            key,
            p,
            a_hat,
            rng,
            pending: None,
            guard,
            owner,
            reseed,
        }
    }

    pub fn index(&self) -> usize {
        self.key.i
    }

    pub fn key(&self) -> &KeyShare {
        &self.key
    }

    #[cfg(feature = "test-utils")]
    pub fn key_mut_for_test(&mut self) -> &mut KeyShare {
        &mut self.key
    }

    /// Abandon an open attempt: burns its durable epoch if active and zeroizes secret nonces.
    pub fn abandon(&mut self) {
        if let Some(pend) = self.pending.take() {
            if let (Some(g), Some(ep)) = (&self.guard, pend.epoch) {
                let _ = g.consume_attempt(ep);
            }
            drop(pend);
        }
    }

    #[cfg(feature = "test-utils")]
    pub fn snapshot(&self) -> Option<Box<dyn std::any::Any>> {
        self.pending
            .clone()
            .map(|x| Box::new(x) as Box<dyn std::any::Any>)
    }

    #[cfg(feature = "test-utils")]
    pub fn restore(&mut self, s: Box<dyn std::any::Any>) {
        self.pending = Some(*s.downcast::<Pending>().unwrap());
    }

    fn check_owner(&self) -> Res<()> {
        let expected: [u8; 32] = H::new(b"pebble/guard-owner/v1")
            .field(&self.key.pk)
            .u64(self.key.i as u64)
            .out();
        if !ct_eq_32(&self.owner, &expected) {
            return abort(usize::MAX, "guard owner integrity check failed");
        }
        Ok(())
    }

    /// `Sign0`: advance O(1) `MonotonicEpochGuard` (1 fsync), sample `K` nonces, output commitments.
    pub fn sign0(&mut self, req: SignRequest) -> Res<Vec<u8>> {
        self.check_owner()?;
        let p = self.p;
        let i = self.key.i;
        if !valid_act(p.n() as u32, p.t() as u32, req.act) || (req.act >> i) & 1 == 0 {
            return abort(usize::MAX, "invalid signing set");
        }
        if req.ad.is_some() != p.is_ada() {
            return abort(usize::MAX, "associated data does not match the parameter set");
        }
        if self.pending.is_some() {
            return abort(usize::MAX, "an attempt is already open");
        }
        let (k, l) = (p.k(), p.l());
        let sid = session_id(&self.key.pk, &req.mu, req.act, &req.attempt, req.ad.as_deref());

        let epoch = if let Some(g) = &self.guard {
            let ep = g.begin_attempt().map_err(|_| Abort {
                by: usize::MAX,
                what: "monotonic epoch guard refused attempt",
            })?;
            let mut fresh = [0u8; 32];
            if self.reseed {
                rand::rngs::OsRng
                    .try_fill_bytes(&mut fresh)
                    .map_err(|_| Abort {
                        by: usize::MAX,
                        what: "OS randomness unavailable",
                    })?;
            }
            let anchor = g.identity();
            let ep_bytes = ep.to_le_bytes();
            self.rng.mix(
                b"sign0-epoch",
                &[&self.owner, &anchor, &ep_bytes, &sid, &fresh],
            );
            fresh.zeroize();
            Some(ep)
        } else {
            if self.reseed {
                let mut fresh = [0u8; 32];
                rand::rngs::OsRng
                    .try_fill_bytes(&mut fresh)
                    .map_err(|_| Abort {
                        by: usize::MAX,
                        what: "OS randomness unavailable",
                    })?;
                self.rng.mix(b"sign0-reseed", &[&self.owner, &sid, &fresh]);
                fresh.zeroize();
            }
            None
        };

        let g0 = Gauss::new(p.sigma0()).ok_or(Abort {
            by: usize::MAX,
            what: "invalid sigma0",
        })?;
        let g1 = Gauss::new(p.sigma1()).ok_or(Abort {
            by: usize::MAX,
            what: "invalid sigma1",
        })?;
        let mut y = Vec::with_capacity(p.k_sessions());
        let mut w = Vec::with_capacity(p.k_sessions());
        let mut own = Vec::with_capacity(p.k_sessions());
        for kappa in 0..p.k_sessions() {
            let mut yk = g0.vec(&mut self.rng, l);
            yk.extend(g1.vec(&mut self.rng, k));
            let ym = vec_to_mod(&yk);
            let wk = vec_add(&mat_vec(&self.a_hat, &ym[..l], k, l), &ym[l..]);
            own.push(h_cmt(&self.key.pk, &sid, i, kappa, &enc_vec(&wk)));
            y.push(yk);
            w.push(wk);
        }
        let out = enc_cmts(&own);
        self.pending = Some(Pending {
            req,
            sid,
            epoch,
            y,
            w,
            own,
            cmts: None,
            r1_echo: None,
        });
        Ok(out)
    }

    /// `Sign1`: validate all Round-1 commitments, compute the Round-1 transcript echo digest over
    /// `(sid, req, all r1 commitments)`, and reveal `(r1_echo, w_i)`.
    pub fn sign1(&mut self, r1: &[Vec<u8>]) -> Res<Vec<u8>> {
        let p = self.p;
        let i = self.key.i;
        let pend = match self.pending.as_mut() {
            Some(x) if x.cmts.is_none() => x,
            _ => return abort(usize::MAX, "Sign1 without a fresh Sign0"),
        };
        let mem = members(pend.req.act);
        if r1.len() != mem.len() {
            self.abandon();
            return abort(usize::MAX, "wrong number of round-1 messages");
        }
        let mut cmts = Vec::with_capacity(mem.len());
        for (pos, &j) in mem.iter().enumerate() {
            match dec_cmts(&r1[pos], p.k_sessions()) {
                Some(c) if j != i || c == pend.own => cmts.push(c),
                _ => {
                    self.abandon();
                    return abort(j, "malformed round-1 message");
                }
            }
        }
        let echo = h_r1_echo(
            &pend.sid,
            pend.req.act,
            &pend.req.mu,
            &pend.req.attempt,
            pend.req.ad.as_deref(),
            &cmts,
        );
        pend.cmts = Some(cmts);
        pend.r1_echo = Some(echo);
        Ok(enc_r2(&echo, &pend.w))
    }

    /// `Sign2`: verify the Round-1 transcript echo + commitment openings, consume monotonic epoch (2nd fsync),
    /// and release accepted `z^(0)` shares while zeroizing all secret intermediates.
    pub fn sign2(&mut self, r2: &[Vec<u8>]) -> Res<(Vec<u8>, Vec<SessionView>)> {
        let p = self.p;
        let core = p.core();
        let (k, l, kk) = (p.k(), p.l(), p.k_sessions());
        let i = self.key.i;

        // Move Pending out immediately: single-use + automatically zeroized on drop.
        let pend = match self.pending.take() {
            Some(x) if x.cmts.is_some() && x.r1_echo.is_some() => x,
            other => {
                if let Some(p0) = other {
                    if let (Some(g), Some(ep)) = (&self.guard, p0.epoch) {
                        let _ = g.consume_attempt(ep);
                    }
                }
                return abort(usize::MAX, "Sign2 without Sign1");
            }
        };

        // Helper closure to burn the epoch if we abort before reaching consumption.
        let burn_epoch = |guard: &Option<Arc<MonotonicEpochGuard>>, ep: Option<u64>| {
            if let (Some(g), Some(e)) = (guard, ep) {
                let _ = g.consume_attempt(e);
            }
        };

        let cmts = pend.cmts.as_ref().unwrap();
        let expected_echo = pend.r1_echo.unwrap();
        let mem = members(pend.req.act);
        if r2.len() != mem.len() {
            burn_epoch(&self.guard, pend.epoch);
            return abort(usize::MAX, "wrong number of round-2 messages");
        }
        let one = vec_bytes(k);
        let mut w_sum: Vec<Vec<Poly>> = pend.w.clone();

        for (pos, &j) in mem.iter().enumerate() {
            let (peer_echo, wj) = match dec_r2(&r2[pos], kk, k) {
                Some(x) => x,
                None => {
                    burn_epoch(&self.guard, pend.epoch);
                    return abort(j, "malformed round-2 message");
                }
            };
            // Verify Round-1 transcript echo digest matches across ALL active signers.
            if !ct_eq_32(&peer_echo, &expected_echo) {
                burn_epoch(&self.guard, pend.epoch);
                return abort(j, "round-1 transcript echo mismatch");
            }
            if j == i {
                if r2[pos] != enc_r2(&expected_echo, &pend.w) {
                    burn_epoch(&self.guard, pend.epoch);
                    return abort(usize::MAX, "own round-2 message altered");
                }
                continue;
            }
            for kappa in 0..kk {
                let start = ECHO_BYTES + kappa * one;
                let bytes = &r2[pos][start..start + one];
                if h_cmt(&self.key.pk, &pend.sid, j, kappa, bytes) != cmts[pos][kappa] {
                    burn_epoch(&self.guard, pend.epoch);
                    return abort(j, "w does not open its commitment");
                }
                w_sum[kappa] = vec_add(&w_sum[kappa], &wj[kappa]);
            }
        }

        // Challenges & ADA tweaks.
        let alpha = 2 * p.gamma2();
        let t0b = enc_t0(&self.key.t0);
        let designated = mem[0];
        let mut views = Vec::with_capacity(kk);
        let mut tweaks: Vec<Option<Vec<IPoly>>> = Vec::with_capacity(kk);
        for kappa in 0..kk {
            let (w, w_pr, tw) = match (&pend.req.ad, p.sigma_ad()) {
                (Some(ad), Some(sad)) => {
                    let w_pr = w_sum[kappa].clone();
                    let coins = h_ad(&enc_vec(&w_pr), &t0b, ad, &self.key.pk);
                    let yp = match sample_ad(sad, &coins, l) {
                        Some(v) => v,
                        None => {
                            burn_epoch(&self.guard, pend.epoch);
                            return abort(usize::MAX, "invalid sigma_ad");
                        }
                    };
                    let w = vec_add(&w_pr, &mat_vec(&self.a_hat, &vec_to_mod(&yp), k, l));
                    (w, Some(w_pr), Some(yp))
                }
                _ => (w_sum[kappa].clone(), None, None),
            };
            let ctilde = challenge_hash(&core, &pend.req.mu, &vec_high_bits(&w, alpha));
            views.push(SessionView { ctilde, w, w_pr });
            tweaks.push(tw);
        }

        // Consume the monotonic epoch BEFORE releasing any secret-dependent output (2nd fsync).
        self.check_owner()?;
        if let Some(g) = &self.guard {
            let ep = pend.epoch.ok_or(Abort {
                by: usize::MAX,
                what: "missing monotonic epoch",
            })?;
            if g.consume_attempt(ep).is_err() {
                return abort(usize::MAX, "monotonic epoch consumption refused (possible rollback)");
            }
        }

        // s_i = RSSRecover(act)_i.
        let mut s_i = vec![[0i32; 256]; l + k];
        for m in recover(p.n() as u32, p.t() as u32, pend.req.act, i as u32) {
            let sh = &self
                .key
                .shares
                .iter()
                .find(|(mm, _)| *mm == m)
                .expect("share for assigned subset")
                .1;
            s_i = add_i(&s_i, sh);
        }
        let mut s_hat = vec_ntt(&vec_to_mod(&s_i));
        let coef0 = coef_q96(p.sigma0());
        let coef1 = coef_q96(p.sigma1());
        let ln_m = p.ln_m_q64();

        let mut out: Vec<Option<Vec<Poly>>> = Vec::with_capacity(kk);
        for kappa in 0..kk {
            let c_hat = ntt_of(&sample_in_ball(&views[kappa].ctilde, p.tau()));
            let mut v = mul_small(&c_hat, &s_hat);
            let mut z = add_i(&pend.y[kappa], &v);
            let mut z0_flat = flatten_i(&z[..l]);
            let mut v0_flat = flatten_i(&v[..l]);
            let mut z1_flat = flatten_i(&z[l..]);
            let mut v1_flat = flatten_i(&v[l..]);

            // Extracted reject::stat returns Option<i64> and rejects mismatched lengths.
            let x0 = stat(&z0_flat, &v0_flat).ok_or(Abort {
                by: usize::MAX,
                what: "reject::stat l-part length mismatch",
            })?;
            let x1 = stat(&z1_flat, &v1_flat).ok_or(Abort {
                by: usize::MAX,
                what: "reject::stat k-part length mismatch",
            })?;
            z0_flat.zeroize();
            v0_flat.zeroize();
            z1_flat.zeroize();
            v1_flat.zeroize();

            let a = exponent_q64(coef0, x0, coef1, x1, ln_m);
            let ok = accept(a, self.rng.next_u64());
            out.push(if ok {
                let mut z0 = z[..l].to_vec();
                if let (Some(yp), true) = (&tweaks[kappa], designated == i) {
                    z0 = add_i(&z0, yp);
                }
                let encoded = vec_to_mod(&z0);
                zeroize_ipoly_slice(&mut z0);
                Some(encoded)
            } else {
                None
            });
            zeroize_ipoly_slice(&mut v);
            zeroize_ipoly_slice(&mut z);
        }
        zeroize_ipoly_slice(&mut s_i);
        zeroize_poly_slice(&mut s_hat);
        drop(pend);

        Ok((crate::msg::enc_z(&out), views))
    }
}
