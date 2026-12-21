//! Single Pebble signer with linear, consuming typestate round transitions.
//!
//! Signing progresses strictly along the compile-time enforced linear chain:
//! `Party::start_signing(req)` -> `(Round1State, Round1Commitment)`
//! `Round1State::open_round2(self, r1)` -> `(Round2State, Round2Opening)`
//! `Round2State::sign_round3(self, party, r2)` -> `(PartialSignature, Vec<SessionView>)`
//!
//! Because `SigningSession` (aliased as `Round1State` / `Round2State`) is neither `Clone`
//! nor `Copy` and every transition consumes `self` by value, reusing a secret Gaussian
//! nonce or skipping a round is a **compile-time error**. Dropping an unfinished session
//! automatically zeroizes all secret nonces and burns its `EpochLease`.

use crate::epoch::MonotonicEpochGuard;
use crate::fips204::{
    IPoly, Poly, challenge_hash, expand_a, mat_vec, sample_in_ball, vec_add, vec_high_bits, vec_ntt,
};
use crate::gauss::{Gauss, sample_ad};
use crate::hash::{H, h_ad, h_cmt, h_r1_echo, session_id};
use crate::keygen::KeyShare;
use crate::msg::{PartialSignature, Round1Commitment, Round2Opening, enc_t0, enc_vec};
use crate::params::ApprovedParams;
use crate::poly::{
    add_i, add_i_assign, flatten_i, mul_small, ntt_of, vec_to_mod, zeroize_ipoly_slice,
    zeroize_poly_slice,
};
use crate::rng::ZeroizingRng;
use crate::{Abort, Res, abort};
use ctutils::CtEq;
use ml_dsa_pebble_core::checks::ct_eq_32;
use ml_dsa_pebble_core::gauss::coef_q96;
use ml_dsa_pebble_core::reject::{accept_extended, exponent_q64, stat};
use ml_dsa_pebble_core::rss::{recover, valid_act};
use rand::{RngCore, TryRngCore};
use std::sync::Arc;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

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

/// Single-use secret Gaussian nonces `y` and commitment vectors `w`.
///
/// Intentionally NOT `Clone`: linear ownership ensures nonces cannot be reused across
/// signing rounds, and `Drop` scrubs all secret coefficients unconditionally.
struct SigningNonces {
    y: Vec<Vec<IPoly>>,
    w: Vec<Vec<Poly>>,
}

impl Zeroize for SigningNonces {
    fn zeroize(&mut self) {
        for yk in self.y.iter_mut() {
            zeroize_ipoly_slice(yk);
        }
        self.y.clear();
        for wk in self.w.iter_mut() {
            zeroize_poly_slice(wk);
        }
        self.w.clear();
    }
}

impl Drop for SigningNonces {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for SigningNonces {}

/// RAII lease over an active durable monotonic epoch (intentionally NOT `Clone`).
///
/// Dropping the lease before `EpochLease::consume` burns (consumes) the active epoch so
/// transient failures or aborts never leave `active = true` permanently locked out.
struct EpochLease {
    guard: Option<Arc<MonotonicEpochGuard>>,
    epoch: Option<u64>,
}

impl EpochLease {
    fn empty() -> Self {
        Self {
            guard: None,
            epoch: None,
        }
    }

    fn new(guard: Option<Arc<MonotonicEpochGuard>>, epoch: Option<u64>) -> Self {
        Self { guard, epoch }
    }

    /// Explicitly consume the active epoch before releasing any secret-dependent output.
    fn consume(&mut self) -> Res<()> {
        let guard = self.guard.take();
        let epoch = self.epoch.take();
        if let Some(g) = guard {
            let ep = epoch.ok_or(Abort {
                by: usize::MAX,
                what: "missing monotonic epoch",
            })?;
            if g.consume_attempt(ep).is_err() {
                return abort(
                    usize::MAX,
                    "monotonic epoch consumption refused (possible rollback)",
                );
            }
        }
        Ok(())
    }
}

impl Drop for EpochLease {
    fn drop(&mut self) {
        if let (Some(g), Some(ep)) = (self.guard.take(), self.epoch.take()) {
            let _ = g.consume_attempt(ep);
        }
    }
}

/// Typestate marker: Round-1 commitments published; awaiting all peers' `Round1Commitment`s.
pub struct Round1 {
    own: Round1Commitment,
}

/// Typestate marker: Round-2 opening published; awaiting all peers' `Round2Opening`s.
pub struct Round2 {
    cmts: Vec<Round1Commitment>,
    r1_echo: [u8; 32],
}

impl Drop for Round2 {
    fn drop(&mut self) {
        self.r1_echo.zeroize();
    }
}

/// Linear, consuming typestate signing session for one party in one attempt.
///
/// # Compile-time nonce-reuse prevention
///
/// Reusing a [`Round2State`] to sign twice is rejected by the Rust compiler:
///
/// ```compile_fail
/// # use ml_dsa_pebble::{Party, Round2Opening, Round2State};
/// fn double_sign(state: Round2State, party: &mut Party, r2: &[Round2Opening]) {
///     let _ = state.sign_round3(party, r2);
///     let _ = state.sign_round3(party, r2);
/// }
/// ```
///
/// Skipping Round 2 and trying to call `sign_round3` on a [`Round1State`] is also a
/// compile-time error:
///
/// ```compile_fail
/// # use ml_dsa_pebble::{Party, Round1State, Round2Opening};
/// fn skip_round2(state: Round1State, party: &mut Party, r2: &[Round2Opening]) {
///     let _ = state.sign_round3(party, r2);
/// }
/// ```
pub struct SigningSession<S> {
    p: ApprovedParams,
    party_index: usize,
    req: SignRequest,
    sid: Zeroizing<[u8; 32]>,
    nonces: SigningNonces,
    lease: EpochLease,
    state: S,
}

/// Typestate alias for a signer awaiting Round-1 peer commitments.
pub type Round1State = SigningSession<Round1>;

/// Typestate alias for a signer awaiting Round-2 peer commitment openings.
pub type Round2State = SigningSession<Round2>;

impl<S> SigningSession<S> {
    /// Session identifier binding `(pk, mu, act, attempt, ad)`.
    pub fn session_id(&self) -> &[u8; 32] {
        &self.sid
    }

    /// Explicitly abandon this attempt: burns its durable epoch and zeroizes secret nonces.
    pub fn abandon(self) {
        drop(self);
    }
}

#[cfg(feature = "test-utils")]
impl SigningSession<Round1> {
    /// Test-only helper modeling an **external hypervisor VM memory snapshot** taken right
    /// after Round 1, to verify that the on-disk `MonotonicEpochGuard` refuses rollback even
    /// if process memory is duplicated outside Rust's type system.
    pub fn simulate_vm_snapshot_clone(&self) -> Self {
        Self {
            p: self.p,
            party_index: self.party_index,
            req: self.req.clone(),
            sid: self.sid.clone(),
            nonces: SigningNonces {
                y: self.nonces.y.clone(),
                w: self.nonces.w.clone(),
            },
            lease: EpochLease::new(self.lease.guard.clone(), self.lease.epoch),
            state: Round1 {
                own: self.state.own.clone(),
            },
        }
    }
}

impl SigningSession<Round1> {
    /// Round 2 (`Sign1`): consume `Round1State`, validate all Round-1 commitments, compute the
    /// Round-1 transcript echo digest over `(sid, req, all r1 commitments)`, and reveal
    /// `Round2Opening { r1_echo, w_i }` alongside the next linear state `Round2State`.
    pub fn open_round2(self, r1: &[Round1Commitment]) -> Res<(Round2State, Round2Opening)> {
        let p = self.p;
        let i = self.party_index;
        let mem = members(self.req.act);
        if r1.len() != mem.len() {
            return abort(usize::MAX, "wrong number of round-1 messages");
        }
        let mut raw_cmts = Vec::with_capacity(mem.len());
        for (pos, &j) in mem.iter().enumerate() {
            let c = &r1[pos].commitments;
            if c.len() != p.k_sessions() {
                return abort(j, "malformed round-1 message");
            }
            if j == i {
                let own_match = c
                    .iter()
                    .zip(&self.state.own.commitments)
                    .all(|(a, b)| a.ct_eq(b).to_bool());
                if !own_match {
                    return abort(j, "malformed round-1 message");
                }
            }
            raw_cmts.push(c.clone());
        }
        let echo = h_r1_echo(
            &self.sid,
            self.req.act,
            &self.req.mu,
            &self.req.attempt,
            self.req.ad.as_deref(),
            &raw_cmts,
        );
        let opening = Round2Opening {
            r1_echo: echo,
            w: self.nonces.w.clone(),
        };

        // Move linear fields out directly (zeroizing `sid` via `Zeroizing`, no custom `Drop` on `SigningSession`).
        let Self {
            p,
            party_index,
            req,
            sid,
            nonces,
            lease,
            state: _,
        } = self;
        let next = SigningSession {
            p,
            party_index,
            req,
            sid,
            nonces,
            lease,
            state: Round2 {
                cmts: r1.to_vec(),
                r1_echo: echo,
            },
        };
        Ok((next, opening))
    }
}

impl SigningSession<Round2> {
    /// Round 3 (`Sign2`): consume `Round2State` (both secret nonces and `EpochLease`),
    /// verify the Round-1 transcript echo + all commitment openings, consume the durable
    /// monotonic epoch (2nd fsync), and release the accepted `PartialSignature`.
    pub fn sign_round3(
        mut self,
        party: &mut Party,
        r2: &[Round2Opening],
    ) -> Res<(PartialSignature, Vec<SessionView>)> {
        let p = self.p;
        let core = p.core();
        let (k, l, kk) = (p.k(), p.l(), p.k_sessions());
        let i = self.party_index;
        let expected_echo = self.state.r1_echo;
        let mem = members(self.req.act);
        if r2.len() != mem.len() {
            return abort(usize::MAX, "wrong number of round-2 messages");
        }

        let mut w_sum: Vec<Vec<Poly>> = self.nonces.w.clone();
        for (pos, &j) in mem.iter().enumerate() {
            let opening = &r2[pos];
            if opening.w.len() != kk || opening.w.iter().any(|wk| wk.len() != k) {
                return abort(j, "malformed round-2 message");
            }
            // Verify Round-1 transcript echo digest matches across ALL active signers.
            if !ct_eq_32(&opening.r1_echo, &expected_echo) {
                return abort(j, "round-1 transcript echo mismatch");
            }
            if j == i {
                if opening.w != self.nonces.w {
                    return abort(usize::MAX, "own round-2 message altered");
                }
                continue;
            }
            for kappa in 0..kk {
                let w_bytes = enc_vec(&opening.w[kappa]);
                let recomputed = h_cmt(&party.key.pk, &self.sid, j, kappa, &w_bytes);
                if !recomputed
                    .ct_eq(&self.state.cmts[pos].commitments[kappa])
                    .to_bool()
                {
                    return abort(j, "w does not open its commitment");
                }
                w_sum[kappa] = vec_add(&w_sum[kappa], &opening.w[kappa]);
            }
        }

        // Challenges & ADA tweaks.
        let alpha = 2 * p.gamma2();
        let t0b = Zeroizing::new(enc_t0(&party.key.t0));
        let designated = mem[0];
        let mut views = Vec::with_capacity(kk);
        let mut tweaks: Vec<Option<Zeroizing<Vec<IPoly>>>> = Vec::with_capacity(kk);
        for w_k in w_sum.iter().take(kk) {
            let (w, w_pr, tw) = match (&self.req.ad, p.sigma_ad()) {
                (Some(ad), Some(sad)) => {
                    let w_pr = w_k.clone();
                    let coins = h_ad(&enc_vec(&w_pr), &t0b, ad, &party.key.pk);
                    let yp_raw = match sample_ad(sad, &coins, l) {
                        Some(v) => v,
                        None => {
                            return abort(usize::MAX, "invalid sigma_ad");
                        }
                    };
                    let yp = Zeroizing::new(yp_raw);
                    let yp_mod = Zeroizing::new(vec_to_mod(&yp));
                    let w = vec_add(&w_pr, &mat_vec(&party.a_hat, &yp_mod, k, l));
                    (w, Some(w_pr), Some(yp))
                }
                _ => (w_k.clone(), None, None),
            };
            let ctilde = challenge_hash(&core, &self.req.mu, &vec_high_bits(&w, alpha));
            views.push(SessionView { ctilde, w, w_pr });
            tweaks.push(tw);
        }

        // Verify signer owner binding & consume monotonic epoch BEFORE releasing any
        // secret-dependent output (2nd fsync). Any early error here drops `self`,
        // burning `self.lease` and zeroizing `self.nonces`.
        party.check_owner()?;
        if party.key.i != i {
            return abort(usize::MAX, "guard owner integrity check failed");
        }
        self.lease.consume()?;

        // s_i = RSSRecover(act)_i (accumulated in place inside Zeroizing).
        let mut s_i = Zeroizing::new(vec![[0i32; 256]; l + k]);
        for m in recover(p.n() as u32, p.t() as u32, self.req.act, i as u32) {
            let sh = &party
                .key
                .shares
                .iter()
                .find(|(mm, _)| *mm == m)
                .expect("share for assigned subset")
                .1;
            add_i_assign(&mut s_i, sh);
        }
        let s_i_mod = Zeroizing::new(vec_to_mod(&s_i));
        let s_hat = Zeroizing::new(vec_ntt(&s_i_mod));
        drop(s_i_mod);
        let coef0 = coef_q96(p.sigma0());
        let coef1 = coef_q96(p.sigma1());
        let ln_m = p.ln_m_q64();

        let mut shares: Vec<Option<Vec<Poly>>> = Vec::with_capacity(kk);
        for kappa in 0..kk {
            let c_hat = ntt_of(&sample_in_ball(&views[kappa].ctilde, p.tau()));
            let v = Zeroizing::new(mul_small(&c_hat, &s_hat));
            let z = Zeroizing::new(add_i(&self.nonces.y[kappa], &v));
            let z0_flat = Zeroizing::new(flatten_i(&z[..l]));
            let v0_flat = Zeroizing::new(flatten_i(&v[..l]));
            let z1_flat = Zeroizing::new(flatten_i(&z[l..]));
            let v1_flat = Zeroizing::new(flatten_i(&v[l..]));

            // Extracted reject::stat returns Option<i64> and rejects mismatched lengths.
            let x0 = stat(&z0_flat, &v0_flat).ok_or(Abort {
                by: usize::MAX,
                what: "reject::stat l-part length mismatch",
            })?;
            let x1 = stat(&z1_flat, &v1_flat).ok_or(Abort {
                by: usize::MAX,
                what: "reject::stat k-part length mismatch",
            })?;

            let a = exponent_q64(coef0, x0, coef1, x1, ln_m);
            let ok = accept_extended(
                a,
                party.rng.next_u64(),
                party.rng.next_u64(),
                party.rng.next_u64(),
                party.rng.next_u64(),
            );
            shares.push(if ok {
                let mut z0 = Zeroizing::new(z[..l].to_vec());
                if let (Some(yp), true) = (&tweaks[kappa], designated == i) {
                    add_i_assign(&mut z0, yp);
                }
                Some(vec_to_mod(&z0))
            } else {
                None
            });
        }
        drop(s_hat);
        drop(s_i);
        drop(self);

        Ok((PartialSignature { shares }, views))
    }
}

pub fn members(act: u32) -> Vec<usize> {
    (0..32).filter(|&i| (act >> i) & 1 == 1).collect()
}

pub struct Party {
    pub(crate) key: KeyShare,
    pub(crate) p: ApprovedParams,
    a_hat: Vec<Poly>,
    rng: ZeroizingRng,
    guard: Option<Arc<MonotonicEpochGuard>>,
    owner: [u8; 32],
    reseed: bool,
}

impl Party {
    /// Construct a standalone threshold signer party for multi-host or local deployment.
    ///
    /// # Invariants
    /// - `key` must match the parameter set `p` with `key.i < p.n()` and all RSS shares
    ///   assigned to party `key.i`.
    /// - `rng` should be seeded from OS randomness (`ZeroizingRng::from_os_rng()`) in production.
    /// - `guard` should be `Some(Arc<MonotonicEpochGuard>)` in production to enforce O(1)
    ///   durable monotonic epoch progression and crash/rollback protection.
    /// - `reseed` should be `true` in production so OS entropy is mixed into every attempt.
    pub fn new(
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

    /// Round 1 (`Sign0`): advance O(1) `MonotonicEpochGuard` (1 fsync), sample `K` Gaussian
    /// nonces, and return the linear `Round1State` paired with the broadcast `Round1Commitment`.
    pub fn start_signing(&mut self, req: SignRequest) -> Res<(Round1State, Round1Commitment)> {
        self.check_owner()?;
        let p = self.p;
        let i = self.key.i;
        if !valid_act(p.n() as u32, p.t() as u32, req.act) || (req.act >> i) & 1 == 0 {
            return abort(usize::MAX, "invalid signing set");
        }
        if req.ad.is_some() != p.is_ada() {
            return abort(
                usize::MAX,
                "associated data does not match the parameter set",
            );
        }
        let (k, l) = (p.k(), p.l());
        let sid = Zeroizing::new(session_id(
            &self.key.pk,
            &req.mu,
            req.act,
            &req.attempt,
            req.ad.as_deref(),
        ));

        let lease = if let Some(g) = &self.guard {
            let ep = g.begin_attempt().map_err(|_| Abort {
                by: usize::MAX,
                what: "monotonic epoch guard refused attempt",
            })?;
            // Guard every subsequent fallible step so transient failures burn `ep`.
            let lease = EpochLease::new(Some(Arc::clone(g)), Some(ep));
            let mut fresh = Zeroizing::new([0u8; 32]);
            if self.reseed {
                rand::rngs::OsRng
                    .try_fill_bytes(&mut *fresh)
                    .map_err(|_| Abort {
                        by: usize::MAX,
                        what: "OS randomness unavailable",
                    })?;
            }
            let anchor = g.identity();
            let ep_bytes = ep.to_le_bytes();
            self.rng.mix(
                b"sign0-epoch",
                &[&self.owner, &anchor, &ep_bytes, &*sid, &*fresh],
            );
            lease
        } else {
            if self.reseed {
                let mut fresh = Zeroizing::new([0u8; 32]);
                rand::rngs::OsRng
                    .try_fill_bytes(&mut *fresh)
                    .map_err(|_| Abort {
                        by: usize::MAX,
                        what: "OS randomness unavailable",
                    })?;
                self.rng
                    .mix(b"sign0-reseed", &[&self.owner, &*sid, &*fresh]);
            }
            EpochLease::empty()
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
            let ym = Zeroizing::new(vec_to_mod(&yk));
            let wk = vec_add(&mat_vec(&self.a_hat, &ym[..l], k, l), &ym[l..]);
            own.push(h_cmt(&self.key.pk, &sid, i, kappa, &enc_vec(&wk)));
            y.push(yk);
            w.push(wk);
        }
        let commitment = Round1Commitment { commitments: own };
        let state = SigningSession {
            p,
            party_index: i,
            req,
            sid,
            nonces: SigningNonces { y, w },
            lease,
            state: Round1 {
                own: commitment.clone(),
            },
        };
        Ok((state, commitment))
    }
}
