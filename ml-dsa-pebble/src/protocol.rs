//! End-to-end Pebble threshold signing session coordinator driving the linear typestate API.

use crate::combine::{check_party_share_norm, combine, mu_of, verify_ad};
use crate::epoch::MonotonicEpochGuard;
use crate::fips204::hash_tr;
use crate::keygen::{KeyShare, dealer, dkg};
use crate::msg::{PartialSignature, Round1Commitment, Round2Opening, SignaturePackage, enc_proof};
use crate::net::Net;
use crate::params::ApprovedParams;
use crate::party::{Party, SignRequest, members};
use crate::rng::ZeroizingRng;
use crate::{Abort, Res, abort};
use ml_dsa_pebble_core::checks::release_ada_proof_ok;
use ml_dsa_pebble_core::retry_fsm::{
    retry_guard_new, retry_record_combine_fail, retry_record_combine_ok,
};
use ml_dsa_pebble_core::rss::valid_act;
use rand::{RngCore, TryRngCore};
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

#[derive(Clone, Debug, Default)]
pub struct SignStats {
    pub attempts: usize,
    pub all_accepted: usize,
    pub combined: usize,
}

pub struct Session {
    configured: ApprovedParams,
    pk: Vec<u8>,
    parties: Vec<Party>,
    pub net: Net,
    coord: ZeroizingRng,
    pub max_attempts: usize,
    pub last: SignStats,
}

fn os_rng() -> Res<ZeroizingRng> {
    ZeroizingRng::from_os_rng().map_err(|what| Abort {
        by: usize::MAX,
        what,
    })
}

impl Session {
    #[allow(clippy::too_many_arguments)]
    fn build(
        p: ApprovedParams,
        pk: Vec<u8>,
        keys: Vec<KeyShare>,
        net: Net,
        rngs: Vec<ZeroizingRng>,
        coord: ZeroizingRng,
        guards: Vec<Option<Arc<MonotonicEpochGuard>>>,
        reseed: bool,
    ) -> Self {
        let parties = keys
            .into_iter()
            .zip(rngs)
            .zip(guards)
            .map(|((k, r), g)| Party::new(p, k, r, g, reseed))
            .collect();
        Self {
            configured: p,
            pk,
            parties,
            net,
            coord,
            max_attempts: 256,
            last: SignStats::default(),
        }
    }

    /// Trusted-dealer keygen (Alg. 8) with OS randomness and one O(1) `MonotonicEpochGuard` per party.
    pub fn new_durable(p: ApprovedParams, guards: Vec<Arc<MonotonicEpochGuard>>) -> Res<Self> {
        if guards.len() != p.n() {
            return abort(usize::MAX, "one MonotonicEpochGuard per party required");
        }
        let mut d = os_rng()?;
        let (pk, keys) = dealer(&p, &mut d);
        let rngs = (0..p.n()).map(|_| os_rng()).collect::<Res<Vec<_>>>()?;
        let g_opts = guards.into_iter().map(Some).collect();
        Ok(Self::build(
            p,
            pk,
            keys,
            Net::new(p.n())?,
            rngs,
            os_rng()?,
            g_opts,
            true,
        ))
    }

    /// Hardened DKG keygen (requires `|I| >= 2`, rejects N-of-N) with OS randomness and guards.
    pub fn new_durable_dkg(p: ApprovedParams, guards: Vec<Arc<MonotonicEpochGuard>>) -> Res<Self> {
        if guards.len() != p.n() {
            return abort(usize::MAX, "one MonotonicEpochGuard per party required");
        }
        let mut dkg_sid = Zeroizing::new([0u8; 32]);
        rand::rngs::OsRng
            .try_fill_bytes(&mut *dkg_sid)
            .map_err(|_| Abort {
                by: usize::MAX,
                what: "OS randomness unavailable",
            })?;
        let mut net = Net::new(p.n())?;
        let mut rngs = (0..p.n()).map(|_| os_rng()).collect::<Res<Vec<_>>>()?;
        let (pk, keys) = dkg(&p, &dkg_sid, &mut net, &mut rngs)?;
        let g_opts = guards.into_iter().map(Some).collect();
        Ok(Self::build(p, pk, keys, net, rngs, os_rng()?, g_opts, true))
    }

    #[cfg(feature = "test-utils")]
    pub fn test_seeded(p: ApprovedParams, seed: u64) -> Self {
        Self::test_inner(p, seed, false, vec![None; p.n()]).expect("dealer keygen succeeds")
    }

    #[cfg(feature = "test-utils")]
    pub fn test_seeded_dkg(p: ApprovedParams, seed: u64) -> Res<Self> {
        Self::test_inner(p, seed, true, vec![None; p.n()])
    }

    #[cfg(feature = "test-utils")]
    pub fn test_with_guards(
        p: ApprovedParams,
        seed: u64,
        guards: Vec<Arc<MonotonicEpochGuard>>,
    ) -> Res<Self> {
        if guards.len() != p.n() {
            return abort(usize::MAX, "one MonotonicEpochGuard per party required");
        }
        Self::test_inner(p, seed, false, guards.into_iter().map(Some).collect())
    }

    #[cfg(feature = "test-utils")]
    fn test_inner(
        p: ApprovedParams,
        seed: u64,
        use_dkg: bool,
        guards: Vec<Option<Arc<MonotonicEpochGuard>>>,
    ) -> Res<Self> {
        let mk = |j: u64| {
            ZeroizingRng::from_u64(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(j))
        };
        let mut master_seed = Zeroizing::new([0u8; 32]);
        mk(9000).fill_bytes(&mut *master_seed);
        let mut net = Net::from_seed(p.n(), &master_seed);
        let mut rngs: Vec<ZeroizingRng> = (0..p.n() as u64).map(|j| mk(j + 1)).collect();
        let (pk, keys) = if use_dkg {
            let mut dkg_sid = Zeroizing::new([0u8; 32]);
            mk(3000).fill_bytes(&mut *dkg_sid);
            dkg(&p, &dkg_sid, &mut net, &mut rngs)?
        } else {
            dealer(&p, &mut mk(1000))
        };
        Ok(Self::build(p, pk, keys, net, rngs, mk(2000), guards, false))
    }

    pub fn params(&self) -> ApprovedParams {
        self.configured
    }

    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    pub fn party(&self, i: usize) -> &Party {
        &self.parties[i]
    }

    #[cfg(feature = "test-utils")]
    pub fn party_mut(&mut self, i: usize) -> &mut Party {
        &mut self.parties[i]
    }

    fn check_config(&self) -> Res<()> {
        if self.parties.len() != self.configured.n() || self.net.n != self.configured.n() {
            return abort(usize::MAX, "session parameter integrity check failed");
        }
        let tr = hash_tr(&self.pk);
        if self.parties.iter().enumerate().any(|(i, party)| {
            party.p != self.configured
                || party.key.i != i
                || party.key.pk != self.pk
                || party.key.tr != tr
                || self.pk.get(..32) != Some(&party.key.rho[..])
        }) {
            return abort(usize::MAX, "public key integrity check failed");
        }
        Ok(())
    }

    /// Threshold FIPS 204 signature by signing set `act`.
    pub fn sign(&mut self, act: u32, msg: &[u8], ctx: &[u8]) -> Res<SignaturePackage> {
        if self.configured.is_ada() {
            return abort(usize::MAX, "use sign_ad for Pebble-ADA parameters");
        }
        self.sign_inner(act, msg, ctx, None)
    }

    /// Pebble-ADA: threshold signature + proof `pi` binding it to `ad`.
    ///
    /// Verifies `verify_ad` before releasing the `SignaturePackage`.
    pub fn sign_ad(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        ad: &[u8],
    ) -> Res<SignaturePackage> {
        if !self.configured.is_ada() {
            return abort(usize::MAX, "not a Pebble-ADA parameter set");
        }
        let pkg = self.sign_inner(act, msg, ctx, Some(ad))?;
        let proof = pkg.ad_proof().ok_or(Abort {
            by: usize::MAX,
            what: "missing ADA proof",
        })?;
        // Defense-in-depth verification gate before releasing (sig, proof).
        let proof_ok = verify_ad(
            &self.configured,
            &self.pk,
            msg,
            ctx,
            ad,
            pkg.signature(),
            proof,
        );
        if !release_ada_proof_ok(true, proof_ok) {
            return abort(usize::MAX, "verify_ad self-check failed before release");
        }
        Ok(pkg)
    }

    fn sign_inner(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        ad: Option<&[u8]>,
    ) -> Res<SignaturePackage> {
        self.check_config()?;
        if !valid_act(self.configured.n() as u32, self.configured.t() as u32, act) {
            return abort(usize::MAX, "invalid signing set");
        }
        let mu = match mu_of(self.configured.level(), &self.pk, msg, ctx) {
            Some(m) => m,
            None => return abort(usize::MAX, "context longer than 255 bytes"),
        };
        self.last = SignStats::default();
        let mut retry_guard = retry_guard_new();
        for _ in 0..self.max_attempts {
            self.last.attempts += 1;
            let prev_all_accepted = self.last.all_accepted;
            if let Some(out) = self.attempt(act, msg, ctx, &mu, ad)? {
                let _ = retry_record_combine_ok(retry_guard);
                return Ok(out);
            }
            if self.last.all_accepted > prev_all_accepted {
                retry_guard = retry_record_combine_fail(retry_guard).ok_or(Abort {
                    by: usize::MAX,
                    what: "consecutive round-3 combine failures exceeded limit",
                })?;
            }
        }
        abort(usize::MAX, "no signature within max_attempts")
    }

    /// One 3-round signing attempt over `K` parallel sessions using the linear typestate API.
    ///
    /// Any early error drops the in-flight `Round1State` / `Round2State` vector, automatically
    /// burning every party's `EpochLease` and zeroizing all secret nonces.
    pub fn attempt(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        mu: &[u8; 64],
        ad: Option<&[u8]>,
    ) -> Res<Option<SignaturePackage>> {
        self.check_config()?;
        if !valid_act(self.configured.n() as u32, self.configured.t() as u32, act) {
            return abort(usize::MAX, "invalid signing set");
        }
        if ad.is_some() != self.configured.is_ada() {
            return abort(
                usize::MAX,
                "associated data does not match the parameter set",
            );
        }
        let mem = members(act);
        let t = mem.len();
        let (k, l, kk) = (
            self.configured.k(),
            self.configured.l(),
            self.configured.k_sessions(),
        );
        let mut attempt_nonce = Zeroizing::new([0u8; 32]);
        self.coord.fill_bytes(&mut *attempt_nonce);
        let req = SignRequest {
            act,
            mu: *mu,
            attempt: *attempt_nonce,
            ad: ad.map(|x| x.to_vec()),
        };
        self.net.set_phase("sign");

        // Round 1: commitments (produces linear Round1State values).
        self.net.set_round(1);
        let mut r1_states = Vec::with_capacity(t);
        let mut out1 = Vec::with_capacity(t);
        for &i in &mem {
            let st = std::time::Instant::now();
            let (state1, cmt) = self.parties[i].start_signing(req.clone())?;
            self.net.add_time(i, st);
            r1_states.push(state1);
            out1.push(cmt.to_bytes());
        }
        let views1 = self.deliver(&mem, &out1, "cmt")?;

        // Round 2: consume Round1State -> Round2State + Round2Opening.
        self.net.set_round(2);
        let mut r2_states = Vec::with_capacity(t);
        let mut out2 = Vec::with_capacity(t);
        for (pos, (state1, &i)) in r1_states.into_iter().zip(&mem).enumerate() {
            let st = std::time::Instant::now();
            let mut cmts = Vec::with_capacity(t);
            for (s_pos, &j) in mem.iter().enumerate() {
                let c = Round1Commitment::from_bytes(&views1[pos][s_pos], kk).ok_or(Abort {
                    by: j,
                    what: "malformed round-1 message",
                })?;
                cmts.push(c);
            }
            let (state2, opening) = state1.open_round2(&cmts)?;
            self.net.add_time(i, st);
            r2_states.push(state2);
            out2.push(opening.to_bytes());
        }
        let views2 = self.deliver(&mem, &out2, "w")?;

        // Round 3: consume Round2State -> PartialSignature.
        self.net.set_round(3);
        let mut out3 = Vec::with_capacity(t);
        let mut sess = None;
        for (pos, (state2, &i)) in r2_states.into_iter().zip(&mem).enumerate() {
            let st = std::time::Instant::now();
            let mut openings = Vec::with_capacity(t);
            for (s_pos, &j) in mem.iter().enumerate() {
                let o = Round2Opening::from_bytes(&views2[pos][s_pos], kk, k).ok_or(Abort {
                    by: j,
                    what: "malformed round-2 message",
                })?;
                openings.push(o);
            }
            let (partial, v) = state2.sign_round3(&mut self.parties[i], &openings)?;
            self.net.add_time(i, st);
            if pos == 0 {
                sess = Some(v);
            }
            out3.push(partial.to_bytes());
        }
        let mut views3 = self.deliver(&mem, &out3, "z")?;
        let sess = sess.unwrap();

        // Decode Round-3 partial signatures and immediately enforce per-party ||z_j||_inf norm check.
        let mut partials = Vec::with_capacity(t);
        for (pos, &j) in mem.iter().enumerate() {
            let partial = match PartialSignature::from_bytes(&views3[0][pos], kk, l) {
                Some(z) => z,
                None => return abort(j, "malformed round-3 message"),
            };
            // Abort immediately if ANY party's accepted share exceeds the per-party norm bound.
            for zj in partial.shares.iter().flatten() {
                if !check_party_share_norm(&self.configured, zj, pos == 0) {
                    return abort(j, "round-3 share norm bound exceeded");
                }
            }
            partials.push(partial);
        }
        for b in out3.iter_mut() {
            b.zeroize();
        }
        for row in views3.iter_mut() {
            for b in row.iter_mut() {
                b.zeroize();
            }
        }

        let st = std::time::Instant::now();
        let mut found = None;
        for kappa in 0..kk {
            if partials.iter().any(|p| p.shares[kappa].is_none()) {
                continue;
            }
            self.last.all_accepted += 1;
            if found.is_some() {
                continue;
            }
            let zk = Zeroizing::new(
                partials
                    .iter()
                    .map(|p| p.shares[kappa].clone().unwrap())
                    .collect::<Vec<_>>(),
            );
            if let Some(sig) = combine(
                &self.configured,
                &self.pk,
                msg,
                ctx,
                &sess[kappa].ctilde,
                &sess[kappa].w,
                &zk,
            ) {
                self.last.combined += 1;
                if let Some(ad_bytes) = ad {
                    let ad_proof = sess[kappa]
                        .w_pr
                        .as_ref()
                        .map(|w_pr| enc_proof(w_pr, &self.parties[mem[0]].key.t0));
                    let proof_ok = ad_proof.as_deref().is_some_and(|proof| {
                        verify_ad(&self.configured, &self.pk, msg, ctx, ad_bytes, &sig, proof)
                    });
                    if !release_ada_proof_ok(true, proof_ok) {
                        return abort(usize::MAX, "verify_ad self-check failed before release");
                    }
                    found = Some(SignaturePackage {
                        signature: sig,
                        ad_proof,
                    });
                } else {
                    found = Some(SignaturePackage {
                        signature: sig,
                        ad_proof: None,
                    });
                }
            }
        }
        for p_sig in partials.iter_mut() {
            for slot in p_sig.shares.iter_mut().flatten() {
                for poly in slot.iter_mut() {
                    poly.zeroize();
                }
            }
        }
        self.net.add_time(mem[0], st);
        Ok(found)
    }

    fn deliver(
        &mut self,
        mem: &[usize],
        out: &[Vec<u8>],
        tag: &'static str,
    ) -> Res<Vec<Vec<Vec<u8>>>> {
        let mut views = vec![Vec::with_capacity(mem.len()); mem.len()];
        for (r, &to) in mem.iter().enumerate() {
            for (s, &from) in mem.iter().enumerate() {
                let m = if from == to {
                    out[s].clone()
                } else {
                    self.net.send(from, to, tag, out[s].clone())?
                };
                views[r].push(m);
            }
        }
        Ok(views)
    }
}
