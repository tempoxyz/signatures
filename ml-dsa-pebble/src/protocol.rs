//! End-to-end Pebble threshold signing session.

use crate::combine::{check_party_share_norm, combine, mu_of, verify_ad};
use crate::epoch::MonotonicEpochGuard;
use crate::fips204::hash_tr;
use crate::keygen::{KeyShare, dealer, dkg};
use crate::msg::{dec_z, enc_proof};
use crate::net::Net;
use crate::params::ApprovedParams;
use crate::party::{Party, SignRequest, members};
use crate::rng::ZeroizingRng;
use crate::{Abort, Res, abort};
use ml_dsa_pebble_core::rss::valid_act;
use rand::{RngCore, TryRngCore};
use std::sync::Arc;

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
    pub fn new_durable(
        p: ApprovedParams,
        guards: Vec<Arc<MonotonicEpochGuard>>,
    ) -> Res<Self> {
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
    pub fn new_durable_dkg(
        p: ApprovedParams,
        guards: Vec<Arc<MonotonicEpochGuard>>,
    ) -> Res<Self> {
        if guards.len() != p.n() {
            return abort(usize::MAX, "one MonotonicEpochGuard per party required");
        }
        let mut dkg_sid = [0u8; 32];
        rand::rngs::OsRng
            .try_fill_bytes(&mut dkg_sid)
            .map_err(|_| Abort {
                by: usize::MAX,
                what: "OS randomness unavailable",
            })?;
        let mut net = Net::new(p.n())?;
        let mut rngs = (0..p.n()).map(|_| os_rng()).collect::<Res<Vec<_>>>()?;
        let (pk, keys) = dkg(&p, &dkg_sid, &mut net, &mut rngs)?;
        let g_opts = guards.into_iter().map(Some).collect();
        Ok(Self::build(
            p,
            pk,
            keys,
            net,
            rngs,
            os_rng()?,
            g_opts,
            true,
        ))
    }

    #[cfg(feature = "test-utils")]
    pub fn test_seeded(p: ApprovedParams, seed: u64) -> Self {
        Self::test_inner(p, seed, false, vec![None; p.n()]).unwrap()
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
            ZeroizingRng::from_u64(
                seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(j),
            )
        };
        let mut master_seed = [0u8; 32];
        mk(9000).fill_bytes(&mut master_seed);
        let mut net = Net::from_seed(p.n(), &master_seed);
        let mut rngs: Vec<ZeroizingRng> = (0..p.n() as u64).map(|j| mk(j + 1)).collect();
        let (pk, keys) = if use_dkg {
            let mut dkg_sid = [0u8; 32];
            mk(3000).fill_bytes(&mut dkg_sid);
            dkg(&p, &dkg_sid, &mut net, &mut rngs)?
        } else {
            dealer(&p, &mut mk(1000))
        };
        Ok(Self::build(
            p,
            pk,
            keys,
            net,
            rngs,
            mk(2000),
            guards,
            false,
        ))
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
    pub fn sign(&mut self, act: u32, msg: &[u8], ctx: &[u8]) -> Res<Vec<u8>> {
        if self.configured.is_ada() {
            return abort(usize::MAX, "use sign_ad for Pebble-ADA parameters");
        }
        Ok(self.sign_inner(act, msg, ctx, None)?.0)
    }

    /// Pebble-ADA: threshold signature + proof `pi` binding it to `ad`.
    ///
    /// Verifies `verify_ad` before releasing `(sig, proof)`.
    pub fn sign_ad(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        ad: &[u8],
    ) -> Res<(Vec<u8>, Vec<u8>)> {
        if !self.configured.is_ada() {
            return abort(usize::MAX, "not a Pebble-ADA parameter set");
        }
        let (sig, proof_opt) = self.sign_inner(act, msg, ctx, Some(ad))?;
        let proof = proof_opt.ok_or(Abort {
            by: usize::MAX,
            what: "missing ADA proof",
        })?;
        // Mandatory self-verification before releasing (sig, proof).
        if !verify_ad(&self.configured, &self.pk, msg, ctx, ad, &sig, &proof) {
            return abort(usize::MAX, "verify_ad self-check failed before release");
        }
        Ok((sig, proof))
    }

    fn sign_inner(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        ad: Option<&[u8]>,
    ) -> Res<(Vec<u8>, Option<Vec<u8>>)> {
        self.check_config()?;
        if !valid_act(self.configured.n() as u32, self.configured.t() as u32, act) {
            return abort(usize::MAX, "invalid signing set");
        }
        let mu = match mu_of(&self.pk, msg, ctx) {
            Some(m) => m,
            None => return abort(usize::MAX, "context longer than 255 bytes"),
        };
        self.last = SignStats::default();
        for _ in 0..self.max_attempts {
            self.last.attempts += 1;
            if let Some(out) = self.attempt(act, msg, ctx, &mu, ad)? {
                return Ok(out);
            }
        }
        abort(usize::MAX, "no signature within max_attempts")
    }

    /// One 3-round signing attempt over `K` parallel sessions.
    pub fn attempt(
        &mut self,
        act: u32,
        msg: &[u8],
        ctx: &[u8],
        mu: &[u8; 64],
        ad: Option<&[u8]>,
    ) -> Res<Option<(Vec<u8>, Option<Vec<u8>>)>> {
        self.check_config()?;
        if !valid_act(self.configured.n() as u32, self.configured.t() as u32, act) {
            return abort(usize::MAX, "invalid signing set");
        }
        if ad.is_some() != self.configured.is_ada() {
            return abort(usize::MAX, "associated data does not match the parameter set");
        }
        let mem = members(act);
        let t = mem.len();
        let mut attempt_nonce = [0u8; 32];
        self.coord.fill_bytes(&mut attempt_nonce);
        let req = SignRequest {
            act,
            mu: *mu,
            attempt: attempt_nonce,
            ad: ad.map(|x| x.to_vec()),
        };
        self.net.set_phase("sign");

        // Round 1: commitments.
        self.net.set_round(1);
        let mut out1 = Vec::with_capacity(t);
        for &i in &mem {
            let st = std::time::Instant::now();
            let r = self.parties[i].sign0(req.clone());
            self.net.add_time(i, st);
            match r {
                Ok(m) => out1.push(m),
                Err(e) => {
                    self.abandon_all(&mem);
                    return Err(e);
                }
            }
        }
        let views1 = match self.deliver(&mem, &out1, "cmt") {
            Ok(v) => v,
            Err(e) => {
                self.abandon_all(&mem);
                return Err(e);
            }
        };

        // Round 2: reveal (r1_echo, w).
        self.net.set_round(2);
        let mut out2 = Vec::with_capacity(t);
        for (pos, &i) in mem.iter().enumerate() {
            let st = std::time::Instant::now();
            let r = self.parties[i].sign1(&views1[pos]);
            self.net.add_time(i, st);
            match r {
                Ok(m) => out2.push(m),
                Err(e) => {
                    self.abandon_all(&mem);
                    return Err(e);
                }
            }
        }
        let views2 = match self.deliver(&mem, &out2, "w") {
            Ok(v) => v,
            Err(e) => {
                self.abandon_all(&mem);
                return Err(e);
            }
        };

        // Round 3: z^(0).
        self.net.set_round(3);
        let mut out3 = Vec::with_capacity(t);
        let mut sess = None;
        for (pos, &i) in mem.iter().enumerate() {
            let st = std::time::Instant::now();
            let r = self.parties[i].sign2(&views2[pos]);
            self.net.add_time(i, st);
            match r {
                Ok((m, v)) => {
                    if pos == 0 {
                        sess = Some(v);
                    }
                    out3.push(m);
                }
                Err(e) => {
                    self.abandon_all(&mem);
                    return Err(e);
                }
            }
        }
        let views3 = self.deliver(&mem, &out3, "z")?;
        let sess = sess.unwrap();
        let (kk, l) = (self.configured.k_sessions(), self.configured.l());

        // Decode Round-3 shares and immediately enforce the per-party ||z_j||_inf norm check.
        let mut zs = Vec::with_capacity(t);
        for (pos, &j) in mem.iter().enumerate() {
            let decoded = match dec_z(&views3[0][pos], kk, l) {
                Some(z) => z,
                None => return abort(j, "malformed round-3 message"),
            };
            // Abort immediately if ANY party's accepted share exceeds the per-party norm bound
            // (eliminating the 256x silent retry DoS!).
            for z_opt in &decoded {
                if let Some(zj) = z_opt {
                    if !check_party_share_norm(&self.configured, zj, pos == 0) {
                        return abort(j, "round-3 share norm bound exceeded");
                    }
                }
            }
            zs.push(decoded);
        }

        let st = std::time::Instant::now();
        let mut found = None;
        for kappa in 0..kk {
            if zs.iter().any(|z| z[kappa].is_none()) {
                continue;
            }
            self.last.all_accepted += 1;
            if found.is_some() {
                continue;
            }
            let zk: Vec<_> = zs.iter().map(|z| z[kappa].clone().unwrap()).collect();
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
                let proof = sess[kappa]
                    .w_pr
                    .as_ref()
                    .map(|w_pr| enc_proof(w_pr, &self.parties[mem[0]].key.t0));
                found = Some((sig, proof));
            }
        }
        self.net.add_time(mem[0], st);
        Ok(found)
    }

    fn abandon_all(&mut self, mem: &[usize]) {
        for &i in mem {
            self.parties[i].abandon();
        }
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
