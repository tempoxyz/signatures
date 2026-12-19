//! Key generation: trusted dealer (Alg. 8) and hardened commit-reveal DKG.
//!
//! DKG invariants enforced here (and driven by `ml_dsa_pebble_core::dkg_fsm`):
//! 1. Rejects unverified singleton / N-of-N DKG (`|I| = N - T + 1 < 2`) without a trusted dealer or ZKPoK.
//! 2. Full DKG commitment domain binding:
//!    `(domain, dkg_sid, level, N, T, participants, rho, subset_mask, sender, payload)`.
//! 3. Joint commit-reveal seed among ALL members of subset `I` (`|I| >= 2`), eliminating leader bias.
//! 4. Echo verification of BOTH `pk` AND `t0` agreement across all `N` parties.

use crate::fips204::{
    IPoly, Poly, expand_a, hash_tr, mat_vec, pk_encode, vec_add, vec_power2round,
};
use crate::gauss::seeded_shake_rng;
use crate::hash::{H, h_dkg_bound};
use crate::msg::{dec_vec, enc_t0, enc_vec};
use crate::net::Net;
use crate::params::ApprovedParams;
use crate::poly::{add_i, vec_to_mod, zeroize_ipoly_slice};
use crate::{Abort, Res, abort};
use ml_dsa_pebble_core::checks::ct_eq_32;
use ml_dsa_pebble_core::dkg_fsm::{
    dkg_advance_echo_verify, dkg_advance_rho_cmt, dkg_advance_rho_reveal,
    dkg_advance_subset_seed_cmt, dkg_advance_subset_seed_reveal, dkg_advance_t_reveal, dkg_new,
};
use ml_dsa_pebble_core::rss::share_subsets;
use rand::RngCore;
use zeroize::{Zeroize, ZeroizeOnDrop};

/// One party's long-term key share; secret shares are zeroized on drop.
#[derive(Clone)]
pub struct KeyShare {
    pub i: usize,
    pub rho: [u8; 32],
    pub pk: Vec<u8>,
    pub tr: [u8; 64],
    pub t0: Vec<Poly>,
    pub(crate) shares: Vec<(u32, Vec<IPoly>)>,
}

impl Zeroize for KeyShare {
    fn zeroize(&mut self) {
        for (mask, vec_s) in self.shares.iter_mut() {
            mask.zeroize();
            zeroize_ipoly_slice(vec_s);
        }
        self.shares.clear();
        for p in self.t0.iter_mut() {
            p.zeroize();
        }
        self.rho.zeroize();
        self.tr.zeroize();
    }
}

impl Drop for KeyShare {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for KeyShare {}

impl KeyShare {
    #[cfg(feature = "test-utils")]
    pub fn shares(&self) -> &[(u32, Vec<IPoly>)] {
        &self.shares
    }
}

/// `eta`-bounded uniform coefficients by rejection on `bitlen(2 eta)` bits.
pub fn sample_eta<R: RngCore + ?Sized>(rng: &mut R, eta: u32, len: usize) -> Vec<IPoly> {
    let bits = 32 - (2 * eta).leading_zeros();
    let mask = (1u32 << bits) - 1;
    (0..len)
        .map(|_| {
            let mut p = [0i32; 256];
            for c in p.iter_mut() {
                loop {
                    let v = rng.next_u32() & mask;
                    if v <= 2 * eta {
                        *c = v as i32 - eta as i32;
                        break;
                    }
                }
            }
            p
        })
        .collect()
}

/// `A s_1 + s_2 mod q`.
pub fn t_of(p: &ApprovedParams, a_hat: &[Poly], s: &[IPoly]) -> Vec<Poly> {
    let (k, l) = (p.k(), p.l());
    let sm = vec_to_mod(s);
    vec_add(&mat_vec(a_hat, &sm[..l], k, l), &sm[l..])
}

fn finish(p: &ApprovedParams, rho: [u8; 32], t: &[Poly]) -> (Vec<u8>, [u8; 64], Vec<Poly>) {
    let core = p.core();
    let (t1, t0) = vec_power2round(t);
    let pk = pk_encode(&core, &rho, &t1);
    let tr = hash_tr(&pk);
    (pk, tr, t0)
}

fn shares_of(i: usize, all: &[(u32, Vec<IPoly>)]) -> Vec<(u32, Vec<IPoly>)> {
    all.iter()
        .filter(|(m, _)| (m >> i) & 1 == 1)
        .cloned()
        .collect()
}

/// `Pebble.KeyGen` (Alg. 8): trusted dealer.
pub fn dealer<R: RngCore + ?Sized>(p: &ApprovedParams, rng: &mut R) -> (Vec<u8>, Vec<KeyShare>) {
    let (k, l) = (p.k(), p.l());
    let mut rho = [0u8; 32];
    rng.fill_bytes(&mut rho);
    let a_hat = expand_a(&rho, k, l);
    let subsets = share_subsets(p.n() as u32, p.t() as u32);
    let mut all: Vec<(u32, Vec<IPoly>)> = subsets
        .iter()
        .map(|&m| (m, sample_eta(rng, p.eta(), l + k)))
        .collect();
    let mut s = vec![[0i32; 256]; l + k];
    for (_, si) in &all {
        s = add_i(&s, si);
    }
    let t = t_of(p, &a_hat, &s);
    zeroize_ipoly_slice(&mut s);
    let (pk, tr, t0) = finish(p, rho, &t);
    let keys = (0..p.n())
        .map(|i| KeyShare {
            i,
            rho,
            pk: pk.clone(),
            tr,
            t0: t0.clone(),
            shares: shares_of(i, &all),
        })
        .collect();
    for (_, si) in all.iter_mut() {
        zeroize_ipoly_slice(si);
    }
    (pk, keys)
}

fn subset_members(mask: u32, n: usize) -> Vec<usize> {
    (0..n).filter(|&i| (mask >> i) & 1 == 1).collect()
}

/// Hardened 6-round commit-reveal DKG:
/// - Rejects singleton / N-of-N (`|I| < 2`) without trusted dealer or ZKPoK via `dkg_fsm::dkg_new`.
/// - Domain-binds every commitment to `(domain, dkg_sid, level, N, T, participants, rho, subset_mask, sender)`.
/// - Joint commit-reveal seed among ALL members of every subset `I` (`|I| >= 2`) eliminating leader bias.
/// - Final echo round checks BOTH `pk` AND `t0` agreement across all `N` parties.
pub fn dkg<R: RngCore>(
    p: &ApprovedParams,
    dkg_sid: &[u8; 32],
    net: &mut Net,
    rngs: &mut [R],
) -> Res<(Vec<u8>, Vec<KeyShare>)> {
    let (k, l, n, t_thr, level) = (p.k(), p.l(), p.n(), p.t(), p.level());
    if rngs.len() != n {
        return abort(usize::MAX, "wrong number of DKG RNGs");
    }
    // Reject singleton and N-of-N DKG (|I| = N - T + 1 < 2) without a trusted dealer or ZKPoK.
    let mut fsm = dkg_new(level, n as u32, t_thr as u32).ok_or(Abort {
        by: usize::MAX,
        what: "DKG requires |I| = N - T + 1 >= 2 (singleton/N-of-N DKG rejected without trusted dealer or ZKPoK)",
    })?;
    let participants: u32 = (1u32 << n) - 1;
    let zero_rho = [0u8; 32];
    net.set_phase("dkg");

    // Round 1: every party commits to its rho seed share.
    net.set_round(1);
    let mut rho_seeds: Vec<[u8; 32]> = rngs
        .iter_mut()
        .map(|r| {
            let mut s = [0u8; 32];
            r.fill_bytes(&mut s);
            s
        })
        .collect();
    let rho_cmts: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            h_dkg_bound(
                b"rho-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &zero_rho,
                0,
                i,
                &rho_seeds[i],
            )
        })
        .collect();
    let mut seen_rho_cmt = vec![vec![[0u8; 32]; n]; n];
    for (i, &cmt) in rho_cmts.iter().enumerate().take(n) {
        for (j, seen_j) in seen_rho_cmt.iter_mut().enumerate().take(n) {
            seen_j[i] = if i == j {
                cmt
            } else {
                net.send(i, j, "dkg-rho-cmt", cmt.to_vec())?
                    .try_into()
                    .map_err(|_| Abort {
                        by: i,
                        what: "bad DKG rho commitment",
                    })?
            };
        }
    }
    fsm = dkg_advance_rho_cmt(fsm, n as u32).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM rho-commit transition failed",
    })?;

    // Round 2: reveal rho seed shares and derive joint rho.
    net.set_round(2);
    let mut rhos = vec![[0u8; 32]; n];
    for i in 0..n {
        let mut seen = vec![[0u8; 32]; n];
        for j in 0..n {
            seen[j] = if i == j {
                rho_seeds[j]
            } else {
                net.send(j, i, "dkg-rho-rev", rho_seeds[j].to_vec())?
                    .try_into()
                    .map_err(|_| Abort {
                        by: j,
                        what: "bad DKG rho seed",
                    })?
            };
            let expect = h_dkg_bound(
                b"rho-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &zero_rho,
                0,
                j,
                &seen[j],
            );
            if !ct_eq_32(&expect, &seen_rho_cmt[i][j]) {
                return abort(j, "DKG rho seed does not open its commitment");
            }
        }
        let mut h = H::new(b"pebble/dkg-rho/v2")
            .field(dkg_sid)
            .u64(level as u64)
            .u64(n as u64)
            .u64(t_thr as u64)
            .u64(participants as u64);
        for s in &seen {
            h = h.field(s);
        }
        rhos[i] = h.out();
    }
    for s in rho_seeds.iter_mut() {
        s.zeroize();
    }
    fsm = dkg_advance_rho_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM rho-reveal transition failed",
    })?;

    // Round 3: joint commit-reveal seed among ALL members of every subset I (|I| >= 2), eliminating leader bias.
    let subsets = share_subsets(n as u32, t_thr as u32);
    let num_sub = subsets.len();
    net.set_round(3);
    // sub_seeds[si][member_pos] = 32-byte secret contribution from that member of subset I.
    let mut sub_seeds: Vec<Vec<[u8; 32]>> = Vec::with_capacity(num_sub);
    // seen_sub_cmt[receiver][si][member_pos]
    let mut seen_sub_cmt: Vec<Vec<Vec<[u8; 32]>>> = vec![vec![Vec::new(); num_sub]; n];
    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        debug_assert!(mems.len() >= 2);
        let mut s_vec = Vec::with_capacity(mems.len());
        let mut c_vec = Vec::with_capacity(mems.len());
        for &m_id in &mems {
            let mut seed = [0u8; 32];
            rngs[m_id].fill_bytes(&mut seed);
            let cmt = h_dkg_bound(
                b"subset-seed-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[m_id],
                mask,
                m_id,
                &seed,
            );
            s_vec.push(seed);
            c_vec.push(cmt);
        }
        for &recv in &mems {
            let mut rec_cmts = Vec::with_capacity(mems.len());
            for (pos, &sender) in mems.iter().enumerate() {
                let c = if sender == recv {
                    c_vec[pos]
                } else {
                    net.send(sender, recv, "dkg-sub-seed-cmt", c_vec[pos].to_vec())?
                        .try_into()
                        .map_err(|_| Abort {
                            by: sender,
                            what: "bad subset seed commitment",
                        })?
                };
                rec_cmts.push(c);
            }
            seen_sub_cmt[recv][si] = rec_cmts;
        }
        sub_seeds.push(s_vec);
    }
    fsm = dkg_advance_subset_seed_cmt(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM subset-seed-commit transition failed",
    })?;

    // Round 4: members of I reveal their seed shares privately over EncryptedChannel,
    // verify ALL member commitments, derive unbiased joint s_I, and broadcast commitment to t_I.
    net.set_round(4);
    let mut mine: Vec<Vec<(u32, Vec<IPoly>)>> = vec![Vec::new(); n];
    // computed_t[si][member_pos] = t_I computed by that member of I
    let mut computed_t: Vec<Vec<Vec<Poly>>> = Vec::with_capacity(num_sub);
    // seen_t_cmt[receiver][si][member_pos]
    let mut seen_t_cmt: Vec<Vec<Vec<[u8; 32]>>> = vec![vec![Vec::new(); num_sub]; n];

    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        let mut t_by_member = Vec::with_capacity(mems.len());
        let mut t_cmts_by_member = Vec::with_capacity(mems.len());

        for &recv in &mems {
            let mut revealed = Vec::with_capacity(mems.len());
            for (pos, &sender) in mems.iter().enumerate() {
                let seed: [u8; 32] = if sender == recv {
                    sub_seeds[si][pos]
                } else {
                    net.send(
                        sender,
                        recv,
                        "dkg-sub-seed-rev",
                        sub_seeds[si][pos].to_vec(),
                    )?
                    .try_into()
                    .map_err(|_| Abort {
                        by: sender,
                        what: "bad subset seed reveal",
                    })?
                };
                let expect = h_dkg_bound(
                    b"subset-seed-cmt",
                    dkg_sid,
                    level,
                    n as u32,
                    t_thr as u32,
                    participants,
                    &rhos[recv],
                    mask,
                    sender,
                    &seed,
                );
                if !ct_eq_32(&expect, &seen_sub_cmt[recv][si][pos]) {
                    return abort(sender, "subset seed does not open its commitment");
                }
                revealed.push(seed);
            }
            let mut h = H::new(b"pebble/dkg-subset-seed/v2")
                .field(dkg_sid)
                .u64(level as u64)
                .u64(n as u64)
                .u64(t_thr as u32 as u64)
                .u64(participants as u64)
                .field(&rhos[recv])
                .u64(mask as u64);
            for s in &revealed {
                h = h.field(s);
            }
            let mut joint_seed: [u8; 32] = h.out();
            for s in revealed.iter_mut() {
                s.zeroize();
            }
            let mut sub_rng = seeded_shake_rng(b"pebble/dkg-share-eta/v2", &joint_seed);
            joint_seed.zeroize();
            let s_i = sample_eta(&mut sub_rng, p.eta(), l + k);
            let a_hat = expand_a(&rhos[recv], k, l);
            let t_i = t_of(p, &a_hat, &s_i);
            let t_cmt = h_dkg_bound(
                b"t-cmt",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[recv],
                mask,
                recv,
                &enc_vec(&t_i),
            );
            mine[recv].push((mask, s_i));
            t_by_member.push(t_i);
            t_cmts_by_member.push(t_cmt);
        }

        // Broadcast every member's t_I commitment to ALL N parties.
        for (j, seen_j) in seen_t_cmt.iter_mut().enumerate().take(n) {
            let mut rec_t_cmts = Vec::with_capacity(mems.len());
            for (pos, &sender) in mems.iter().enumerate() {
                let c = if j == sender {
                    t_cmts_by_member[pos]
                } else {
                    net.send(sender, j, "dkg-t-cmt", t_cmts_by_member[pos].to_vec())?
                        .try_into()
                        .map_err(|_| Abort {
                            by: sender,
                            what: "bad t_I commitment",
                        })?
                };
                rec_t_cmts.push(c);
            }
            seen_j[si] = rec_t_cmts;
        }
        computed_t.push(t_by_member);
    }
    for v in sub_seeds.iter_mut() {
        for s in v.iter_mut() {
            s.zeroize();
        }
    }
    fsm = dkg_advance_subset_seed_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM subset-seed-reveal transition failed",
    })?;

    // Round 5: reveal t_I; every party verifies ALL members of I committed to the SAME t_I,
    // and every member of I verifies t_I == A s_I.
    net.set_round(5);
    let mut t_rev: Vec<Vec<Vec<Poly>>> = vec![Vec::with_capacity(num_sub); n];
    for (si, &mask) in subsets.iter().enumerate() {
        let mems = subset_members(mask, n);
        let lead = mems[0];
        let lead_bytes = enc_vec(&computed_t[si][0]);
        for j in 0..n {
            let tj = if j == lead {
                computed_t[si][0].clone()
            } else {
                match dec_vec(&net.send(lead, j, "dkg-t-rev", lead_bytes.clone())?, k) {
                    Some(x) => x,
                    None => return abort(lead, "malformed t_I reveal"),
                }
            };
            let tj_bytes = enc_vec(&tj);
            // Every member of I (|I| >= 2) MUST have committed to this exact t_I!
            for (pos, &member) in mems.iter().enumerate() {
                let expect = h_dkg_bound(
                    b"t-cmt",
                    dkg_sid,
                    level,
                    n as u32,
                    t_thr as u32,
                    participants,
                    &rhos[j],
                    mask,
                    member,
                    &tj_bytes,
                );
                if !ct_eq_32(&expect, &seen_t_cmt[j][si][pos]) {
                    return abort(member, "t_I does not open member commitment");
                }
            }
            // Members of I also verify t_I == A s_I locally.
            if (mask >> j) & 1 == 1 {
                let a_hat = expand_a(&rhos[j], k, l);
                let s_local = &mine[j].iter().find(|(mm, _)| *mm == mask).unwrap().1;
                if t_of(p, &a_hat, s_local) != tj {
                    return abort(lead, "share inconsistent with t_I");
                }
            }
            t_rev[j].push(tj);
        }
    }
    fsm = dkg_advance_t_reveal(fsm, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM t-reveal transition failed",
    })?;

    // Compute (pk, tr, t0) per party.
    let mut party_pks = Vec::with_capacity(n);
    let mut party_trs = Vec::with_capacity(n);
    let mut party_t0s = Vec::with_capacity(n);
    for j in 0..n {
        let mut t_sum = vec![[0u32; 256]; k];
        for x in &t_rev[j] {
            t_sum = vec_add(&t_sum, x);
        }
        let (pk, tr, t0) = finish(p, rhos[j], &t_sum);
        party_pks.push(pk);
        party_trs.push(tr);
        party_t0s.push(t0);
    }

    // Round 6 (Echo): check BOTH pk AND t0 agreement across ALL N parties.
    net.set_round(6);
    let pk_echo_local: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            h_dkg_bound(
                b"echo-pk",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[i],
                0,
                0, // sender-independent digest so all honest parties compute the exact same value
                &party_pks[i],
            )
        })
        .collect();
    let t0_echo_local: Vec<[u8; 32]> = (0..n)
        .map(|i| {
            h_dkg_bound(
                b"echo-t0",
                dkg_sid,
                level,
                n as u32,
                t_thr as u32,
                participants,
                &rhos[i],
                0,
                0,
                &enc_t0(&party_t0s[i]),
            )
        })
        .collect();

    for i in 0..n {
        let mut payload = Vec::with_capacity(64);
        payload.extend_from_slice(&pk_echo_local[i]);
        payload.extend_from_slice(&t0_echo_local[i]);
        for j in 0..n {
            let rec = if i == j {
                payload.clone()
            } else {
                net.send(i, j, "dkg-echo", payload.clone())?
            };
            if rec.len() != 64 {
                return abort(i, "malformed DKG echo message");
            }
            let rec_pk: [u8; 32] = rec[..32].try_into().unwrap();
            let rec_t0: [u8; 32] = rec[32..64].try_into().unwrap();
            let pk_ok = ct_eq_32(&rec_pk, &pk_echo_local[j]);
            let t0_ok = ct_eq_32(&rec_t0, &t0_echo_local[j]);
            if dkg_advance_echo_verify(fsm, pk_ok, t0_ok).is_none() {
                return abort(
                    i,
                    if !pk_ok {
                        "DKG echo pk disagreement"
                    } else {
                        "DKG echo t0 disagreement"
                    },
                );
            }
        }
    }
    let _completed = dkg_advance_echo_verify(fsm, true, true).ok_or(Abort {
        by: usize::MAX,
        what: "DKG FSM echo completion failed",
    })?;

    let pk0 = party_pks[0].clone();
    let mut keys = Vec::with_capacity(n);
    for j in 0..n {
        keys.push(KeyShare {
            i: j,
            rho: rhos[j],
            pk: std::mem::take(&mut party_pks[j]),
            tr: party_trs[j],
            t0: std::mem::take(&mut party_t0s[j]),
            shares: std::mem::take(&mut mine[j]),
        });
    }
    Ok((pk0, keys))
}
