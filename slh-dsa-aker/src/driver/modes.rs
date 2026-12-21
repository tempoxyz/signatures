//! Two-party Aker signing modes (FIPS 205 pure signing, Alg. 22/24) calling the formally verified
//! core modules: `pure_msg`, `randomizer`, `prefix_alloc`, `key_state`, and `party_fsm`.
use crate::driver::net::Abort;
use crate::driver::party::Party;
use crate::driver::rollback::{append_suffix, unique_tmp_path};
use crate::driver::slhmpc::*;
use crate::driver::state::Claim;
use ctutils::CtEq;
use rayon::prelude::*;
use shake::digest::{ExtendableOutput, Update};
use shake::Shake256;
use slh_dsa_aker_core::adrs::*;
use slh_dsa_aker_core::encode::{base_2b, split_digest, wots_digits};
use slh_dsa_aker_core::key_state::SigningMode;
use slh_dsa_aker_core::params::*;
use slh_dsa_aker_core::prefix_alloc::{allocate_prefix_next, PrefixAllocError};
use slh_dsa_aker_core::pure_msg::pure_message;
use slh_dsa_aker_core::randomizer::{candidate, joint_seed_len, max_counter};
use slh_dsa_aker_core::share::{zeroize_lanes, Lanes};
use slh_dsa_aker_core::slh_core as slh;
use std::collections::{HashMap, HashSet};
use zeroize::Zeroizing;

/// RAII wrapper ensuring removed OTS boundary chains are zeroized on every exit path.
struct ZeroizingChains(Vec<Vec<Lanes>>);

impl Drop for ZeroizingChains {
    fn drop(&mut self) {
        for chain in &mut self.0 {
            for share in chain {
                zeroize_lanes(share);
            }
        }
    }
}

pub fn g_index(p: &Params, idx_tree: u64, idx_leaf: u32) -> u128 {
    ((idx_tree as u128) << p.hp) | idx_leaf as u128
}

fn path(p: &Params, idx_tree: u64, idx_leaf: u32) -> Vec<(u64, u32)> {
    (0..p.d)
        .map(|j| slh::path_at(p, idx_tree, idx_leaf, j))
        .collect()
}

/// Record at most one MAC check failure per aborted session against the per-key MAC abort cap.
fn track_mac_abort<T>(
    party: &mut Party,
    key: &KeyShare,
    res: Result<T, Abort>,
) -> Result<T, Abort> {
    if party.take_unreported_mac_abort() {
        let _ = key.state.record_mac_abort();
    }
    res
}

/// Shared prefix state (zeroizes boundary/retained shares on drop).
pub struct Prefix {
    owner: Vec<u8>,
    pub(crate) l: usize,
    pub(crate) c: usize,
    pub(crate) pv: u64,
    pub(crate) sigs: Vec<u8>,
    pub(crate) top_msg: Vec<u8>,
    pub(crate) cache: HashMap<(usize, u64), Vec<u8>>,
    pub(crate) fors_used: HashSet<u128>,
    pub(crate) boundary_used: HashSet<u128>,
    pub(crate) boundary: HashMap<(u64, u32), Vec<Vec<Lanes>>>,
    pub(crate) retained: HashMap<(usize, u64, u32), Vec<Lanes>>,
    pub(crate) real_used: HashSet<u128>,
}

impl Drop for Prefix {
    fn drop(&mut self) {
        for chains in self.boundary.values_mut() {
            for chain in chains {
                for share in chain {
                    zeroize_lanes(share);
                }
            }
        }
        for shares in self.retained.values_mut() {
            for share in shares {
                zeroize_lanes(share);
            }
        }
    }
}

impl Prefix {
    pub fn value(&self) -> u64 {
        self.pv
    }
    pub fn layers(&self) -> (usize, usize) {
        (self.l, self.c)
    }
    fn validate(&self, key: &KeyShare) -> Result<(), Abort> {
        if self.owner != key.pk() || !valid_prefix(&key.p, self.l, self.c, self.pv, false) {
            return Err(Abort("prefix does not belong to this key/layout"));
        }
        Ok(())
    }
    pub fn lo(&self, p: &Params) -> usize {
        p.d - self.l - self.c
    }
    pub fn top(&self, p: &Params) -> usize {
        p.d - self.l
    }
    pub fn selects(&self, p: &Params, g: u128) -> bool {
        (g >> (self.top(p) * p.hp)) == self.pv as u128
    }
    fn root(&self, p: &Params, pk_seed: &[u8], j: usize, t: u64) -> Vec<u8> {
        slh::xmss_root_auth(p, &self.cache[&(j, t)], pk_seed, j as u32, t, 0).0
    }
}

fn begin_prefix(key: &KeyShare, pre: &Prefix, mode: SigningMode) -> Result<(), Abort> {
    pre.validate(key)?;
    let budget = max_counter(pre.l, key.p.hp);
    key.state.begin(mode, Some((pre.l, pre.c)), budget)
}

fn checked_signature(
    party: &mut Party,
    key: &KeyShare,
    mp: &[u8],
    sig: Vec<u8>,
) -> Result<Vec<u8>, Abort> {
    if sig.len() != sig_bytes(&key.p) || !slh::slh_verify_internal(&key.p, mp, &sig, &key.pk()) {
        return party.fail("post-sign FIPS 205 verification failed");
    }
    Ok(sig)
}

fn frame_pure_msg(party: &mut Party, m: &[u8], ctx: &[u8]) -> Result<Vec<u8>, Abort> {
    pure_message(m, ctx).map_err(|_| {
        let _ = party.fail::<()>("context exceeds 255 bytes");
        Abort("context exceeds 255 bytes")
    })
}

fn verify_opt_rand_agreement(
    party: &mut Party,
    pk_seed: &[u8],
    opt_rand: &[u8],
) -> Result<(), Abort> {
    let mut hasher = Shake256::default();
    hasher.update(b"Aker/opt_rand/v2");
    hasher.update(pk_seed);
    hasher.update(opt_rand);
    let mut digest = Zeroizing::new([0u8; 32]);
    hasher.finalize_xof_into(&mut *digest);
    let mine = Zeroizing::new(
        digest
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_le_bytes(*c))
            .collect::<Vec<u64>>(),
    );
    let theirs = Zeroizing::new(party.exchange_plain(mine.to_vec(), 4)?);
    let mut peer_bytes = Zeroizing::new([0u8; 32]);
    for (i, w) in theirs.iter().enumerate() {
        peer_bytes[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    let ok: bool = digest.as_slice().ct_eq(peer_bytes.as_slice()).into();
    if !ok {
        return party.fail("peer opt_rand mismatch");
    }
    Ok(())
}

/// Standard two-party FIPS 205 pure signing (Alg. 22).
///
/// - When `opt_rand` is `None` (hedged signing), both parties jointly generate an agreed
///   uniform `n`-byte `opt_rand` via `open_rho(party, key.p.n)`.
/// - When `opt_rand` is `Some(bytes)` (deterministic signing such as `Some(key.pk_seed())`
///   or pre-agreed hedging bytes), both parties verify agreement via a SHAKE256 echo digest
///   before `mpc_prf_msg` so mismatched inputs fail cleanly without triggering a spurious
///   MAC check failure.
pub fn sign_standard(
    party: &mut Party,
    key: &KeyShare,
    m: &[u8],
    ctx: &[u8],
    opt_rand: Option<&[u8]>,
) -> Result<Vec<u8>, Abort> {
    let mp = frame_pure_msg(party, m, ctx)?;
    let n = key.p.n;
    if let Some(orand) = opt_rand {
        if orand.len() != n {
            return party.fail("opt_rand must have n bytes");
        }
    }
    key.state.begin(SigningMode::Standard, None, 1)?;
    let res = (|| {
        let agreed_opt_rand = Zeroizing::new(match opt_rand {
            None => open_rho(party, n)?,
            Some(orand) => {
                verify_opt_rand_agreement(party, &key.pk_seed, orand)?;
                orand.to_vec()
            }
        });
        let r = mpc_prf_msg(party, &key.sk_prf, n, &agreed_opt_rand, &mp)?;
        let r = open_bytes(party, &[r])?.pop().unwrap();
        sign_with_r(party, key, &mp, &r, None)
    })();
    track_mac_abort(party, key, res)
}

pub(crate) fn sign_with_r(
    party: &mut Party,
    key: &KeyShare,
    mp: &[u8],
    r: &[u8],
    pre: Option<&Prefix>,
) -> Result<Vec<u8>, Abort> {
    let p = key.p;
    if r.len() != p.n {
        return party.fail("randomizer must have n bytes");
    }
    if let Some(pre) = pre {
        pre.validate(key)?;
    }
    let l = len(&p);
    let ps = key.pk_seed.clone();
    let digest = slh::h_msg(&p, r, &key.pk_seed, &key.pk_root, mp);
    let (md, idx_tree, idx_leaf) = split_digest(&p, &digest);
    let (pl, pc) = match pre {
        Some(x) => (x.l, x.c),
        None => (0, 0),
    };
    let lo = p.d - pl - pc;
    let top = p.d - pl;
    let path = path(&p, idx_tree, idx_leaf);
    let indices = base_2b(&md, p.a, p.k);
    let mut jobs = Vec::new();
    for (i, &idx) in indices.iter().enumerate().take(p.k) {
        for j in 0..(1usize << p.a) {
            jobs.push(fors_job(
                idx_tree,
                idx_leaf,
                ((i << p.a) + j) as u32,
                j as u32 == idx,
            ));
        }
    }
    let fors_n = jobs.len();
    let full = vec![(W - 1) as u32; l];
    let mut start = vec![0usize; p.d];
    for j in 0..lo {
        start[j] = jobs.len();
        let (t, lf) = path[j];
        for kp in 0..(1u32 << p.hp) {
            jobs.extend(wots_jobs(&p, j as u32, t, kp, &full, kp == lf));
        }
    }
    for j in lo..top {
        start[j] = jobs.len();
        let (t, lf) = path[j];
        if j > lo {
            let msg = pre.unwrap().root(&p, &ps, j - 1, path[j - 1].0);
            jobs.extend(wots_jobs(
                &p,
                j as u32,
                t,
                lf,
                &wots_digits(&p, &msg),
                false,
            ));
        } else {
            jobs.extend(wots_jobs(&p, j as u32, t, lf, &full, true));
        }
    }
    let vals = sweep(party, key, &jobs)?;
    let mut to_open = Vec::new();
    for val in vals.iter().take(fors_n) {
        to_open.push(val[1].clone().unwrap());
    }
    for val in vals.iter().skip(fors_n).take(lo * (l << p.hp)) {
        to_open.push(val.last().unwrap().clone().unwrap());
    }
    let opened = open_bytes(party, &to_open)?;
    let mut roots = Vec::new();
    let mut fors_auth = Vec::new();
    for i in 0..p.k {
        let leaves: Vec<u8> = opened[i << p.a..(i + 1) << p.a].concat();
        let (root, auth) =
            slh::fors_root_auth(&p, &leaves, &ps, idx_tree, idx_leaf, i as u32, indices[i]);
        roots.extend(root);
        fors_auth.push(auth);
    }
    let mut msg = slh::fors_pk_from_roots(&p, &roots, &ps, idx_tree, idx_leaf);
    let mut claims: Vec<Claim> = Vec::new();
    let mut sel = Vec::new();
    for i in 0..p.k {
        sel.push(vals[(i << p.a) + indices[i] as usize][0].clone().unwrap());
    }
    let mut auths = Vec::new();
    for j in 0..top {
        let (t, lf) = path[j];
        claims.push(((j, t, lf), msg.clone()));
        let leaves = if j < lo {
            let base = fors_n + j * (l << p.hp);
            leaves_from_ends(&p, &ps, j as u32, t, &opened[base..base + (l << p.hp)])
        } else {
            pre.unwrap().cache[&(j, t)].clone()
        };
        let (root, auth) = slh::xmss_root_auth(&p, &leaves, &ps, j as u32, t, lf);
        auths.push(auth);
        let dg = wots_digits(&p, &msg);
        let st = start[j] + if j < lo { (lf as usize) * l } else { 0 };
        for c in 0..l {
            let v = if j <= lo {
                vals[st + c][dg[c] as usize].clone()
            } else {
                vals[st + c].last().unwrap().clone()
            };
            match v {
                Some(v) => sel.push(v),
                None => return party.fail("missing chain value"),
            }
        }
        msg = root;
    }
    if let Some(x) = pre {
        if msg != x.top_msg {
            return party.fail("lower root does not match the prefix");
        }
    }
    key.state.reserve(&claims)?;
    verify_fors_selections(party, key, &sel[..p.k], idx_tree, idx_leaf, &indices)?;
    verify_wots_selections(party, key, &sel[p.k..], &claims)?;
    let sv = open_bytes(party, &sel)?;
    let mut sig = r.to_vec();
    for i in 0..p.k {
        sig.extend(&sv[i]);
        sig.extend(&fors_auth[i]);
    }
    for j in 0..top {
        for c in 0..l {
            sig.extend(&sv[p.k + j * l + c]);
        }
        sig.extend(&auths[j]);
    }
    if let Some(x) = pre {
        sig.extend(&x.sigs);
    }
    checked_signature(party, key, mp, sig)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Usage {
    Fors,
    Boundary,
}

fn usage_id(p: &Params, pre: &Prefix, g: u128, u: Usage) -> u128 {
    match u {
        Usage::Fors => g,
        Usage::Boundary => g >> (pre.lo(p) * p.hp),
    }
}

fn usable(p: &Params, key: &KeyShare, pre: &Prefix, mp: &[u8], r: &[u8], u: Usage) -> Option<u128> {
    let digest = slh::h_msg(p, r, &key.pk_seed, &key.pk_root, mp);
    let (_, t, lf) = split_digest(p, &digest);
    let g = g_index(p, t, lf);
    let id = usage_id(p, pre, g, u);
    let b = g >> (pre.lo(p) * p.hp);
    let used = match u {
        Usage::Fors => pre.fors_used.contains(&id) || pre.boundary_used.contains(&b),
        Usage::Boundary => pre.boundary_used.contains(&id) || pre.real_used.contains(&b),
    };
    if pre.selects(p, g) && !used {
        Some(id)
    } else {
        None
    }
}

fn record_use(p: &Params, pre: &mut Prefix, id: u128, u: Usage) {
    match u {
        Usage::Fors => {
            pre.fors_used.insert(id);
            pre.real_used.insert(id >> (pre.lo(p) * p.hp));
        }
        Usage::Boundary => {
            pre.boundary_used.insert(id);
        }
    }
}

/// Open a jointly random value of `bytes` bytes (must be a multiple of 8).
pub fn open_rho(party: &mut Party, bytes: usize) -> Result<Vec<u8>, Abort> {
    assert_eq!(bytes % 8, 0);
    let rho = party.joint_random(bytes / 8)?;
    Ok(open_bytes(party, &[rho])?.pop().unwrap())
}

/// Joint-seed randomizer agreement:
/// ALWAYS opens a 32-byte (256-bit) joint seed via `joint_seed_len()` regardless of `p.n`,
/// and derives candidates via `candidate(p.n, &key.pk_seed, &seed, c)` (domain tag "Aker/R/v2").
pub(crate) fn agree_randomizer(
    party: &mut Party,
    key: &KeyShare,
    pre: &mut Prefix,
    mp: &[u8],
    u: Usage,
) -> Result<(Vec<u8>, u64, usize), Abort> {
    let p = key.p;
    let seed_len = joint_seed_len();
    let seed = Zeroizing::new(open_rho(party, seed_len)?);
    let bound = max_counter(pre.l, p.hp);
    let (r, trials) = if party.id() == 0 {
        let block = 1u64 << 14;
        let mut ctr = 0u64;
        let hit = loop {
            if ctr >= bound {
                break None;
            }
            let end = (ctr + block).min(bound);
            let pre_ref: &Prefix = pre;
            let found = (ctr..end).into_par_iter().find_first(|&c| {
                usable(
                    &p,
                    key,
                    pre_ref,
                    mp,
                    &candidate(p.n, &key.pk_seed, &seed, c),
                    u,
                )
                .is_some()
            });
            if found.is_some() {
                break found;
            }
            ctr = end;
        };
        let Some(c) = hit else {
            party.send_plain(vec![1, 0])?;
            return party.fail("no usable randomizer within the counter bound");
        };
        party.send_plain(vec![0, c])?;
        if party.recv_plain(1)? != vec![1] {
            return party.fail("peer rejected the randomizer");
        }
        (candidate(p.n, &key.pk_seed, &seed, c), c + 1)
    } else {
        let w = party.recv_plain_long(2)?;
        if w.len() != 2 || w[0] > 1 {
            return party.fail("malformed randomizer message");
        }
        if w[0] == 1 {
            return party.fail("peer found no usable randomizer");
        }
        let c = w[1];
        let r = candidate(p.n, &key.pk_seed, &seed, c);
        let ok = c < bound && usable(&p, key, pre, mp, &r, u).is_some();
        party.send_plain(vec![ok as u64])?;
        if !ok {
            return party.fail("randomizer rejected by verifier");
        }
        (r, c + 1)
    };
    let id = usable(&p, key, pre, mp, &r, u).expect("checked above");
    record_use(&p, pre, id, u);
    Ok((r, trials, seed.len()))
}

/// Prefix signing with public-key caching (FIPS 205 pure signing).
pub fn sign_prefix_cached(
    party: &mut Party,
    key: &KeyShare,
    pre: &mut Prefix,
    m: &[u8],
    ctx: &[u8],
) -> Result<Vec<u8>, Abort> {
    let mp = frame_pure_msg(party, m, ctx)?;
    begin_prefix(key, pre, SigningMode::Cached)?;
    let res = (|| {
        let (r, _, _) = agree_randomizer(party, key, pre, &mp, Usage::Fors)?;
        sign_with_r(party, key, &mp, &r, Some(pre))
    })();
    track_mac_abort(party, key, res)
}

pub fn hgen(n: usize, rho: &[u8], pk_seed: &[u8], mp: &[u8], r: &[u8], ad: &[u8; 32]) -> Vec<u8> {
    let mut hasher = Shake256::default();
    hasher.update(b"Aker/Hgen/v2");
    hasher.update(rho);
    hasher.update(pk_seed);
    hasher.update(r);
    hasher.update(ad);
    hasher.update(mp);
    let mut out = vec![0u8; n];
    hasher.finalize_xof_into(&mut out);
    out
}

#[allow(clippy::too_many_arguments)]
pub fn sample_lower(
    p: &Params,
    pk_seed: &[u8],
    rho: &[u8],
    mp: &[u8],
    r: &[u8],
    md: &[u8],
    idx_tree: u64,
    idx_leaf: u32,
    b: usize,
) -> (Vec<u8>, Vec<u8>) {
    let n = p.n;
    let indices = base_2b(md, p.a, p.k);
    let mut fs = Vec::new();
    for (i, &idx) in indices.iter().enumerate().take(p.k) {
        let g = ((i << p.a) as u32) + idx;
        fs.extend(hgen(
            n,
            rho,
            pk_seed,
            mp,
            r,
            &slh::fors_prf_adrs(idx_tree, idx_leaf, g),
        ));
        for j in 0..p.a {
            let s = (idx >> j) ^ 1;
            let gi = ((i as u32) << (p.a - j)) | s;
            fs.extend(hgen(
                n,
                rho,
                pk_seed,
                mp,
                r,
                &slh::fors_tree_adrs(idx_tree, idx_leaf, j as u32, gi),
            ));
        }
    }
    let mut msg = slh::fors_pk_from_sig(p, &fs, md, pk_seed, idx_tree, idx_leaf);
    let mut out = fs;
    for j in 0..b {
        let (t, lf) = slh::path_at(p, idx_tree, idx_leaf, j);
        let dg = wots_digits(p, &msg);
        let mut sig = Vec::new();
        for (c, &d) in dg.iter().enumerate().take(len(p)) {
            let mut a = slh::wots_hash_adrs(j as u32, t, lf, c as u32);
            set_hash(&mut a, d);
            sig.extend(hgen(n, rho, pk_seed, mp, r, &a));
        }
        for z in 0..p.hp {
            let mut a = new_adrs(j as u32, t, TREE);
            set_tree_height(&mut a, z as u32);
            set_tree_index(&mut a, (lf >> z) ^ 1);
            sig.extend(hgen(n, rho, pk_seed, mp, r, &a));
        }
        msg = slh::xmss_pk_from_sig(p, lf, &sig, &msg, pk_seed, j as u32, t);
        out.extend(sig);
    }
    (out, msg)
}

/// Hybrid OTS signing (FIPS 205 pure signing).
/// `begin_prefix` calls verified `KeyState::begin`, which rejects `c == 0`
/// before mutating mode or layout.
pub fn sign_hybrid_ots(
    party: &mut Party,
    key: &KeyShare,
    pre: &mut Prefix,
    m: &[u8],
    ctx: &[u8],
) -> Result<Vec<u8>, Abort> {
    let mp = frame_pure_msg(party, m, ctx)?;
    begin_prefix(key, pre, SigningMode::Hybrid)?;
    let res = (|| {
        let p = key.p;
        let ps = key.pk_seed.clone();
        let (r, _, _) = agree_randomizer(party, key, pre, &mp, Usage::Boundary)?;
        let rho = Zeroizing::new(open_rho(party, joint_seed_len())?);
        let digest = slh::h_msg(&p, &r, &ps, &key.pk_root, &mp);
        let (md, idx_tree, idx_leaf) = split_digest(&p, &digest);
        let (lo, top) = (pre.lo(&p), pre.top(&p));
        let (lower, mb) = sample_lower(&p, &ps, &rho, &mp, &r, &md, idx_tree, idx_leaf, lo);
        let path = path(&p, idx_tree, idx_leaf);
        let mut jobs = Vec::new();
        let mut claims: Vec<Claim> = Vec::new();
        let mut auths = Vec::new();
        let mut msg = mb;
        for j in lo..top {
            let (t, lf) = path[j];
            claims.push(((j, t, lf), msg.clone()));
            let dg = wots_digits(&p, &msg);
            jobs.extend(wots_jobs(&p, j as u32, t, lf, &dg, false));
            let (root, auth) = slh::xmss_root_auth(&p, &pre.cache[&(j, t)], &ps, j as u32, t, lf);
            auths.push(auth);
            msg = root;
        }
        if msg != pre.top_msg {
            return party.fail("lower root does not match the prefix");
        }
        let vals = sweep(party, key, &jobs)?;
        let sel: Vec<Lanes> = vals
            .iter()
            .map(|v| v.last().unwrap().clone().unwrap())
            .collect();
        key.state.reserve(&claims)?;
        verify_wots_selections(party, key, &sel, &claims)?;
        let sv = open_bytes(party, &sel)?;
        let ln = len(&p);
        let mut sig = r.clone();
        sig.extend(lower);
        for (k, _) in (lo..top).enumerate() {
            for c in 0..ln {
                sig.extend(&sv[k * ln + c]);
            }
            sig.extend(&auths[k]);
        }
        sig.extend(&pre.sigs);
        checked_signature(party, key, &mp, sig)
    })();
    track_mac_abort(party, key, res)
}

/// Prefix with one-time subtrees (FIPS 205 pure signing).
/// Removed boundary chains are wrapped in the `ZeroizingChains` RAII guard, and
/// `begin_prefix` validates `c > 0` before pinning mode or layout.
pub fn sign_prefix_ots(
    party: &mut Party,
    key: &KeyShare,
    pre: &mut Prefix,
    m: &[u8],
    ctx: &[u8],
) -> Result<Vec<u8>, Abort> {
    let mp = frame_pure_msg(party, m, ctx)?;
    begin_prefix(key, pre, SigningMode::PrefixOts)?;
    let res = (|| {
        let p = key.p;
        let ps = key.pk_seed.clone();
        let (r, _, _) = agree_randomizer(party, key, pre, &mp, Usage::Boundary)?;
        let rho = Zeroizing::new(open_rho(party, joint_seed_len())?);
        let digest = slh::h_msg(&p, &r, &ps, &key.pk_root, &mp);
        let (md, idx_tree, idx_leaf) = split_digest(&p, &digest);
        let (lo, top) = (pre.lo(&p), pre.top(&p));
        let (lower, mb) = sample_lower(&p, &ps, &rho, &mp, &r, &md, idx_tree, idx_leaf, lo);
        let path = path(&p, idx_tree, idx_leaf);
        let ln = len(&p);
        let mut sel = Vec::new();
        let mut claims: Vec<Claim> = Vec::new();
        let mut auths = Vec::new();
        let (tb, lb) = path[lo];
        let Some(raw_chains) = pre.boundary.remove(&(tb, lb)) else {
            return party.fail("boundary leaf material missing or used");
        };
        let chains = ZeroizingChains(raw_chains);
        let dg = wots_digits(&p, &mb);
        for c in 0..ln {
            sel.push(chains.0[c][dg[c] as usize].clone());
        }
        let mut msg = mb;
        for j in lo..top {
            let (t, lf) = path[j];
            claims.push(((j, t, lf), msg.clone()));
            let (root, auth) = slh::xmss_root_auth(&p, &pre.cache[&(j, t)], &ps, j as u32, t, lf);
            auths.push(auth);
            if j > lo {
                let Some(v) = pre.retained.get(&(j, t, lf)) else {
                    return party.fail("retained material missing");
                };
                sel.extend(v.iter().cloned());
            }
            msg = root;
        }
        if msg != pre.top_msg {
            return party.fail("lower root does not match the prefix");
        }
        key.state.reserve(&claims)?;
        verify_wots_selections(party, key, &sel, &claims)?;
        let sv = open_bytes(party, &sel)?;
        let mut sig = r.clone();
        sig.extend(lower);
        for k in 0..(top - lo) {
            for c in 0..ln {
                sig.extend(&sv[k * ln + c]);
            }
            sig.extend(&auths[k]);
        }
        sig.extend(&pre.sigs);
        checked_signature(party, key, &mp, sig)
    })();
    track_mac_abort(party, key, res)
}

/// Durable, fail-closed prefix-allocation record with collision-free `.lock` / `.tmp.<pid>` naming.
pub struct PrefixRecord {
    path: std::path::PathBuf,
    lock_timeout: std::time::Duration,
}

pub const DEFAULT_LOCK_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

impl PrefixRecord {
    fn lock_path(&self) -> std::path::PathBuf {
        append_suffix(&self.path, ".lock")
    }

    pub fn create(path: impl Into<std::path::PathBuf>, l: usize) -> std::io::Result<PrefixRecord> {
        use std::io::Write;
        let rec = PrefixRecord {
            path: path.into(),
            lock_timeout: DEFAULT_LOCK_TIMEOUT,
        };
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(rec.lock_path())?;
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&rec.path)?;
        write!(f, "{l} 0")?;
        f.sync_all()?;
        sync_dir(&rec.path)?;
        Ok(rec)
    }

    pub fn open(path: impl Into<std::path::PathBuf>) -> PrefixRecord {
        PrefixRecord {
            path: path.into(),
            lock_timeout: DEFAULT_LOCK_TIMEOUT,
        }
    }

    pub fn with_lock_timeout(mut self, t: std::time::Duration) -> PrefixRecord {
        self.lock_timeout = t;
        self
    }

    fn lock(&self) -> Result<std::fs::File, Abort> {
        let f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(self.lock_path())
            .map_err(|_| Abort("prefix record lock missing"))?;
        let deadline = std::time::Instant::now() + self.lock_timeout;
        loop {
            match f.try_lock() {
                Ok(()) => return Ok(f),
                Err(std::fs::TryLockError::WouldBlock) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(_) => return Err(Abort("prefix record lock")),
            }
        }
    }

    pub(crate) fn load(&self) -> Result<(usize, u64), Abort> {
        let s = std::fs::read_to_string(&self.path)
            .map_err(|_| Abort("prefix record missing or unreadable"))?;
        let mut it = s.split_whitespace();
        let l = it
            .next()
            .and_then(|x| x.parse().ok())
            .ok_or(Abort("prefix record corrupt"))?;
        let n = it
            .next()
            .and_then(|x| x.parse().ok())
            .ok_or(Abort("prefix record corrupt"))?;
        if it.next().is_some() {
            return Err(Abort("prefix record corrupt"));
        }
        Ok((l, n))
    }

    fn store(&self, l: usize, v: u64) -> Result<(), Abort> {
        use std::io::Write;
        let e = |_| Abort("prefix record write");
        let tmp = unique_tmp_path(&self.path);
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(e)?;
        write!(f, "{l} {v}").map_err(e)?;
        f.sync_all().map_err(e)?;
        std::fs::rename(&tmp, &self.path).map_err(e)?;
        sync_dir(&self.path).map_err(e)?;
        Ok(())
    }
}

fn sync_dir(path: &std::path::Path) -> std::io::Result<()> {
    let d = path
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(std::path::Path::new("."));
    std::fs::File::open(d)?.sync_all()
}

/// Agree on a fresh prefix using the formally verified `allocate_prefix_next`.
pub fn allocate_prefix(
    party: &mut Party,
    rec: &PrefixRecord,
    l: usize,
    p: &Params,
) -> Result<u64, Abort> {
    if !valid_params(p) || l == 0 || l >= p.d {
        return party.fail("invalid prefix parameters");
    }
    let local = |rec: &PrefixRecord, l: usize| -> Result<(std::fs::File, u64), Abort> {
        let f = rec.lock()?;
        let (rl, n) = rec.load()?;
        if rl != l {
            return Err(Abort("prefix record is for another L"));
        }
        Ok((f, n))
    };
    let parse = |o: Vec<u64>| -> Result<u64, Abort> {
        if o.len() != 2 || o[0] > 1 || (o[0] == 1 && o[1] != 0) {
            return Err(Abort("malformed prefix allocation message"));
        }
        if o[0] == 1 {
            return Err(Abort("peer refused prefix allocation"));
        }
        Ok(o[1])
    };
    let (guard, mine, theirs) = if party.id() == 0 {
        let (g, mine) = match local(rec, l) {
            Ok(x) => x,
            Err(e) => {
                party.send_plain(vec![1, 0])?;
                return Err(e);
            }
        };
        party.send_plain(vec![0, mine])?;
        let theirs = parse(party.recv_plain(2)?)?;
        (g, mine, theirs)
    } else {
        let theirs = parse(party.recv_plain(2)?)?;
        let (g, mine) = match local(rec, l) {
            Ok(x) => x,
            Err(e) => {
                party.send_plain(vec![1, 0])?;
                return Err(e);
            }
        };
        party.send_plain(vec![0, mine])?;
        (g, mine, theirs)
    };
    let pv = allocate_prefix_next(mine, theirs, l, p.hp).map_err(|e| match e {
        PrefixAllocError::InvalidParams => Abort("invalid prefix parameters"),
        PrefixAllocError::PeerSkipTooLarge => Abort("peer prefix skip exceeds bound"),
        PrefixAllocError::PrefixesExhausted => Abort("all prefixes of this length are allocated"),
    })?;
    let next = pv.checked_add(1).ok_or(Abort("prefix counter overflow"))?;
    rec.store(l, next)?;
    drop(guard);
    Ok(pv)
}

/// Prepare a fresh allocated prefix on shares.
pub fn prepare_prefix(
    party: &mut Party,
    key: &KeyShare,
    rec: &PrefixRecord,
    l: usize,
    c: usize,
    reserve: bool,
) -> Result<Prefix, Abort> {
    if !valid_prefix(&key.p, l, c, 0, reserve) {
        return party.fail("invalid prefix parameters");
    }
    let pv = allocate_prefix(party, rec, l, &key.p)?;
    let res = prepare_prefix_with_pv(party, key, l, c, pv, reserve);
    track_mac_abort(party, key, res)
}

pub(crate) fn prepare_prefix_with_pv(
    party: &mut Party,
    key: &KeyShare,
    l: usize,
    c: usize,
    pv: u64,
    reserve: bool,
) -> Result<Prefix, Abort> {
    let p = key.p;
    let ln = len(&p);
    let ps = key.pk_seed.clone();
    if !valid_prefix(&p, l, c, pv, reserve) {
        return party.fail("invalid prefix parameters");
    }
    key.state.prefix(l, c, pv)?;
    let top = p.d - l;
    let lo = top - c;
    let mut trees: Vec<(usize, u64, bool)> = Vec::new();
    for j in lo..top {
        let sh = (top - 1 - j) * p.hp;
        for t in ((pv as u128) << sh)..(((pv as u128) + 1) << sh) {
            trees.push((j, t as u64, reserve));
        }
    }
    if c == 0 {
        trees.push((top - 1, pv, false));
    }
    let g0 = (pv as u128) << (top * p.hp);
    let path = path(&p, (g0 >> p.hp) as u64, (g0 & ((1u128 << p.hp) - 1)) as u32);
    let full = vec![(W - 1) as u32; ln];
    let mut jobs = Vec::new();
    for &(j, t, ka) in &trees {
        for kp in 0..(1u32 << p.hp) {
            jobs.extend(wots_jobs(&p, j as u32, t, kp, &full, ka));
        }
    }
    let nt = trees.len();
    for (j, &(t, lf)) in path.iter().enumerate().take(p.d).skip(top) {
        for kp in 0..(1u32 << p.hp) {
            jobs.extend(wots_jobs(&p, j as u32, t, kp, &full, kp == lf));
        }
    }
    let vals = sweep(party, key, &jobs)?;
    let ends: Vec<Lanes> = vals
        .iter()
        .map(|v| v.last().unwrap().clone().unwrap())
        .collect();
    let ends = open_bytes(party, &ends)?;
    let per = ln << p.hp;
    let mut cache = HashMap::new();
    for (q, &(j, t, _)) in trees.iter().enumerate() {
        cache.insert(
            (j, t),
            leaves_from_ends(&p, &ps, j as u32, t, &ends[q * per..(q + 1) * per]),
        );
    }
    let top_msg = slh::xmss_root_auth(&p, &cache[&(top - 1, pv)], &ps, (top - 1) as u32, pv, 0).0;
    let mut msg = top_msg.clone();
    let mut claims: Vec<Claim> = Vec::new();
    let mut sel = Vec::new();
    let mut auths = Vec::new();
    for (k, j) in (top..p.d).enumerate() {
        let (t, lf) = path[j];
        claims.push(((j, t, lf), msg.clone()));
        let base = (nt + k) * per;
        let leaves = leaves_from_ends(&p, &ps, j as u32, t, &ends[base..base + per]);
        let (root, auth) = slh::xmss_root_auth(&p, &leaves, &ps, j as u32, t, lf);
        auths.push(auth);
        let dg = wots_digits(&p, &msg);
        for ch in 0..ln {
            sel.push(
                vals[base + (lf as usize) * ln + ch][dg[ch] as usize]
                    .clone()
                    .unwrap(),
            );
        }
        msg = root;
    }
    if msg != key.pk_root {
        return party.fail("prefix path does not reach PK.root");
    }
    key.state.reserve(&claims)?;
    verify_wots_selections(party, key, &sel, &claims)?;
    let sv = open_bytes(party, &sel)?;
    let mut sigs = Vec::new();
    for k in 0..l {
        for ch in 0..ln {
            sigs.extend(&sv[k * ln + ch]);
        }
        sigs.extend(&auths[k]);
    }
    let mut pre = Prefix {
        owner: key.pk(),
        l,
        c,
        pv,
        sigs,
        top_msg,
        cache,
        fors_used: HashSet::new(),
        boundary_used: HashSet::new(),
        boundary: HashMap::new(),
        retained: HashMap::new(),
        real_used: HashSet::new(),
    };
    if reserve {
        for (q, &(j, t, _)) in trees.iter().enumerate() {
            for kp in 0..(1u32 << p.hp) {
                let base = q * per + (kp as usize) * ln;
                if j == lo {
                    let chains: Vec<Vec<Lanes>> = (0..ln)
                        .map(|ch| vals[base + ch].iter().map(|v| v.clone().unwrap()).collect())
                        .collect();
                    pre.boundary.insert((t, kp), chains);
                } else {
                    let child = ((t as u128) << p.hp | kp as u128) as u64;
                    let dg = wots_digits(&p, &pre.root(&p, &ps, j - 1, child));
                    let v: Vec<Lanes> = (0..ln)
                        .map(|ch| vals[base + ch][dg[ch] as usize].clone().unwrap())
                        .collect();
                    pre.retained.insert((j, t, kp), v);
                }
            }
        }
    }
    Ok(pre)
}

#[cfg(test)]
pub(crate) fn test_prepare_prefix_clear(
    party: &mut Party,
    key: &KeyShare,
    l: usize,
    c: usize,
    pv: u64,
) -> Result<Prefix, Abort> {
    let p = key.p;
    let o = Zeroizing::new(open_bytes(party, std::slice::from_ref(&key.sk_seed))?);
    let sk_seed = &o[0];
    let ps = &key.pk_seed;
    let top = p.d - l;
    let lo = top - c;
    let mut cache = HashMap::new();
    let mut list = Vec::new();
    for j in lo..top {
        let sh = (top - 1 - j) * p.hp;
        for t in ((pv as u128) << sh)..(((pv as u128) + 1) << sh) {
            list.push((j, t as u64));
        }
    }
    if c == 0 {
        list.push((top - 1, pv));
    }
    let leaves: Vec<Vec<u8>> = list
        .par_iter()
        .map(|&(j, t)| slh::xmss_leaves(&p, sk_seed, ps, j as u32, t))
        .collect();
    for (k, &(j, t)) in list.iter().enumerate() {
        cache.insert((j, t), leaves[k].clone());
    }
    let top_msg = slh::xmss_root_auth(&p, &cache[&(top - 1, pv)], ps, (top - 1) as u32, pv, 0).0;
    let g0 = (pv as u128) << (top * p.hp);
    let path = path(&p, (g0 >> p.hp) as u64, (g0 & ((1u128 << p.hp) - 1)) as u32);
    let mut msg = top_msg.clone();
    let mut sigs = Vec::new();
    for (j, &(t, lf)) in path.iter().enumerate().take(p.d).skip(top) {
        let s = slh::xmss_sign(&p, &msg, sk_seed, lf, ps, j as u32, t);
        msg = slh::xmss_pk_from_sig(&p, lf, &s, &msg, ps, j as u32, t);
        sigs.extend(s);
    }
    Ok(Prefix {
        owner: key.pk(),
        l,
        c,
        pv,
        sigs,
        top_msg,
        cache,
        fors_used: HashSet::new(),
        boundary_used: HashSet::new(),
        boundary: HashMap::new(),
        retained: HashMap::new(),
        real_used: HashSet::new(),
    })
}
