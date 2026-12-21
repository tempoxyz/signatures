//! SLH-DSA MPC building blocks and two-party key generation.
use crate::driver::net::Abort;
use crate::driver::party::{
    const_state, lanes_to_kstate, take_lanes, xor_into, Party, ZeroizingKState, ZeroizingKStates,
};
use crate::driver::rollback::RollbackGuard;
use crate::driver::state::{Claim, GuardedKeyState};
use ctutils::CtEq;
use slh_dsa_aker_core::adrs::*;
use slh_dsa_aker_core::encode::{bytes_to_lanes, lanes_to_bytes, wots_digits};
use slh_dsa_aker_core::mpc_keccak::{self as mk, KState};
use slh_dsa_aker_core::params::*;
use slh_dsa_aker_core::share::{self, Lanes};
use slh_dsa_aker_core::slh_core as slh;
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

/// Non-clonable two-party SLH-DSA signing capability (zeroized on drop via `Lanes`).
pub struct KeyShare {
    pub(crate) p: Params,
    pub(crate) sk_seed: Lanes,
    pub(crate) sk_prf: Lanes,
    pub(crate) pk_seed: Vec<u8>,
    pub(crate) pk_root: Vec<u8>,
    pub(crate) state: GuardedKeyState,
}

impl KeyShare {
    pub fn params(&self) -> Params {
        self.p
    }
    pub fn pk_seed(&self) -> &[u8] {
        &self.pk_seed
    }
    pub fn pk_root(&self) -> &[u8] {
        &self.pk_root
    }
    pub fn pk(&self) -> Vec<u8> {
        let mut v = self.pk_seed.clone();
        v.extend_from_slice(&self.pk_root);
        v
    }
    pub fn is_retired(&self) -> bool {
        self.state.is_retired()
    }
    pub fn mac_aborts(&self) -> u64 {
        self.state.mac_aborts()
    }
}

pub fn block_lanes(bytes: &[u8]) -> [u64; 25] {
    let mut b = Zeroizing::new([0u8; 200]);
    b[..bytes.len()].copy_from_slice(bytes);
    let l = Zeroizing::new(bytes_to_lanes(&*b, 25));
    let mut out = [0u64; 25];
    out.copy_from_slice(&l[..25]);
    out
}

pub fn tweak_state(party: &Party, pk_seed: &[u8], ad: &[u8; 32], x: &Lanes) -> KState {
    mk::tweak_state(
        party.id(),
        party.delta(),
        pk_seed,
        ad,
        &x.bits,
        &x.mac,
        &x.key,
    )
}

fn mpc_thash_deferred(
    party: &mut Party,
    pk_seed: &[u8],
    jobs: &[([u8; 32], &Lanes)],
) -> Result<Vec<Lanes>, Abort> {
    let n8 = pk_seed.len() / 8;
    let states: Vec<_> = jobs
        .iter()
        .map(|(a, x)| tweak_state(party, pk_seed, a, x))
        .collect();
    let out_states = ZeroizingKStates(party.keccak_batch_deferred(states)?);
    Ok(out_states.0.iter().map(|s| take_lanes(s, n8)).collect())
}

pub fn mpc_thash(
    party: &mut Party,
    pk_seed: &[u8],
    jobs: &[([u8; 32], &Lanes)],
) -> Result<Vec<Lanes>, Abort> {
    let n8 = pk_seed.len() / 8;
    let states: Vec<_> = jobs
        .iter()
        .map(|(a, x)| tweak_state(party, pk_seed, a, x))
        .collect();
    let out_states = ZeroizingKStates(party.keccak_batch(states)?);
    Ok(out_states.0.iter().map(|s| take_lanes(s, n8)).collect())
}

pub fn mpc_prf_msg(
    party: &mut Party,
    sk_prf: &Lanes,
    n: usize,
    opt_rand: &[u8],
    m: &[u8],
) -> Result<Lanes, Abort> {
    let mut buf = Zeroizing::new(vec![0u8; n]);
    buf.extend_from_slice(opt_rand);
    buf.extend_from_slice(m);
    buf.push(0x1f);
    while !buf.len().is_multiple_of(136) {
        buf.push(0);
    }
    let last = buf.len() - 1;
    buf[last] ^= 0x80;
    let mut blk0 = Zeroizing::new(block_lanes(&buf[..136]));
    let mut st = ZeroizingKState(const_state(party.id(), party.delta(), &blk0));
    blk0.zeroize();
    xor_into(&mut st.0, sk_prf, 0);
    st = ZeroizingKState(party.keccak_batch_deferred(vec![st.take()])?.pop().unwrap());
    let mut off = 136;
    while off < buf.len() {
        let mut blk = Zeroizing::new(block_lanes(&buf[off..off + 136]));
        let c = share::constant(party.id(), party.delta(), &*blk);
        blk.zeroize();
        let cs = ZeroizingKState(lanes_to_kstate(&c));
        let mut ns = ZeroizingKState(st.take());
        for l in 0..25 {
            ns.0.bits[l] ^= cs.0.bits[l];
        }
        for j in 0..1600 {
            ns.0.mac[j] ^= cs.0.mac[j];
            ns.0.key[j] ^= cs.0.key[j];
        }
        st = ZeroizingKState(party.keccak_batch_deferred(vec![ns.take()])?.pop().unwrap());
        off += 136;
    }
    party.flush_macs()?;
    Ok(take_lanes(&st.0, n / 8))
}

#[derive(Clone)]
pub struct ChainJob {
    pub prf: [u8; 32],
    pub steps: Vec<[u8; 32]>,
    pub keep: Vec<bool>,
}

pub(crate) fn sweep(
    party: &mut Party,
    key: &KeyShare,
    jobs: &[ChainJob],
) -> Result<Vec<Vec<Option<Lanes>>>, Abort> {
    let pk_seed = key.pk_seed.clone();
    let prf_jobs: Vec<([u8; 32], &Lanes)> = jobs.iter().map(|j| (j.prf, &key.sk_seed)).collect();
    let mut cur = mpc_thash_deferred(party, &pk_seed, &prf_jobs)?;
    let mut out: Vec<Vec<Option<Lanes>>> =
        jobs.iter().map(|j| vec![None; j.steps.len() + 1]).collect();
    for (i, j) in jobs.iter().enumerate() {
        if j.keep[0] {
            out[i][0] = Some(cur[i].clone());
        }
    }
    let maxs = jobs.iter().map(|j| j.steps.len()).max().unwrap_or(0);
    for s in 0..maxs {
        let idx: Vec<usize> = (0..jobs.len())
            .filter(|&i| jobs[i].steps.len() > s)
            .collect();
        let batch: Vec<([u8; 32], &Lanes)> =
            idx.iter().map(|&i| (jobs[i].steps[s], &cur[i])).collect();
        let res = mpc_thash_deferred(party, &pk_seed, &batch)?;
        for (k, &i) in idx.iter().enumerate() {
            if jobs[i].keep[s + 1] {
                out[i][s + 1] = Some(res[k].clone());
            }
        }
        for (k, &i) in idx.iter().enumerate() {
            cur[i] = res[k].clone();
        }
    }
    party.flush_macs()?;
    Ok(out)
}

pub fn wots_jobs(
    p: &Params,
    layer: u32,
    tree: u64,
    kp: u32,
    steps: &[u32],
    keep_all: bool,
) -> Vec<ChainJob> {
    (0..len(p))
        .map(|c| {
            let prf = slh::wots_prf_adrs(layer, tree, kp, c as u32);
            let s: Vec<[u8; 32]> = (0..steps[c])
                .map(|j| {
                    let mut a = slh::wots_hash_adrs(layer, tree, kp, c as u32);
                    set_hash(&mut a, j);
                    a
                })
                .collect();
            let mut keep = vec![keep_all; s.len() + 1];
            keep[s.len()] = true;
            ChainJob {
                prf,
                steps: s,
                keep,
            }
        })
        .collect()
}

pub fn fors_job(tree: u64, kp: u32, g: u32, selected: bool) -> ChainJob {
    ChainJob {
        prf: slh::fors_prf_adrs(tree, kp, g),
        steps: vec![slh::fors_tree_adrs(tree, kp, 0, g)],
        keep: vec![selected, true],
    }
}

pub fn to_bytes(v: &[u64]) -> Vec<u8> {
    lanes_to_bytes(v)
}

pub fn open_bytes(party: &mut Party, vals: &[Lanes]) -> Result<Vec<Vec<u8>>, Abort> {
    let mut opened = party.open_auth(vals)?;
    let out = opened.iter().map(|v| lanes_to_bytes(v)).collect();
    for v in &mut opened {
        v.zeroize();
    }
    Ok(out)
}

pub fn leaves_from_ends(
    p: &Params,
    pk_seed: &[u8],
    layer: u32,
    tree: u64,
    ends: &[Vec<u8>],
) -> Vec<u8> {
    let l = len(p);
    let mut out = Vec::new();
    for kp in 0..(1usize << p.hp) {
        let e: Vec<u8> = ends[kp * l..(kp + 1) * l].concat();
        out.extend(slh::wots_pk_from_ends(
            p, &e, pk_seed, layer, tree, kp as u32,
        ));
    }
    out
}

/// Two-party key generation with rollback guard enrollment.
pub fn keygen(
    party: &mut Party,
    p: Params,
    guard: Arc<dyn RollbackGuard>,
) -> Result<KeyShare, Abort> {
    if !valid_params(&p) {
        return party.fail("unsupported SLH-DSA parameters");
    }
    let n8 = p.n / 8;
    let sk_seed = party.joint_random(n8)?;
    let sk_prf = party.joint_random(n8)?;
    let pks = party.joint_random(n8)?;
    let pk_seed = to_bytes(&party.open_auth(&[pks])?[0]);
    let mut key = KeyShare {
        p,
        sk_seed,
        sk_prf,
        pk_seed,
        pk_root: vec![],
        state: GuardedKeyState::default(),
    };
    let layer = (p.d - 1) as u32;
    let full = vec![(W - 1) as u32; len(&p)];
    let mut jobs = Vec::new();
    for kp in 0..(1u32 << p.hp) {
        jobs.extend(wots_jobs(&p, layer, 0, kp, &full, false));
    }
    let vals = sweep(party, &key, &jobs)?;
    let ends: Vec<Lanes> = vals
        .iter()
        .map(|v| v.last().unwrap().clone().unwrap())
        .collect();
    let ends = open_bytes(party, &ends)?;
    let leaves = leaves_from_ends(&p, &key.pk_seed, layer, 0, &ends);
    let (root, _) = slh::xmss_root_auth(&p, &leaves, &key.pk_seed, layer, 0, 0);
    key.pk_root = root;
    key.state = GuardedKeyState::bind(guard, &key.pk(), party.id())?;
    Ok(key)
}

#[cfg(test)]
pub fn test_keygen(party: &mut Party, p: Params) -> Result<KeyShare, Abort> {
    keygen(
        party,
        p,
        Arc::new(crate::driver::rollback::EphemeralGuard::default()),
    )
}

#[cfg(test)]
pub fn test_keygen_fast(party: &mut Party, p: Params) -> Result<KeyShare, Abort> {
    let n8 = p.n / 8;
    let sk_seed = party.joint_random(n8)?;
    let sk_prf = party.joint_random(n8)?;
    let pks = party.joint_random(n8)?;
    let mut o = party.open_auth(&[pks, sk_seed.clone()])?;
    let pk_seed = to_bytes(&o[0]);
    let s = Zeroizing::new(to_bytes(&o[1]));
    for v in &mut o {
        v.zeroize();
    }
    let leaves = slh::xmss_leaves(&p, &s, &pk_seed, (p.d - 1) as u32, 0);
    let (root, _) = slh::xmss_root_auth(&p, &leaves, &pk_seed, (p.d - 1) as u32, 0, 0);
    let mut key = KeyShare {
        p,
        sk_seed,
        sk_prf,
        pk_seed,
        pk_root: root,
        state: GuardedKeyState::default(),
    };
    key.state = GuardedKeyState::bind(
        Arc::new(crate::driver::rollback::EphemeralGuard::default()),
        &key.pk(),
        party.id(),
    )?;
    Ok(key)
}

fn check_shared_equal(
    party: &mut Party,
    key: &KeyShare,
    selected: &[Lanes],
    expected: &[Lanes],
    kind: u32,
) -> Result<bool, Abort> {
    if selected.len() != expected.len() {
        return Ok(false);
    }
    let mut jobs = Vec::new();
    for (i, (a, b)) in selected.iter().zip(expected).enumerate() {
        let mut ad = new_adrs(u32::MAX, u64::MAX, u32::MAX);
        set_keypair(&mut ad, kind);
        set_chain(&mut ad, i as u32);
        jobs.push((ad, a));
        jobs.push((ad, b));
    }
    let digests = mpc_thash(party, &key.pk_seed, &jobs)?;
    let public = open_bytes(party, &digests)?;
    Ok(public
        .as_chunks::<2>()
        .0
        .iter()
        .all(|x| bool::from(x[0].as_slice().ct_eq(x[1].as_slice()))))
}

pub(crate) fn verify_wots_selections(
    party: &mut Party,
    key: &KeyShare,
    selected: &[Lanes],
    claims: &[Claim],
) -> Result<(), Abort> {
    let p = key.p;
    let ln = len(&p);
    if selected.len() != claims.len() * ln {
        return party.fail("WOTS selection shape");
    }
    let mut jobs = Vec::new();
    for ((layer, tree, leaf), message) in claims {
        jobs.extend(wots_jobs(
            &p,
            *layer as u32,
            *tree,
            *leaf,
            &wots_digits(&p, message),
            false,
        ));
    }
    let recomputed = sweep(party, key, &jobs)?;
    let expected: Vec<_> = recomputed
        .iter()
        .map(|v| v.last().unwrap().clone().unwrap())
        .collect();
    if !check_shared_equal(party, key, selected, &expected, 0)? {
        return party.fail("faulted WOTS selection");
    }
    Ok(())
}

pub(crate) fn verify_fors_selections(
    party: &mut Party,
    key: &KeyShare,
    selected: &[Lanes],
    tree: u64,
    leaf: u32,
    indices: &[u32],
) -> Result<(), Abort> {
    let p = key.p;
    if selected.len() != p.k || indices.len() != p.k {
        return party.fail("FORS selection shape");
    }
    let jobs: Vec<_> = (0..p.k)
        .map(|i| fors_job(tree, leaf, ((i << p.a) as u32) + indices[i], true))
        .collect();
    let recomputed = sweep(party, key, &jobs)?;
    let expected: Vec<_> = recomputed.iter().map(|v| v[0].clone().unwrap()).collect();
    if !check_shared_equal(party, key, selected, &expected, 1)? {
        return party.fail("faulted FORS selection");
    }
    Ok(())
}
