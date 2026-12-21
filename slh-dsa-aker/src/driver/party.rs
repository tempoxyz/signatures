//! Two-party Tinier/GMW evaluation driver with a compile-time typestate API wired directly
//! to the formally verified `PartyFsm`.
//!
//! - `Party<Clean>` exposes `open_auth` and `keccak_rounds(self, ...) -> Result<(Vec<KState>, Party<MacPending>), Abort>`.
//! - `Party<MacPending>` intentionally does **NOT** expose `open` or `open_auth` — it ONLY
//!   exposes `verify_macs(self) -> Result<Party<Clean>, Abort>`, making opening shares while
//!   intermediate Keccak round MACs are pending a **compile-time error**.
//! - As defense-in-depth, `open_auth` also consults the formally verified
//!   `PartyFsm::open_auth_step` and `PartyFsm::open_auth_emit_guard` before emitting any share.
use crate::driver::dealer::{
    session_id, zeroize_kstate, zeroize_triples, PartyDealer, PrepSession,
};
use crate::driver::gf_fast::combine_seeded as combine;
use crate::driver::net::{Abort, Net, Stats};
use crate::driver::prg::{os_entropy, Prg};
use ctutils::CtEq;
use rayon::prelude::*;
use slh_dsa_aker_core::mpc_keccak::{self as mk, KState, Triples};
use slh_dsa_aker_core::party_fsm::{FsmError, OpenAuthStep, PartyFsm};
use slh_dsa_aker_core::share::{self, Lanes};
use std::marker::PhantomData;
use zeroize::{Zeroize, Zeroizing};

type Work = (KState, Triples, [u64; 25], [u64; 25], Vec<u64>);

struct ZeroizingWork(Box<Work>);

impl Drop for ZeroizingWork {
    fn drop(&mut self) {
        zeroize_kstate(&mut self.0 .0);
        zeroize_triples(&mut self.0 .1);
        self.0 .2.zeroize();
        self.0 .3.zeroize();
        self.0 .4.zeroize();
    }
}

/// RAII wrapper that wipes a single `KState` share on drop.
pub(crate) struct ZeroizingKState(pub(crate) KState);

impl ZeroizingKState {
    pub(crate) fn take(mut self) -> KState {
        std::mem::replace(&mut self.0, mk::kstate_zero())
    }
}

impl Drop for ZeroizingKState {
    fn drop(&mut self) {
        zeroize_kstate(&mut self.0);
    }
}

/// RAII wrapper that wipes every `KState` share in a vector on drop.
pub(crate) struct ZeroizingKStates(pub(crate) Vec<KState>);

impl ZeroizingKStates {
    pub(crate) fn into_inner(mut self) -> Vec<KState> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ZeroizingKStates {
    fn drop(&mut self) {
        for s in &mut self.0 {
            zeroize_kstate(s);
        }
    }
}

/// Typestate marker indicating all prior MAC obligations have been verified.
#[derive(Debug, Clone, Copy)]
pub struct Clean;

/// Typestate marker indicating intermediate Keccak round MACs are pending verification.
///
/// `Party<MacPending>` does not expose `open` or `open_auth` — callers MUST consume it
/// via [`Party::<MacPending>::verify_macs`] to return to `Party<Clean>` before opening shares.
#[derive(Debug, Clone, Copy)]
pub struct MacPending;

struct PartyInner {
    id: u8,
    delta: Zeroizing<u64>,
    net: Box<dyn Net>,
    dealer: PartyDealer,
    rng: Prg,
    fsm: PartyFsm,
    prev_own: Option<Vec<u64>>,
    next_chal: Option<(u64, u64)>,
    acc_own: u64,
    acc_exp: u64,
    stats: Stats,
    and_gates: u64,
    keccak_calls: u64,
    shard: usize,
    aborted: Option<Abort>,
    prep: Option<PrepSession>,
    next_triples: u64,
    next_bits: u64,
    /// Test-only fault-injection hook (strictly gated behind cfg(test)).
    #[cfg(test)]
    cheat_next_open: bool,
    /// Test-only fault-injection hook: flip 1 bit in Round 0 of the next Keccak batch.
    #[cfg(test)]
    cheat_round0_once: bool,
}

impl Drop for PartyInner {
    fn drop(&mut self) {
        if let Some(p) = &self.prep {
            self.dealer.end_session(p.sid());
        }
        self.delta.zeroize();
        self.acc_own.zeroize();
        self.acc_exp.zeroize();
        if let Some(mut prev) = self.prev_own.take() {
            prev.zeroize();
        }
        if let Some((mut s, mut t)) = self.next_chal.take() {
            s.zeroize();
            t.zeroize();
        }
    }
}

/// Typestate two-party Aker protocol participant.
///
/// Defaults to `Party<Clean>`. Running `keccak_rounds` transitions to `Party<MacPending>`,
/// which can only return to `Party<Clean>` via `verify_macs`.
pub struct Party<S = Clean> {
    inner: PartyInner,
    _state: PhantomData<S>,
}

fn map_fsm_err(e: FsmError) -> &'static str {
    match e {
        FsmError::SessionAborted => "session already aborted",
        FsmError::UnexpectedChallenge => "challenge without a pending batch",
        FsmError::MacCheckFailed => "MAC check failed",
        FsmError::PendingMacsUnchecked => "pending MACs unchecked before open_auth",
    }
}

impl PartyInner {
    fn fail<T>(&mut self, reason: &'static str) -> Result<T, Abort> {
        self.fsm.abort();
        let e = self.aborted.get_or_insert(Abort(reason)).clone();
        Err(e)
    }

    fn send(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
        if let Some(e) = &self.aborted {
            return Err(e.clone());
        }
        self.stats.messages += 1;
        self.stats.bytes += 8 * msg.len() as u64;
        match self.net.send(msg) {
            Ok(()) => Ok(()),
            Err(Abort(r)) => self.fail(r),
        }
    }

    fn recv(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        if let Some(e) = &self.aborted {
            return Err(e.clone());
        }
        match self.net.recv(max_words) {
            Ok(m) => Ok(m),
            Err(Abort(r)) => self.fail(r),
        }
    }

    fn recv_exact(&mut self, words: usize) -> Result<Vec<u64>, Abort> {
        let m = self.recv(words)?;
        if m.len() != words {
            return self.fail("malformed message");
        }
        Ok(m)
    }

    fn exchange_words(&mut self, msg: Vec<u64>, expected_in: usize) -> Result<Vec<u64>, Abort> {
        if let Some(e) = &self.aborted {
            return Err(e.clone());
        }
        self.stats.messages += 1;
        self.stats.bytes += 8 * msg.len() as u64;
        let other = match self.net.exchange(msg, expected_in) {
            Ok(m) => m,
            Err(Abort(r)) => return self.fail(r),
        };
        if other.len() != expected_in {
            return self.fail("malformed message");
        }
        Ok(other)
    }

    fn ensure_prep(&mut self) -> Result<(), Abort> {
        if self.prep.is_some() {
            return Ok(());
        }
        let e = Zeroizing::new(os_entropy());
        let mine = vec![
            u64::from_le_bytes(e[..8].try_into().unwrap()),
            u64::from_le_bytes(e[8..16].try_into().unwrap()),
        ];
        let theirs = self.exchange_words(mine.clone(), 2)?;
        let sid = if self.id == 0 {
            session_id(&mine, &theirs)
        } else {
            session_id(&theirs, &mine)
        };
        self.prep = Some(self.dealer.session(sid));
        Ok(())
    }

    #[allow(unused_mut)]
    fn exchange(&mut self, payload: Vec<u64>, my_tags: Vec<u64>) -> Result<Vec<u64>, Abort> {
        let mut payload = Zeroizing::new(payload);
        let mut my_tags = Zeroizing::new(my_tags);
        #[cfg(test)]
        if self.cheat_next_open && !payload.is_empty() {
            payload[0] ^= 1;
            self.cheat_next_open = false;
        }
        let payload_len = payload.len();
        let mut msg = Vec::with_capacity(payload_len + 3);
        match self.next_chal.take() {
            Some((s, t)) => {
                msg.push(1);
                msg.push(s);
                msg.push(t);
            }
            None => {
                msg.push(0);
                msg.push(0);
                msg.push(0);
            }
        }
        msg.extend_from_slice(&payload);
        payload.zeroize();
        let other = Zeroizing::new(self.exchange_words(msg, payload_len + 3)?);
        if other[0] > 1 {
            return self.fail("malformed message");
        }
        let peer_has_chal = other[0] == 1;
        if let Err(e) = self.fsm.on_exchange(peer_has_chal) {
            return self.fail(map_fsm_err(e));
        }
        if peer_has_chal {
            let Some(mut prev) = self.prev_own.take() else {
                return self.fail("challenge without a pending batch");
            };
            self.acc_own ^= combine(other[1], other[2], &prev);
            prev.zeroize();
        }
        let owned_tags = std::mem::take(&mut *my_tags);
        if let Some(mut old) = self.prev_own.replace(owned_tags) {
            old.zeroize();
        }
        Ok(other[3..].to_vec())
    }

    fn expect(&mut self, expected: &[u64]) -> Result<(), Abort> {
        if let Err(e) = self.fsm.on_expect() {
            return self.fail(map_fsm_err(e));
        }
        let s = self.rng.next();
        let t = self.rng.next();
        self.acc_exp ^= combine(s, t, expected);
        self.next_chal = Some((s, t));
        Ok(())
    }

    fn check(&mut self) -> Result<(), Abort> {
        let mut msg = vec![0u64; 3];
        if let Some((s, t)) = self.next_chal.take() {
            msg = vec![1, s, t];
        }
        let other = Zeroizing::new(self.exchange_words(msg, 3)?);
        if other[0] > 1 {
            return self.fail("malformed message");
        }
        let peer_has_chal = other[0] == 1;
        if let Err(e) = self.fsm.on_check_start(peer_has_chal) {
            return self.fail(map_fsm_err(e));
        }
        if peer_has_chal {
            let Some(mut prev) = self.prev_own.take() else {
                return self.fail("challenge without a pending batch");
            };
            self.acc_own ^= combine(other[1], other[2], &prev);
            prev.zeroize();
        }
        if let Some(mut prev) = self.prev_own.take() {
            prev.zeroize();
        }
        let mine = Zeroizing::new(self.acc_own);
        let theirs = Zeroizing::new(self.exchange_words(vec![*mine], 1)?);
        let ok: bool = theirs[0].ct_eq(&self.acc_exp).into();
        self.acc_own.zeroize();
        self.acc_exp.zeroize();
        if let Err(e) = self.fsm.on_check_finish(ok) {
            return self.fail(map_fsm_err(e));
        }
        Ok(())
    }

    fn open(&mut self, vals: &[Lanes]) -> Result<Vec<Vec<u64>>, Abort> {
        let mut payload = Vec::new();
        let mut tags = Vec::new();
        for v in vals {
            payload.extend_from_slice(&v.bits);
            tags.extend_from_slice(&v.mac);
        }
        let other = Zeroizing::new(self.exchange(payload, tags)?);
        let mut expected = Zeroizing::new(Vec::new());
        let mut out = Vec::new();
        let mut off = 0;
        let delta = *self.delta;
        for v in vals {
            let ob = &other[off..off + v.bits.len()];
            let tmp_tags = Zeroizing::new(share::expected_tags(delta, v, ob));
            expected.extend_from_slice(&tmp_tags);
            out.push(share::open_bits(v, ob));
            off += v.bits.len();
        }
        self.expect(&expected)?;
        Ok(out)
    }

    fn keccak_batch_deferred(&mut self, states: Vec<KState>) -> Result<Vec<KState>, Abort> {
        let mut remaining = ZeroizingKStates(states);
        let mut out = ZeroizingKStates(Vec::with_capacity(remaining.0.len()));
        let shard = self.shard.max(1);
        while !remaining.0.is_empty() {
            let take_n = shard.min(remaining.0.len());
            let chunk: Vec<KState> = remaining.0.drain(..take_n).collect();
            out.0.extend(self.keccak_shard(chunk)?);
        }
        Ok(out.into_inner())
    }

    fn keccak_shard(&mut self, st: Vec<KState>) -> Result<Vec<KState>, Abort> {
        let mut st = ZeroizingKStates(st);
        let n = st.0.len();
        self.keccak_calls += n as u64;
        self.and_gates += 1600 * 24 * n as u64;
        let id = self.id;
        let delta = Zeroizing::new(*self.delta);
        self.ensure_prep()?;
        for r in 0..24 {
            let base = self.next_triples;
            self.next_triples += n as u64;
            let dealer = &self.dealer;
            let prep = self.prep.as_ref().unwrap();
            let work: Vec<ZeroizingWork> =
                st.0.par_iter()
                    .with_min_len(4)
                    .enumerate()
                    .map(|(k, s)| {
                        let t = dealer.triples(prep, base + k as u64);
                        let b = mk::linear(s);
                        let (d, e) = mk::open_shares(id, &b, &t);
                        let tags = mk::open_macs(&b, &t);
                        ZeroizingWork(Box::new((b, t, d, e, tags)))
                    })
                    .collect();
            let mut payload = Zeroizing::new(Vec::with_capacity(50 * n));
            let mut tags = Zeroizing::new(Vec::with_capacity(3200 * n));
            for w in &work {
                payload.extend_from_slice(&w.0 .2);
                payload.extend_from_slice(&w.0 .3);
                tags.extend_from_slice(&w.0 .4);
            }
            #[cfg(test)]
            if r == 0 && self.cheat_round0_once && !payload.is_empty() {
                payload[0] ^= 1;
                self.cheat_round0_once = false;
            }
            let payload_owned = std::mem::take(&mut *payload);
            let tags_owned = std::mem::take(&mut *tags);
            let other = Zeroizing::new(self.exchange(payload_owned, tags_owned)?);
            let delta_val = *delta;
            let expected: Zeroizing<Vec<u64>> = Zeroizing::new(
                work.par_iter()
                    .with_min_len(4)
                    .enumerate()
                    .map(|(k, w)| {
                        let od = Zeroizing::new(
                            <[u64; 25]>::try_from(&other[50 * k..50 * k + 25]).unwrap(),
                        );
                        let oe = Zeroizing::new(
                            <[u64; 25]>::try_from(&other[50 * k + 25..50 * k + 50]).unwrap(),
                        );
                        Zeroizing::new(mk::expected_macs(id, delta_val, &w.0 .0, &w.0 .1, &od, &oe))
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .flat_map(|v| v.to_vec())
                    .collect(),
            );
            self.expect(&expected)?;
            let rc = mk::rc(r);
            let next_st = ZeroizingKStates(
                work.par_iter()
                    .with_min_len(4)
                    .enumerate()
                    .map(|(k, w)| {
                        let od = Zeroizing::new(
                            <[u64; 25]>::try_from(&other[50 * k..50 * k + 25]).unwrap(),
                        );
                        let oe = Zeroizing::new(
                            <[u64; 25]>::try_from(&other[50 * k + 25..50 * k + 50]).unwrap(),
                        );
                        let d = Zeroizing::new(mk::combine(&w.0 .2, &od));
                        let e = Zeroizing::new(mk::combine(&w.0 .3, &oe));
                        mk::close(id, delta_val, &w.0 .0, &w.0 .1, &d, &e, rc)
                    })
                    .collect(),
            );
            st = next_st;
            drop(work);
        }
        Ok(st.into_inner())
    }
}

impl Party<Clean> {
    /// Create a new `Party<Clean>` from an authenticated transport and its isolated `PartyDealer`.
    pub fn new(net: Box<dyn Net>, dealer: PartyDealer, rng_seed: [u8; 32]) -> Party<Clean> {
        let seed = Zeroizing::new(rng_seed);
        let id = dealer.party_id();
        let delta = Zeroizing::new(dealer.delta());
        Party {
            inner: PartyInner {
                id,
                delta,
                net,
                dealer,
                rng: Prg::new(&seed, 7 + id as u64),
                fsm: PartyFsm::new(id),
                prev_own: None,
                next_chal: None,
                acc_own: 0,
                acc_exp: 0,
                stats: Stats::default(),
                and_gates: 0,
                keccak_calls: 0,
                shard: 2048,
                aborted: None,
                prep: None,
                next_triples: 0,
                next_bits: 0,
                #[cfg(test)]
                cheat_next_open: false,
                #[cfg(test)]
                cheat_round0_once: false,
            },
            _state: PhantomData,
        }
    }

    pub fn id(&self) -> u8 {
        self.inner.id
    }

    pub fn delta(&self) -> u64 {
        *self.inner.delta
    }

    pub fn stats(&self) -> Stats {
        self.inner.stats
    }

    pub fn and_gates(&self) -> u64 {
        self.inner.and_gates
    }

    pub fn keccak_calls(&self) -> u64 {
        self.inner.keccak_calls
    }

    pub fn set_shard(&mut self, shard: usize) {
        self.inner.shard = shard;
    }

    #[cfg(test)]
    pub fn set_cheat_next_open(&mut self, cheat: bool) {
        self.inner.cheat_next_open = cheat;
    }

    #[cfg(test)]
    pub fn set_cheat_round0_once(&mut self, cheat: bool) {
        self.inner.cheat_round0_once = cheat;
    }

    pub fn fail<T>(&mut self, reason: &'static str) -> Result<T, Abort> {
        self.inner.fail(reason)
    }

    pub fn aborted(&self) -> Option<&Abort> {
        self.inner.aborted.as_ref()
    }

    pub fn has_pending_macs(&self) -> bool {
        self.inner.fsm.has_pending_macs()
    }

    /// Consume any unreported MAC check failure on this session at most once.
    pub fn take_unreported_mac_abort(&mut self) -> bool {
        self.inner.fsm.take_unreported_mac_abort()
    }

    pub fn send_plain(&mut self, msg: Vec<u64>) -> Result<(), Abort> {
        self.inner.send(msg)
    }

    pub fn recv_plain(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        self.inner.recv(max_words)
    }

    pub fn exchange_plain(&mut self, msg: Vec<u64>, expected_in: usize) -> Result<Vec<u64>, Abort> {
        self.inner.exchange_words(msg, expected_in)
    }

    pub fn recv_plain_long(&mut self, max_words: usize) -> Result<Vec<u64>, Abort> {
        if let Some(e) = &self.inner.aborted {
            return Err(e.clone());
        }
        match self.inner.net.recv_long(max_words) {
            Ok(m) => Ok(m),
            Err(Abort(r)) => self.inner.fail(r),
        }
    }

    /// Evaluate 24-round MPC Keccak batches, transitioning `Party<Clean>` into
    /// `Party<MacPending>`.
    ///
    /// No share opening is possible on the returned `Party<MacPending>` until
    /// [`Party::<MacPending>::verify_macs`] succeeds and yields `Party<Clean>`.
    pub fn keccak_rounds(
        mut self,
        states: Vec<KState>,
    ) -> Result<(Vec<KState>, Party<MacPending>), Abort> {
        let out = self.inner.keccak_batch_deferred(states)?;
        Ok((
            out,
            Party {
                inner: self.inner,
                _state: PhantomData,
            },
        ))
    }

    /// Evaluate a Keccak batch and immediately verify all pending round MACs before returning,
    /// preserving the `Party<Clean>` invariant.
    pub fn keccak_batch(&mut self, states: Vec<KState>) -> Result<Vec<KState>, Abort> {
        let out = self.inner.keccak_batch_deferred(states)?;
        self.inner.check()?;
        Ok(out)
    }

    /// Crate-internal deferred Keccak evaluation for multi-step sweeps that flush MACs via
    /// `flush_macs` before returning control with `Party<Clean>`.
    pub(crate) fn keccak_batch_deferred(
        &mut self,
        states: Vec<KState>,
    ) -> Result<Vec<KState>, Abort> {
        self.inner.keccak_batch_deferred(states)
    }

    /// Crate-internal MAC flush paired with `keccak_batch_deferred`.
    pub(crate) fn flush_macs(&mut self) -> Result<(), Abort> {
        self.inner.check()
    }

    /// OpenAuth with compile-time typestate enforcement and runtime verified-FSM guard:
    ///
    /// Only callable on `Party<Clean>`. As defense-in-depth, also consults the formally
    /// verified `PartyFsm::open_auth_step` and `PartyFsm::open_auth_emit_guard` before
    /// emitting any share payload, and verifies the opened shares' MACs before returning.
    pub fn open_auth(&mut self, vals: &[Lanes]) -> Result<Vec<Vec<u64>>, Abort> {
        match self.inner.fsm.open_auth_step() {
            Err(e) => return self.inner.fail(map_fsm_err(e)),
            Ok(OpenAuthStep::FlushCheckFirst) => {
                self.inner.check()?;
            }
            Ok(OpenAuthStep::EmitShares) => {}
        }
        if let Err(e) = self.inner.fsm.open_auth_emit_guard() {
            return self.inner.fail(map_fsm_err(e));
        }
        let out = self.inner.open(vals)?;
        self.inner.check()?;
        Ok(out)
    }

    pub fn input(&mut self, owner: u8, x: Option<&[u64]>, lanes: usize) -> Result<Lanes, Abort> {
        self.inner.ensure_prep()?;
        let idx = self.inner.next_bits;
        self.inner.next_bits += 1;
        let (r, rv) =
            self.inner
                .dealer
                .rand_auth(self.inner.prep.as_ref().unwrap(), owner, idx, lanes);
        let eps: Vec<u64> = if self.inner.id == owner {
            let x = match x {
                Some(x) if x.len() >= lanes => x,
                _ => {
                    return self.inner.fail("owner input missing or too short");
                }
            };
            let e: Vec<u64> = (0..lanes).map(|i| x[i] ^ rv[i]).collect();
            self.inner.send(e.clone())?;
            e
        } else {
            self.inner.recv_exact(lanes)?
        };
        Ok(share::xor_const(self.inner.id, *self.inner.delta, &r, &eps))
    }

    pub fn joint_random(&mut self, lanes: usize) -> Result<Lanes, Abort> {
        let mine = Zeroizing::new(
            (0..lanes)
                .map(|_| self.inner.rng.next())
                .collect::<Vec<_>>(),
        );
        if self.inner.id == 0 {
            let a = self.input(0, Some(&mine), lanes)?;
            let b = self.input(1, None, lanes)?;
            Ok(share::xor(&a, &b))
        } else {
            let a = self.input(0, None, lanes)?;
            let b = self.input(1, Some(&mine), lanes)?;
            Ok(share::xor(&a, &b))
        }
    }
}

impl Party<MacPending> {
    /// Flush and verify all pending Keccak round MACs, returning `Party<Clean>` on success
    /// or aborting before any share opening can occur.
    ///
    /// Opening shares directly on `Party<MacPending>` is a compile-time error:
    ///
    /// ```compile_fail
    /// use slh_dsa_aker::driver::party::{MacPending, Party};
    /// use slh_dsa_aker_core::share::Lanes;
    ///
    /// fn cannot_open_while_macs_pending(mut p: Party<MacPending>, vals: &[Lanes]) {
    ///     let _ = p.open_auth(vals);
    /// }
    /// ```
    ///
    /// After calling `verify_macs`, `open_auth` is available on `Party<Clean>`:
    ///
    /// ```no_run
    /// use slh_dsa_aker::driver::net::Abort;
    /// use slh_dsa_aker::driver::party::{MacPending, Party};
    /// use slh_dsa_aker_core::share::Lanes;
    ///
    /// fn verify_then_open(p: Party<MacPending>, vals: &[Lanes]) -> Result<Vec<Vec<u64>>, Abort> {
    ///     let mut clean = p.verify_macs()?;
    ///     clean.open_auth(vals)
    /// }
    /// ```
    pub fn verify_macs(mut self) -> Result<Party<Clean>, Abort> {
        self.inner.check()?;
        Ok(Party {
            inner: self.inner,
            _state: PhantomData,
        })
    }
}

pub fn const_state(id: u8, delta: u64, lanes: &[u64; 25]) -> KState {
    let c = share::constant(id, delta, lanes);
    lanes_to_kstate(&c)
}

pub fn lanes_to_kstate(c: &Lanes) -> KState {
    let mut s = mk::kstate_zero();
    s.bits.copy_from_slice(&c.bits[..25]);
    s.mac.copy_from_slice(&c.mac[..1600]);
    s.key.copy_from_slice(&c.key[..1600]);
    s
}

pub fn xor_into(s: &mut KState, v: &Lanes, off: usize) {
    for l in 0..v.bits.len() {
        s.bits[off + l] ^= v.bits[l];
        for z in 0..64 {
            s.mac[64 * (off + l) + z] ^= v.mac[64 * l + z];
            s.key[64 * (off + l) + z] ^= v.key[64 * l + z];
        }
    }
}

pub fn take_lanes(s: &KState, count: usize) -> Lanes {
    Lanes {
        bits: s.bits[..count].to_vec(),
        mac: s.mac[..64 * count].to_vec(),
        key: s.key[..64 * count].to_vec(),
    }
}
