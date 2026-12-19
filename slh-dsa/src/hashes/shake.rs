use core::fmt::Debug;

use crate::address::{Address, WotsHash};
use crate::fors::ForsParams;
use crate::hashes::HashSuite;
use crate::hypertree::HypertreeParams;
use crate::wots::WotsParams;
use crate::xmss::XmssParams;
use crate::{ParameterSet, PkSeed, SkPrf, SkSeed};
use ::shake::Shake256;
use digest::{ExtendableOutput, Update};
use hybrid_array::typenum::consts::{U16, U30, U32};
use hybrid_array::typenum::{U24, U34, U39, U42, U47, U49};
use hybrid_array::{Array, ArraySize};
use keccak::{Backend, BackendClosure, Keccak, State1600};
use typenum::{U, Unsigned};

#[cfg(feature = "pkcs8")]
use const_oid::db::fips205;

/// SHAKE256 rate in 64-bit words.
const RATE: usize = 17;

/// Reads little-endian words from `bytes`, whose length is a multiple of eight.
#[inline(always)]
#[allow(clippy::inline_always)]
fn load(bytes: &[u8], words: &mut [u64]) {
    let n = words.len().min(bytes.len() / 8);
    for i in 0..n {
        let off = i * 8;
        words[i] = u64::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]);
    }
}

/// Writes `words` to `bytes` in little-endian order.
#[inline(always)]
#[allow(clippy::inline_always)]
fn store(words: &[u64], bytes: &mut [u8]) {
    let n = words.len().min(bytes.len() / 8);
    for i in 0..n {
        let off = i * 8;
        let le = words[i].to_le_bytes();
        bytes[off..off + 8].copy_from_slice(&le);
    }
}

/// The Keccak state that absorbs `PK.seed || ADRS || M` for a message of `msg` words, with the
/// SHAKE256 padding in place and the address and message words still zero.
///
/// `n`, the address and the message are whole words, and the input is at most 4 * 32 = 128
/// bytes, so it always fits in a single block.
fn template(pk_seed: &[u64; 4], n: usize, msg: usize) -> State1600 {
    let mut state = State1600::default();
    state[..n].copy_from_slice(&pk_seed[..n]);
    state[n + ADRS + msg] = 0x1f;
    state[RATE - 1] ^= 0x80 << 56;
    state
}

/// Length of an address in words.
const ADRS: usize = 4;

/// The first blocks of the parallel states, lane-sliced: word i of every state side by side,
/// which is the layout the SIMD backends permute in.
type Block<B> = [Array<u64, <B as Backend>::ParSize1600>; RATE];

/// A block with every state set to the rate words of `template`.
fn splat<B: Backend>(template: &State1600) -> Block<B> {
    let mut block: Block<B> = Array::<Array<u64, B::ParSize1600>, U<RATE>>::default().0;
    for i in 0..RATE {
        for l in 0..B::ParSize1600::USIZE {
            block[i][l] = template[i];
        }
    }
    block
}

/// Runs the first-block Keccak-f[1600] permutation on `block`, writing `W` words into `digest`.
#[inline(always)]
#[allow(clippy::inline_always, unexpected_cfgs)]
fn run_first_block<B: Backend, const W: usize>(
    block: &Block<B>,
    input_words: usize,
    out_digest: &mut [Array<u64, B::ParSize1600>],
) {
    #[cfg(keccak_backend = "soft")]
    {
        for l in 0..B::ParSize1600::USIZE {
            let mut hasher = Shake256::default();
            for i in 0..input_words {
                hasher.update(&block[i][l].to_le_bytes());
            }
            let mut out = [0u8; 32];
            hasher.finalize_xof_into(&mut out[..W * 8]);
            for i in 0..W {
                let off = i * 8;
                out_digest[i][l] = u64::from_le_bytes([
                    out[off],
                    out[off + 1],
                    out[off + 2],
                    out[off + 3],
                    out[off + 4],
                    out[off + 5],
                    out[off + 6],
                    out[off + 7],
                ]);
            }
        }
    }
    #[cfg(not(keccak_backend = "soft"))]
    {
        let _ = input_words;
        let first_block = B::get_par_f1600_first_block::<RATE, W>();
        let out_arr: &mut [Array<u64, B::ParSize1600>; W] =
            (&mut out_digest[..W]).try_into().expect("digest has at least W words");
        first_block(block, out_arr);
    }
}

/// Feeds a single slice of message fragments into `hasher`.
fn update_msg_group(hasher: &mut Shake256, group: &[impl AsRef<[u8]>]) {
    if let Some((first, rest)) = group.split_first() {
        hasher.update(first.as_ref());
        update_msg_group(hasher, rest);
    }
}

/// Feeds a slice of message fragment groups into `hasher`.
fn update_msg_parts(hasher: &mut Shake256, msg: &[&[impl AsRef<[u8]>]]) {
    if let Some((first, rest)) = msg.split_first() {
        update_msg_group(hasher, first);
        update_msg_parts(hasher, rest);
    }
}

/// Advances `(want, next)` to the next chain index in `steps` of length `want`.
fn find_next_chain(steps: &[u32], want: &mut u32, next: &mut usize) -> bool {
    while *want > 0 {
        while *next < steps.len() && steps[*next] != *want {
            *next += 1;
        }
        if *next < steps.len() {
            return true;
        }
        *want -= 1;
        *next = 0;
    }
    false
}

/// Where the message of each hash in a [`Many`] batch comes from.
#[cfg(not(keccak_backend = "soft"))]
#[allow(unexpected_cfgs)]
enum Input<'a, N: ArraySize> {
    /// The output slot itself, which is overwritten (`F`).
    InPlace,
    /// The same bytes for every hash (`PRF` with `SK.seed`).
    Fixed(&'a [u8]),
    /// Two adjacent values per hash (`H`).
    Pairs(&'a [Array<u8, N>]),
}

/// Independent single-block hashes under one address with a per-hash adjustment, as many at a
/// time as the backend supports.
#[cfg(not(keccak_backend = "soft"))]
#[allow(unexpected_cfgs)]
struct Many<'a, 'b, N: ArraySize, A, S> {
    pk_seed: &'a [u64; 4],
    adrs: &'a A,
    at: S,
    input: Input<'a, N>,
    out: &'b mut [Array<u8, N>],
}

#[cfg(not(keccak_backend = "soft"))]
#[allow(unexpected_cfgs)]
impl<N: ArraySize, A: Address + Clone, S: Fn(&mut A, usize)> Many<'_, '_, N, A, S> {
    /// The batch on backend `B`, for values of `W` words.
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn run<B: Backend, const W: usize>(self) {
        let pairs = matches!(self.input, Input::Pairs(_));
        let msg = if pairs { 2 * W } else { W };
        let mut block = splat::<B>(&template(self.pk_seed, W, msg));
        let mut digest = Array::<Array<u64, B::ParSize1600>, typenum::U4>::default().0;
        let mut adrs = self.adrs.clone();
        let par = B::ParSize1600::USIZE;
        let total = self.out.len();
        let mut first = 0usize;

        while first < total {
            let count = (total - first).min(par);
            for l in 0..count {
                let i = first + l;
                (self.at)(&mut adrs, i);
                // The address and the message: at most two values of four words.
                let mut words = [0u64; ADRS + 8];
                load(adrs.as_ref(), &mut words[..ADRS]);
                match self.input {
                    Input::InPlace => load(&self.out[i], &mut words[ADRS..ADRS + W]),
                    Input::Fixed(m) => load(m, &mut words[ADRS..ADRS + W]),
                    Input::Pairs(pairs) => {
                        load(&pairs[2 * i], &mut words[ADRS..ADRS + W]);
                        load(&pairs[2 * i + 1], &mut words[ADRS + W..ADRS + 2 * W]);
                    }
                }
                for k in 0..(ADRS + msg) {
                    block[W + k][l] = words[k];
                }
            }
            run_first_block::<B, W>(&block, W + ADRS + msg, &mut digest);
            for l in 0..count {
                let mut value = [0u64; W];
                for k in 0..W {
                    value[k] = digest[k][l];
                }
                store(&value, &mut self.out[first + l]);
            }
            first += count;
        }
    }
}

#[cfg(not(keccak_backend = "soft"))]
#[allow(unexpected_cfgs)]
impl<N: ArraySize, A: Address + Clone, S: Fn(&mut A, usize)> BackendClosure
    for Many<'_, '_, N, A, S>
{
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn call_once<B: Backend>(self) {
        match N::USIZE {
            16 => self.run::<B, 2>(),
            24 => self.run::<B, 3>(),
            32 => self.run::<B, 4>(),
            _ => unreachable!("the security parameter is 16, 24 or 32 bytes"),
        }
    }
}

/// A WOTS+ chain being advanced in one of the parallel Keccak states.
struct Lane {
    chain: usize,
    hash: u32,
    left: u32,
}

/// Advances WOTS+ chains, as many at a time as the backend supports.
///
/// Each state advances one chain by one step per permutation. Only the first block of every
/// state is kept, lane-sliced, and of it only the hash address and the value change between
/// steps: the backend returns the new value alone. A state whose chain is finished picks up the
/// next pending chain, so chains of different lengths keep the states full.
struct Chains<'a, 'b, N: ArraySize, S> {
    pk_seed: &'a [u64; 4],
    adrs: &'a WotsHash,
    at: S,
    vals: &'b mut [Array<u8, N>],
    start: &'a [u32],
    steps: &'a [u32],
}

impl<N: ArraySize, S: Fn(&mut WotsHash, usize)> Chains<'_, '_, N, S> {
    /// The chains on backend `B`, for values of `W` words.
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn run<B: Backend, const W: usize>(self) {
        let msg = W + ADRS;
        let par = B::ParSize1600::USIZE;
        let mut block = splat::<B>(&template(self.pk_seed, W, W));
        let mut digest = Array::<Array<u64, B::ParSize1600>, typenum::U4>::default().0;
        let mut lanes = Array::<Option<Lane>, B::ParSize1600>::default();
        // Chains are handed out longest first, so the states finish close together instead of
        // one long chain running alone at the end. `want` is the length being handed out and
        // `next` scans for the next chain of that length.
        let mut want = 0u32;
        for i in 0..self.steps.len() {
            if self.steps[i] > want {
                want = self.steps[i];
            }
        }
        let mut next = 0usize;

        loop {
            let mut busy = false;
            for l in 0..par {
                if lanes[l].is_none() && find_next_chain(self.steps, &mut want, &mut next) {
                    let mut adrs = self.adrs.clone();
                    (self.at)(&mut adrs, next);
                    let mut words = [0u64; ADRS + 4];
                    load(adrs.as_ref(), &mut words[..ADRS]);
                    load(&self.vals[next], &mut words[ADRS..ADRS + W]);
                    for k in 0..(ADRS + W) {
                        block[W + k][l] = words[k];
                    }
                    lanes[l] = Some(Lane {
                        chain: next,
                        hash: self.start[next],
                        left: self.steps[next],
                    });
                    next += 1;
                }
                if let Some(ref lane) = lanes[l] {
                    // The hash address is the last four bytes of the address, big-endian.
                    let word = &mut block[msg - 1][l];
                    *word = (*word & 0xffff_ffff)
                        | (u64::from(u32::from_le_bytes(lane.hash.to_be_bytes())) << 32);
                    busy = true;
                }
            }
            if !busy {
                break;
            }

            run_first_block::<B, W>(&block, W + ADRS + W, &mut digest);

            // The output becomes the message of the next step.
            for k in 0..W {
                block[msg + k] = digest[k].clone();
            }
            for l in 0..par {
                if let Some(ref mut lane) = lanes[l] {
                    lane.hash += 1;
                    lane.left -= 1;
                    if lane.left == 0 {
                        let chain = lane.chain;
                        let mut value = [0u64; W];
                        for k in 0..W {
                            value[k] = digest[k][l];
                        }
                        store(&value, &mut self.vals[chain]);
                        lanes[l] = None;
                    }
                }
            }
        }
    }
}

impl<N: ArraySize, S: Fn(&mut WotsHash, usize)> BackendClosure for Chains<'_, '_, N, S> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn call_once<B: Backend>(self) {
        match N::USIZE {
            16 => self.run::<B, 2>(),
            24 => self.run::<B, 3>(),
            32 => self.run::<B, 4>(),
            _ => unreachable!("the security parameter is 16, 24 or 32 bytes"),
        }
    }
}

/// Single-block hashes across independent `PK.seed`s and addresses, packed into parallel lanes.
#[cfg(feature = "alloc")]
struct BatchMany<'a, N: ArraySize, A> {
    pk_seeds: &'a [&'a PkSeed<N>],
    adrs: &'a [A],
    pairs: Option<&'a [Array<u8, N>]>,
    out: &'a mut [Array<u8, N>],
}

#[cfg(feature = "alloc")]
impl<N: ArraySize, A: Address> BatchMany<'_, N, A> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn run<B: Backend, const W: usize>(self) {
        let first_block = B::get_par_f1600_first_block::<RATE, W>();
        let msg = if self.pairs.is_some() { 2 * W } else { W };
        let mut tmpl = State1600::default();
        tmpl[W + ADRS + msg] = 0x1f;
        tmpl[RATE - 1] ^= 0x80 << 56;
        let mut block = splat::<B>(&tmpl);
        let mut digest = Array::<Array<u64, B::ParSize1600>, typenum::U4>::default().0;
        let mut first = 0;

        for group in self.out.chunks_mut(B::ParSize1600::USIZE) {
            for (l, slot) in group.iter().enumerate() {
                let i = first + l;
                let mut words = [0u64; 4 + ADRS + 8];
                load(self.pk_seeds[i].as_ref(), &mut words[..W]);
                load(self.adrs[i].as_ref(), &mut words[W..W + ADRS]);
                if let Some(pairs) = self.pairs {
                    load(&pairs[2 * i], &mut words[W + ADRS..W + ADRS + W]);
                    load(
                        &pairs[2 * i + 1],
                        &mut words[W + ADRS + W..W + ADRS + 2 * W],
                    );
                } else {
                    load(slot, &mut words[W + ADRS..W + ADRS + W]);
                }
                for (lane, word) in block.iter_mut().zip(&words[..W + ADRS + msg]) {
                    lane[l] = *word;
                }
            }
            let out_arr: &mut [Array<u64, B::ParSize1600>; W] =
                (&mut digest[..W]).try_into().expect("digest has at least W words");
            first_block(&block, out_arr);
            for (l, slot) in group.iter_mut().enumerate() {
                let value: [u64; W] = core::array::from_fn(|k| digest[k][l]);
                store(&value, slot);
            }
            first += group.len();
        }
    }
}

#[cfg(feature = "alloc")]
impl<N: ArraySize, A: Address> BackendClosure for BatchMany<'_, N, A> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn call_once<B: Backend>(self) {
        match N::USIZE {
            16 => self.run::<B, 2>(),
            24 => self.run::<B, 3>(),
            32 => self.run::<B, 4>(),
            _ => unreachable!("the security parameter is 16, 24 or 32 bytes"),
        }
    }
}

/// Multi-block `T_len` hashes across independent `PK.seed`s and addresses, absorbing in lockstep
/// in lane-sliced form.
#[cfg(feature = "alloc")]
struct BatchT<'a, N: ArraySize, A, L: ArraySize> {
    pk_seeds: &'a [&'a PkSeed<N>],
    adrs: &'a [A],
    vals: &'a [Array<Array<u8, N>, L>],
    out: &'a mut [Array<u8, N>],
}

#[cfg(feature = "alloc")]
impl<N: ArraySize, A: Address, L: ArraySize> BatchT<'_, N, A, L> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn run<B: Backend, const W: usize>(self) {
        let permute = B::get_par_f1600_lanes();
        let mut first = 0;

        for group in self.out.chunks_mut(B::ParSize1600::USIZE) {
            let count = group.len();
            let mut lanes: keccak::ParLanes1600<B> = core::array::from_fn(|_| Array::default());
            let mut pos = 0usize;

            // Absorb PK.seed (W words)
            let mut pk_words = [[0u64; 4]; 16];
            for (l, slot) in pk_words.iter_mut().take(count).enumerate() {
                load(self.pk_seeds[first + l].as_ref(), &mut slot[..W]);
            }
            for w in 0..W {
                for (l, slot) in pk_words.iter().take(count).enumerate() {
                    lanes[pos][l] ^= slot[w];
                }
                pos += 1;
                if pos == RATE {
                    permute(&mut lanes);
                    pos = 0;
                }
            }

            // Absorb ADRS (4 words)
            let mut adrs_words = [[0u64; ADRS]; 16];
            for (l, slot) in adrs_words.iter_mut().take(count).enumerate() {
                load(self.adrs[first + l].as_ref(), slot);
            }
            for w in 0..ADRS {
                for (l, slot) in adrs_words.iter().take(count).enumerate() {
                    lanes[pos][l] ^= slot[w];
                }
                pos += 1;
                if pos == RATE {
                    permute(&mut lanes);
                    pos = 0;
                }
            }

            // Absorb L values of W words each
            let mut val_words = [[0u64; 4]; 16];
            for elem in 0..L::USIZE {
                for (l, slot) in val_words.iter_mut().take(count).enumerate() {
                    load(&self.vals[first + l][elem], &mut slot[..W]);
                }
                for w in 0..W {
                    for (l, slot) in val_words.iter().take(count).enumerate() {
                        lanes[pos][l] ^= slot[w];
                    }
                    pos += 1;
                    if pos == RATE {
                        permute(&mut lanes);
                        pos = 0;
                    }
                }
            }

            // SHAKE256 padding
            for l in 0..count {
                lanes[pos][l] ^= 0x1f;
                lanes[RATE - 1][l] ^= 0x80 << 56;
            }
            permute(&mut lanes);

            for (l, slot) in group.iter_mut().enumerate() {
                let value: [u64; W] = core::array::from_fn(|k| lanes[k][l]);
                store(&value, slot);
            }
            first += count;
        }
    }
}

#[cfg(feature = "alloc")]
impl<N: ArraySize, A: Address, L: ArraySize> BackendClosure for BatchT<'_, N, A, L> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn call_once<B: Backend>(self) {
        match N::USIZE {
            16 => self.run::<B, 2>(),
            24 => self.run::<B, 3>(),
            32 => self.run::<B, 4>(),
            _ => unreachable!("the security parameter is 16, 24 or 32 bytes"),
        }
    }
}

/// WOTS+ chains across multiple signatures (with distinct `PK.seed`s and addresses), scheduled
/// longest-first across parallel Keccak lanes.
#[cfg(feature = "alloc")]
struct BatchChains<'a, N: ArraySize> {
    pk_seeds: &'a [&'a PkSeed<N>],
    adrs: &'a [WotsHash],
    vals: &'a mut [Array<u8, N>],
    start: &'a [u32],
    steps: &'a [u32],
}

#[cfg(feature = "alloc")]
impl<N: ArraySize> BatchChains<'_, N> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn run<B: Backend, const W: usize>(self) {
        let first_block = B::get_par_f1600_first_block::<RATE, W>();
        let msg = W + ADRS;
        let mut tmpl = State1600::default();
        tmpl[msg + W] = 0x1f;
        tmpl[RATE - 1] ^= 0x80 << 56;
        let mut block = splat::<B>(&tmpl);
        let mut digest = Array::<Array<u64, B::ParSize1600>, typenum::U4>::default().0;
        let mut lanes = Array::<Option<Lane>, B::ParSize1600>::default();
        let mut want = self.steps.iter().copied().max().unwrap_or(0);
        let mut next = 0;

        loop {
            let mut busy = false;
            for (l, lane) in lanes.iter_mut().enumerate() {
                if lane.is_none() {
                    while want > 0 {
                        while next < self.vals.len() && self.steps[next] != want {
                            next += 1;
                        }
                        if next < self.vals.len() {
                            break;
                        }
                        want -= 1;
                        next = 0;
                    }
                    if want > 0 {
                        let mut words = [0u64; 4 + ADRS + 4];
                        load(self.pk_seeds[next].as_ref(), &mut words[..W]);
                        load(self.adrs[next].as_ref(), &mut words[W..msg]);
                        load(&self.vals[next], &mut words[msg..msg + W]);
                        for (state, word) in block.iter_mut().zip(&words[..msg + W]) {
                            state[l] = *word;
                        }
                        *lane = Some(Lane {
                            chain: next,
                            hash: self.start[next],
                            left: self.steps[next],
                        });
                        next += 1;
                    }
                }
                if let Some(lane) = lane {
                    let word = &mut block[msg - 1][l];
                    *word = (*word & 0xffff_ffff)
                        | (u64::from(u32::from_le_bytes(lane.hash.to_be_bytes())) << 32);
                    busy = true;
                }
            }
            if !busy {
                break;
            }

            let out_arr: &mut [Array<u64, B::ParSize1600>; W] =
                (&mut digest[..W]).try_into().expect("digest has at least W words");
            first_block(&block, out_arr);

            block[msg..msg + W].clone_from_slice(&digest[..W]);
            for (l, slot) in lanes.iter_mut().enumerate() {
                if let Some(lane) = slot {
                    lane.hash += 1;
                    lane.left -= 1;
                    if lane.left == 0 {
                        let value: [u64; W] = core::array::from_fn(|k| digest[k][l]);
                        store(&value, &mut self.vals[lane.chain]);
                        *slot = None;
                    }
                }
            }
        }
    }
}

#[cfg(feature = "alloc")]
impl<N: ArraySize> BackendClosure for BatchChains<'_, N> {
    #[inline(always)]
    #[allow(clippy::inline_always)]
    fn call_once<B: Backend>(self) {
        match N::USIZE {
            16 => self.run::<B, 2>(),
            24 => self.run::<B, 3>(),
            32 => self.run::<B, 4>(),
            _ => unreachable!("the security parameter is 16, 24 or 32 bytes"),
        }
    }
}

/// Implementation of the component hash functions using SHAKE256
///
/// Follows section 11.1 of FIPS-205
#[derive(Debug, Clone)]
pub struct Shake<N, M> {
    _n: core::marker::PhantomData<N>,
    _m: core::marker::PhantomData<M>,
    /// `PK.seed` as the first `N / 8` words of a Keccak state, for the hashes that are computed
    /// directly on Keccak states.
    pk_seed: [u64; 4],
    keccak: Keccak,
}

impl<N: ArraySize, M: ArraySize> Shake<N, M> {
    /// SHAKE256 of PK.seed || ADRS || the concatenated parts, truncated to N bytes, on one Keccak
    /// state. Every part is a whole number of words, so the input is absorbed a word at a time
    /// with no buffering, which the single hashes on the verification path are dominated by.
    #[inline(always)]
    #[allow(clippy::inline_always, unexpected_cfgs)]
    fn direct<'p>(
        &self,
        adrs: &impl Address,
        parts: impl IntoIterator<Item = &'p [u8]>,
    ) -> Array<u8, N> {
        let n = N::USIZE / 8;
        let mut out = Array::<u8, N>::default();
        #[cfg(keccak_backend = "soft")]
        {
            let mut hasher = Shake256::default();
            let mut seed_bytes = [0u8; 32];
            store(&self.pk_seed[..n], &mut seed_bytes[..N::USIZE]);
            hasher.update(&seed_bytes[..N::USIZE]);
            hasher.update(adrs.as_ref());
            for part in parts {
                hasher.update(part);
            }
            hasher.finalize_xof_into(&mut out);
            return out;
        }
        #[cfg(not(keccak_backend = "soft"))]
        self.keccak.with_f1600(|f1600| {
            let mut state = State1600::default();
            state[..n].copy_from_slice(&self.pk_seed[..n]);
            let mut pos = n;
            let mut absorb = |state: &mut State1600, bytes: &[u8]| {
                for chunk in bytes.chunks_exact(8) {
                    state[pos] ^= u64::from_le_bytes(chunk.try_into().expect("chunk is 8 bytes"));
                    pos += 1;
                    if pos == RATE {
                        f1600(state);
                        pos = 0;
                    }
                }
            };
            absorb(&mut state, adrs.as_ref());
            for part in parts {
                absorb(&mut state, part);
            }
            state[pos] ^= 0x1f;
            state[RATE - 1] ^= 0x80 << 56;
            f1600(&mut state);
            store(&state[..n], &mut out);
        });
        out
    }
}

impl<N: ArraySize, M: ArraySize> HashSuite for Shake<N, M>
where
    N: Debug + Clone + PartialEq + Eq + Send + Sync,
    M: Debug + Clone + PartialEq + Eq + Send + Sync,
{
    type N = N;
    type M = M;

    fn new_from_pk_seed(pk_seed: &PkSeed<Self::N>) -> Self {
        let mut seed = [0u64; 4];
        load(pk_seed.as_ref(), &mut seed);

        Self {
            _n: core::marker::PhantomData,
            _m: core::marker::PhantomData,
            pk_seed: seed,
            keccak: Keccak::new(),
        }
    }

    fn prf_msg(
        sk_prf: &SkPrf<Self::N>,
        opt_rand: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::N> {
        let mut hasher = Shake256::default();
        hasher.update(sk_prf.as_ref());
        hasher.update(opt_rand.as_slice());
        update_msg_parts(&mut hasher, msg);
        let mut output = Array::<u8, Self::N>::default();
        hasher.finalize_xof_into(&mut output);
        output
    }

    fn h_msg(
        rand: &Array<u8, Self::N>,
        pk_seed: &PkSeed<Self::N>,
        pk_root: &Array<u8, Self::N>,
        msg: &[&[impl AsRef<[u8]>]],
    ) -> Array<u8, Self::M> {
        let mut hasher = Shake256::default();
        hasher.update(rand.as_slice());
        hasher.update(pk_seed.as_ref());
        hasher.update(<Array<u8, N> as AsRef<[u8]>>::as_ref(pk_root));
        update_msg_parts(&mut hasher, msg);
        let mut output = Array::<u8, Self::M>::default();
        hasher.finalize_xof_into(&mut output);
        output
    }

    fn prf_sk(&self, sk_seed: &SkSeed<Self::N>, adrs: &impl Address) -> Array<u8, Self::N> {
        self.direct(adrs, [sk_seed.as_ref()])
    }

    #[allow(unexpected_cfgs)]
    fn t<L: ArraySize>(
        &self,
        adrs: &impl Address,
        m: &Array<Array<u8, Self::N>, L>,
    ) -> Array<u8, Self::N> {
        #[cfg(keccak_backend = "soft")]
        {
            let n = N::USIZE / 8;
            let mut hasher = Shake256::default();
            let mut seed_bytes = [0u8; 32];
            store(&self.pk_seed[..n], &mut seed_bytes[..N::USIZE]);
            hasher.update(&seed_bytes[..N::USIZE]);
            hasher.update(adrs.as_ref());
            for i in 0..L::USIZE {
                hasher.update(m[i].as_slice());
            }
            let mut out = Array::<u8, Self::N>::default();
            hasher.finalize_xof_into(&mut out);
            return out;
        }
        #[cfg(not(keccak_backend = "soft"))]
        self.direct(adrs, m.iter().map(Array::as_slice))
    }

    fn h(
        &self,
        adrs: &impl Address,
        m1: &Array<u8, Self::N>,
        m2: &Array<u8, Self::N>,
    ) -> Array<u8, Self::N> {
        self.direct(adrs, [m1.as_slice(), m2.as_slice()])
    }

    fn f(&self, adrs: &impl Address, m: &Array<u8, Self::N>) -> Array<u8, Self::N> {
        self.direct(adrs, [m.as_slice()])
    }

    #[allow(unexpected_cfgs)]
    fn prf_sk_many<A: Address + Clone>(
        &self,
        sk_seed: &SkSeed<Self::N>,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        out: &mut [Array<u8, Self::N>],
    ) {
        #[cfg(keccak_backend = "soft")]
        {
            let mut a = adrs.clone();
            for i in 0..out.len() {
                at(&mut a, i);
                out[i] = self.prf_sk(sk_seed, &a);
            }
            return;
        }
        #[cfg(not(keccak_backend = "soft"))]
        self.keccak.with_backend(Many {
            pk_seed: &self.pk_seed,
            adrs,
            at,
            input: Input::Fixed(sk_seed.as_ref()),
            out,
        });
    }

    #[allow(unexpected_cfgs)]
    fn f_many<A: Address + Clone>(
        &self,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        vals: &mut [Array<u8, Self::N>],
    ) {
        #[cfg(keccak_backend = "soft")]
        {
            let mut a = adrs.clone();
            for i in 0..vals.len() {
                at(&mut a, i);
                vals[i] = self.f(&a, &vals[i]);
            }
            return;
        }
        #[cfg(not(keccak_backend = "soft"))]
        self.keccak.with_backend(Many {
            pk_seed: &self.pk_seed,
            adrs,
            at,
            input: Input::InPlace,
            out: vals,
        });
    }

    #[allow(unexpected_cfgs)]
    fn h_many<A: Address + Clone>(
        &self,
        adrs: &A,
        at: impl Fn(&mut A, usize),
        pairs: &[Array<u8, Self::N>],
        out: &mut [Array<u8, Self::N>],
    ) {
        #[cfg(keccak_backend = "soft")]
        {
            let mut a = adrs.clone();
            for i in 0..out.len() {
                at(&mut a, i);
                out[i] = self.h(&a, &pairs[2 * i], &pairs[2 * i + 1]);
            }
            return;
        }
        #[cfg(not(keccak_backend = "soft"))]
        self.keccak.with_backend(Many {
            pk_seed: &self.pk_seed,
            adrs,
            at,
            input: Input::Pairs(pairs),
            out,
        });
    }

    fn f_chains(
        &self,
        adrs: &WotsHash,
        at: impl Fn(&mut WotsHash, usize),
        vals: &mut [Array<u8, Self::N>],
        start: &[u32],
        steps: &[u32],
    ) {
        self.keccak.with_backend(Chains {
            pk_seed: &self.pk_seed,
            adrs,
            at,
            vals,
            start,
            steps,
        });
    }

    #[cfg(feature = "alloc")]
    fn batch_f<A: Address>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        vals: &mut [Array<u8, Self::N>],
    ) {
        Keccak::new().with_backend(BatchMany {
            pk_seeds,
            adrs,
            pairs: None,
            out: vals,
        });
    }

    #[cfg(feature = "alloc")]
    fn batch_h<A: Address>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        pairs: &[Array<u8, Self::N>],
        out: &mut [Array<u8, Self::N>],
    ) {
        Keccak::new().with_backend(BatchMany {
            pk_seeds,
            adrs,
            pairs: Some(pairs),
            out,
        });
    }

    #[cfg(feature = "alloc")]
    fn batch_t<A: Address, L: ArraySize>(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[A],
        vals: &[Array<Array<u8, Self::N>, L>],
        out: &mut [Array<u8, Self::N>],
    ) {
        Keccak::new().with_backend(BatchT {
            pk_seeds,
            adrs,
            vals,
            out,
        });
    }

    #[cfg(feature = "alloc")]
    fn batch_f_chains(
        pk_seeds: &[&PkSeed<Self::N>],
        adrs: &[WotsHash],
        vals: &mut [Array<u8, Self::N>],
        start: &[u32],
        steps: &[u32],
    ) {
        Keccak::new().with_backend(BatchChains {
            pk_seeds,
            adrs,
            vals,
            start,
            steps,
        });
    }
}

// TODO: Consolidate parameters between Shake and SHA2 instances

/// SHAKE256 at L1 security with small signatures
pub type Shake128s = Shake<U16, U30>;
impl WotsParams for Shake128s {
    type WotsMsgLen = U<32>;
    type WotsSigLen = U<35>;
}
impl XmssParams for Shake128s {
    type HPrime = U<9>;
}
impl HypertreeParams for Shake128s {
    type D = U<7>;
    type H = U<63>;
}
impl ForsParams for Shake128s {
    type K = U<14>;
    type A = U<12>;
    type MD = U<{ (12 * 14usize).div_ceil(8) }>;
}
impl ParameterSet for Shake128s {
    const NAME: &'static str = "SLH-DSA-SHAKE-128s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_128_S;
}

/// SHAKE256 at L1 security with fast signatures
pub type Shake128f = Shake<U16, U34>;
impl WotsParams for Shake128f {
    type WotsMsgLen = U<32>;
    type WotsSigLen = U<35>;
}
impl XmssParams for Shake128f {
    type HPrime = U<3>;
}
impl HypertreeParams for Shake128f {
    type D = U<22>;
    type H = U<66>;
}
impl ForsParams for Shake128f {
    type K = U<33>;
    type A = U<6>;
    type MD = U<25>;
}
impl ParameterSet for Shake128f {
    const NAME: &'static str = "SLH-DSA-SHAKE-128f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_128_F;
}

/// SHAKE256 at L3 security with small signatures
pub type Shake192s = Shake<U24, U39>;
impl WotsParams for Shake192s {
    type WotsMsgLen = U<{ 24 * 2 }>;
    type WotsSigLen = U<{ 24 * 2 + 3 }>;
}
impl XmssParams for Shake192s {
    type HPrime = U<9>;
}
impl HypertreeParams for Shake192s {
    type D = U<7>;
    type H = U<63>;
}
impl ForsParams for Shake192s {
    type K = U<17>;
    type A = U<14>;
    type MD = U<{ (14 * 17usize).div_ceil(8) }>;
}
impl ParameterSet for Shake192s {
    const NAME: &'static str = "SLH-DSA-SHAKE-192s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_192_S;
}

/// SHAKE256 at L3 security with fast signatures
pub type Shake192f = Shake<U24, U42>;
impl WotsParams for Shake192f {
    type WotsMsgLen = U<{ 24 * 2 }>;
    type WotsSigLen = U<{ 24 * 2 + 3 }>;
}
impl XmssParams for Shake192f {
    type HPrime = U<3>;
}
impl HypertreeParams for Shake192f {
    type D = U<22>;
    type H = U<66>;
}
impl ForsParams for Shake192f {
    type K = U<33>;
    type A = U<8>;
    type MD = U<{ (33 * 8usize).div_ceil(8) }>;
}
impl ParameterSet for Shake192f {
    const NAME: &'static str = "SLH-DSA-SHAKE-192f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_192_F;
}

/// SHAKE256 at L5 security with small signatures
pub type Shake256s = Shake<U32, U47>;
impl WotsParams for Shake256s {
    type WotsMsgLen = U<{ 32 * 2 }>;
    type WotsSigLen = U<{ 32 * 2 + 3 }>;
}
impl XmssParams for Shake256s {
    type HPrime = U<8>;
}
impl HypertreeParams for Shake256s {
    type D = U<8>;
    type H = U<64>;
}
impl ForsParams for Shake256s {
    type K = U<22>;
    type A = U<14>;
    type MD = U<{ (14 * 22usize).div_ceil(8) }>;
}
impl ParameterSet for Shake256s {
    const NAME: &'static str = "SLH-DSA-SHAKE-256s";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_256_S;
}

/// SHAKE256 at L5 security with fast signatures
pub type Shake256f = Shake<U32, U49>;
impl WotsParams for Shake256f {
    type WotsMsgLen = U<{ 32 * 2 }>;
    type WotsSigLen = U<{ 32 * 2 + 3 }>;
}
impl XmssParams for Shake256f {
    type HPrime = U<4>;
}
impl HypertreeParams for Shake256f {
    type D = U<17>;
    type H = U<68>;
}
impl ForsParams for Shake256f {
    type K = U<35>;
    type A = U<9>;
    type MD = U<{ (35 * 9usize).div_ceil(8) }>;
}
impl ParameterSet for Shake256f {
    const NAME: &'static str = "SLH-DSA-SHAKE-256f";

    #[cfg(feature = "pkcs8")]
    const ALGORITHM_OID: pkcs8::ObjectIdentifier = fips205::ID_SLH_DSA_SHAKE_256_F;
}

#[cfg(test)]
mod tests {
    use super::*;
    use hex_literal::hex;
    fn prf_msg<H: HashSuite>() {
        let sk_prf = SkPrf(Array::<u8, H::N>::from_fn(|_| 0));
        let opt_rand = Array::<u8, H::N>::from_fn(|_| 1);
        let msg = [2u8; 32];

        let expected = hex!("bc5c062307df0a41aeeae19ad655f7b2");

        let result = H::prf_msg(&sk_prf, &opt_rand, &[&[msg]]);

        assert_eq!(result.as_slice(), expected);
    }

    #[test]
    fn prf_msg_16_30() {
        prf_msg::<Shake128f>();
    }
}
