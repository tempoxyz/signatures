//! Algorithms 30, 31 and 34 on as many SHAKE instances as the Keccak backend permutes at once.

#[cfg(test)]
use super::rej_ntt_coeffs;
use super::{
    expand_mask_xof, rej_bounded_coeffs, rej_bounded_poly, rej_ntt_poly,
    rejection::rej_ntt_block_168,
};
use crate::{
    algebra::Elem,
    param::{Eta, MaskSamplingSize},
};
use core::marker::PhantomData;
use hybrid_array::{Array, typenum::Unsigned};
use keccak::{Backend, BackendClosure, Keccak, ParLanes1600, ParLanesFn1600};
#[cfg(feature = "zeroize")]
use zeroize::Zeroize;

const SHAKE128_RATE: usize = 168;
const SHAKE256_RATE: usize = 136;

/// The coefficients of a polynomial and the two bytes following the seed in its XOF input.
pub(super) type Entry<'a> = (&'a mut [Elem; 256], [u8; 2]);

type Batch<'a, B> = Array<Option<Entry<'a>>, <B as Backend>::ParLanesSize1600>;

/// A rejection or mask sampler over an XOF of `seed || nonce`.
pub(super) trait Sampler {
    /// The XOF block size in bytes.
    const RATE: usize;

    /// Samples one polynomial from one XOF instance.
    fn sample(seed: &[u8], entry: Entry<'_>);

    /// Samples one polynomial per lane.
    ///
    /// `seed` must be shorter than `RATE - 2` bytes.
    fn sample_batch<B: Backend>(seed: &[u8], batch: &mut Batch<'_, B>);
}

/// Samples every entry, in batches where the Keccak backend permutes several states at once.
pub(super) fn sample<'a, S: Sampler>(seed: &[u8], entries: impl Iterator<Item = Entry<'a>>) {
    struct Sample<'s, S, I> {
        seed: &'s [u8],
        entries: I,
        sampler: PhantomData<S>,
    }

    impl<'a, S: Sampler, I: Iterator<Item = Entry<'a>>> BackendClosure for Sample<'_, S, I> {
        fn call_once<B: Backend>(mut self) {
            let is_batchable = self.seed.len() + 2 < S::RATE;

            loop {
                let mut batch: Batch<'_, B> = Array::from_fn(|_| self.entries.next());
                match batch.as_mut_slice() {
                    [] | [None, ..] => break,
                    [Some(_), Some(_), ..] if is_batchable => {
                        S::sample_batch::<B>(self.seed, &mut batch);
                    }
                    _ => {
                        for entry in batch.iter_mut().filter_map(Option::take) {
                            S::sample(self.seed, entry);
                        }
                    }
                }
            }
        }
    }

    Keccak::new().with_backend(Sample {
        seed,
        entries: entries.fuse(),
        sampler: PhantomData::<S>,
    });
}

/// SHAKE instances after their input, with blocks of `RATE` bytes, stored lane-sliced.
struct Shake<B: Backend, const RATE: usize, const SECRET: bool> {
    lanes: ParLanes1600<B>,
    permute: ParLanesFn1600<B>,
}

impl<B: Backend, const RATE: usize, const SECRET: bool> Shake<B, RATE, SECRET> {
    /// Absorbs `seed || nonce` into the state of each lane. A lane without an entry absorbs a
    /// zero nonce.
    ///
    /// # Panics
    /// If `seed` is not shorter than `RATE - 2` bytes.
    fn new(seed: &[u8], batch: &Batch<'_, B>) -> Self {
        const { assert!(RATE <= 200 && RATE.is_multiple_of(8)) };
        assert!(seed.len() + 2 < RATE);

        // The instances differ only in the nonce, which follows the seed.
        let mut block = [0u8; 200];
        block[..seed.len()].copy_from_slice(seed);
        block[seed.len() + 2] = 0x1f;
        block[RATE - 1] ^= 0x80;
        let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());
        for (word_slot, chunk) in lanes.iter_mut().zip(block[..RATE].as_chunks::<8>().0) {
            let w = u64::from_le_bytes(*chunk);
            for slot in word_slot.iter_mut() {
                *slot = w;
            }
        }
        #[cfg(feature = "zeroize")]
        if SECRET {
            block[..].zeroize();
        }

        for (lane, entry) in batch.iter().enumerate() {
            let nonce = entry.as_ref().map_or([0; 2], |(_, nonce)| *nonce);
            for (i, byte) in (seed.len()..).zip(nonce) {
                lanes[i >> 3][lane] ^= u64::from(byte) << ((i & 7) << 3);
            }
        }

        Self {
            lanes,
            permute: B::get_par_f1600_lanes(),
        }
    }

    /// Permutes all lanes once and extracts `RATE` bytes for each active lane into a single
    /// reusable L1-resident buffer of size `BUF >= RATE`, invoking `f(lane, &buf)`.
    fn squeeze_block<const BUF: usize>(
        &mut self,
        active_mask: u64,
        mut f: impl FnMut(usize, &[u8; BUF]),
    ) {
        const { assert!(RATE <= 200 && BUF >= RATE && RATE.is_multiple_of(8)) };
        (self.permute)(&mut self.lanes);
        let mut buf = [0u8; BUF];
        let words_per_block = RATE >> 3;
        for lane in 0..<B::ParLanesSize1600 as Unsigned>::USIZE {
            if (active_mask >> lane) & 1 == 0 {
                continue;
            }
            for (dst, word_lane) in buf[..RATE]
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(&self.lanes[..words_per_block])
            {
                *dst = word_lane[lane].to_le_bytes();
            }
            f(lane, &buf);
        }
        #[cfg(feature = "zeroize")]
        if SECRET {
            buf[..].zeroize();
        }
    }

    /// Fills each output with the next bytes of its instance.
    ///
    /// Discards the rest of the last block, so only a multiple of `RATE` bytes can be continued.
    fn squeeze<T: AsMut<[u8]>>(&mut self, outputs: &mut Array<T, B::ParLanesSize1600>) {
        let len = outputs.iter_mut().map(|x| x.as_mut().len()).max();
        for index in 0..len.unwrap_or(0).div_ceil(RATE) {
            (self.permute)(&mut self.lanes);

            for (lane, output) in outputs.iter_mut().enumerate() {
                if let Some(block) = output.as_mut().chunks_mut(RATE).nth(index) {
                    // Whole words have a constant size, so their copies stay inline.
                    let (words, rest) = block.as_chunks_mut::<8>();
                    for (bytes, word_lane) in words.iter_mut().zip(&self.lanes) {
                        *bytes = word_lane[lane].to_le_bytes();
                    }
                    if let Some(word_lane) = self.lanes.get(words.len()) {
                        rest.copy_from_slice(&word_lane[lane].to_le_bytes()[..rest.len()]);
                    }
                }
            }
        }
    }
}

#[cfg(feature = "zeroize")]
impl<B: Backend, const RATE: usize, const SECRET: bool> Drop for Shake<B, RATE, SECRET> {
    fn drop(&mut self) {
        if SECRET {
            for lane in &mut self.lanes {
                lane.as_mut_slice().zeroize();
            }
        }
    }
}

/// Runs `rej` over `first` and then over further blocks until every entry has 256 coefficients.
fn sample_by_rejection<B: Backend, const RATE: usize, const FIRST: usize, const SECRET: bool>(
    seed: &[u8],
    batch: &mut Batch<'_, B>,
    rej: impl Fn(&mut [Elem; 256], usize, &[u8]) -> usize,
) {
    const { assert!(FIRST.is_multiple_of(RATE)) };
    let mut xof = Shake::<B, RATE, SECRET>::new(seed, batch);

    let mut first: Array<[u8; FIRST], B::ParLanesSize1600> = Array::from_fn(|_| [0; FIRST]);
    xof.squeeze(&mut first);
    let mut counts: Array<usize, B::ParLanesSize1600> = Array::from_fn(|lane| match &mut batch[lane] {
        Some((coeffs, _)) => rej(coeffs, 0, &first[lane]),
        None => 256,
    });

    if counts.iter().any(|n| *n < 256) {
        let mut block: Array<[u8; RATE], B::ParLanesSize1600> = Array::from_fn(|_| [0; RATE]);
        while counts.iter().any(|n| *n < 256) {
            xof.squeeze(&mut block);
            for ((entry, n), block) in batch.iter_mut().zip(&mut counts).zip(&block) {
                if let Some((coeffs, _)) = entry {
                    *n = rej(coeffs, *n, block);
                }
            }
        }
        #[cfg(feature = "zeroize")]
        if SECRET {
            for bytes in &mut block {
                bytes[..].zeroize();
            }
        }
    }

    #[cfg(feature = "zeroize")]
    if SECRET {
        for bytes in &mut first {
            bytes[..].zeroize();
        }
    }
}

/// Co-schedules `tr = SHAKE256(enc, 64)` in lane 0 alongside `ExpandA` (`RejNtt`) entries in
/// lanes `1..W` whenever the Keccak backend permutes at least 2 states at once.
pub(super) fn expand_a_and_hash_tr<'a>(
    rho: &'a [u8],
    enc: &'a [u8],
    entries: impl Iterator<Item = Entry<'a>>,
) -> [u8; 64] {
    struct CoSched<'r, 'a, I> {
        rho: &'a [u8],
        enc: &'a [u8],
        entries: I,
        tr: &'r mut [u8; 64],
    }

    /// Absorbs one 136-byte SHAKE256 block of `enc` into lane 0 of `lanes`, returning `true`
    /// if that block was the final padded block.
    #[inline]
    fn absorb_tr_block<B: Backend>(
        lanes: &mut ParLanes1600<B>,
        enc: &[u8],
        offset: &mut usize,
    ) -> bool {
        let rem = enc.len() - *offset;
        if rem >= SHAKE256_RATE {
            let chunk = &enc[*offset..*offset + SHAKE256_RATE];
            for (word_slot, bytes) in lanes.iter_mut().zip(chunk.as_chunks::<8>().0) {
                word_slot[0] ^= u64::from_le_bytes(*bytes);
            }
            *offset += SHAKE256_RATE;
            false
        } else {
            let mut block = [0u8; SHAKE256_RATE];
            block[..rem].copy_from_slice(&enc[*offset..]);
            block[rem] = 0x1f;
            block[SHAKE256_RATE - 1] ^= 0x80;
            for (word_slot, bytes) in lanes.iter_mut().zip(block.as_chunks::<8>().0) {
                word_slot[0] ^= u64::from_le_bytes(*bytes);
            }
            *offset = enc.len();
            true
        }
    }

    impl<'a, I: Iterator<Item = Entry<'a>>> BackendClosure for CoSched<'_, 'a, I> {
        fn call_once<B: Backend>(mut self) {
            let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
            if width < 2 || self.rho.len() + 2 >= SHAKE128_RATE {
                let mut h = crate::crypto::H::default().absorb(self.enc);
                let tr: crate::B64 = h.squeeze_new();
                *self.tr = tr.into();
                for entry in self.entries {
                    RejNtt::sample(self.rho, entry);
                }
                return;
            }

            let permute = B::get_par_f1600_lanes();
            let mut tr_offset = 0usize;
            let mut tr_done = false;

            // Precompute shared SHAKE128 seed+padding words for ExpandA lanes.
            let mut seed_block = [0u8; 200];
            seed_block[..self.rho.len()].copy_from_slice(self.rho);
            seed_block[self.rho.len() + 2] = 0x1f;
            seed_block[SHAKE128_RATE - 1] ^= 0x80;
            let shared_words: [u64; 21] = core::array::from_fn(|i| {
                u64::from_le_bytes(core::array::from_fn(|j| seed_block[8 * i + j]))
            });

            #[inline]
            fn init_ntt_lane<B: Backend>(
                lanes: &mut ParLanes1600<B>,
                lane: usize,
                shared_words: &[u64; 21],
                rho_len: usize,
                nonce: [u8; 2],
            ) {
                for (w, &val) in shared_words.iter().enumerate() {
                    lanes[w][lane] = val;
                }
                for w in 21..25 {
                    lanes[w][lane] = 0;
                }
                for (i, byte) in (rho_len..).zip(nonce) {
                    lanes[i >> 3][lane] ^= u64::from(byte) << ((i & 7) << 3);
                }
            }

            let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());
            let mut active: Batch<'_, B> = Array::from_fn(|lane| {
                if lane == 0 {
                    None
                } else {
                    let entry = self.entries.next();
                    if let Some((_, nonce)) = &entry {
                        init_ntt_lane::<B>(&mut lanes, lane, &shared_words, self.rho.len(), *nonce);
                    }
                    entry
                }
            });
            let mut counts: Array<usize, B::ParLanesSize1600> =
                Array::from_fn(|lane| if active[lane].is_some() { 0 } else { 256 });
            let mut buf = [0u8; SHAKE128_RATE + 8];
            let words_per_block = SHAKE128_RATE >> 3;

            // Unified dynamic lane-refill loop: lane 0 hashes `tr` and joins the ExpandA pool
            // as soon as `tr` finishes; every ExpandA lane refills immediately upon reaching 256.
            loop {
                let any_ntt = active.iter().any(Option::is_some);
                if tr_done && !any_ntt {
                    break;
                }

                let tr_finishing = if !tr_done {
                    absorb_tr_block::<B>(&mut lanes, self.enc, &mut tr_offset)
                } else {
                    false
                };

                permute(&mut lanes);

                if tr_finishing {
                    for (dst, word_lane) in
                        self.tr.as_chunks_mut::<8>().0.iter_mut().zip(&lanes[..8])
                    {
                        *dst = word_lane[0].to_le_bytes();
                    }
                    tr_done = true;
                    if let Some(next_entry) = self.entries.next() {
                        init_ntt_lane::<B>(&mut lanes, 0, &shared_words, self.rho.len(), next_entry.1);
                        active[0] = Some(next_entry);
                        counts[0] = 0;
                    }
                }

                let start_lane = usize::from(!tr_done || tr_finishing);
                for lane in start_lane..width {
                    if active[lane].is_none() {
                        continue;
                    }
                    for (dst, word_lane) in buf[..SHAKE128_RATE]
                        .as_chunks_mut::<8>()
                        .0
                        .iter_mut()
                        .zip(&lanes[..words_per_block])
                    {
                        *dst = word_lane[lane].to_le_bytes();
                    }
                    if let Some((coeffs, _)) = &mut active[lane] {
                        counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
                    }
                    if counts[lane] == 256 {
                        if let Some(next_entry) = self.entries.next() {
                            init_ntt_lane::<B>(&mut lanes, lane, &shared_words, self.rho.len(), next_entry.1);
                            active[lane] = Some(next_entry);
                            counts[lane] = 0;
                        } else {
                            active[lane] = None;
                        }
                    }
                }
            }
        }
    }

    let mut tr = [0u8; 64];
    Keccak::new().with_backend(CoSched {
        rho,
        enc,
        entries: entries.fuse(),
        tr: &mut tr,
    });
    tr
}

/// Samples public `ExpandA` entries with dynamic lane-refill so finished lanes immediately
/// start the next polynomial without idling on stragglers.
pub(super) fn expand_a_dynamic<'a>(rho: &'a [u8], entries: impl Iterator<Item = Entry<'a>>) {
    struct DynExpandA<'a, I> {
        rho: &'a [u8],
        entries: I,
    }

    impl<'a, I: Iterator<Item = Entry<'a>>> BackendClosure for DynExpandA<'a, I> {
        fn call_once<B: Backend>(mut self) {
            let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
            if width < 2 || self.rho.len() + 2 >= SHAKE128_RATE {
                for entry in self.entries {
                    RejNtt::sample(self.rho, entry);
                }
                return;
            }
            let permute = B::get_par_f1600_lanes();
            let mut seed_block = [0u8; 200];
            seed_block[..self.rho.len()].copy_from_slice(self.rho);
            seed_block[self.rho.len() + 2] = 0x1f;
            seed_block[SHAKE128_RATE - 1] ^= 0x80;
            let shared_words: [u64; 21] = core::array::from_fn(|i| {
                u64::from_le_bytes(core::array::from_fn(|j| seed_block[8 * i + j]))
            });
            let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());
            let mut active: Batch<'_, B> = Array::from_fn(|lane| {
                let entry = self.entries.next();
                if let Some((_, nonce)) = &entry {
                    for (w, &val) in shared_words.iter().enumerate() {
                        lanes[w][lane] = val;
                    }
                    for (i, byte) in (self.rho.len()..).zip(*nonce) {
                        lanes[i >> 3][lane] ^= u64::from(byte) << ((i & 7) << 3);
                    }
                }
                entry
            });
            let mut counts: Array<usize, B::ParLanesSize1600> =
                Array::from_fn(|lane| if active[lane].is_some() { 0 } else { 256 });
            let mut buf = [0u8; SHAKE128_RATE + 8];
            let words_per_block = SHAKE128_RATE >> 3;

            while active.iter().any(Option::is_some) {
                permute(&mut lanes);
                for lane in 0..width {
                    if active[lane].is_none() {
                        continue;
                    }
                    for (dst, word_lane) in buf[..SHAKE128_RATE]
                        .as_chunks_mut::<8>()
                        .0
                        .iter_mut()
                        .zip(&lanes[..words_per_block])
                    {
                        *dst = word_lane[lane].to_le_bytes();
                    }
                    if let Some((coeffs, _)) = &mut active[lane] {
                        counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
                    }
                    if counts[lane] == 256 {
                        if let Some(next_entry) = self.entries.next() {
                            for (w, &val) in shared_words.iter().enumerate() {
                                lanes[w][lane] = val;
                            }
                            for w in 21..25 {
                                lanes[w][lane] = 0;
                            }
                            for (i, byte) in (self.rho.len()..).zip(next_entry.1) {
                                lanes[i >> 3][lane] ^= u64::from(byte) << ((i & 7) << 3);
                            }
                            active[lane] = Some(next_entry);
                            counts[lane] = 0;
                        } else {
                            active[lane] = None;
                        }
                    }
                }
            }
        }
    }

    Keccak::new().with_backend(DynExpandA {
        rho,
        entries: entries.fuse(),
    });
}

/// Samples public `ExpandA` entries from potentially distinct `rho` seeds with dynamic
/// lane-refill across all `B::ParLanesSize1600` lanes.
pub(crate) fn expand_a_multi_rho<'a, B: Backend>(
    entries: impl Iterator<Item = (&'a [u8], &'a mut [Elem; 256], [u8; 2])>,
) {
    let mut entries = entries.fuse();
    let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
    if width < 2 {
        for (rho, coeffs, [s, r]) in entries {
            *coeffs = rej_ntt_poly(rho, r, s).0.into();
        }
        return;
    }
    let permute = B::get_par_f1600_lanes();
    let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());

    #[inline]
    fn init_lane<B: Backend>(lanes: &mut ParLanes1600<B>, lane: usize, rho: &[u8], nonce: [u8; 2]) {
        debug_assert_eq!(rho.len(), 32);
        for (w, chunk) in rho.as_chunks::<8>().0.iter().enumerate() {
            lanes[w][lane] = u64::from_le_bytes(*chunk);
        }
        lanes[4][lane] = u64::from(nonce[0]) | (u64::from(nonce[1]) << 8) | (0x1fu64 << 16);
        for w in 5..20 {
            lanes[w][lane] = 0;
        }
        lanes[20][lane] = 0x80u64 << 56;
        for w in 21..25 {
            lanes[w][lane] = 0;
        }
    }

    let mut active: Array<Option<&'a mut [Elem; 256]>, B::ParLanesSize1600> =
        Array::from_fn(|lane| match entries.next() {
            Some((rho, coeffs, nonce)) => {
                init_lane::<B>(&mut lanes, lane, rho, nonce);
                Some(coeffs)
            }
            None => None,
        });
    let mut counts: Array<usize, B::ParLanesSize1600> =
        Array::from_fn(|lane| if active[lane].is_some() { 0 } else { 256 });
    let mut buf = [0u8; SHAKE128_RATE + 8];
    let words_per_block = SHAKE128_RATE >> 3;

    while active.iter().any(Option::is_some) {
        permute(&mut lanes);
        for lane in 0..width {
            let Some(coeffs) = active[lane].as_mut() else {
                continue;
            };
            for (dst, word_lane) in buf[..SHAKE128_RATE]
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(&lanes[..words_per_block])
            {
                *dst = word_lane[lane].to_le_bytes();
            }
            counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
            if counts[lane] == 256 {
                if let Some((rho, next_coeffs, nonce)) = entries.next() {
                    init_lane::<B>(&mut lanes, lane, rho, nonce);
                    active[lane] = Some(next_coeffs);
                    counts[lane] = 0;
                } else {
                    active[lane] = None;
                }
            }
        }
    }
}

/// Algorithm 30 `RejNTTPoly`, with the nonce `[s, r]`.
pub(super) struct RejNtt;

impl Sampler for RejNtt {
    const RATE: usize = SHAKE128_RATE;

    fn sample(seed: &[u8], (coeffs, [s, r]): Entry<'_>) {
        *coeffs = rej_ntt_poly(seed, r, s).0.into();
    }

    // The XOF input is the public seed `rho`, so the data-dependent loop does not leak secrets.
    fn sample_batch<B: Backend>(seed: &[u8], batch: &mut Batch<'_, B>) {
        let mut xof = Shake::<B, SHAKE128_RATE, false>::new(seed, batch);
        let mut counts: Array<usize, B::ParLanesSize1600> =
            Array::from_fn(|lane| if batch[lane].is_some() { 0 } else { 256 });

        // Squeeze one 168-byte block at a time into a single 176-byte L1-resident buffer
        // (8 trailing zero bytes let AVX2 process all 7 * 24 = 168 bytes without a scalar tail).
        loop {
            let mut active_mask = 0u64;
            for (lane, &n) in counts.iter().enumerate() {
                if n < 256 {
                    active_mask |= 1u64 << lane;
                }
            }
            if active_mask == 0 {
                break;
            }
            xof.squeeze_block::<{ SHAKE128_RATE + 8 }>(active_mask, |lane, buf| {
                if let Some((coeffs, _)) = &mut batch[lane] {
                    counts[lane] = rej_ntt_block_168(coeffs, counts[lane], buf);
                }
            });
        }
    }
}

/// Algorithm 31 `RejBoundedPoly` with eta 2, with the nonce in little-endian order.
pub(super) struct RejBoundedTwo;

impl Sampler for RejBoundedTwo {
    const RATE: usize = SHAKE256_RATE;

    fn sample(seed: &[u8], (coeffs, nonce): Entry<'_>) {
        *coeffs = rej_bounded_poly(seed, Eta::Two, u16::from_le_bytes(nonce))
            .0
            .into();
    }

    fn sample_batch<B: Backend>(seed: &[u8], batch: &mut Batch<'_, B>) {
        sample_by_rejection::<B, SHAKE256_RATE, { 2 * SHAKE256_RATE }, true>(
            seed,
            batch,
            |c, n, b| rej_bounded_coeffs(c, n, b, Eta::Two),
        );
    }
}

/// Algorithm 31 `RejBoundedPoly` with eta 4, with the nonce in little-endian order.
pub(super) struct RejBoundedFour;

impl Sampler for RejBoundedFour {
    const RATE: usize = SHAKE256_RATE;

    fn sample(seed: &[u8], (coeffs, nonce): Entry<'_>) {
        *coeffs = rej_bounded_poly(seed, Eta::Four, u16::from_le_bytes(nonce))
            .0
            .into();
    }

    fn sample_batch<B: Backend>(seed: &[u8], batch: &mut Batch<'_, B>) {
        sample_by_rejection::<B, SHAKE256_RATE, { 2 * SHAKE256_RATE }, true>(
            seed,
            batch,
            |c, n, b| rej_bounded_coeffs(c, n, b, Eta::Four),
        );
    }
}

/// Algorithm 34 `ExpandMask` for one polynomial, with the nonce in little-endian order.
pub(super) struct Mask<Gamma1>(PhantomData<Gamma1>);

impl<Gamma1: MaskSamplingSize> Sampler for Mask<Gamma1> {
    const RATE: usize = SHAKE256_RATE;

    fn sample(seed: &[u8], (coeffs, nonce): Entry<'_>) {
        #[cfg_attr(not(feature = "zeroize"), allow(unused_mut))]
        let mut v = expand_mask_xof::<Gamma1>(seed, u16::from_le_bytes(nonce));
        *coeffs = Gamma1::unpack(&v).0.into();
        #[cfg(feature = "zeroize")]
        v.as_mut_slice().zeroize();
    }

    fn sample_batch<B: Backend>(seed: &[u8], batch: &mut Batch<'_, B>) {
        let mut xof = Shake::<B, SHAKE256_RATE, true>::new(seed, batch);
        let mut packed: Array<Array<u8, Gamma1::SampleSize>, B::ParLanesSize1600> = Array::default();
        xof.squeeze(&mut packed);

        for (entry, v) in batch.iter_mut().zip(&packed) {
            if let Some((coeffs, _)) = entry {
                **coeffs = Gamma1::unpack(v).0.into();
            }
        }

        #[cfg(feature = "zeroize")]
        for bytes in &mut packed {
            bytes.as_mut_slice().zeroize();
        }
    }
}

#[cfg(test)]
#[allow(clippy::as_conversions, reason = "tests")]
#[allow(clippy::cast_possible_truncation, reason = "tests")]
#[allow(clippy::integer_division_remainder_used, reason = "tests")]
mod tests {
    use super::*;
    use crate::{MlDsa44, MlDsa65, ParameterSet};

    fn seed<const N: usize>(n: u8) -> [u8; N] {
        core::array::from_fn(|i| n.wrapping_mul(31).wrapping_add(i as u8))
    }

    fn lanes_to_fill<B: Backend>(n: u8) -> usize {
        let lanes = <B::ParLanesSize1600 as Unsigned>::USIZE;
        if n.is_multiple_of(2) {
            lanes
        } else {
            (lanes - 1).max(1)
        }
    }

    fn check_batch<B: Backend, const N: usize>(
        sample_batch: impl Fn(&[u8], &mut Batch<'_, B>),
        sample: impl Fn(&[u8], Entry<'_>),
    ) {
        for n in 0..40 {
            let seed = seed::<N>(n);
            let filled = lanes_to_fill::<B>(n);
            let nonce = |lane: usize| [n ^ 0x55, lane as u8];

            let mut outputs: Array<[Elem; 256], B::ParLanesSize1600> =
                Array::from_fn(|_| [Elem::new(0); 256]);
            {
                let mut slots = outputs.iter_mut().enumerate();
                let mut batch = Array::from_fn(|_| {
                    let slot = slots.next().filter(|(lane, _)| *lane < filled);
                    slot.map(|(lane, coeffs)| (coeffs, nonce(lane)))
                });
                sample_batch(&seed, &mut batch);
            }

            for (lane, output) in outputs.iter().enumerate() {
                let mut expected = [Elem::new(0); 256];
                if lane < filled {
                    sample(&seed, (&mut expected, nonce(lane)));
                }
                assert_eq!(*output, expected, "n = {n}, lane = {lane}");
            }
        }
    }

    struct Batches;

    impl BackendClosure for Batches {
        fn call_once<B: Backend>(self) {
            check_batch::<B, 32>(RejNtt::sample_batch::<B>, RejNtt::sample);
            check_batch::<B, 64>(RejBoundedTwo::sample_batch::<B>, RejBoundedTwo::sample);
            check_batch::<B, 64>(RejBoundedFour::sample_batch::<B>, RejBoundedFour::sample);

            type Gamma17 = <MlDsa44 as ParameterSet>::Gamma1;
            type Gamma19 = <MlDsa65 as ParameterSet>::Gamma1;
            check_batch::<B, 64>(Mask::<Gamma17>::sample_batch::<B>, Mask::<Gamma17>::sample);
            check_batch::<B, 64>(Mask::<Gamma19>::sample_batch::<B>, Mask::<Gamma19>::sample);
        }
    }

    #[test]
    fn batches_match_single_instances() {
        Keccak::new().with_backend(Batches);
    }

    struct PartialWord;

    impl BackendClosure for PartialWord {
        fn call_once<B: Backend>(self) {
            const RATE: usize = SHAKE256_RATE;
            const LEN: usize = 2 * RATE + 13;
            let seed = seed::<32>(7);
            let batch: Batch<'_, B> = Array::from_fn(|_| None);

            let mut whole: Array<[u8; 3 * RATE], B::ParLanesSize1600> = Array::from_fn(|_| [0; _]);
            Shake::<B, RATE, false>::new(&seed, &batch).squeeze(&mut whole);
            let mut partial: Array<[u8; LEN], B::ParLanesSize1600> = Array::from_fn(|_| [0; LEN]);
            Shake::<B, RATE, false>::new(&seed, &batch).squeeze(&mut partial);

            for (partial, whole) in partial.iter().zip(&whole) {
                assert_eq!(partial[..], whole[..LEN]);
            }
        }
    }

    #[test]
    fn squeeze_ends_inside_a_word() {
        Keccak::new().with_backend(PartialWord);
    }

    struct ShortFirstBuffers;

    impl BackendClosure for ShortFirstBuffers {
        fn call_once<B: Backend>(self) {
            check_batch::<B, 32>(
                |seed, batch| {
                    sample_by_rejection::<B, SHAKE128_RATE, SHAKE128_RATE, false>(
                        seed,
                        batch,
                        rej_ntt_coeffs,
                    );
                },
                RejNtt::sample,
            );
            check_batch::<B, 64>(
                |seed, batch| {
                    sample_by_rejection::<B, SHAKE256_RATE, SHAKE256_RATE, true>(
                        seed,
                        batch,
                        |c, n, b| rej_bounded_coeffs(c, n, b, Eta::Four),
                    );
                },
                RejBoundedFour::sample,
            );
        }
    }

    #[test]
    fn rejection_continues_past_the_first_buffer() {
        Keccak::new().with_backend(ShortFirstBuffers);
    }

    struct Marker;

    impl Sampler for Marker {
        const RATE: usize = SHAKE256_RATE;

        fn sample(_: &[u8], (coeffs, _): Entry<'_>) {
            coeffs[0] = Elem::new(1);
        }

        fn sample_batch<B: Backend>(_: &[u8], batch: &mut Batch<'_, B>) {
            for (coeffs, _) in batch.iter_mut().flatten() {
                coeffs[0] = Elem::new(2);
            }
        }
    }

    struct Lanes(usize);

    impl BackendClosure for &mut Lanes {
        fn call_once<B: Backend>(self) {
            self.0 = <B::ParLanesSize1600 as Unsigned>::USIZE;
        }
    }

    #[test]
    fn every_entry_is_sampled_once() {
        let mut lanes = Lanes(0);
        Keccak::new().with_backend(&mut lanes);
        let lanes = lanes.0;

        for len in 0..=9 {
            let mut polys = [[Elem::new(0); 256]; 9];
            sample::<Marker>(&[0; 64], polys[..len].iter_mut().map(|p| (p, [0, 0])));

            let leftover = if lanes == 1 {
                len
            } else {
                usize::from(len % lanes == 1)
            };
            for (i, p) in polys.iter().enumerate() {
                let expected = match i {
                    i if i >= len => 0,
                    i if i >= len - leftover => 1,
                    _ => 2,
                };
                assert_eq!(p[0].0, expected, "len = {len}, i = {i}");
            }

            let mut polys = [[Elem::new(0); 256]; 9];
            sample::<Marker>(&[0; 134], polys[..len].iter_mut().map(|p| (p, [0, 0])));
            assert!(polys[..len].iter().all(|p| p[0].0 == 1));
        }
    }
}
