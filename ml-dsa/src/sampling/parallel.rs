//! Algorithms 30, 31 and 34 on as many SHAKE instances as the Keccak backend permutes at once.

#[cfg(test)]
use super::rej_ntt_coeffs;
use super::{
    NttPolynomial, NttVector, expand_mask_xof, rej_bounded_coeffs, rej_bounded_poly, rej_ntt_poly,
    rejection::rej_ntt_block_168,
};
use crate::{
    algebra::Elem,
    param::{Eta, MaskSamplingSize},
};
use core::marker::PhantomData;
use hybrid_array::{Array, ArraySize, typenum::Unsigned};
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
    let mut counts: Array<usize, B::ParLanesSize1600> =
        Array::from_fn(|lane| match &mut batch[lane] {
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
                        init_ntt_lane::<B>(
                            &mut lanes,
                            0,
                            &shared_words,
                            self.rho.len(),
                            next_entry.1,
                        );
                        active[0] = Some(next_entry);
                        counts[0] = 0;
                    }
                }

                let start_lane = usize::from(!tr_done || tr_finishing);
                #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
                if width == 8 && crate::ntt::has_avx512() && crate::ntt::has_avx2() {
                    #[allow(unsafe_code)]
                    // SAFETY: width == 8, AVX-512F, and AVX2 (+POPCNT) were checked above.
                    let bufs = unsafe { transpose_8_blocks_avx512::<B>(&lanes) };
                    for lane in start_lane..8 {
                        if let Some((coeffs, _)) = &mut active[lane] {
                            #[allow(unsafe_code)]
                            // SAFETY: AVX-512F/BW/VL and AVX2 checked above.
                            let next = unsafe {
                                rej_ntt_block_168_avx512(coeffs, counts[lane], &bufs[lane])
                            };
                            counts[lane] = next;
                        }
                        if active[lane].is_some() && counts[lane] == 256 {
                            if let Some(next_entry) = self.entries.next() {
                                init_ntt_lane::<B>(
                                    &mut lanes,
                                    lane,
                                    &shared_words,
                                    self.rho.len(),
                                    next_entry.1,
                                );
                                active[lane] = Some(next_entry);
                                counts[lane] = 0;
                            } else {
                                active[lane] = None;
                            }
                        }
                    }
                    continue;
                }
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
                            init_ntt_lane::<B>(
                                &mut lanes,
                                lane,
                                &shared_words,
                                self.rho.len(),
                                next_entry.1,
                            );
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

/// Pure register-level AVX-512F 8×8 `u64` lane-slice transpose:
/// `out[lane].lane64[w] == rows[w].lane64[lane]` for all `lane, w < 8`.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline]
#[target_feature(enable = "avx512f")]
pub(crate) fn transpose_8x8_regs(
    rows: [core::arch::x86_64::__m512i; 8],
) -> [core::arch::x86_64::__m512i; 8] {
    use core::arch::x86_64::{_mm512_shuffle_i64x2, _mm512_unpackhi_epi64, _mm512_unpacklo_epi64};
    let t0 = _mm512_unpacklo_epi64(rows[0], rows[1]);
    let t1 = _mm512_unpackhi_epi64(rows[0], rows[1]);
    let t2 = _mm512_unpacklo_epi64(rows[2], rows[3]);
    let t3 = _mm512_unpackhi_epi64(rows[2], rows[3]);
    let t4 = _mm512_unpacklo_epi64(rows[4], rows[5]);
    let t5 = _mm512_unpackhi_epi64(rows[4], rows[5]);
    let t6 = _mm512_unpacklo_epi64(rows[6], rows[7]);
    let t7 = _mm512_unpackhi_epi64(rows[6], rows[7]);

    let u0 = _mm512_shuffle_i64x2::<0x44>(t0, t2);
    let u1 = _mm512_shuffle_i64x2::<0x44>(t1, t3);
    let u2 = _mm512_shuffle_i64x2::<0xEE>(t0, t2);
    let u3 = _mm512_shuffle_i64x2::<0xEE>(t1, t3);
    let u4 = _mm512_shuffle_i64x2::<0x44>(t4, t6);
    let u5 = _mm512_shuffle_i64x2::<0x44>(t5, t7);
    let u6 = _mm512_shuffle_i64x2::<0xEE>(t4, t6);
    let u7 = _mm512_shuffle_i64x2::<0xEE>(t5, t7);

    [
        _mm512_shuffle_i64x2::<0x88>(u0, u4),
        _mm512_shuffle_i64x2::<0x88>(u1, u5),
        _mm512_shuffle_i64x2::<0xDD>(u0, u4),
        _mm512_shuffle_i64x2::<0xDD>(u1, u5),
        _mm512_shuffle_i64x2::<0x88>(u2, u6),
        _mm512_shuffle_i64x2::<0x88>(u3, u7),
        _mm512_shuffle_i64x2::<0xDD>(u2, u6),
        _mm512_shuffle_i64x2::<0xDD>(u3, u7),
    ]
}

/// Transposes 8 rows of 8 `u64` lane words in registers using AVX-512F and stores each lane's
/// 8 contiguous words (64 bytes) at byte offset `block_off` of `out_ptr[lane]`.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline]
#[allow(
    unsafe_code,
    reason = "AVX-512F 8x8 u64 transpose on valid 192-byte per-lane buffers"
)]
#[target_feature(enable = "avx512f")]
unsafe fn transpose_8x8_store(
    rows: [core::arch::x86_64::__m512i; 8],
    out_ptr: *mut [u8; 192],
    block_off: usize,
) {
    use core::arch::x86_64::_mm512_storeu_si512;
    let o = transpose_8x8_regs(rows);
    for (lane, v) in o.into_iter().enumerate() {
        // SAFETY: block_off <= 128 and each lane buffer is 192 bytes, so block_off + 64 <= 192.
        unsafe {
            _mm512_storeu_si512(out_ptr.add(lane).cast::<u8>().add(block_off).cast(), v);
        }
    }
}

/// Pure-Rust 8-way lane-sliced SHAKE128 absorb for `ExpandA` (`rho || nonce`), matching
/// `Shake::new` / `init_ntt_lane` for Aeneas MIR equivalence proofs.
#[cfg(feature = "proof-harness")]
pub(crate) fn shake128_init_8_lanes(rho: &[u8; 32], nonces: &[[u8; 2]; 8]) -> [[u64; 8]; 25] {
    let mut seed_block = [0u8; 168];
    let mut i = 0;
    while i < 32 {
        seed_block[i] = rho[i];
        i += 1;
    }
    seed_block[34] = 0x1f;
    seed_block[167] ^= 0x80;

    let mut lanes = [[0u64; 8]; 25];
    let mut w = 0;
    while w < 21 {
        let word = u64::from_le_bytes([
            seed_block[8 * w],
            seed_block[8 * w + 1],
            seed_block[8 * w + 2],
            seed_block[8 * w + 3],
            seed_block[8 * w + 4],
            seed_block[8 * w + 5],
            seed_block[8 * w + 6],
            seed_block[8 * w + 7],
        ]);
        let mut lane = 0;
        while lane < 8 {
            lanes[w][lane] = word;
            lane += 1;
        }
        w += 1;
    }
    let mut lane = 0;
    while lane < 8 {
        lanes[4][lane] ^= u64::from(nonces[lane][0]);
        lanes[4][lane] ^= u64::from(nonces[lane][1]) << 8;
        lane += 1;
    }
    lanes
}

/// Pure-Rust serial single-lane SHAKE128 absorb for `ExpandA` (`rho || nonce`).
#[cfg(feature = "proof-harness")]
pub(crate) fn shake128_init_1_serial(rho: &[u8; 32], nonce: [u8; 2]) -> [u64; 25] {
    let mut block = [0u8; 168];
    let mut i = 0;
    while i < 32 {
        block[i] = rho[i];
        i += 1;
    }
    block[32] = nonce[0];
    block[33] = nonce[1];
    block[34] = 0x1f;
    block[167] ^= 0x80;

    let mut state = [0u64; 25];
    let mut w = 0;
    while w < 21 {
        state[w] = u64::from_le_bytes([
            block[8 * w],
            block[8 * w + 1],
            block[8 * w + 2],
            block[8 * w + 3],
            block[8 * w + 4],
            block[8 * w + 5],
            block[8 * w + 6],
            block[8 * w + 7],
        ]);
        w += 1;
    }
    state
}

/// 16-wide AVX-512 `RejNTTPoly` parser for one 168-byte SHAKE128 block (padded to 192 bytes),
/// using `vpshufb` + `vpcompressd` (`_mm512_mask_compressstoreu_epi32`) with no lookup tables.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline]
#[allow(
    unsafe_code,
    clippy::as_conversions,
    clippy::cast_possible_wrap,
    reason = "AVX-512F/BW/VL 16-wide rejection sampling on 192-byte padded SHAKE128 block"
)]
#[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vl")]
fn rej_ntt_block_168_avx512(out: &mut [Elem; 256], mut written: usize, buf: &[u8; 192]) -> usize {
    use core::arch::x86_64::{
        _mm_loadu_si128, _mm_setr_epi8, _mm256_and_si256, _mm256_cmplt_epu32_mask,
        _mm256_maskz_compress_epi32, _mm256_set1_epi32, _mm256_shuffle_epi8, _mm256_storeu_si256,
        _mm512_and_si512, _mm512_broadcast_i32x4, _mm512_castsi128_si512, _mm512_castsi512_si256,
        _mm512_cmplt_epu32_mask, _mm512_inserti32x4, _mm512_maskz_compress_epi32,
        _mm512_set1_epi32, _mm512_shuffle_epi8, _mm512_storeu_si512,
    };
    use module_lattice::Field;
    const {
        assert!(size_of::<Elem>() == size_of::<u32>());
        assert!(align_of::<Elem>() == align_of::<u32>());
    }
    let shuf128 = _mm_setr_epi8(0, 1, 2, -1, 3, 4, 5, -1, 6, 7, 8, -1, 9, 10, 11, -1);
    let shuf512 = _mm512_broadcast_i32x4(shuf128);
    let mask23 = _mm512_set1_epi32(0x007f_ffff);
    let q_vec = _mm512_set1_epi32(crate::algebra::BaseField::Q as i32);

    // Three 48-byte chunks = 48 candidate coefficients (bytes 0..144).
    // Each 128-bit load reads 16 bytes (max offset 132 + 16 = 148 <= 192).
    for chunk in 0..3 {
        let off = 48 * chunk;
        // SAFETY: off + 36 + 16 = off + 52 <= 148 <= 192.
        let v = unsafe {
            let p = buf.as_ptr().add(off);
            let mut z = _mm512_castsi128_si512(_mm_loadu_si128(p.cast()));
            z = _mm512_inserti32x4::<1>(z, _mm_loadu_si128(p.add(12).cast()));
            z = _mm512_inserti32x4::<2>(z, _mm_loadu_si128(p.add(24).cast()));
            _mm512_inserti32x4::<3>(z, _mm_loadu_si128(p.add(36).cast()))
        };
        let c = _mm512_and_si512(_mm512_shuffle_epi8(v, shuf512), mask23);
        let good = _mm512_cmplt_epu32_mask(c, q_vec);
        if good == 0xFFFF && written + 16 <= 256 {
            // SAFETY: all 16 lanes accepted and written + 16 <= 256.
            unsafe {
                _mm512_storeu_si512(out.as_mut_ptr().add(written).cast(), c);
            }
            written += 16;
            if written == 256 {
                return 256;
            }
            continue;
        }
        let compressed = _mm512_maskz_compress_epi32(good, c);
        let cnt = good.count_ones() as usize;
        if written + 16 <= 256 {
            // SAFETY: written + 16 <= 256, so a 64-byte unaligned store is in-bounds.
            unsafe {
                _mm512_storeu_si512(out.as_mut_ptr().add(written).cast(), compressed);
            }
            written += cnt;
            if written == 256 {
                return 256;
            }
        } else {
            let mut tmp = [Elem::new(0); 16];
            // SAFETY: tmp holds 16 Elems (64 bytes).
            unsafe {
                _mm512_storeu_si512(tmp.as_mut_ptr().cast(), compressed);
            }
            let take = cnt.min(256 - written);
            out[written..written + take].copy_from_slice(&tmp[..take]);
            written += take;
            if written == 256 {
                return 256;
            }
        }
    }

    // Final 24-byte tail = 8 candidate coefficients (bytes 144..168; max load 156 + 16 = 172 <= 192).
    // SAFETY: 156 + 16 = 172 <= 192.
    let v8 = unsafe {
        let p = buf.as_ptr().add(144);
        let z = _mm512_castsi128_si512(_mm_loadu_si128(p.cast()));
        _mm512_castsi512_si256(_mm512_inserti32x4::<1>(
            z,
            _mm_loadu_si128(p.add(12).cast()),
        ))
    };
    let shuf256 = _mm512_castsi512_si256(shuf512);
    let c8 = _mm256_and_si256(
        _mm256_shuffle_epi8(v8, shuf256),
        _mm256_set1_epi32(0x007f_ffff),
    );
    let good8 = _mm256_cmplt_epu32_mask(c8, _mm256_set1_epi32(crate::algebra::BaseField::Q as i32));
    let comp8 = _mm256_maskz_compress_epi32(good8, c8);
    let cnt8 = good8.count_ones() as usize;
    if written + 8 <= 256 {
        // SAFETY: written + 8 <= 256, so a 32-byte unaligned store is in-bounds.
        unsafe {
            _mm256_storeu_si256(out.as_mut_ptr().add(written).cast(), comp8);
        }
        written += cnt8;
    } else {
        let mut tmp = [Elem::new(0); 8];
        // SAFETY: tmp holds 8 Elems (32 bytes).
        unsafe {
            _mm256_storeu_si256(tmp.as_mut_ptr().cast(), comp8);
        }
        let take = cnt8.min(256 - written);
        out[written..written + take].copy_from_slice(&tmp[..take]);
        written += take;
    }
    written
}

/// Extracts all 8 lanes' 168-byte SHAKE128 blocks via three AVX-512 8x8 transposes.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[allow(
    unsafe_code,
    reason = "AVX-512F/BW/VL detected by caller; B::ParLanesSize1600 == 8"
)]
#[target_feature(enable = "avx512f", enable = "avx512bw", enable = "avx512vl")]
unsafe fn transpose_8_blocks_avx512<B: Backend>(lanes: &ParLanes1600<B>) -> [[u8; 192]; 8] {
    use core::arch::x86_64::{_mm512_loadu_si512, _mm512_setzero_si512};
    let mut bufs = core::mem::MaybeUninit::<[[u8; 192]; 8]>::uninit();
    let out_ptr = bufs.as_mut_ptr().cast::<[u8; 192]>();
    // SAFETY: Caller verified B::ParLanesSize1600::USIZE == 8, so each lanes[w] is 64 bytes.
    let load = |w: usize| unsafe { _mm512_loadu_si512(lanes[w].as_ptr().cast()) };
    let z = _mm512_setzero_si512();
    // SAFETY: AVX-512F is enabled; the three transposes initialize all 192 bytes of all 8 lanes.
    unsafe {
        transpose_8x8_store(
            [
                load(0),
                load(1),
                load(2),
                load(3),
                load(4),
                load(5),
                load(6),
                load(7),
            ],
            out_ptr,
            0,
        );
        transpose_8x8_store(
            [
                load(8),
                load(9),
                load(10),
                load(11),
                load(12),
                load(13),
                load(14),
                load(15),
            ],
            out_ptr,
            64,
        );
        transpose_8x8_store(
            [load(16), load(17), load(18), load(19), load(20), z, z, z],
            out_ptr,
            128,
        );
        bufs.assume_init()
    }
}

/// Streams all `num_rows` rows of public `ExpandA` matrices for up to `ParLanesSize1600`
/// distinct `rho` seeds through a single continuous multi-lane Keccak pool, invoking
/// `on_row_done(r, row_polys)` as soon as row `r`'s polynomials finish while lanes continue
/// expanding row `r + 1` without draining between rows.
pub(crate) fn expand_a_multi_rho_rows<B: Backend, L: ArraySize>(
    num_rows: usize,
    rhos: &[Option<&[u8]>],
    mut on_row_done: impl FnMut(usize, &Array<NttVector<L>, B::ParLanesSize1600>),
) {
    let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
    let l_len = L::USIZE;
    let active_lanes = rhos.iter().filter(|r| r.is_some()).count();
    if active_lanes == 0 || num_rows == 0 {
        return;
    }

    // 2-row ring buffer lets row r+1 expand while row r finishes, initialized so unused lanes
    // and in-progress polynomial slots are always valid under Stacked Borrows and Miri.
    let mut ring: [Array<NttVector<L>, B::ParLanesSize1600>; 2] =
        [Array::default(), Array::default()];

    if width < 2 {
        for r in 0..num_rows {
            #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
            let r_u8 = r as u8;
            for (lane, rho_opt) in rhos.iter().enumerate() {
                let Some(rho) = rho_opt else { continue };
                for s in 0..l_len {
                    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
                    let p = rej_ntt_poly(rho, r_u8, s as u8);
                    ring[0][lane].0[s] = p;
                }
            }
            on_row_done(r, &ring[0]);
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

    let polys_per_row = active_lanes * l_len;
    let mut rem = [0usize; 2];
    let mut slot_row = [usize::MAX; 2];

    let mut cur_r = 0usize;
    let mut cur_sig = 0usize;
    let mut cur_s = 0usize;

    let mut next_job =
        |rem: &mut [usize; 2], slot_row: &mut [usize; 2]| -> Option<(usize, usize, usize, &[u8])> {
            while cur_r < num_rows {
                let slot = cur_r & 1;
                if slot_row[slot] != cur_r {
                    if rem[slot] != 0 {
                        // Ring slot is still in use by row `cur_r - 2`; pause dispatching until it finishes.
                        return None;
                    }
                    slot_row[slot] = cur_r;
                    rem[slot] = polys_per_row;
                }
                while cur_sig < rhos.len() {
                    if let Some(rho) = rhos[cur_sig] {
                        let job = (cur_r, cur_sig, cur_s, rho);
                        cur_s += 1;
                        if cur_s == l_len {
                            cur_s = 0;
                            cur_sig += 1;
                        }
                        return Some(job);
                    }
                    cur_sig += 1;
                }
                cur_sig = 0;
                cur_s = 0;
                cur_r += 1;
            }
            None
        };

    // Track (row, raw pointer to [Elem; 256]) for each active Keccak lane.
    let mut active_row: Array<usize, B::ParLanesSize1600> = Array::from_fn(|_| usize::MAX);
    let mut active_ptr: Array<*mut [Elem; 256], B::ParLanesSize1600> =
        Array::from_fn(|_| core::ptr::null_mut());
    let mut counts: Array<usize, B::ParLanesSize1600> = Array::from_fn(|_| 256);

    // Derive a single base pointer for `ring` so `active_ptr` entries across lanes never get
    // invalidated by re-borrowing `ring` inside the loop.
    let ring_base = ring.as_mut_ptr();

    #[allow(
        unsafe_code,
        reason = "indexing disjoint polynomials inside 2-row ring buffer"
    )]
    let poly_ptr = |r: usize, sig_lane: usize, s: usize| -> *mut [Elem; 256] {
        // SAFETY: `r & 1 < 2`, `sig_lane < ParLanesSize1600`, and `s < L`.
        // `hybrid_array::Array<T, U>` is `#[repr(transparent)]` over `U::ArrayType<T>` (which is
        // `[T; N]` for `typenum` sizes), while `NttVector` and `NttPolynomial` are accessed via
        // `addr_of_mut!` on their `.0` fields with no `repr(transparent)` assumption.
        unsafe {
            let row_ptr = ring_base.add(r & 1);
            let vec_ptr = row_ptr.cast::<NttVector<L>>().add(sig_lane);
            let poly_arr_ptr = core::ptr::addr_of_mut!((*vec_ptr).0);
            let poly_ptr = poly_arr_ptr.cast::<NttPolynomial>().add(s);
            core::ptr::addr_of_mut!((*poly_ptr).0).cast::<[Elem; 256]>()
        }
    };

    for lane in 0..width {
        if let Some((r, sig_lane, s, rho)) = next_job(&mut rem, &mut slot_row) {
            #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
            init_lane::<B>(&mut lanes, lane, rho, [s as u8, r as u8]);
            active_row[lane] = r;
            active_ptr[lane] = poly_ptr(r, sig_lane, s);
            counts[lane] = 0;
        }
    }

    let mut buf = [0u8; SHAKE128_RATE + 8];
    let words_per_block = SHAKE128_RATE >> 3;
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    let use_avx512_8 = width == 8 && crate::ntt::has_avx512() && crate::ntt::has_avx2();

    while active_ptr.iter().any(|p| !p.is_null()) {
        permute(&mut lanes);
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        if use_avx512_8 {
            #[allow(unsafe_code)]
            // SAFETY: use_avx512_8 checks width == 8, AVX-512F, and AVX2.
            let bufs = unsafe { transpose_8_blocks_avx512::<B>(&lanes) };
            for lane in 0..8 {
                if !active_ptr[lane].is_null() {
                    #[allow(
                        unsafe_code,
                        reason = "each active Keccak lane owns a distinct polynomial slot"
                    )]
                    // SAFETY: active lanes hold distinct `(r, sig_lane, s)` pointers into `ring`; AVX-512 checked above.
                    let next = unsafe {
                        rej_ntt_block_168_avx512(&mut *active_ptr[lane], counts[lane], &bufs[lane])
                    };
                    counts[lane] = next;
                }
            }
            for lane in 0..8 {
                if !active_ptr[lane].is_null() && counts[lane] == 256 {
                    let done_r = active_row[lane];
                    active_ptr[lane] = core::ptr::null_mut();
                    active_row[lane] = usize::MAX;
                    let slot = done_r & 1;
                    rem[slot] -= 1;
                    if rem[slot] == 0 {
                        #[allow(
                            unsafe_code,
                            reason = "all active polynomials of row done_r are complete and no active lane points into ring[slot]"
                        )]
                        // SAFETY: `rem[slot] == 0` guarantees no `active_ptr` references `ring[slot]`;
                        // deriving via `ring_base` preserves provenance for active lanes in the other slot.
                        let row_ref = unsafe { &*ring_base.add(slot) };
                        on_row_done(done_r, row_ref);
                    }
                }
            }
            for lane in 0..8 {
                if active_ptr[lane].is_null()
                    && let Some((r, sig_lane, s, rho)) = next_job(&mut rem, &mut slot_row)
                {
                    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
                    init_lane::<B>(&mut lanes, lane, rho, [s as u8, r as u8]);
                    active_row[lane] = r;
                    active_ptr[lane] = poly_ptr(r, sig_lane, s);
                    counts[lane] = 0;
                }
            }
            continue;
        }
        for lane in 0..width {
            if active_ptr[lane].is_null() {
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
            #[allow(unsafe_code, reason = "active lane owns a distinct polynomial slot")]
            // SAFETY: active lanes hold distinct pointers into `ring`.
            let coeffs = unsafe { &mut *active_ptr[lane] };
            counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
            if counts[lane] == 256 {
                let done_r = active_row[lane];
                active_ptr[lane] = core::ptr::null_mut();
                active_row[lane] = usize::MAX;
                let slot = done_r & 1;
                rem[slot] -= 1;
                if rem[slot] == 0 {
                    #[allow(
                        unsafe_code,
                        reason = "all active polynomials of row done_r are complete and no active lane points into ring[slot]"
                    )]
                    // SAFETY: `rem[slot] == 0` guarantees no `active_ptr` references `ring[slot]`;
                    // deriving via `ring_base` preserves provenance for active lanes in the other slot.
                    let row_ref = unsafe { &*ring_base.add(slot) };
                    on_row_done(done_r, row_ref);
                }
            }
        }
        for lane in 0..width {
            if active_ptr[lane].is_null()
                && let Some((r, sig_lane, s, rho)) = next_job(&mut rem, &mut slot_row)
            {
                #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
                init_lane::<B>(&mut lanes, lane, rho, [s as u8, r as u8]);
                active_row[lane] = r;
                active_ptr[lane] = poly_ptr(r, sig_lane, s);
                counts[lane] = 0;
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
        let mut packed: Array<Array<u8, Gamma1::SampleSize>, B::ParLanesSize1600> =
            Array::default();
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

// Keep the borrowed lane iterators local to the parallel backend. The
// caller owns the destinations and never has to carry an iterator of borrows.
#[inline]
pub(super) fn fill_matrix<K: ArraySize, L: ArraySize>(
    rho: &[u8],
    matrix: &mut super::NttMatrix<K, L>,
) {
    let entries = matrix.0.iter_mut().zip(0u8..).flat_map(|(row, r)| {
        let indexed = row.0.iter_mut().zip(0u8..);
        indexed.map(move |(entry, s)| (entry.0.as_mut(), [s, r]))
    });
    expand_a_dynamic(rho, entries);
}

#[inline]
pub(super) fn fill_pair<S: Sampler, L: ArraySize, K: ArraySize>(
    rho: &[u8],
    s1: &mut super::Vector<L>,
    s2: &mut super::Vector<K>,
) {
    let entries =
        s1.0.iter_mut()
            .chain(s2.0.iter_mut())
            .zip(0u16..)
            .map(|(entry, r)| (entry.0.as_mut(), r.to_le_bytes()));
    sample::<S>(rho, entries);
}

#[inline]
pub(super) fn fill_mask<Gamma1: MaskSamplingSize, K: ArraySize>(
    rho: &[u8],
    vector: &mut super::Vector<K>,
    mu: u16,
) {
    let entries = vector.0.iter_mut().zip(0u16..);
    let entries = entries.map(|(entry, r)| (entry.0.as_mut(), (mu + r).to_le_bytes()));
    sample::<Mask<Gamma1>>(rho, entries);
}

#[inline]
#[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
pub(super) fn refill_mask<Gamma1: MaskSamplingSize>(
    rho: &[u8],
    buf: &mut [super::Polynomial; 8],
    start: u16,
) {
    let entries = buf.iter_mut().enumerate().map(|(i, poly)| {
        let nonce = start.wrapping_add(i as u16).to_le_bytes();
        (poly.0.as_mut(), nonce)
    });
    sample::<Mask<Gamma1>>(rho, entries);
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

    struct MultiRhoRows;

    impl BackendClosure for MultiRhoRows {
        fn call_once<B: Backend>(self) {
            use hybrid_array::sizes::U2;
            let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
            let r0 = seed::<32>(1);
            let r1 = seed::<32>(2);
            let rhos_full: [Option<&[u8]>; 3] = [Some(&r0), None, Some(&r1)];
            let rhos = &rhos_full[..width.min(3)];
            let mut seen = [false; 3];
            expand_a_multi_rho_rows::<B, U2>(3, rhos, |r, row| {
                seen[r] = true;
                for (lane, rho_opt) in rhos.iter().enumerate() {
                    if let Some(rho) = rho_opt {
                        for s in 0..2 {
                            let expected = rej_ntt_poly(rho, r as u8, s as u8);
                            assert_eq!(row[lane].0[s], expected, "r = {r}, lane = {lane}, s = {s}");
                        }
                    } else {
                        assert_eq!(row[lane], NttVector::<U2>::default());
                    }
                }
                for lane in rhos.len()..width {
                    assert_eq!(row[lane], NttVector::<U2>::default());
                }
            });
            assert_eq!(seen, [true; 3]);
        }
    }

    #[test]
    fn expand_a_multi_rho_rows_sparse_matches_scalar() {
        Keccak::new().with_backend(MultiRhoRows);
    }

    /// Portable 4-lane Keccak backend so Miri (where runtime CPUID selects the 1-lane soft
    /// backend) still executes the multi-lane `ring_base` / `poly_ptr` / `active_ptr` / `row_ref`
    /// unsafe pointer path in `expand_a_multi_rho_rows`.
    struct PortablePar4Backend;

    impl Backend for PortablePar4Backend {
        type ParSize1600 = hybrid_array::sizes::U4;
        type ParLanesSize1600 = hybrid_array::sizes::U4;

        fn get_p1600<const ROUNDS: usize>() -> keccak::Fn1600 {
            fn permute<const ROUNDS: usize>(state: &mut keccak::State1600) {
                Keccak::new().with_p1600::<ROUNDS>(|f| f(state));
            }
            permute::<ROUNDS>
        }
    }

    #[test]
    fn expand_a_multi_rho_rows_multilane_pointer_miri() {
        use hybrid_array::sizes::U2;

        let r0 = seed::<32>(11);
        let r1 = seed::<32>(22);
        let r2 = seed::<32>(33);

        // Exercise sparse mixes of Some and None across 4 lanes and multiple rows so both ring
        // slots overlap in flight, wrap around, and hit backpressure.
        let patterns: &[&[Option<&[u8]>]] = if cfg!(miri) {
            &[&[None, Some(&r0), None, Some(&r1)]]
        } else {
            &[
                &[Some(&r0), None, Some(&r1), None],
                &[None, Some(&r0), Some(&r1), Some(&r2)],
                &[Some(&r2), None, Some(&r0)],
            ]
        };
        let num_rows = if cfg!(miri) { 3 } else { 4 };

        for (case_idx, rhos) in patterns.iter().enumerate() {
            let mut seen = [false; 4];
            expand_a_multi_rho_rows::<PortablePar4Backend, U2>(num_rows, rhos, |r, row| {
                assert!(!seen[r], "case {case_idx}: duplicate callback for row {r}");
                seen[r] = true;
                for (lane, rho_opt) in rhos.iter().enumerate() {
                    if let Some(rho) = rho_opt {
                        for s in 0..2 {
                            let expected = rej_ntt_poly(rho, r as u8, s as u8);
                            assert_eq!(
                                row[lane].0[s], expected,
                                "case {case_idx}, r = {r}, lane = {lane}, s = {s}"
                            );
                        }
                    } else {
                        assert_eq!(
                            row[lane],
                            NttVector::<U2>::default(),
                            "case {case_idx}, r = {r}, inactive lane = {lane}"
                        );
                    }
                }
                for lane in rhos.len()..4 {
                    assert_eq!(
                        row[lane],
                        NttVector::<U2>::default(),
                        "case {case_idx}, r = {r}, trailing lane = {lane}"
                    );
                }
            });
            assert!(
                seen[..num_rows].iter().all(|&s| s),
                "case {case_idx}: missing rows"
            );
        }
    }
}
