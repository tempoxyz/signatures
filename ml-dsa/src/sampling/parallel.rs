//! Algorithms 30, 31 and 34 on as many SHAKE instances as the Keccak backend permutes at once.

#[cfg(test)]
use super::rej_ntt_coeffs;
use super::{
    NttVector, Polynomial, expand_mask_xof, rej_bounded_coeffs, rej_bounded_poly, rej_ntt_poly,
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

/// Active lanes form a prefix. Their destinations are consecutive, but a
/// batch may cross the boundary between the two vectors in ExpandS.
pub(super) struct Batch<'a, B: Backend> {
    first: &'a mut [Polynomial],
    second: &'a mut [Polynomial],
    nonces: Array<[u8; 2], B::ParLanesSize1600>,
}

impl<B: Backend> Batch<'_, B> {
    #[inline]
    fn len(&self) -> usize {
        self.first.len() + self.second.len()
    }
}

/// Index the concatenation without building an array of mutable references.
#[inline]
fn output_coeffs<'a>(
    first: &'a mut [Polynomial],
    second: &'a mut [Polynomial],
    lane: usize,
) -> &'a mut [Elem; 256] {
    if lane < first.len() {
        first[lane].0.as_mut()
    } else {
        second[lane - first.len()].0.as_mut()
    }
}

/// A rejection or mask sampler over an XOF of `seed || nonce`.
pub(super) trait Sampler {
    /// The XOF block size in bytes.
    const RATE: usize;

    /// Samples one polynomial from one XOF instance.
    fn sample(seed: &[u8], entry: Entry<'_>);

    /// Samples one polynomial per lane.
    ///
    /// `seed` must be shorter than `RATE - 2` bytes.
    fn sample_batch<B: Backend>(seed: &[u8], batch: Batch<'_, B>);
}

/// Sample consecutive nonces across one or two output vectors. A batch may
/// straddle the boundary between `s1` and `s2` in ExpandS.
pub(super) fn sample<S: Sampler>(
    seed: &[u8],
    first: &mut [Polynomial],
    second: Option<&mut [Polynomial]>,
    start: u16,
) {
    struct Sample<'a, S> {
        seed: &'a [u8],
        first: &'a mut [Polynomial],
        second: Option<&'a mut [Polynomial]>,
        start: u16,
        sampler: PhantomData<S>,
    }

    impl<S: Sampler> BackendClosure for Sample<'_, S> {
        fn call_once<B: Backend>(self) {
            let width = B::ParLanesSize1600::USIZE;
            let is_batchable = width >= 2 && self.seed.len() + 2 < S::RATE;
            let second = self.second.unwrap_or_default();
            let count = self.first.len() + second.len();
            let nonce = |index: usize| {
                self.start
                    .wrapping_add(module_lattice::Truncate::truncate(index))
                    .to_le_bytes()
            };
            let mut start = 0;
            while is_batchable && count - start >= 2 {
                let n = width.min(count - start);
                let i = start.min(self.first.len());
                let j = start - i;
                let left = n.min(self.first.len() - i);
                let nonces = Array::from_fn(|lane| {
                    if lane < n {
                        nonce(start + lane)
                    } else {
                        [0; 2]
                    }
                });
                S::sample_batch::<B>(
                    self.seed,
                    Batch {
                        first: &mut self.first[i..i + left],
                        second: &mut second[j..j + (n - left)],
                        nonces,
                    },
                );
                start += n;
            }

            // A single trailing output is cheaper to sample serially.
            for i in start..count {
                let coeffs = output_coeffs(self.first, second, i);
                S::sample(self.seed, (coeffs, nonce(i)));
            }
        }
    }

    Keccak::new().with_backend(Sample {
        seed,
        first,
        second,
        start,
        sampler: PhantomData::<S>,
    });
}

/// Broadcast the seed and domain separator, then the final padding word.
/// The intervening words and the capacity are already zero. For a long seed
/// the final word can also contain the separator; both fills then agree.
#[inline]
fn broadcast_words<Word: Default + AsMut<[u64]>>(words: &[[u8; 8]], domain: usize) -> [Word; 25] {
    let mut lanes: [Word; 25] = Default::default();
    let mut w = 0;
    while w <= domain {
        lanes[w].as_mut().fill(u64::from_le_bytes(words[w]));
        w += 1;
    }
    let last = words.len() - 1;
    lanes[last].as_mut().fill(u64::from_le_bytes(words[last]));
    lanes
}

/// Absorb the common seed, domain padding and two-byte nonce into zeroed SHAKE lanes.
/// Each word holds one slot per lane, in the layout used by the permutation backend.
#[inline]
pub(crate) fn init_lanes<const RATE: usize, const SECRET: bool, Word: Default + AsMut<[u64]>>(
    seed: &[u8],
    nonce_at: impl Fn(usize) -> [u8; 2],
) -> [Word; 25] {
    const { assert!(RATE <= 200 && RATE.is_multiple_of(8)) };
    assert!(seed.len() + 2 < RATE);

    // The instances differ only in the nonce, which follows the seed.
    let mut block = [0u8; RATE];
    block[..seed.len()].copy_from_slice(seed);
    block[seed.len() + 2] = 0x1f;
    block[RATE - 1] ^= 0x80;
    let mut lanes = broadcast_words::<Word>(block.as_chunks::<8>().0, (seed.len() + 2) >> 3);
    #[cfg(feature = "zeroize")]
    if SECRET {
        block[..].zeroize();
    }

    // A nonce may straddle a word boundary.
    let i = seed.len();
    let j = i + 1;
    let width = lanes[0].as_mut().len();
    let mut lane = 0;
    while lane < width {
        let [lo, hi] = nonce_at(lane);
        lanes[i >> 3].as_mut()[lane] ^= u64::from(lo) << ((i & 7) * 8);
        lanes[j >> 3].as_mut()[lane] ^= u64::from(hi) << ((j & 7) * 8);
        lane += 1;
    }

    lanes
}

/// Serialize a prefix of a single permutation lane, including a possible partial word.
#[inline]
fn squeeze_lane<B: Backend>(lanes: &ParLanes1600<B>, lane: usize, out: &mut [u8]) {
    let (words, rest) = out.as_chunks_mut::<8>();
    for i in 0..words.len() {
        words[i] = lanes[i][lane].to_le_bytes();
    }
    if let Some(word) = lanes.get(words.len()) {
        rest.copy_from_slice(&word[lane].to_le_bytes()[..rest.len()]);
    }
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
    fn new(seed: &[u8], nonces: &Array<[u8; 2], B::ParLanesSize1600>) -> Self {
        let lanes = init_lanes::<RATE, SECRET, _>(seed, move |lane| nonces[lane]);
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
        for lane in 0..<B::ParLanesSize1600 as Unsigned>::USIZE {
            if (active_mask >> lane) & 1 == 0 {
                continue;
            }
            squeeze_lane::<B>(&self.lanes, lane, &mut buf[..RATE]);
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
    #[inline(never)]
    fn squeeze<T: AsMut<[u8]>>(&mut self, outputs: &mut [T]) {
        let len = outputs.iter_mut().map(|x| x.as_mut().len()).max();
        for index in 0..len.unwrap_or(0).div_ceil(RATE) {
            (self.permute)(&mut self.lanes);

            for lane in 0..outputs.len() {
                if let Some(block) = outputs[lane].as_mut().chunks_mut(RATE).nth(index) {
                    squeeze_lane::<B>(&self.lanes, lane, block);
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
    batch: Batch<'_, B>,
    rej: impl Fn(&mut [Elem; 256], usize, &[u8]) -> usize,
) {
    const { assert!(FIRST.is_multiple_of(RATE)) };
    let mut xof = Shake::<B, RATE, SECRET>::new(seed, &batch.nonces);

    let mut first: Array<[u8; FIRST], B::ParLanesSize1600> = Array::from_fn(|_| [0; FIRST]);
    xof.squeeze(&mut first);
    let mut counts: Array<usize, B::ParLanesSize1600> = Array::from_fn(|_| 256);
    for lane in 0..batch.len() {
        counts[lane] = rej(
            output_coeffs(batch.first, batch.second, lane),
            0,
            &first[lane],
        );
    }

    if counts.iter().any(|n| *n < 256) {
        let mut block: Array<[u8; RATE], B::ParLanesSize1600> = Array::from_fn(|_| [0; RATE]);
        while counts.iter().any(|n| *n < 256) {
            xof.squeeze(&mut block);
            for lane in 0..batch.len() {
                counts[lane] = rej(
                    output_coeffs(batch.first, batch.second, lane),
                    counts[lane],
                    &block[lane],
                );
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

/// Matrix destinations can be boxed by row or stored inline. Track just the
/// SHAKE nonce in each active lane and borrow its coefficients only for the
/// duration of a rejection step.
pub(super) trait Matrix {
    const ROWS: usize;
    const COLS: usize;
    fn coeffs(&mut self, nonce: [u8; 2]) -> &mut [Elem; 256];
}

impl<K: ArraySize, L: ArraySize> Matrix for super::NttMatrix<K, L> {
    const ROWS: usize = K::USIZE;
    const COLS: usize = L::USIZE;

    #[inline]
    fn coeffs(&mut self, [s, r]: [u8; 2]) -> &mut [Elem; 256] {
        self.0[usize::from(r)].0[usize::from(s)].0.as_mut()
    }
}

impl<K: ArraySize, L: ArraySize> Matrix for Array<NttVector<L>, K> {
    const ROWS: usize = K::USIZE;
    const COLS: usize = L::USIZE;

    #[inline]
    fn coeffs(&mut self, [s, r]: [u8; 2]) -> &mut [Elem; 256] {
        self[usize::from(r)].0[usize::from(s)].0.as_mut()
    }
}

#[inline]
fn matrix_nonces<M: Matrix>() -> impl Iterator<Item = [u8; 2]> {
    use module_lattice::Truncate;
    (0..M::ROWS)
        .flat_map(|r| (0..M::COLS).map(move |s| [Truncate::truncate(s), Truncate::truncate(r)]))
}

/// Expand the matrix, optionally using lane zero for `tr = SHAKE256(enc, 64)`
/// until the hash is complete. Key generation starts with every lane free.
fn expand_matrix<const HASH: bool, M: Matrix>(rho: &[u8], enc: &[u8], matrix: &mut M) -> [u8; 64] {
    struct CoSched<'a, const HASH: bool, M> {
        rho: &'a [u8],
        enc: &'a [u8],
        matrix: &'a mut M,
        tr: &'a mut [u8; 64],
    }

    #[inline]
    fn absorb_tr_words<B: Backend>(lanes: &mut ParLanes1600<B>, block: &[u8]) {
        let (words, _) = block.as_chunks::<8>();
        for i in 0..(SHAKE256_RATE >> 3) {
            lanes[i][0] ^= u64::from_le_bytes(words[i]);
        }
    }

    /// While the hash is active, absorb one SHAKE256 block into lane 0. Return `true`
    /// if that block was the final padded block.
    #[inline]
    fn absorb_tr_block<B: Backend>(
        lanes: &mut ParLanes1600<B>,
        enc: &[u8],
        offset: &mut usize,
        done: bool,
    ) -> bool {
        if done {
            return false;
        }
        let rem = enc.len() - *offset;
        if rem >= SHAKE256_RATE {
            let chunk = &enc[*offset..*offset + SHAKE256_RATE];
            absorb_tr_words::<B>(lanes, chunk);
            *offset += SHAKE256_RATE;
            false
        } else {
            let mut block = [0u8; SHAKE256_RATE];
            block[..rem].copy_from_slice(&enc[*offset..]);
            block[rem] = 0x1f;
            block[SHAKE256_RATE - 1] ^= 0x80;
            absorb_tr_words::<B>(lanes, &block);
            *offset = enc.len();
            true
        }
    }

    impl<const HASH: bool, M: Matrix> BackendClosure for CoSched<'_, HASH, M> {
        fn call_once<B: Backend>(self) {
            let mut nonces = matrix_nonces::<M>();
            let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
            if width < 2 || self.rho.len() + 2 >= SHAKE128_RATE {
                if HASH {
                    let mut h = crate::crypto::H::default().absorb(self.enc);
                    let tr: crate::B64 = h.squeeze_new();
                    *self.tr = tr.into();
                }
                for nonce in nonces {
                    RejNtt::sample(self.rho, (self.matrix.coeffs(nonce), nonce));
                }
                return;
            }

            let permute = B::get_par_f1600_lanes();
            let mut tr_offset = 0usize;
            let mut tr_done = !HASH;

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
            let mut active: Array<Option<[u8; 2]>, B::ParLanesSize1600> = Array::from_fn(|lane| {
                if HASH && lane == 0 {
                    None
                } else {
                    let entry = nonces.next();
                    if let Some(nonce) = &entry {
                        init_ntt_lane::<B>(&mut lanes, lane, &shared_words, self.rho.len(), *nonce);
                    }
                    entry
                }
            });
            let mut counts: Array<usize, B::ParLanesSize1600> =
                Array::from_fn(|lane| if active[lane].is_some() { 0 } else { 256 });
            let mut buf = [0u8; SHAKE128_RATE + 8];

            // Unified dynamic lane-refill loop: lane 0 hashes `tr` and joins the ExpandA pool
            // as soon as `tr` finishes; every ExpandA lane refills immediately upon reaching 256.
            while !tr_done || active.iter().flatten().next().is_some() {
                let tr_finishing =
                    absorb_tr_block::<B>(&mut lanes, self.enc, &mut tr_offset, tr_done);

                permute(&mut lanes);

                if tr_finishing {
                    squeeze_lane::<B>(&lanes, 0, self.tr);
                    tr_done = true;
                    if let Some(nonce) = nonces.next() {
                        init_ntt_lane::<B>(&mut lanes, 0, &shared_words, self.rho.len(), nonce);
                        active[0] = Some(nonce);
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
                        if let Some(nonce) = active[lane] {
                            let coeffs = self.matrix.coeffs(nonce);
                            #[allow(unsafe_code)]
                            // SAFETY: AVX-512F/BW/VL and AVX2 checked above.
                            let next = unsafe {
                                rej_ntt_block_168_avx512(coeffs, counts[lane], &bufs[lane])
                            };
                            counts[lane] = next;
                        }
                        if active[lane].is_some() && counts[lane] == 256 {
                            if let Some(nonce) = nonces.next() {
                                init_ntt_lane::<B>(
                                    &mut lanes,
                                    lane,
                                    &shared_words,
                                    self.rho.len(),
                                    nonce,
                                );
                                active[lane] = Some(nonce);
                                counts[lane] = 0;
                            } else {
                                active[lane] = None;
                            }
                        }
                    }
                    continue;
                }
                for lane in start_lane..width {
                    let Some(nonce) = active[lane] else {
                        continue;
                    };
                    squeeze_lane::<B>(&lanes, lane, &mut buf[..SHAKE128_RATE]);
                    let coeffs = self.matrix.coeffs(nonce);
                    counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
                    if counts[lane] == 256 {
                        if let Some(nonce) = nonces.next() {
                            init_ntt_lane::<B>(
                                &mut lanes,
                                lane,
                                &shared_words,
                                self.rho.len(),
                                nonce,
                            );
                            active[lane] = Some(nonce);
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
    Keccak::new().with_backend(CoSched::<HASH, M> {
        rho,
        enc,
        matrix,
        tr: &mut tr,
    });
    tr
}

#[inline]
pub(super) fn expand_a_and_hash_tr<M: Matrix>(rho: &[u8], enc: &[u8], matrix: &mut M) -> [u8; 64] {
    expand_matrix::<true, _>(rho, enc, matrix)
}

#[inline]
pub(super) fn fill_matrix<K: ArraySize, L: ArraySize>(
    rho: &[u8],
    matrix: &mut super::NttMatrix<K, L>,
) {
    expand_matrix::<false, _>(rho, &[], matrix);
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

/// Stream rows of the public `ExpandA` matrices. A permutation batch can
/// straddle two adjacent rows, so a short row need not leave lanes idle.
pub(crate) fn expand_a_multi_rho_rows<B: Backend, L: ArraySize>(
    num_rows: usize,
    rhos: &[Option<&[u8]>],
    mut on_row_done: impl FnMut(usize, &Array<NttVector<L>, B::ParLanesSize1600>),
) {
    let width = <B::ParLanesSize1600 as Unsigned>::USIZE;
    let l_len = L::USIZE;
    let mut active: Array<usize, B::ParLanesSize1600> = Array::default();
    let mut n = 0;
    for i in 0..rhos.len() {
        if rhos[i].is_some() {
            active[n] = i;
            n += 1;
        }
    }
    if n == 0 || num_rows == 0 || l_len == 0 {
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

    // Decode each active seed once. Every column reuses these four words.
    let seeds: Array<[u64; 4], B::ParLanesSize1600> = Array::from_fn(|key| {
        if key >= n {
            return [0; 4];
        }
        let rho = rhos[active[key]].expect("active seed");
        let words = rho.as_chunks::<8>().0;
        core::array::from_fn(|i| u64::from_le_bytes(words[i]))
    });

    #[inline]
    fn init_row_lane<B: Backend>(
        lanes: &mut ParLanes1600<B>,
        lane: usize,
        words: &[u64; 4],
        col: usize,
        row: usize,
    ) {
        for w in 0..4 {
            lanes[w][lane] = words[w];
        }
        let s: u8 = module_lattice::Truncate::truncate(col);
        let r: u8 = module_lattice::Truncate::truncate(row);
        lanes[4][lane] = u64::from(s) | (u64::from(r) << 8) | (0x1fu64 << 16);
        for w in 5..25 {
            lanes[w][lane] = 0;
        }
        lanes[20][lane] = 0x80u64 << 56;
    }

    let permute = B::get_par_f1600_lanes();
    let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());

    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    let use_avx512_8 = width == 8 && crate::ntt::has_avx512() && crate::ntt::has_avx2();
    let mut row = 0;
    let mut key = 0;
    let mut col = 0;
    while row < num_rows {
        let first = row;
        let mut jobs: Array<(usize, usize, usize), B::ParLanesSize1600> = Array::default();
        let mut used = 0;
        // Only indices survive the permutation. No job borrows a seed or
        // a polynomial, and rows are consumed before their slots are reused.
        while used < width && row < num_rows && row - first < 2 {
            let sig = active[key];
            init_row_lane::<B>(&mut lanes, used, &seeds[key], col, row);
            jobs[used] = (row & 1, sig, col);
            used += 1;
            col += 1;
            if col == l_len {
                col = 0;
                key += 1;
                if key == n {
                    key = 0;
                    row += 1;
                }
            }
        }

        let mut counts: Array<usize, B::ParLanesSize1600> = Array::default();
        while counts[..used].iter().any(|&count| count < 256) {
            permute(&mut lanes);
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            if use_avx512_8 {
                #[allow(unsafe_code)]
                // SAFETY: use_avx512_8 checks width == 8, AVX-512F, and AVX2.
                let bufs = unsafe { transpose_8_blocks_avx512::<B>(&lanes) };
                for lane in 0..used {
                    if counts[lane] < 256 {
                        let (slot, sig, s) = jobs[lane];
                        let coeffs = ring[slot][sig].0[s].0.as_mut();
                        #[allow(unsafe_code)]
                        // SAFETY: AVX-512F/BW/VL and AVX2 checked above.
                        let next =
                            unsafe { rej_ntt_block_168_avx512(coeffs, counts[lane], &bufs[lane]) };
                        counts[lane] = next;
                    }
                }
                continue;
            }
            for lane in 0..used {
                if counts[lane] < 256 {
                    let (slot, sig, s) = jobs[lane];
                    let coeffs = ring[slot][sig].0[s].0.as_mut();
                    let mut buf = [0u8; SHAKE128_RATE + 8];
                    squeeze_lane::<B>(&lanes, lane, &mut buf[..SHAKE128_RATE]);
                    counts[lane] = rej_ntt_block_168(coeffs, counts[lane], &buf);
                }
            }
        }
        for r in first..row {
            on_row_done(r, &ring[r & 1]);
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
    fn sample_batch<B: Backend>(seed: &[u8], batch: Batch<'_, B>) {
        let mut xof = Shake::<B, SHAKE128_RATE, false>::new(seed, &batch.nonces);
        let mut counts: Array<usize, B::ParLanesSize1600> =
            Array::from_fn(|lane| if lane < batch.len() { 0 } else { 256 });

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
                counts[lane] = rej_ntt_block_168(
                    output_coeffs(batch.first, batch.second, lane),
                    counts[lane],
                    buf,
                );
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

    fn sample_batch<B: Backend>(seed: &[u8], batch: Batch<'_, B>) {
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

    fn sample_batch<B: Backend>(seed: &[u8], batch: Batch<'_, B>) {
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

    fn sample_batch<B: Backend>(seed: &[u8], batch: Batch<'_, B>) {
        let mut xof = Shake::<B, SHAKE256_RATE, true>::new(seed, &batch.nonces);
        let mut packed: Array<Array<u8, Gamma1::SampleSize>, B::ParLanesSize1600> =
            Array::default();
        // A short final batch need not copy SHAKE output for the unused lanes.
        let n = batch.len();
        xof.squeeze(&mut packed[..n]);

        for lane in 0..n {
            let coeffs = output_coeffs(batch.first, batch.second, lane);
            let v = &packed[lane];
            // A mask has the same full-width encoding as z. Decode into
            // its lane instead of copying a temporary 1 KiB polynomial.
            let bits = Gamma1::SampleSize::USIZE >> 5; // 256 coefficients / 8
            if matches!(bits, 18 | 20) && Gamma1::U32 == 1 << (bits - 1) {
                crate::encode::unpack_z_coeffs(v, bits, Gamma1::U32, coeffs);
            } else {
                *coeffs = Gamma1::unpack(v).0.into();
            }
        }

        #[cfg(feature = "zeroize")]
        for bytes in &mut packed {
            bytes.as_mut_slice().zeroize();
        }
    }
}

#[inline]
pub(super) fn fill_pair<S: Sampler, L: ArraySize, K: ArraySize>(
    rho: &[u8],
    s1: &mut super::Vector<L>,
    s2: &mut super::Vector<K>,
) {
    sample::<S>(rho, &mut s1.0, Some(&mut s2.0), 0);
}

#[inline]
pub(super) fn fill_mask<Gamma1: MaskSamplingSize, K: ArraySize>(
    rho: &[u8],
    vector: &mut super::Vector<K>,
    mu: u16,
) {
    sample::<Mask<Gamma1>>(rho, &mut vector.0, None, mu);
}

#[inline]
pub(super) fn refill_mask<Gamma1: MaskSamplingSize>(
    rho: &[u8],
    buf: &mut [Polynomial; 8],
    start: u16,
) {
    sample::<Mask<Gamma1>>(rho, buf, None, start);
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
        sample_batch: impl Fn(&[u8], Batch<'_, B>),
        sample: impl Fn(&[u8], Entry<'_>),
    ) {
        // A full batch and a partial batch suffice for the interpreted run.
        for n in 0..if cfg!(miri) { 2 } else { 40 } {
            let seed = seed::<N>(n);
            let filled = lanes_to_fill::<B>(n);
            let nonce = |lane: usize| [n ^ 0x55, lane as u8];

            let mut outputs: Array<Polynomial, B::ParLanesSize1600> = Array::default();
            let (first, second) = outputs[..filled].split_at_mut(filled >> 1);
            sample_batch(
                &seed,
                Batch {
                    first,
                    second,
                    nonces: Array::from_fn(|lane| if lane < filled { nonce(lane) } else { [0; 2] }),
                },
            );

            for (lane, output) in outputs.iter().enumerate() {
                let mut expected = [Elem::new(0); 256];
                if lane < filled {
                    sample(&seed, (&mut expected, nonce(lane)));
                }
                assert_eq!(output.0.0, expected, "n = {n}, lane = {lane}");
            }
        }
    }

    struct Batches;

    impl BackendClosure for Batches {
        fn call_once<B: Backend>(self) {
            check_batch::<B, 32>(RejNtt::sample_batch::<B>, RejNtt::sample);
            // A split nonce, and a separator sharing the final padding byte.
            check_batch::<B, 7>(RejNtt::sample_batch::<B>, RejNtt::sample);
            check_batch::<B, { SHAKE128_RATE - 3 }>(RejNtt::sample_batch::<B>, RejNtt::sample);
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
            let nonces: Array<[u8; 2], B::ParLanesSize1600> = Array::default();

            let mut whole: Array<[u8; 3 * RATE], B::ParLanesSize1600> = Array::from_fn(|_| [0; _]);
            Shake::<B, RATE, false>::new(&seed, &nonces).squeeze(&mut whole);
            let mut partial: Array<[u8; LEN], B::ParLanesSize1600> = Array::from_fn(|_| [0; LEN]);
            Shake::<B, RATE, false>::new(&seed, &nonces).squeeze(&mut partial);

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

        fn sample_batch<B: Backend>(_: &[u8], batch: Batch<'_, B>) {
            for lane in 0..batch.len() {
                output_coeffs(batch.first, batch.second, lane)[0] = Elem::new(2);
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
            let mut polys: [Polynomial; 9] = Default::default();
            sample::<Marker>(&[0; 64], &mut polys[..len], None, 0);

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
                assert_eq!(p.0[0].0, expected, "len = {len}, i = {i}");
            }

            let mut polys: [Polynomial; 9] = Default::default();
            sample::<Marker>(&[0; 134], &mut polys[..len], None, 0);
            assert!(polys[..len].iter().all(|p| p.0[0].0 == 1));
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
    /// backend) still executes multi-lane expansion across both ring slots.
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
