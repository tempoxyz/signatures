//! Multi-signature batch verification for encoded ML-DSA keys and signatures.
//!
//! Batches the serial SHAKE256 permutations (`tr`, `mu`, `SampleInBall`, and the commitment hash)
//! across `ParLanesSize1600` signatures at once on lane-sliced Keccak states while keeping only
//! one expanded verifying key (`A_hat`, `t1_2d_hat`) alive at a time.

use crate::{
    B64, EncodedSignature, EncodedVerifyingKey, MlDsaParams, MuBuilder, Signature, VerifyingKey,
    algebra::{BaseField, Elem, NttPolynomial, NttVector, Polynomial},
    ntt::{Ntt, dot_minus_ntt_inverse, ntt_vector},
    sampling::{expand_a_multi_rho_rows, parallel::squeeze_lane},
};
use hybrid_array::{Array, typenum::Unsigned};
use keccak::{Backend, BackendClosure, Keccak, ParLanes1600};
use module_lattice::Field;

const SHAKE256_RATE: usize = 136;
const SHAKE256_WORDS: usize = SHAKE256_RATE >> 3;

/// Lane-sliced parallel SHAKE256 sponge across `B::ParLanesSize1600` instances that absorb
/// equal-length byte sequences in lockstep.
struct ParShake256<B: Backend> {
    lanes: ParLanes1600<B>,
    buf: Array<[u8; SHAKE256_RATE], B::ParLanesSize1600>,
    pos: usize,
}

impl<B: Backend> ParShake256<B> {
    fn new() -> Self {
        Self {
            lanes: core::array::from_fn(|_| Array::default()),
            buf: Array::from_fn(|_| [0u8; SHAKE256_RATE]),
            pos: 0,
        }
    }

    #[inline]
    fn permute(&mut self) {
        B::get_par_f1600_lanes()(&mut self.lanes);
    }

    #[inline]
    fn xor_lane(lanes: &mut ParLanes1600<B>, lane: usize, block: &[u8]) {
        let words = block.as_chunks::<8>().0;
        for i in 0..SHAKE256_WORDS {
            lanes[i][lane] ^= u64::from_le_bytes(words[i]);
        }
    }

    #[inline]
    fn xor_full_block(&mut self) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        for lane in 0..w {
            Self::xor_lane(&mut self.lanes, lane, &self.buf[lane]);
        }
        self.permute();
    }

    /// XOR a full block directly, or stage the partial block at the current position.
    #[inline]
    fn absorb_lane(&mut self, lane: usize, bytes: &[u8]) {
        if bytes.len() == SHAKE256_RATE {
            Self::xor_lane(&mut self.lanes, lane, bytes);
        } else {
            self.buf[lane][self.pos..self.pos + bytes.len()].copy_from_slice(bytes);
        }
    }

    /// Feed the same range of every lane before advancing the shared position.
    /// Each call to `feed` passes that lane's range to `absorb_lane`.
    fn absorb_with(
        &mut self,
        len: usize,
        feed: impl Fn(&mut Self, usize, core::ops::Range<usize>),
    ) {
        let mut offset = 0;
        while offset < len {
            let take = (SHAKE256_RATE - self.pos).min(len - offset);
            for lane in 0..B::ParLanesSize1600::USIZE {
                feed(self, lane, offset..offset + take);
            }
            offset += take;
            if take == SHAKE256_RATE {
                self.permute();
            } else {
                self.pos += take;
                if self.pos == SHAKE256_RATE {
                    self.xor_full_block();
                    self.pos = 0;
                }
            }
        }
    }

    fn absorb_eq<'a>(&mut self, len: usize, slice: impl Fn(usize) -> &'a [u8]) {
        self.absorb_with(len, |s, lane, range| {
            s.absorb_lane(lane, &slice(lane)[range]);
        });
    }

    /// Applies SHAKE256 domain-separation padding (`0x1f` .. `0x80`) and absorbs the final block.
    fn finalize(&mut self) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        for lane in 0..w {
            self.buf[lane][self.pos..].fill(0);
            self.buf[lane][self.pos] ^= 0x1f;
            self.buf[lane][SHAKE256_RATE - 1] ^= 0x80;
        }
        self.xor_full_block();
        self.pos = 0;
    }

    /// Read at most one block without computing an unused next block.
    /// The challenge sampler advances the state only if it needs more bytes.
    fn read_block<T: AsMut<[u8]>>(&self, out: &mut Array<T, B::ParLanesSize1600>) {
        for lane in 0..B::ParLanesSize1600::USIZE {
            let dst = out[lane].as_mut();
            assert!(dst.len() <= SHAKE256_RATE);
            squeeze_lane::<B>(&self.lanes, lane, dst);
        }
    }
}

fn verify_one_encoded<P: MlDsaParams>(
    pk_enc: &EncodedVerifyingKey<P>,
    msg: &[u8],
    sig_enc: &EncodedSignature<P>,
    ctx: &[u8],
) -> bool {
    let Some(sig) = Signature::<P>::decode(sig_enc) else {
        return false;
    };
    let vk = VerifyingKey::<P>::decode(pk_enc);
    vk.verify_with_context(msg, ctx, &sig)
}

fn sample_in_ball_batch<B: Backend, P: MlDsaParams>(
    sigs: &Array<Option<Signature<P>>, B::ParLanesSize1600>,
) -> Array<Polynomial, B::ParLanesSize1600> {
    const ONE: Elem = Elem::new(1);
    const MINUS_ONE: Elem = Elem::new(BaseField::Q - 1);

    let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
    let lambda = <P::Lambda as Unsigned>::USIZE;
    let tau = P::TAU;
    let zero_ctilde = Array::<u8, P::Lambda>::default();

    let mut xof = ParShake256::<B>::new();
    xof.absorb_with(lambda, |s, lane, range| {
        let challenge = match &sigs[lane] {
            Some(sig) => &sig.c_tilde,
            None => &zero_ctilde,
        };
        s.absorb_lane(lane, &challenge[range]);
    });
    xof.finalize();

    let mut block: Array<[u8; SHAKE256_RATE], B::ParLanesSize1600> =
        Array::from_fn(|_| [0u8; SHAKE256_RATE]);
    xof.read_block(&mut block);

    let mut polys: Array<Polynomial, B::ParLanesSize1600> =
        Array::from_fn(|_| Polynomial::default());
    let mut signs: Array<[u8; 8], B::ParLanesSize1600> = Array::from_fn(|lane| {
        let mut s = [0u8; 8];
        s.copy_from_slice(&block[lane][..8]);
        s
    });
    let mut idx: Array<usize, B::ParLanesSize1600> =
        Array::from_fn(|lane| if sigs[lane].is_some() { 256 - tau } else { 256 });

    // Consume bytes from the first block starting at offset 8, then squeeze further blocks if any
    // lane still needs bytes.
    let mut start_off = 8usize;
    loop {
        for lane in 0..w {
            let mut off = start_off;
            let mut i = idx[lane];
            while i < 256 && off < SHAKE256_RATE {
                let j = usize::from(block[lane][off]);
                off += 1;
                if j <= i {
                    let bit = i + tau - 256;
                    let neg = (signs[lane][bit >> 3] & (1 << (bit & 7))) != 0;
                    polys[lane].0[i] = polys[lane].0[j];
                    polys[lane].0[j] = if neg { MINUS_ONE } else { ONE };
                    i += 1;
                }
            }
            idx[lane] = i;
        }
        if idx.iter().all(|&i| i == 256) {
            break;
        }
        xof.permute();
        xof.read_block(&mut block);
        start_off = 0;
    }

    let _ = &mut signs;
    polys
}

/// Hash the public keys and messages for a chunk with at least two active lanes.
#[inline]
fn message_hashes<B: Backend, P: MlDsaParams>(
    chunk: &[(&EncodedVerifyingKey<P>, &[u8], &EncodedSignature<P>)],
    ctx: &[u8],
    sigs: &Array<Option<Signature<P>>, B::ParLanesSize1600>,
    fallback_lane: usize,
) -> Array<B64, B::ParLanesSize1600> {
    let n = chunk.len();
    // Parallel tr = SHAKE256(pk_enc, 64).
    let pk_len = chunk[0].0.len();
    let mut tr_xof = ParShake256::<B>::new();
    tr_xof.absorb_with(pk_len, |s, lane, range| {
        let src = if lane < n { lane } else { 0 };
        s.absorb_lane(lane, &chunk[src].0[range]);
    });
    tr_xof.finalize();
    let mut trs: Array<B64, B::ParLanesSize1600> = Array::from_fn(|_| B64::default());
    tr_xof.read_block(&mut trs);

    // Parallel mu = SHAKE256(tr || 0x00 || ctx.len() || ctx || msg, 64) when all active
    // messages have the same length; otherwise serial MuBuilder.
    // At least two lanes are active. Use the first one's message both as the
    // length reference and as a valid placeholder for inactive lanes.
    let mlen = chunk[fallback_lane].1.len();
    let same_msg_len = (0..n).all(|lane| sigs[lane].is_none() || chunk[lane].1.len() == mlen);
    if !same_msg_len {
        return Array::from_fn(|lane| {
            if lane < n && sigs[lane].is_some() {
                MuBuilder::new(&trs[lane], ctx).message(&[chunk[lane].1])
            } else {
                B64::default()
            }
        });
    }

    #[allow(
        clippy::cast_possible_truncation,
        reason = "ctx.len() <= 255 checked by caller"
    )]
    let domain = [0u8, module_lattice::Truncate::truncate(ctx.len())];
    let mut mu_xof = ParShake256::<B>::new();
    mu_xof.absorb_eq(64, |lane| trs[lane].as_slice());
    mu_xof.absorb_eq(2, |_| &domain);
    mu_xof.absorb_eq(ctx.len(), |_| ctx);
    mu_xof.absorb_with(mlen, |s, lane, range| {
        let src = if lane < n && sigs[lane].is_some() {
            lane
        } else {
            fallback_lane
        };
        s.absorb_lane(lane, &chunk[src].1[range]);
    });
    mu_xof.finalize();
    let mut mus = Array::default();
    mu_xof.read_block(&mut mus);
    mus
}

/// Transform all active z and c polynomials with one backend selection.
#[inline]
#[allow(
    clippy::type_complexity,
    reason = "lane-sliced NTT arrays for batch verify"
)]
fn ntt_batch<B: Backend, P: MlDsaParams>(
    sigs: &Array<Option<Signature<P>>, B::ParLanesSize1600>,
    cs: &Array<Polynomial, B::ParLanesSize1600>,
) -> (
    Array<Option<NttVector<P::L>>, B::ParLanesSize1600>,
    Array<NttPolynomial, B::ParLanesSize1600>,
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::ntt::has_avx512() {
        #[allow(
            clippy::type_complexity,
            reason = "lane-sliced NTT arrays for batch verify"
        )]
        #[target_feature(enable = "avx512f")]
        fn ntt_batch_avx512<B: Backend, P: MlDsaParams>(
            sigs: &Array<Option<Signature<P>>, B::ParLanesSize1600>,
            cs: &Array<Polynomial, B::ParLanesSize1600>,
        ) -> (
            Array<Option<NttVector<P::L>>, B::ParLanesSize1600>,
            Array<NttPolynomial, B::ParLanesSize1600>,
        ) {
            let z_hats = Array::from_fn(|lane| {
                sigs[lane].as_ref().map(|sig| {
                    let mut out = NttVector::default();
                    super::ntt_z_avx512(&sig.z, &mut out);
                    out
                })
            });
            let c_hats = Array::from_fn(|lane| {
                let mut ch = NttPolynomial::default();
                if sigs[lane].is_some() {
                    crate::ntt::avx512_ntt::ntt::<false>(&cs[lane].0, &mut ch.0);
                }
                ch
            });
            (z_hats, c_hats)
        }
        #[allow(unsafe_code)]
        // SAFETY: AVX-512F support was verified above.
        return unsafe { ntt_batch_avx512::<B, P>(sigs, cs) };
    }
    (
        Array::from_fn(|lane| sigs[lane].as_ref().map(|sig| ntt_vector(&sig.z))),
        Array::from_fn(|lane| {
            if sigs[lane].is_some() {
                cs[lane].ntt()
            } else {
                NttPolynomial::default()
            }
        }),
    )
}

fn verify_chunk<B: Backend, P: MlDsaParams>(
    chunk: &[(&EncodedVerifyingKey<P>, &[u8], &EncodedSignature<P>)],
    ctx: &[u8],
    out: &mut [bool],
) {
    let n = chunk.len();
    if n == 0 {
        return;
    }
    // The caller caps each chunk at the backend width, including width one.
    if n == 1 {
        let (pk, msg, sig) = chunk[0];
        out[0] = verify_one_encoded::<P>(pk, msg, sig, ctx);
        return;
    }

    // 1. Decode signatures up front; invalid signatures skip all further work.
    let sigs: Array<Option<Signature<P>>, B::ParLanesSize1600> = Array::from_fn(|lane| {
        chunk
            .get(lane)
            .and_then(|&(_, _, s)| Signature::<P>::decode(s))
    });

    let mut active = (0..n).filter(|&lane| sigs[lane].is_some());
    let Some(first) = active.next() else {
        out.fill(false);
        return;
    };
    if active.next().is_none() {
        out.fill(false);
        let (pk, msg, _) = chunk[first];
        out[first] = sigs[first]
            .as_ref()
            .is_some_and(|sig| VerifyingKey::<P>::decode(pk).verify_with_context(msg, ctx, sig));
        return;
    }

    // 2–3. Compute tr and mu for the active signatures.
    let mus = message_hashes::<B, P>(chunk, ctx, &sigs, first);

    // 4. Parallel SampleInBall across active signatures.
    let cs = sample_in_ball_batch::<B, P>(&sigs);

    // 5. Row-streamed cross-key ExpandA + fused dot_minus_ntt_inverse.
    //    No NttMatrix is materialized: each row expands `active_count * L` polynomials across
    //    all active keys in one continuous multi-lane Keccak pool and immediately reduces into w1p.
    let mut w1p_tildes: Array<crate::param::EncodedW1<P>, B::ParLanesSize1600> =
        Array::from_fn(|_| Default::default());
    let (z_hats, c_hats) = ntt_batch::<B, P>(&sigs, &cs);
    let w1_poly_bytes =
        <<P::W1Bits as module_lattice::EncodingSize>::EncodedPolynomialSize as Unsigned>::USIZE;
    // Build dedup map: for lanes sharing a rho (same verifying key), expand A only
    // once and reuse the expanded row for all matching lanes.
    let seeds: Array<Option<&[u8]>, B::ParLanesSize1600> = Array::from_fn(|lane| {
        if lane < n && sigs[lane].is_some() {
            Some(P::split_vk(chunk[lane].0).0.as_slice())
        } else {
            None
        }
    });
    // The first occurrence is always the lane that owns the expanded row.
    let dedup_src: Array<usize, B::ParLanesSize1600> = Array::from_fn(|lane| {
        if let Some(rho) = seeds[lane] {
            seeds[..lane]
                .iter()
                .position(|seed| *seed == Some(rho))
                .unwrap_or(lane)
        } else {
            lane
        }
    });
    let rhos: Array<Option<&[u8]>, B::ParLanesSize1600> = Array::from_fn(|lane| {
        if dedup_src[lane] == lane {
            seeds[lane]
        } else {
            None
        }
    });

    struct BatchRowCtx<'a, B: Backend, P: MlDsaParams> {
        n: usize,
        w1_poly_bytes: usize,
        chunk: &'a [(
            &'a EncodedVerifyingKey<P>,
            &'a [u8],
            &'a EncodedSignature<P>,
        )],
        sigs: &'a Array<Option<Signature<P>>, B::ParLanesSize1600>,
        z_hats: &'a Array<Option<NttVector<P::L>>, B::ParLanesSize1600>,
        c_hats: &'a Array<NttPolynomial, B::ParLanesSize1600>,
        dedup_src: &'a Array<usize, B::ParLanesSize1600>,
    }
    let ctx = BatchRowCtx::<B, P> {
        n,
        w1_poly_bytes,
        chunk,
        sigs: &sigs,
        z_hats: &z_hats,
        c_hats: &c_hats,
        dedup_src: &dedup_src,
    };

    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    let use_avx512 = crate::ntt::has_avx512();
    expand_a_multi_rho_rows::<B, P::L, _>(
        <P::K as Unsigned>::USIZE,
        &rhos[..n],
        &mut w1p_tildes,
        |w1p_tildes, r, row_buf| {
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            if use_avx512 {
                #[target_feature(
                    enable = "avx512f",
                    enable = "avx512bw",
                    enable = "avx512dq",
                    enable = "avx512vl"
                )]
                fn reduce_row_avx512<B: Backend, P: MlDsaParams>(
                    ctx: &BatchRowCtx<'_, B, P>,
                    r: usize,
                    row_buf: &Array<NttVector<P::L>, B::ParLanesSize1600>,
                    w1p_tildes: &mut Array<crate::param::EncodedW1<P>, B::ParLanesSize1600>,
                ) {
                    let mut t1_2d = Polynomial::default();
                    let mut t1_i_hat = NttPolynomial::default();
                    for lane in 0..ctx.n {
                        let (Some(sig), Some(z_hat)) = (&ctx.sigs[lane], &ctx.z_hats[lane]) else {
                            continue;
                        };
                        let (_, t1_enc) = P::split_vk(ctx.chunk[lane].0);
                        super::decode_t1_ntt_avx512(
                            &t1_enc[r * 320..(r + 1) * 320],
                            &mut t1_2d,
                            &mut t1_i_hat,
                        );
                        let w1_out = &mut w1p_tildes[lane]
                            [r * ctx.w1_poly_bytes..(r + 1) * ctx.w1_poly_bytes];
                        crate::ntt::avx512_ntt::dot_minus_ntt_inverse_use_hint_encode_w1::<
                            P::L,
                            P::TwoGamma2,
                        >(
                            &row_buf[ctx.dedup_src[lane]].0,
                            &z_hat.0,
                            &ctx.c_hats[lane],
                            &t1_i_hat,
                            &sig.h.0[r],
                            w1_out,
                        );
                    }
                }
                #[allow(unsafe_code)]
                // SAFETY: AVX-512F/BW/DQ/VL support was checked above.
                unsafe {
                    reduce_row_avx512::<B, P>(&ctx, r, row_buf, w1p_tildes);
                }
                return;
            }
            let mut t1_2d = Polynomial::default();
            let mut t1_i_hat = NttPolynomial::default();
            let mut w1p_i = Polynomial::default();

            for lane in 0..ctx.n {
                let (Some(sig), Some(z_hat)) = (&ctx.sigs[lane], &ctx.z_hats[lane]) else {
                    continue;
                };
                let (_, t1_enc) = P::split_vk(ctx.chunk[lane].0);
                crate::encode::decode_t1_poly::<13>(
                    &t1_enc[r * 320..(r + 1) * 320],
                    t1_2d.0.as_mut(),
                );
                <BaseField as module_lattice::ntt::NttField>::forward_into(&t1_2d, &mut t1_i_hat);
                dot_minus_ntt_inverse(
                    &row_buf[ctx.dedup_src[lane]].0,
                    &z_hat.0,
                    Some((&ctx.c_hats[lane], &t1_i_hat)),
                    &mut w1p_i,
                );
                sig.h.use_hint_and_encode_w1(
                    r,
                    &w1p_i,
                    &mut w1p_tildes[lane][r * ctx.w1_poly_bytes..(r + 1) * ctx.w1_poly_bytes],
                );
            }
        },
    );

    // 6. Parallel commitment hash cp_tilde = SHAKE256(mu || w1p_tilde, Lambda).
    let w1_len = w1p_tildes[0].len();
    let mut cp_xof = ParShake256::<B>::new();
    cp_xof.absorb_eq(64, |lane| mus[lane].as_slice());
    cp_xof.absorb_eq(w1_len, |lane| w1p_tildes[lane].as_slice());
    cp_xof.finalize();
    let mut cp_tildes: Array<Array<u8, P::Lambda>, B::ParLanesSize1600> =
        Array::from_fn(|_| Default::default());
    cp_xof.read_block(&mut cp_tildes);

    let matches: Array<bool, B::ParLanesSize1600> = Array::from_fn(|lane| {
        sigs[lane]
            .as_ref()
            .is_some_and(|sig| sig.c_tilde == cp_tildes[lane])
    });
    out.copy_from_slice(&matches[..n]);
}

/// Verifies a slice of encoded `(VerifyingKey, message, Signature)` tuples under a shared `ctx`,
/// writing each item's validity into `results`.
pub(super) fn verify_encoded_batch<P: MlDsaParams>(
    items: &[(&EncodedVerifyingKey<P>, &[u8], &EncodedSignature<P>)],
    ctx: &[u8],
    results: &mut [bool],
) {
    assert_eq!(
        items.len(),
        results.len(),
        "results length must match items length"
    );

    if ctx.len() > 255 {
        results.fill(false);
        return;
    }

    struct BatchVerify<'a, P: MlDsaParams> {
        items: &'a [(
            &'a EncodedVerifyingKey<P>,
            &'a [u8],
            &'a EncodedSignature<P>,
        )],
        ctx: &'a [u8],
        results: &'a mut [bool],
    }

    impl<P: MlDsaParams> BackendClosure for BatchVerify<'_, P> {
        fn call_once<B: Backend>(self) {
            let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
            let mut start = 0;
            while start < self.items.len() {
                let end = (start + w).min(self.items.len());
                verify_chunk::<B, P>(
                    &self.items[start..end],
                    self.ctx,
                    &mut self.results[start..end],
                );
                start = end;
            }
        }
    }

    Keccak::new().with_backend(BatchVerify::<P> {
        items,
        ctx,
        results,
    });
}

#[cfg(test)]
#[allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "tests"
)]
mod tests {
    use super::*;
    use crate::crypto::H;
    #[cfg(feature = "alloc")]
    use crate::{B32, Keypair, MlDsa44, MlDsa65, MlDsa87, SigningKey};

    #[test]
    fn par_shake256_matches_scalar_all_lengths_0_to_410() {
        struct Check;
        impl BackendClosure for Check {
            fn call_once<B: Backend>(self) {
                let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
                for len in 0..=410 {
                    let inputs: Array<[u8; 410], B::ParLanesSize1600> = Array::from_fn(|lane| {
                        core::array::from_fn(|i| {
                            ((i as u8).wrapping_mul(37)).wrapping_add((lane as u8).wrapping_mul(13))
                                ^ (len as u8)
                        })
                    });
                    let mut xof = ParShake256::<B>::new();
                    // Split into two pieces to test streaming across partial blocks too.
                    #[allow(clippy::integer_division_remainder_used, reason = "test fixture")]
                    let split = len / 3;
                    xof.absorb_eq(split, |lane| &inputs[lane][..split]);
                    xof.absorb_eq(len - split, |lane| &inputs[lane][split..len]);
                    xof.finalize();
                    let mut out: Array<B64, B::ParLanesSize1600> =
                        Array::from_fn(|_| B64::default());
                    xof.read_block(&mut out);
                    xof.permute();
                    let mut next: Array<[u8; 13], B::ParLanesSize1600> = Array::default();
                    xof.read_block(&mut next);

                    for lane in 0..w {
                        let mut expected = [0u8; SHAKE256_RATE + 13];
                        H::default()
                            .absorb(&inputs[lane][..len])
                            .squeeze(&mut expected);
                        assert_eq!(
                            out[lane].as_slice(),
                            &expected[..64],
                            "len={len} lane={lane}"
                        );
                        assert_eq!(
                            next[lane],
                            expected[SHAKE256_RATE..],
                            "len={len} lane={lane}"
                        );
                    }
                }
            }
        }
        Keccak::new().with_backend(Check);
    }

    #[cfg(feature = "alloc")]
    fn check_batch_for_param<P: MlDsaParams>() {
        const MAX_N: usize = 19;
        let mut pks = alloc::vec::Vec::with_capacity(MAX_N);
        let mut sigs = alloc::vec::Vec::with_capacity(MAX_N);
        let mut msgs = alloc::vec::Vec::with_capacity(MAX_N);

        let ctx_small = b"tempo-batch-ctx";
        let ctx_255 = [0x42u8; 255];

        for i in 0..MAX_N {
            let mut seed = B32::default();
            seed[0] = i as u8;
            seed[1] = 0xA5;
            let sk = SigningKey::<P>::from_seed(&seed);
            let vk = sk.verifying_key();
            let msg: alloc::vec::Vec<u8> =
                (0..(17 + i * 7)).map(|j| (j as u8) ^ (i as u8)).collect();
            let sig = sk
                .expanded_key()
                .sign_deterministic(&msg, ctx_small)
                .unwrap();
            pks.push(vk.encode());
            sigs.push(sig.encode());
            msgs.push(msg);
        }

        // Test every count 0..=19 with valid items and mixed message lengths.
        for count in 0..=MAX_N {
            let items: alloc::vec::Vec<_> = (0..count)
                .map(|i| (&pks[i], msgs[i].as_slice(), &sigs[i]))
                .collect();
            let mut res = alloc::vec![false; count];
            VerifyingKey::<P>::verify_encoded_batch(&items, ctx_small, &mut res);
            for i in 0..count {
                let expected = verify_one_encoded::<P>(&pks[i], &msgs[i], &sigs[i], ctx_small);
                assert_eq!(res[i], expected, "valid count={count} i={i}");
                assert!(res[i]);
            }
        }

        // Test all failure modes: wrong key, wrong rho, wrong c_tilde, wrong z, undecodable hint,
        // wrong message, wrong context, mixed message lengths, and 255-byte context.
        let mut bad_rho_pk = pks[1].clone();
        bad_rho_pk[0] ^= 1;

        let mut bad_ctilde_sig = sigs[2].clone();
        bad_ctilde_sig[0] ^= 1;

        let mut bad_z_sig = sigs[3].clone();
        let lambda = <P::Lambda as Unsigned>::USIZE;
        bad_z_sig[lambda] ^= 0x80;

        let mut bad_hint_sig = sigs[4].clone();
        let slen = bad_hint_sig.len();
        bad_hint_sig[slen - 1] = 0xFF;

        // A shorter, undecodable first lane must not supply the message length
        // or own the matrix row for the remaining lanes with the same key.
        let inactive = (&pks[1], msgs[0].as_slice(), &bad_hint_sig);
        let active = (&pks[1], msgs[1].as_slice(), &sigs[1]);
        for (items, expected) in [
            ([inactive; 3], [false; 3]),
            ([inactive, active, inactive], [false, true, false]),
            ([inactive, active, active], [false, true, true]),
        ] {
            let mut results = [true; 3];
            VerifyingKey::<P>::verify_encoded_batch(&items, ctx_small, &mut results);
            assert_eq!(results, expected);
        }

        let mut bad_msg = msgs[5].clone();
        bad_msg[0] ^= 1;

        let mut mixed_items: alloc::vec::Vec<_> = (0..10)
            .map(|i| (&pks[i], msgs[i].as_slice(), &sigs[i]))
            .collect();
        mixed_items[0].0 = &pks[9]; // wrong key
        mixed_items[1].0 = &bad_rho_pk; // wrong rho
        mixed_items[2].2 = &bad_ctilde_sig; // wrong c_tilde
        mixed_items[3].2 = &bad_z_sig; // wrong z
        mixed_items[4].2 = &bad_hint_sig; // undecodable hint
        mixed_items[5].1 = &bad_msg; // wrong message

        let mut res = alloc::vec![true; mixed_items.len()];
        VerifyingKey::<P>::verify_encoded_batch(&mixed_items, ctx_small, &mut res);
        for (i, &(pk, msg, sig)) in mixed_items.iter().enumerate() {
            let expected = verify_one_encoded::<P>(pk, msg, sig, ctx_small);
            assert_eq!(res[i], expected, "failure mode i={i}");
        }
        assert_eq!(
            res,
            [
                false, false, false, false, false, false, true, true, true, true
            ]
        );

        // Wrong context
        let mut wrong_ctx_res = alloc::vec![true; 4];
        VerifyingKey::<P>::verify_encoded_batch(&mixed_items[6..10], b"wrong", &mut wrong_ctx_res);
        assert_eq!(wrong_ctx_res, [false, false, false, false]);

        // Oversized 256-byte context
        let mut over_ctx_res = alloc::vec![true; 4];
        VerifyingKey::<P>::verify_encoded_batch(
            &mixed_items[6..10],
            &[0u8; 256],
            &mut over_ctx_res,
        );
        assert_eq!(over_ctx_res, [false, false, false, false]);

        // 255-byte context with equal-length messages
        let eq_msg = [0x11u8; 32];
        let sigs_255: alloc::vec::Vec<_> = (0..9)
            .map(|i| {
                let mut seed = B32::default();
                seed[0] = u8::try_from(i).unwrap();
                seed[1] = 0xA5;
                SigningKey::<P>::from_seed(&seed)
                    .expanded_key()
                    .sign_deterministic(&eq_msg, &ctx_255)
                    .unwrap()
                    .encode()
            })
            .collect();
        let items_255: alloc::vec::Vec<_> = (0..9)
            .map(|i| (&pks[i], eq_msg.as_slice(), &sigs_255[i]))
            .collect();
        let mut res_255 = alloc::vec![false; 9];
        VerifyingKey::<P>::verify_encoded_batch(&items_255, &ctx_255, &mut res_255);
        assert!(res_255.iter().all(|&b| b));
    }

    #[cfg(feature = "alloc")]
    fn check_same_key_dedup_for_param<P: MlDsaParams>() {
        // One signer with 10 distinct valid signatures in a single batch (>8 lanes so both a full
        // 8-lane AVX-512 batch and a 2-lane tail exercise ExpandA deduplication with dedup_src=0).
        let mut seed_a = B32::default();
        seed_a[0] = 0x42;
        seed_a[1] = 0x10;
        let sk_a = SigningKey::<P>::from_seed(&seed_a);
        let pk_a = sk_a.verifying_key().encode();

        let mut seed_b = B32::default();
        seed_b[0] = 0x99;
        seed_b[1] = 0x20;
        let sk_b = SigningKey::<P>::from_seed(&seed_b);
        let pk_b = sk_b.verifying_key().encode();

        let ctx = b"same-key-dedup";
        let msgs_a: alloc::vec::Vec<alloc::vec::Vec<u8>> = (0..10usize)
            .map(|i| {
                (0..17 + i * 5)
                    .map(|b| u8::try_from((b + i * 13) & 0xff).unwrap())
                    .collect()
            })
            .collect();
        let sigs_a: alloc::vec::Vec<_> = msgs_a
            .iter()
            .map(|m| {
                sk_a.expanded_key()
                    .sign_deterministic(m, ctx)
                    .unwrap()
                    .encode()
            })
            .collect();

        // 1. All-valid same-signer batch: every deduplicated lane must return true.
        let items_a: alloc::vec::Vec<_> = (0..10)
            .map(|i| (&pk_a, msgs_a[i].as_slice(), &sigs_a[i]))
            .collect();
        let mut res_a = alloc::vec![false; 10];
        VerifyingKey::<P>::verify_encoded_batch(&items_a, ctx, &mut res_a);
        assert!(
            res_a.iter().all(|&ok| ok),
            "same-key dedup positive batch failed: {res_a:?}"
        );

        // 2. Interleaved two-signer batch with valid + tampered lanes (exercises non-zero
        //    dedup_src groups and ensures tampered lanes do not corrupt deduplicated siblings).
        let msgs_b: alloc::vec::Vec<alloc::vec::Vec<u8>> = (0..4usize)
            .map(|i| {
                (0..23 + i * 7)
                    .map(|b| u8::try_from((b * 3 + i) & 0xff).unwrap())
                    .collect()
            })
            .collect();
        let sigs_b: alloc::vec::Vec<_> = msgs_b
            .iter()
            .map(|m| {
                sk_b.expanded_key()
                    .sign_deterministic(m, ctx)
                    .unwrap()
                    .encode()
            })
            .collect();
        let mut bad_msg_a = msgs_a[2].clone();
        bad_msg_a[0] ^= 1;
        let mut bad_msg_b = msgs_b[1].clone();
        bad_msg_b[0] ^= 1;

        let interleaved = [
            (&pk_a, msgs_a[0].as_slice(), &sigs_a[0]), // true  (group A, owner 0)
            (&pk_b, msgs_b[0].as_slice(), &sigs_b[0]), // true  (group B, owner 1)
            (&pk_a, bad_msg_a.as_slice(), &sigs_a[2]), // false (group A, dedup->0, bad msg)
            (&pk_b, msgs_b[2].as_slice(), &sigs_b[2]), // true  (group B, dedup->1)
            (&pk_a, msgs_a[1].as_slice(), &sigs_a[1]), // true  (group A, dedup->0)
            (&pk_b, bad_msg_b.as_slice(), &sigs_b[1]), // false (group B, dedup->1, bad msg)
            (&pk_a, msgs_a[3].as_slice(), &sigs_a[3]), // true  (group A, dedup->0)
            (&pk_b, msgs_b[3].as_slice(), &sigs_b[3]), // true  (group B, dedup->1)
        ];
        let mut res_inter = alloc::vec![false; interleaved.len()];
        VerifyingKey::<P>::verify_encoded_batch(&interleaved, ctx, &mut res_inter);
        assert_eq!(
            res_inter,
            [true, true, false, true, true, false, true, true],
            "interleaved two-signer dedup batch mismatch"
        );
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn verify_encoded_batch_same_key_dedup_positive_all_params() {
        check_same_key_dedup_for_param::<MlDsa44>();
        check_same_key_dedup_for_param::<MlDsa65>();
        check_same_key_dedup_for_param::<MlDsa87>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn verify_encoded_batch_matches_scalar_all_params() {
        check_batch_for_param::<MlDsa44>();
        check_batch_for_param::<MlDsa65>();
        check_batch_for_param::<MlDsa87>();
    }
}
