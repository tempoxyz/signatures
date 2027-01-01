//! Multi-signature batch verification for encoded ML-DSA keys and signatures.
//!
//! Batches the serial SHAKE256 permutations (`tr`, `mu`, `SampleInBall`, and the commitment hash)
//! across `ParLanesSize1600` signatures at once on lane-sliced Keccak states while keeping only
//! one expanded verifying key (`A_hat`, `t1_2d_hat`) alive at a time.

use crate::{
    B64, EncodedSignature, EncodedVerifyingKey, MlDsaParams, MuBuilder, Signature, VerifyingKey,
    algebra::{BaseField, Elem, NttPolynomial, NttVector, Polynomial},
    ntt::{Ntt, dot_minus_ntt_inverse, ntt_vector},
    sampling::expand_a_multi_rho_rows,
};
use hybrid_array::{Array, typenum::Unsigned};
use keccak::{Backend, BackendClosure, Keccak, ParLanes1600, ParLanesFn1600};
use module_lattice::Field;

const SHAKE256_RATE: usize = 136;
const SHAKE256_WORDS: usize = SHAKE256_RATE >> 3;

/// Lane-sliced parallel SHAKE256 sponge across `B::ParLanesSize1600` instances that absorb
/// equal-length byte sequences in lockstep.
struct ParShake256<B: Backend> {
    lanes: ParLanes1600<B>,
    permute: ParLanesFn1600<B>,
    buf: Array<[u8; SHAKE256_RATE], B::ParLanesSize1600>,
    pos: usize,
}

impl<B: Backend> ParShake256<B> {
    fn new() -> Self {
        Self {
            lanes: core::array::from_fn(|_| Array::default()),
            permute: B::get_par_f1600_lanes(),
            buf: Array::from_fn(|_| [0u8; SHAKE256_RATE]),
            pos: 0,
        }
    }

    #[inline]
    fn xor_full_block(&mut self) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        for lane in 0..w {
            let chunks = self.buf[lane].as_chunks::<8>().0;
            for (word, chunk) in self.lanes[..SHAKE256_WORDS].iter_mut().zip(chunks) {
                word[lane] ^= u64::from_le_bytes(*chunk);
            }
        }
        (self.permute)(&mut self.lanes);
    }

    /// Absorbs `len` bytes per lane, supplied by `slice(lane)` (which must return a slice of
    /// length `len` for every `lane < ParLanesSize1600`).
    fn absorb_eq<'a>(&mut self, len: usize, slice: impl Fn(usize) -> &'a [u8]) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        let mut offset = 0;
        while offset < len {
            // Fast path: XOR full 136-byte blocks straight from caller slices without staging in self.buf.
            if self.pos == 0 && len - offset >= SHAKE256_RATE {
                for lane in 0..w {
                    let block = &slice(lane)[offset..offset + SHAKE256_RATE];
                    let chunks = block.as_chunks::<8>().0;
                    for (word, chunk) in self.lanes[..SHAKE256_WORDS].iter_mut().zip(chunks) {
                        word[lane] ^= u64::from_le_bytes(*chunk);
                    }
                }
                (self.permute)(&mut self.lanes);
                offset += SHAKE256_RATE;
                continue;
            }
            let take = (SHAKE256_RATE - self.pos).min(len - offset);
            for lane in 0..w {
                let src = slice(lane);
                self.buf[lane][self.pos..self.pos + take]
                    .copy_from_slice(&src[offset..offset + take]);
            }
            self.pos += take;
            offset += take;
            if self.pos == SHAKE256_RATE {
                self.xor_full_block();
                self.pos = 0;
            }
        }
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

    /// Extracts the current rate block (`136` bytes) for every lane into `out`, then permutes
    /// for the next block if `squeeze_block` is called again.
    fn squeeze_block(&mut self, out: &mut Array<[u8; SHAKE256_RATE], B::ParLanesSize1600>) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        for lane in 0..w {
            let chunks = out[lane].as_chunks_mut::<8>().0;
            for (dst, word) in chunks.iter_mut().zip(&self.lanes[..SHAKE256_WORDS]) {
                *dst = word[lane].to_le_bytes();
            }
        }
        (self.permute)(&mut self.lanes);
    }

    /// Squeezes `out_len` bytes per lane (up to `SHAKE256_RATE` bytes) after `finalize`.
    fn squeeze_short<T: AsMut<[u8]>>(&mut self, out: &mut Array<T, B::ParLanesSize1600>) {
        let w = <B::ParLanesSize1600 as Unsigned>::USIZE;
        let mut block = Array::from_fn(|_| [0u8; SHAKE256_RATE]);
        self.squeeze_block(&mut block);
        for lane in 0..w {
            let dst = out[lane].as_mut();
            debug_assert!(dst.len() <= SHAKE256_RATE);
            dst.copy_from_slice(&block[lane][..dst.len()]);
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
    xof.absorb_eq(lambda, |lane| {
        sigs[lane]
            .as_ref()
            .map_or(zero_ctilde.as_slice(), |s| s.c_tilde.as_slice())
    });
    xof.finalize();

    let mut block: Array<[u8; SHAKE256_RATE], B::ParLanesSize1600> =
        Array::from_fn(|_| [0u8; SHAKE256_RATE]);
    xof.squeeze_block(&mut block);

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
        xof.squeeze_block(&mut block);
        start_off = 0;
    }

    let _ = &mut signs;
    polys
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
    if n == 1 || <B::ParLanesSize1600 as Unsigned>::USIZE == 1 {
        for ((pk, msg, sig), res) in chunk.iter().zip(out.iter_mut()) {
            *res = verify_one_encoded::<P>(pk, msg, sig, ctx);
        }
        return;
    }

    // 1. Decode signatures up front; invalid signatures skip all further work.
    let mut sigs: Array<Option<Signature<P>>, B::ParLanesSize1600> = Array::from_fn(|lane| {
        chunk
            .get(lane)
            .and_then(|&(_, _, s)| Signature::<P>::decode(s))
    });

    let active_count = sigs.iter().filter(|s| s.is_some()).count();
    if active_count == 0 {
        out.fill(false);
        return;
    }
    if active_count == 1 {
        for lane in 0..n {
            if let Some(sig) = sigs[lane].take() {
                let (pk, msg, _) = chunk[lane];
                let vk = VerifyingKey::<P>::decode(pk);
                out[lane] = vk.verify_with_context(msg, ctx, &sig);
            } else {
                out[lane] = false;
            }
        }
        return;
    }

    // 2. Parallel tr = SHAKE256(pk_enc, 64).
    let pk_len = chunk[0].0.len();
    let mut tr_xof = ParShake256::<B>::new();
    tr_xof.absorb_eq(pk_len, |lane| {
        if lane < n {
            chunk[lane].0.as_slice()
        } else {
            chunk[0].0.as_slice()
        }
    });
    tr_xof.finalize();
    let mut trs: Array<B64, B::ParLanesSize1600> = Array::from_fn(|_| B64::default());
    tr_xof.squeeze_short(&mut trs);

    // 3. Parallel mu = SHAKE256(tr || 0x00 || ctx.len() || ctx || msg, 64) when all active
    //    messages have the same length; otherwise serial MuBuilder.
    let mut first_msg_len: Option<usize> = None;
    let mut same_msg_len = true;
    for lane in 0..n {
        if sigs[lane].is_some() {
            let mlen = chunk[lane].1.len();
            match first_msg_len {
                None => first_msg_len = Some(mlen),
                Some(prev) if prev != mlen => {
                    same_msg_len = false;
                    break;
                }
                _ => {}
            }
        }
    }

    let mut mus: Array<B64, B::ParLanesSize1600> = Array::from_fn(|_| B64::default());
    if let Some(mlen) = first_msg_len.filter(|_| same_msg_len) {
        #[allow(
            clippy::cast_possible_truncation,
            reason = "ctx.len() <= 255 checked by caller"
        )]
        let domain = [0u8, module_lattice::Truncate::truncate(ctx.len())];
        let fallback_lane = (0..n).find(|&l| sigs[l].is_some()).unwrap_or(0);
        let mut mu_xof = ParShake256::<B>::new();
        mu_xof.absorb_eq(64, |lane| trs[lane].as_slice());
        mu_xof.absorb_eq(2, |_| &domain);
        mu_xof.absorb_eq(ctx.len(), |_| ctx);
        mu_xof.absorb_eq(mlen, |lane| {
            if lane < n && sigs[lane].is_some() {
                chunk[lane].1
            } else {
                chunk[fallback_lane].1
            }
        });
        mu_xof.finalize();
        mu_xof.squeeze_short(&mut mus);
    } else {
        for lane in 0..n {
            if sigs[lane].is_some() {
                mus[lane] = MuBuilder::new(&trs[lane], ctx).message(&[chunk[lane].1]);
            }
        }
    }

    // 4. Parallel SampleInBall across active signatures.
    let cs = sample_in_ball_batch::<B, P>(&sigs);

    // 5. Row-streamed cross-key ExpandA + fused dot_minus_ntt_inverse.
    //    No NttMatrix is materialized: each row expands `active_count * L` polynomials across
    //    all active keys in one continuous multi-lane Keccak pool and immediately reduces into w1p.
    let mut w1p_tildes: Array<crate::param::EncodedW1<P>, B::ParLanesSize1600> =
        Array::from_fn(|_| Default::default());
    #[allow(
        clippy::type_complexity,
        reason = "lane-sliced NTT arrays for batch verify"
    )]
    let (mut z_hats, c_hats): (
        Array<Option<NttVector<P::L>>, B::ParLanesSize1600>,
        Array<NttPolynomial, B::ParLanesSize1600>,
    ) = {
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
                        let mut zh = core::mem::MaybeUninit::<NttVector<P::L>>::uninit();
                        #[allow(
                            unsafe_code,
                            reason = "ntt_ptr writes all 256 Elems of each polynomial"
                        )]
                        // SAFETY: every polynomial in `zh` is initialized by `ntt_ptr`.
                        unsafe {
                            let z_arr = core::ptr::addr_of_mut!((*zh.as_mut_ptr()).0);
                            let base = z_arr.cast::<NttPolynomial>();
                            for (idx, src) in sig.z.0.iter().enumerate() {
                                let dst = core::ptr::addr_of_mut!((*base.add(idx)).0).cast();
                                crate::ntt::avx512_ntt::ntt_ptr::<false>(&src.0, dst);
                            }
                            zh.assume_init()
                        }
                    })
                });
                let c_hats = Array::from_fn(|lane| {
                    if sigs[lane].is_some() {
                        let mut ch = core::mem::MaybeUninit::<NttPolynomial>::uninit();
                        #[allow(unsafe_code, reason = "ntt_ptr writes all 256 Elems")]
                        // SAFETY: `ntt_ptr` writes all 256 Elems of `ch`.
                        unsafe {
                            let c_dst = core::ptr::addr_of_mut!((*ch.as_mut_ptr()).0).cast();
                            crate::ntt::avx512_ntt::ntt_ptr::<false>(&cs[lane].0, c_dst);
                            ch.assume_init()
                        }
                    } else {
                        NttPolynomial::default()
                    }
                });
                (z_hats, c_hats)
            }
            #[allow(unsafe_code)]
            // SAFETY: AVX-512F support was verified above.
            unsafe {
                ntt_batch_avx512::<B, P>(&sigs, &cs)
            }
        } else {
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
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        {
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
    };
    let w1_poly_bytes =
        <<P::W1Bits as module_lattice::EncodingSize>::EncodedPolynomialSize as Unsigned>::USIZE;
    // Build dedup map: for lanes sharing a rho (same verifying key), expand A only
    // once and reuse the expanded row for all matching lanes.
    let mut dedup_src: Array<usize, B::ParLanesSize1600> = Array::from_fn(|i| i);
    let rhos: Array<Option<&[u8]>, B::ParLanesSize1600> = {
        let mut rhos_raw: Array<Option<&[u8]>, B::ParLanesSize1600> = Array::from_fn(|lane| {
            if lane < n && sigs[lane].is_some() {
                Some(P::split_vk(chunk[lane].0).0.as_slice())
            } else {
                None
            }
        });
        // Deduplicate: for each lane, check if an earlier lane has the same rho.
        for lane in 1..n {
            if let Some(rho) = rhos_raw[lane] {
                for earlier in 0..lane {
                    if rhos_raw[earlier].is_some()
                        && dedup_src[earlier] == earlier
                        && P::split_vk(chunk[earlier].0).0.as_slice() == rho
                    {
                        dedup_src[lane] = earlier;
                        rhos_raw[lane] = None;
                        break;
                    }
                }
            }
        }
        rhos_raw
    };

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
    let mut t1_2d = Polynomial::default();
    let mut t1_i_hat = NttPolynomial::default();
    let mut w1p_i = Polynomial::default();

    expand_a_multi_rho_rows::<B, P::L>(<P::K as Unsigned>::USIZE, &rhos[..n], |r, row_buf| {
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
                let mut t1_2d = core::mem::MaybeUninit::<Polynomial>::uninit();
                let mut t1_i_hat = core::mem::MaybeUninit::<NttPolynomial>::uninit();
                for lane in 0..ctx.n {
                    let (Some(sig), Some(z_hat)) = (&ctx.sigs[lane], &ctx.z_hats[lane]) else {
                        continue;
                    };
                    let (_, t1_enc) = P::split_vk(ctx.chunk[lane].0);
                    #[allow(
                        unsafe_code,
                        reason = "decode_t1_poly_avx512 and ntt_ptr write all 256 Elems"
                    )]
                    // SAFETY: `decode_t1_poly_avx512` writes all 256 elements of `t1_2d` via raw
                    // pointer, and `ntt_ptr` writes all 256 elements of `t1_i_hat`.
                    let t1_hat = unsafe {
                        let t1_2d_dst = core::ptr::addr_of_mut!((*t1_2d.as_mut_ptr()).0).cast();
                        crate::encode::decode_t1_poly_avx512::<13>(
                            &t1_enc[r * 320..(r + 1) * 320],
                            t1_2d_dst,
                        );
                        let t1_hat_dst = core::ptr::addr_of_mut!((*t1_i_hat.as_mut_ptr()).0).cast();
                        crate::ntt::avx512_ntt::ntt_ptr::<false>(
                            &t1_2d.assume_init_ref().0,
                            t1_hat_dst,
                        );
                        t1_i_hat.assume_init_ref()
                    };
                    let w1_out =
                        &mut w1p_tildes[lane][r * ctx.w1_poly_bytes..(r + 1) * ctx.w1_poly_bytes];
                    #[allow(
                        unsafe_code,
                        reason = "viewing initialized byte slice as MaybeUninit<u8> for write-only helper"
                    )]
                    // SAFETY: `dot_minus_ntt_inverse_use_hint_encode_w1` only writes initialized
                    // bytes to `w1_out`, so viewing `&mut [u8]` as `&mut [MaybeUninit<u8>]`
                    // preserves initialization.
                    let w1_out_uninit = unsafe {
                        core::slice::from_raw_parts_mut(
                            w1_out.as_mut_ptr().cast::<core::mem::MaybeUninit<u8>>(),
                            w1_out.len(),
                        )
                    };
                    crate::ntt::avx512_ntt::dot_minus_ntt_inverse_use_hint_encode_w1::<
                        P::L,
                        P::TwoGamma2,
                    >(
                        &row_buf[ctx.dedup_src[lane]].0,
                        &z_hat.0,
                        &ctx.c_hats[lane],
                        t1_hat,
                        &sig.h.0[r],
                        w1_out_uninit,
                    );
                }
            }
            #[allow(unsafe_code)]
            // SAFETY: AVX-512F/BW/DQ/VL support was checked above.
            unsafe {
                reduce_row_avx512::<B, P>(&ctx, r, row_buf, &mut w1p_tildes);
            }
            return;
        }
        for lane in 0..ctx.n {
            let (Some(sig), Some(z_hat)) = (&ctx.sigs[lane], &ctx.z_hats[lane]) else {
                continue;
            };
            let (_, t1_enc) = P::split_vk(ctx.chunk[lane].0);
            crate::encode::decode_t1_poly::<13>(&t1_enc[r * 320..(r + 1) * 320], t1_2d.0.as_mut());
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
    });
    let _ = &mut z_hats;

    // 6. Parallel commitment hash cp_tilde = SHAKE256(mu || w1p_tilde, Lambda).
    let w1_len = w1p_tildes[0].len();
    let mut cp_xof = ParShake256::<B>::new();
    cp_xof.absorb_eq(64, |lane| mus[lane].as_slice());
    cp_xof.absorb_eq(w1_len, |lane| w1p_tildes[lane].as_slice());
    cp_xof.finalize();
    let mut cp_tildes: Array<Array<u8, P::Lambda>, B::ParLanesSize1600> =
        Array::from_fn(|_| Default::default());
    cp_xof.squeeze_short(&mut cp_tildes);

    for lane in 0..n {
        out[lane] = match &sigs[lane] {
            Some(sig) => sig.c_tilde == cp_tildes[lane],
            None => false,
        };
    }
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
            for (chunk, out) in self.items.chunks(w).zip(self.results.chunks_mut(w)) {
                verify_chunk::<B, P>(chunk, self.ctx, out);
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
                    xof.squeeze_short(&mut out);

                    for lane in 0..w {
                        let expected: B64 = H::default().absorb(&inputs[lane][..len]).squeeze_new();
                        assert_eq!(out[lane], expected, "len={len} lane={lane}");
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
