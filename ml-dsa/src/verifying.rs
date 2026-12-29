//! ML-DSA signature verification.

mod batch;

use crate::{
    B32, B64, EncodedSignature, EncodedVerifyingKey, MlDsaParams, MuBuilder, Signature,
    algebra::{BaseField, NttMatrix, NttPolynomial, NttVector, Polynomial, Vector, shift_left_13},
    crypto::H,
    encode::decode_t1_poly,
    ntt::{Ntt, dot_minus_ntt_inverse},
    param::{EncodedW1, ParameterSet, VerifyingKeySize},
    sampling::{
        expand_a_and_hash_tr, expand_a_and_hash_tr_into, sample_in_ball, sample_in_ball_into_zeroed,
    },
};
use common::{Key, KeyExport, KeyInit, KeySizeUser};
use hybrid_array::{Array, typenum::Unsigned};
use module_lattice::{MaybeBox, ntt::NttField};
use shake::Shake256;
use signature::{DigestVerifier, Error, MultipartVerifier};

/// An ML-DSA verification key.
#[derive(Clone, Debug, PartialEq)]
pub struct VerifyingKey<P: ParameterSet> {
    /// Public seed used to deterministically re-expand `A_hat`.
    rho: B32,

    /// High bits of the public key polynomial `t`.
    t1: MaybeBox<Vector<P::K>>,

    /// Precomputed expanded values.
    precomputed_values: MaybeBox<PrecomputedValues<P>>,
}

/// Cached values derived from `rho` and `t1` at key construction time to avoid re-expanding them
/// when verifying signatures.
#[derive(Clone, Debug, PartialEq)]
struct PrecomputedValues<P: ParameterSet> {
    /// Expanded public matrix in NTT domain.
    A_hat: NttMatrix<P::K, P::L>,

    /// `2ᵈ ⋅ t1` which can be reused in signature verification.
    t1_2d_hat: NttVector<P::K>,

    /// Hash of the encoded public key, used to bind messages to the key this was precomputed from.
    tr: B64,
}

impl<P: MlDsaParams> PrecomputedValues<P> {
    fn new(t1: &Vector<P::K>, tr: B64, A_hat: NttMatrix<P::K, P::L>) -> Self {
        let mut t1_2d_hat = NttVector::default();
        for (t1, t1_2d_hat) in t1.0.iter().zip(t1_2d_hat.0.iter_mut()) {
            let mut t1_2d = t1.clone();
            shift_left_13(&mut t1_2d);
            BaseField::forward_into(&t1_2d, t1_2d_hat);
        }

        Self {
            A_hat,
            t1_2d_hat,
            tr,
        }
    }
}

impl<P: MlDsaParams> VerifyingKey<P> {
    pub(crate) fn new(rho: B32, t1: Vector<P::K>, A_hat: NttMatrix<P::K, P::L>, tr: B64) -> Self {
        let precomputed_values = PrecomputedValues::new(&t1, tr, A_hat);

        Self {
            rho,
            t1: MaybeBox::new(t1),
            precomputed_values: MaybeBox::new(precomputed_values),
        }
    }

    /// Returns `tr`, the hash of the encoded key.
    pub(crate) fn hash_encoding(rho: &B32, t1: &Vector<P::K>) -> B64 {
        let enc = Self::encode_internal(rho, t1);
        H::default().absorb(&enc).squeeze_new()
    }

    /// Computes µ according to FIPS 204 for use in `ML-DSA.Sign` and `ML-DSA.Verify`.
    ///
    /// # Errors
    /// Returns [`Error`] if the context string is more than 255 bytes long or the given `Mp`
    /// returns one. An oversized context is rejected before `Mp` is called.
    pub fn compute_mu<F: FnOnce(&mut Shake256) -> Result<(), Error>>(
        &self,
        Mp: F,
        ctx: &[u8],
    ) -> Result<B64, Error> {
        if ctx.len() > 255 {
            return Err(Error::new());
        }

        let mut mu = MuBuilder::new(&self.precomputed_values.tr, ctx);
        Mp(mu.as_mut())?;
        Ok(mu.finish())
    }

    /// Implementation of Algorithm 8: `ML-DSA.Verify_internal` algorithm from FIPS 204.
    ///
    /// It does not include the domain separator that distinguishes between the normal and
    /// pre-hashed cases, and it does not separate the context string from the rest of the message.
    pub fn verify_internal(&self, M: &[u8], sigma: &Signature<P>) -> bool
    where
        P: MlDsaParams,
    {
        let mu = MuBuilder::internal(&self.precomputed_values.tr, &[M]);
        self.raw_verify_mu(&mu, sigma)
    }

    pub(crate) fn raw_verify_mu(&self, mu: &B64, sigma: &Signature<P>) -> bool
    where
        P: MlDsaParams,
    {
        // Reconstruct w
        let mut c = Polynomial::default();
        sample_in_ball_into_zeroed(&sigma.c_tilde, P::TAU, &mut c);
        let w1_poly_bytes =
            <<P::W1Bits as module_lattice::EncodingSize>::EncodedPolynomialSize as Unsigned>::USIZE;

        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        if crate::ntt::has_avx512() {
            #[target_feature(
                enable = "avx512f",
                enable = "avx512bw",
                enable = "avx512dq",
                enable = "avx512vl"
            )]
            fn verify_rows_cached_avx512<P: MlDsaParams>(
                a_hat: &NttMatrix<P::K, P::L>,
                t1_2d_hat: &NttVector<P::K>,
                z: &Vector<P::L>,
                c: &mut Polynomial,
                h: &crate::hint::Hint<P>,
                w1p_tilde: &mut [core::mem::MaybeUninit<u8>],
                w1_poly_bytes: usize,
            ) {
                let mut z_hat = core::mem::MaybeUninit::<NttVector<P::L>>::uninit();
                let mut c_hat = core::mem::MaybeUninit::<NttPolynomial>::uninit();
                #[allow(
                    unsafe_code,
                    reason = "initializing z_hat and c_hat via ntt_ptr without zeroing first"
                )]
                // SAFETY: `ntt_ptr` initializes all 256 `Elem`s of each `NttPolynomial`'s `.0`
                // field (`hybrid_array::Array<Elem, U256>`, which is `#[repr(transparent)]` over
                // `[Elem; 256]`). `NttVector` and `NttPolynomial` fields are addressed via
                // `addr_of_mut!` with no `repr(transparent)` assumption on `module_lattice` types.
                let (z_hat, c_hat) = unsafe {
                    let z_arr = core::ptr::addr_of_mut!((*z_hat.as_mut_ptr()).0);
                    let z_base = z_arr.cast::<NttPolynomial>();
                    for (idx, src) in z.0.iter().enumerate() {
                        let dst = core::ptr::addr_of_mut!((*z_base.add(idx)).0).cast();
                        crate::ntt::avx512_ntt::ntt_ptr::<false>(&src.0, dst);
                    }
                    let c_dst = core::ptr::addr_of_mut!((*c_hat.as_mut_ptr()).0).cast();
                    crate::ntt::avx512_ntt::ntt_ptr::<false>(&c.0, c_dst);
                    (z_hat.assume_init_ref(), c_hat.assume_init_ref())
                };
                for (i, w1_dst) in w1p_tilde.chunks_exact_mut(w1_poly_bytes).enumerate() {
                    crate::ntt::avx512_ntt::dot_minus_ntt_inverse_use_hint_encode_w1::<
                        P::L,
                        P::TwoGamma2,
                    >(
                        &a_hat.0[i].0,
                        &z_hat.0,
                        c_hat,
                        &t1_2d_hat.0[i],
                        &h.0[i],
                        w1_dst,
                    );
                }
            }
            let mut w1p_tilde = core::mem::MaybeUninit::<EncodedW1<P>>::uninit();
            #[allow(
                unsafe_code,
                reason = "initializing every byte of w1p_tilde via verify_rows_cached_avx512"
            )]
            // SAFETY: AVX-512F/BW/DQ/VL support was checked above; `MaybeUninit<u8>` has no
            // validity invariant for uninitialized memory, and `verify_rows_cached_avx512`
            // writes all `K * w1_poly_bytes == size_of::<EncodedW1<P>>()` bytes before
            // `assume_init_ref`.
            let w1p_tilde = unsafe {
                let slice = core::slice::from_raw_parts_mut(
                    w1p_tilde.as_mut_ptr().cast::<core::mem::MaybeUninit<u8>>(),
                    size_of::<EncodedW1<P>>(),
                );
                verify_rows_cached_avx512::<P>(
                    &self.precomputed_values.A_hat,
                    &self.precomputed_values.t1_2d_hat,
                    &sigma.z,
                    &mut c,
                    &sigma.h,
                    slice,
                    w1_poly_bytes,
                );
                w1p_tilde.assume_init_ref()
            };
            let mut cp_tilde = Array::<u8, P::Lambda>::default();
            {
                use shake::digest::{ExtendableOutput, Update, XofReader};
                let mut hasher = Shake256::default();
                hasher.update(mu);
                hasher.update(w1p_tilde);
                hasher.finalize_xof().read(&mut cp_tilde);
            }
            return sigma.c_tilde == cp_tilde;
        }
        let mut w1p_tilde = EncodedW1::<P>::default();
        {
            let z_hat = sigma.z.ntt();
            let c_hat = c.ntt();
            let mut w1p_i = Polynomial::default();
            for (i, w1_dst) in w1p_tilde.chunks_exact_mut(w1_poly_bytes).enumerate() {
                self.precomputed_values.A_hat.mul_sub_row_ntt_inverse(
                    i,
                    &z_hat,
                    &c_hat,
                    &self.precomputed_values.t1_2d_hat.0[i],
                    &mut w1p_i,
                );
                sigma.h.use_hint_and_encode_w1(i, &w1p_i, w1_dst);
            }
        }
        let mut cp_tilde = Array::<u8, P::Lambda>::default();
        {
            use shake::digest::{ExtendableOutput, Update, XofReader};
            let mut hasher = Shake256::default();
            hasher.update(mu);
            hasher.update(&w1p_tilde);
            hasher.finalize_xof().read(&mut cp_tilde);
        }

        sigma.c_tilde == cp_tilde
    }

    /// Implementation of Algorithm 3: `ML-DSA.Verify` from FIPS 204.
    pub fn verify_with_context(&self, M: &[u8], ctx: &[u8], sigma: &Signature<P>) -> bool {
        self.raw_verify_with_context(&[M], ctx, sigma)
    }

    /// One-shot cold verification from an encoded public key and encoded signature.
    ///
    /// Decodes the signature first (rejecting malformed signatures before expanding `A_hat`),
    /// co-schedules `tr = H(pk)` with `ExpandA`, and transforms `t1 * 2^d` one polynomial at
    /// a time on the stack without allocating `VerifyingKey` or `PrecomputedValues`.
    pub fn verify_encoded_with_context(
        enc_vk: &EncodedVerifyingKey<P>,
        M: &[u8],
        ctx: &[u8],
        enc_sig: &EncodedSignature<P>,
    ) -> bool {
        if ctx.len() > 255 {
            return false;
        }
        let Some(sigma) = Signature::<P>::decode(enc_sig) else {
            return false;
        };
        let (rho, t1_enc) = P::split_vk(enc_vk);
        let mut rows = Array::<NttVector<P::L>, P::K>::default();
        let tr = expand_a_and_hash_tr_into::<P::K, P::L>(rho, enc_vk, &mut rows);
        let rows = &rows;
        let mu = MuBuilder::new(&tr, ctx).message(&[M]);
        let c = sample_in_ball(&sigma.c_tilde, P::TAU);
        let mut w1p_tilde_buf = core::mem::MaybeUninit::<EncodedW1<P>>::uninit();
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        let w1p_tilde: &EncodedW1<P> = if crate::ntt::has_avx512() {
            #[target_feature(
                enable = "avx512f",
                enable = "avx512bw",
                enable = "avx512dq",
                enable = "avx512vl"
            )]
            fn verify_rows_cold_avx512<P: MlDsaParams>(
                rows: &Array<NttVector<P::L>, P::K>,
                t1_enc: &[u8],
                z: &Vector<P::L>,
                c: &Polynomial,
                h: &crate::hint::Hint<P>,
                w1p_tilde: &mut [core::mem::MaybeUninit<u8>],
            ) {
                let mut z_hat = core::mem::MaybeUninit::<NttVector<P::L>>::uninit();
                let mut c_hat = core::mem::MaybeUninit::<NttPolynomial>::uninit();
                #[allow(
                    unsafe_code,
                    reason = "initializing every polynomial via ntt_ptr before assume_init_ref"
                )]
                // SAFETY: `ntt_ptr` writes all 256 `Elem`s of each `NttPolynomial` in `z_hat` and `c_hat`.
                let (z_hat, c_hat) = unsafe {
                    let z_base = z_hat.as_mut_ptr().cast::<NttPolynomial>();
                    for (idx, src) in z.0.iter().enumerate() {
                        crate::ntt::avx512_ntt::ntt_ptr::<false>(&src.0, z_base.add(idx).cast());
                    }
                    crate::ntt::avx512_ntt::ntt_ptr::<false>(&c.0, c_hat.as_mut_ptr().cast());
                    (z_hat.assume_init_ref(), c_hat.assume_init_ref())
                };
                let mut t1_2d = core::mem::MaybeUninit::<Polynomial>::uninit();
                let mut t1_i_hat = core::mem::MaybeUninit::<NttPolynomial>::uninit();
                #[allow(
                    clippy::integer_division_remainder_used,
                    reason = "public parameter set size"
                )]
                let w1_poly_bytes = w1p_tilde.len() / <P::K as Unsigned>::USIZE;
                for (i, (t1_bytes, w1_dst)) in t1_enc
                    .as_chunks::<320>()
                    .0
                    .iter()
                    .zip(w1p_tilde.chunks_exact_mut(w1_poly_bytes))
                    .enumerate()
                {
                    #[allow(
                        unsafe_code,
                        reason = "decode_t1_poly_avx512 and ntt_ptr write all 256 Elems"
                    )]
                    // SAFETY: both buffers are 256-element Elem arrays initialized in full via raw
                    // pointers before reading.
                    let t1_hat_ref = unsafe {
                        crate::encode::decode_t1_poly_avx512::<13>(
                            t1_bytes,
                            t1_2d.as_mut_ptr().cast(),
                        );
                        crate::ntt::avx512_ntt::ntt_ptr::<false>(
                            &t1_2d.assume_init_ref().0,
                            t1_i_hat.as_mut_ptr().cast(),
                        );
                        t1_i_hat.assume_init_ref()
                    };
                    crate::ntt::avx512_ntt::dot_minus_ntt_inverse_use_hint_encode_w1::<
                        P::L,
                        P::TwoGamma2,
                    >(&rows[i].0, &z_hat.0, c_hat, t1_hat_ref, &h.0[i], w1_dst);
                }
            }
            #[allow(
                unsafe_code,
                reason = "initializing every byte of w1p_tilde_buf via verify_rows_cold_avx512"
            )]
            // SAFETY: AVX-512F/BW/DQ/VL support was checked above; `MaybeUninit<u8>` has no
            // validity invariant for uninitialized memory, and `verify_rows_cold_avx512` writes
            // all `K * w1_poly_bytes == size_of::<EncodedW1<P>>()` bytes before `assume_init_ref`.
            unsafe {
                let slice = core::slice::from_raw_parts_mut(
                    w1p_tilde_buf
                        .as_mut_ptr()
                        .cast::<core::mem::MaybeUninit<u8>>(),
                    size_of::<EncodedW1<P>>(),
                );
                verify_rows_cold_avx512::<P>(
                    rows,
                    t1_enc.as_slice(),
                    &sigma.z,
                    &c,
                    &sigma.h,
                    slice,
                );
                w1p_tilde_buf.assume_init_ref()
            }
        } else {
            let w1p_tilde = w1p_tilde_buf.write(EncodedW1::<P>::default());
            let z_hat = sigma.z.ntt();
            let c_hat = c.ntt();
            let mut t1_2d = Polynomial::default();
            let mut t1_i_hat = NttPolynomial::default();
            let mut w1p_i = Polynomial::default();
            #[allow(
                clippy::integer_division_remainder_used,
                reason = "public parameter set size"
            )]
            let w1_poly_bytes = w1p_tilde.len() / <P::K as Unsigned>::USIZE;
            for (i, (t1_bytes, w1_dst)) in t1_enc
                .as_chunks::<320>()
                .0
                .iter()
                .zip(w1p_tilde.chunks_exact_mut(w1_poly_bytes))
                .enumerate()
            {
                decode_t1_poly::<13>(t1_bytes, t1_2d.0.as_mut());
                BaseField::forward_into(&t1_2d, &mut t1_i_hat);
                dot_minus_ntt_inverse(&rows[i].0, &z_hat.0, Some((&c_hat, &t1_i_hat)), &mut w1p_i);
                sigma.h.use_hint_and_encode_w1(i, &w1p_i, w1_dst);
            }
            &*w1p_tilde
        };
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        let w1p_tilde: &EncodedW1<P> = {
            let w1p_tilde = w1p_tilde_buf.write(EncodedW1::<P>::default());
            let z_hat = sigma.z.ntt();
            let c_hat = c.ntt();
            let mut t1_2d = Polynomial::default();
            let mut t1_i_hat = NttPolynomial::default();
            let mut w1p_i = Polynomial::default();
            #[allow(
                clippy::integer_division_remainder_used,
                reason = "public parameter set size"
            )]
            let w1_poly_bytes = w1p_tilde.len() / <P::K as Unsigned>::USIZE;
            for (i, (t1_bytes, w1_dst)) in t1_enc
                .as_chunks::<320>()
                .0
                .iter()
                .zip(w1p_tilde.chunks_exact_mut(w1_poly_bytes))
                .enumerate()
            {
                decode_t1_poly::<13>(t1_bytes, t1_2d.0.as_mut());
                BaseField::forward_into(&t1_2d, &mut t1_i_hat);
                dot_minus_ntt_inverse(&rows[i].0, &z_hat.0, Some((&c_hat, &t1_i_hat)), &mut w1p_i);
                sigma.h.use_hint_and_encode_w1(i, &w1p_i, w1_dst);
            }
            &*w1p_tilde
        };
        let mut cp_tilde = Array::<u8, P::Lambda>::default();
        {
            use shake::digest::{ExtendableOutput, Update, XofReader};
            let mut hasher = Shake256::default();
            hasher.update(&mu);
            hasher.update(w1p_tilde);
            hasher.finalize_xof().read(&mut cp_tilde);
        }
        sigma.c_tilde == cp_tilde
    }

    /// Verify a batch of encoded `(VerifyingKey, message, Signature)` tuples under a shared `ctx`,
    /// writing each item's validity into `results`.
    ///
    /// # Panics
    /// Panics if `results.len() != items.len()`.
    pub fn verify_encoded_batch(
        items: &[(&EncodedVerifyingKey<P>, &[u8], &EncodedSignature<P>)],
        ctx: &[u8],
        results: &mut [bool],
    ) {
        batch::verify_encoded_batch::<P>(items, ctx, results);
    }

    /// Implementation of Algorithm 3: `ML-DSA.Verify` from FIPS 204 with a pre-computed μ.
    pub fn verify_mu(&self, mu: &B64, sigma: &Signature<P>) -> bool {
        self.raw_verify_mu(mu, sigma)
    }

    fn raw_verify_with_context(&self, M: &[&[u8]], ctx: &[u8], sigma: &Signature<P>) -> bool {
        if ctx.len() > 255 {
            return false;
        }

        let mu = MuBuilder::new(&self.precomputed_values.tr, ctx).message(M);
        self.verify_mu(&mu, sigma)
    }

    pub(crate) fn encode_internal(rho: &B32, t1: &Vector<P::K>) -> EncodedVerifyingKey<P> {
        let t1_enc = P::encode_t1(t1);
        P::concat_vk(rho.clone(), t1_enc)
    }

    /// Encode the key in a fixed-size byte array.
    ///
    /// Implementation of Algorithm 22: `pkEncode` from FIPS 204.
    #[must_use]
    pub fn encode(&self) -> EncodedVerifyingKey<P> {
        Self::encode_internal(&self.rho, &self.t1)
    }

    /// Decode the key from an appropriately sized byte array.
    ///
    /// Implementation of Algorithm 23: `pkDecode` from FIPS 204.
    pub fn decode(enc: &EncodedVerifyingKey<P>) -> Self {
        let (rho, t1_enc) = P::split_vk(enc);
        let t1 = P::decode_t1(t1_enc);
        let (A_hat, tr) = expand_a_and_hash_tr::<P::K, P::L>(rho, enc);
        Self::new(rho.clone(), t1, A_hat, tr)
    }
}

impl<P: MlDsaParams> KeySizeUser for VerifyingKey<P> {
    type KeySize = VerifyingKeySize<P>;
}

impl<P: MlDsaParams> KeyInit for VerifyingKey<P> {
    fn new(key: &Key<Self>) -> Self {
        Self::decode(key)
    }
}

impl<P: MlDsaParams> KeyExport for VerifyingKey<P> {
    fn to_bytes(&self) -> Key<Self> {
        self.encode()
    }
}

impl<P: MlDsaParams> core::hash::Hash for VerifyingKey<P> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.encode().hash(state);
    }
}

impl<P: MlDsaParams> signature::Verifier<Signature<P>> for VerifyingKey<P> {
    fn verify(&self, msg: &[u8], signature: &Signature<P>) -> Result<(), Error> {
        self.multipart_verify(&[msg], signature)
    }
}

impl<P: MlDsaParams> MultipartVerifier<Signature<P>> for VerifyingKey<P> {
    fn multipart_verify(&self, msg: &[&[u8]], signature: &Signature<P>) -> Result<(), Error> {
        self.raw_verify_with_context(msg, &[], signature)
            .then_some(())
            .ok_or(Error::new())
    }
}

impl<P: MlDsaParams> DigestVerifier<Shake256, Signature<P>> for VerifyingKey<P> {
    fn verify_digest<F: Fn(&mut Shake256) -> Result<(), Error>>(
        &self,
        f: F,
        signature: &Signature<P>,
    ) -> Result<(), Error> {
        let mut mu = MuBuilder::new(&self.precomputed_values.tr, &[]);
        f(mu.as_mut())?;
        let mu = mu.finish();

        self.raw_verify_mu(&mu, signature)
            .then_some(())
            .ok_or(Error::new())
    }
}
