use crate::ParameterSet;
use crate::Sha2L1;
use crate::Sha2L35;
use crate::Shake;
use crate::address::ForsTree;
use crate::signature_encoding::Signature;
use crate::util::split_digest;
use ::signature::{Error, MultipartVerifier, Verifier};
use hybrid_array::{Array, ArraySize};
use rand_core::CryptoRng;
use typenum::{U, U16, U24, U32, Unsigned};

#[cfg(feature = "pkcs8")]
use pkcs8::{der, spki};

#[cfg(all(feature = "pkcs8", feature = "alloc"))]
use pkcs8::EncodePublicKey;

/// A trait specifying the length of a serialized verifying key for a given parameter set
pub trait VerifyingKeyLen {
    /// The length of the serialized verifying key in bytes
    type VkLen: ArraySize;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PkSeed<N: ArraySize>(pub(crate) Array<u8, N>);
impl<N: ArraySize> AsRef<[u8]> for PkSeed<N> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}
impl<N: ArraySize> From<&[u8]> for PkSeed<N> {
    fn from(slice: &[u8]) -> Self {
        #[allow(deprecated)]
        Self(Array::clone_from_slice(slice))
    }
}
impl<N: ArraySize> PkSeed<N> {
    pub(crate) fn new<R: CryptoRng + ?Sized>(rng: &mut R) -> Self {
        let mut bytes = Array::<u8, N>::default();
        rng.fill_bytes(bytes.as_mut_slice());
        Self(bytes)
    }
}

/// A `VerifyingKey` is an SLH-DSA public key, allowing
/// verification of signatures created with the corresponding
/// `SigningKey`
#[derive(Debug)]
pub struct VerifyingKey<P: ParameterSet> {
    pub(crate) pk_seed: PkSeed<P::N>,
    pub(crate) pk_root: Array<u8, P::N>,
}

impl<P: ParameterSet> PartialEq for VerifyingKey<P> {
    fn eq(&self, other: &Self) -> bool {
        self.pk_seed == other.pk_seed && self.pk_root == other.pk_root
    }
}

impl<P: ParameterSet> Eq for VerifyingKey<P> {}

impl<P: ParameterSet + VerifyingKeyLen> VerifyingKey<P> {
    #[doc(hidden)]
    /// Verify a raw message (without context).
    /// Implements [slh_verify_internal] as defined in FIPS-205.
    /// Published for KAT validation purposes but not intended for general use.
    pub fn slh_verify_internal(
        &self,
        msg: &[&[u8]],
        signature: &Signature<P>,
    ) -> Result<(), Error> {
        self.raw_slh_verify_internal(&[msg], signature)
    }

    fn raw_slh_verify_internal(
        &self,
        msg: &[&[&[u8]]],
        signature: &Signature<P>,
    ) -> Result<(), Error> {
        let pk_seed = &self.pk_seed;
        let ht = P::new_from_pk_seed(pk_seed);
        let randomizer = &signature.randomizer;
        let fors_sig = &signature.fors_sig;
        let ht_sig = &signature.ht_sig;

        let digest = P::h_msg(randomizer, pk_seed, &self.pk_root, msg);
        let (md, idx_tree, idx_leaf) = split_digest::<P>(&digest);

        let adrs = ForsTree::new(idx_tree, idx_leaf);
        let fors_pk = ht.fors_pk_from_sig(fors_sig, md, &adrs);
        ht.ht_verify(&fors_pk, ht_sig, idx_tree, idx_leaf, &self.pk_root)
            .then_some(())
            .ok_or(Error::new())
    }

    /// Implements [slh-verify] as defined in FIPS-205, using a context string.
    /// Context strings must be 255 bytes or less.
    /// # Errors
    /// Returns an error if the context is too long or if the signature is invalid
    pub fn try_verify_with_context(
        &self,
        msg: &[u8],
        ctx: &[u8],
        signature: &Signature<P>,
    ) -> Result<(), Error> {
        self.raw_try_verify_with_context(&[msg], ctx, signature)
    }

    fn raw_try_verify_with_context(
        &self,
        msg: &[&[u8]],
        ctx: &[u8],
        signature: &Signature<P>,
    ) -> Result<(), Error> {
        let Ok(ctx_len) = u8::try_from(ctx.len()) else {
            return Err(Error::new());
        };
        let ctx_len_bytes = ctx_len.to_be_bytes();

        let ctx_msg = [&[&[0], &ctx_len_bytes, ctx], msg];
        self.raw_slh_verify_internal(&ctx_msg, signature) // TODO - context processing
    }

    /// Serialize the verifying key to a new stack-allocated array
    ///
    /// This clones the underlying fields
    pub fn to_bytes(&self) -> Array<u8, P::VkLen> {
        let mut bytes = Array::<u8, P::VkLen>::default();
        debug_assert_eq!(P::N::USIZE * 2, P::VkLen::USIZE);
        bytes[..P::N::USIZE].copy_from_slice(&self.pk_seed.0);
        bytes[P::N::USIZE..].copy_from_slice(&self.pk_root);
        bytes
    }

    /// Serialize the verifying key to a new heap-allocated vector
    #[cfg(feature = "alloc")]
    pub fn to_vec(&self) -> alloc::vec::Vec<u8> {
        self.to_bytes().to_vec()
    }

    /// Verify a batch of `(verifying_key, message, signature)` tuples with empty context,
    /// writing each item's validity into `ok`. No heap allocation is performed.
    ///
    /// # Panics
    /// Panics if `ok.len() != items.len()`.
    pub fn verify_batch_each(items: &[(&Self, &[u8], &Signature<P>)], ok: &mut [bool]) {
        assert_eq!(items.len(), ok.len(), "ok length must match items length");
        if items.is_empty() {
            return;
        }
        if !P::supports_shake_batch_verify() || items.len() == 1 {
            for i in 0..items.len() {
                let (vk, msg, sig) = items[i];
                ok[i] = vk.try_verify_with_context(msg, &[], sig).is_ok();
            }
            return;
        }
        let mut start = 0;
        while start < items.len() {
            let count = (items.len() - start).min(16);
            // Pad the final group with its last item. Only the active prefix is verified.
            let buf: [crate::batch_verify::BatchVerifyItem<'_, P>; 16] =
                core::array::from_fn(|i| {
                    let (vk, msg, sig) = items[start + i.min(count - 1)];
                    (vk, msg, &[][..], sig)
                });
            let end = start + count;
            crate::batch_verify::verify_shake_batch_each(&buf[..count], &mut ok[start..end]);
            start = end;
        }
    }

    /// Verify a batch of `(verifying_key, message, context, signature)` tuples, writing each
    /// item's validity into `ok`. Context strings longer than 255 bytes mark that item `false`.
    /// No heap allocation is performed.
    ///
    /// # Panics
    /// Panics if `ok.len() != items.len()`.
    #[allow(clippy::type_complexity)]
    pub fn verify_batch_each_with_context(
        items: &[(&Self, &[u8], &[u8], &Signature<P>)],
        ok: &mut [bool],
    ) {
        assert_eq!(items.len(), ok.len(), "ok length must match items length");
        if items.is_empty() {
            return;
        }
        if !P::supports_shake_batch_verify() || items.len() == 1 {
            for i in 0..items.len() {
                let (vk, msg, ctx, sig) = items[i];
                ok[i] = vk.try_verify_with_context(msg, ctx, sig).is_ok();
            }
            return;
        }
        crate::batch_verify::verify_shake_batch_each(items, ok);
    }

    /// Verify a batch of `(verifying_key, message, signature)` tuples with empty context.
    ///
    /// # Errors
    /// Returns an error if any signature in the batch is invalid.
    pub fn verify_batch(items: &[(&Self, &[u8], &Signature<P>)]) -> Result<(), Error> {
        let mut ok = [false; 16];
        for chunk in items.chunks(16) {
            Self::verify_batch_each(chunk, &mut ok[..chunk.len()]);
            if !ok[..chunk.len()].iter().all(|&b| b) {
                return Err(Error::new());
            }
        }
        Ok(())
    }

    /// Verify a batch of `(verifying_key, message, context, signature)` tuples.
    ///
    /// Context strings must each be 255 bytes or less.
    ///
    /// # Errors
    /// Returns an error if any context is too long or any signature in the batch is invalid.
    #[allow(clippy::type_complexity)]
    pub fn verify_batch_with_context(
        items: &[(&Self, &[u8], &[u8], &Signature<P>)],
    ) -> Result<(), Error> {
        let mut ok = [false; 16];
        for chunk in items.chunks(16) {
            Self::verify_batch_each_with_context(chunk, &mut ok[..chunk.len()]);
            if !ok[..chunk.len()].iter().all(|&b| b) {
                return Err(Error::new());
            }
        }
        Ok(())
    }
}

impl<P: ParameterSet> core::hash::Hash for VerifyingKey<P> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.to_bytes().hash(state);
    }
}

impl<P: ParameterSet> Clone for VerifyingKey<P> {
    fn clone(&self) -> Self {
        VerifyingKey {
            pk_seed: self.pk_seed.clone(),
            pk_root: self.pk_root.clone(),
        }
    }
}

impl<P: ParameterSet> From<&VerifyingKey<P>> for Array<u8, P::VkLen> {
    fn from(vk: &VerifyingKey<P>) -> Array<u8, P::VkLen> {
        vk.to_bytes()
    }
}

impl<P: ParameterSet> From<Array<u8, P::VkLen>> for VerifyingKey<P> {
    #[allow(deprecated)] // clone_from_slice
    fn from(bytes: Array<u8, P::VkLen>) -> VerifyingKey<P> {
        debug_assert_eq!(P::VkLen::USIZE, 2 * P::N::USIZE);
        let pk_seed = PkSeed(Array::clone_from_slice(&bytes[..P::N::USIZE]));
        let pk_root = Array::clone_from_slice(&bytes[P::N::USIZE..]);
        VerifyingKey { pk_seed, pk_root }
    }
}

impl<P: ParameterSet> TryFrom<&[u8]> for VerifyingKey<P> {
    type Error = Error;

    #[allow(deprecated)] // clone_from_slice
    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        if bytes.len() != P::N::USIZE * 2 {
            return Err(Error::new());
        }
        let pk_seed = PkSeed(Array::clone_from_slice(&bytes[..P::N::USIZE]));
        let pk_root = Array::clone_from_slice(&bytes[P::N::USIZE..]);
        Ok(VerifyingKey { pk_seed, pk_root })
    }
}

impl<P: ParameterSet> Verifier<Signature<P>> for VerifyingKey<P> {
    fn verify(&self, msg: &[u8], signature: &Signature<P>) -> Result<(), Error> {
        self.multipart_verify(&[msg], signature)
    }
}

impl<P: ParameterSet> MultipartVerifier<Signature<P>> for VerifyingKey<P> {
    fn multipart_verify(&self, msg: &[&[u8]], signature: &Signature<P>) -> Result<(), Error> {
        self.raw_try_verify_with_context(msg, &[], signature) // TODO - context processing
    }
}

#[cfg(all(feature = "pkcs8", feature = "alloc"))]
impl<P: ParameterSet> EncodePublicKey for VerifyingKey<P> {
    fn to_public_key_der(&self) -> pkcs8::spki::Result<der::Document> {
        let algorithm_identifier = pkcs8::AlgorithmIdentifierRef {
            oid: P::ALGORITHM_OID,
            parameters: None,
        };

        let public_key = self.to_bytes();
        let subject_public_key = der::asn1::BitStringRef::new(0, &public_key)?;

        pkcs8::SubjectPublicKeyInfo {
            algorithm: algorithm_identifier,
            subject_public_key,
        }
        .try_into()
    }
}

#[cfg(feature = "pkcs8")]
impl<P: ParameterSet> TryFrom<pkcs8::SubjectPublicKeyInfoRef<'_>> for VerifyingKey<P> {
    type Error = spki::Error;

    fn try_from(spki: pkcs8::SubjectPublicKeyInfoRef<'_>) -> spki::Result<Self> {
        spki.algorithm.assert_algorithm_oid(P::ALGORITHM_OID)?;

        if spki.algorithm.parameters.is_some() {
            return Err(spki::Error::KeyMalformed);
        }

        Self::try_from(
            spki.subject_public_key
                .as_bytes()
                .ok_or_else(|| der::Tag::BitString.value_error().to_error())?,
        )
        .map_err(|_| spki::Error::KeyMalformed)
    }
}

impl<M> VerifyingKeyLen for Sha2L1<U16, M> {
    type VkLen = U<32>;
}

impl<M> VerifyingKeyLen for Sha2L35<U24, M> {
    type VkLen = U<48>;
}
impl<M> VerifyingKeyLen for Sha2L35<U32, M> {
    type VkLen = U<64>;
}

impl<M> VerifyingKeyLen for Shake<U16, M> {
    type VkLen = U<32>;
}
impl<M> VerifyingKeyLen for Shake<U24, M> {
    type VkLen = U<48>;
}
impl<M> VerifyingKeyLen for Shake<U32, M> {
    type VkLen = U<64>;
}

#[cfg(test)]
mod tests {
    use crate::*;
    use hybrid_array::Array;

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_each_per_item_and_oversized_ctx() {
        fn check_each<P: ParameterSet + VerifyingKeyLen>() {
            let mut rng = rand::rng();
            let n = 18;
            let sks: alloc::vec::Vec<_> = (0..n).map(|_| SigningKey::<P>::new(&mut rng)).collect();
            let vks: alloc::vec::Vec<_> = sks.iter().map(SigningKey::verifying_key).collect();
            let msgs: alloc::vec::Vec<_> = (0..n).map(|i| [u8::try_from(i).unwrap(); 19]).collect();
            let sigs: alloc::vec::Vec<_> = sks
                .iter()
                .zip(&msgs)
                .map(|(sk, m)| sk.try_sign_with_context(m, b"ctx", None).unwrap())
                .collect();

            let over_ctx = [0u8; 256];
            let mut items: alloc::vec::Vec<crate::batch_verify::BatchVerifyItem<'_, P>> = (0..n)
                .map(|i| (&vks[i], msgs[i].as_slice(), &b"ctx"[..], &sigs[i]))
                .collect();
            items[1].0 = &vks[0]; // wrong vk
            items[3].1 = &msgs[0]; // wrong msg
            items[5].2 = &over_ctx; // oversized ctx -> only item 5 false
            items[7].2 = b"bad"; // wrong ctx
            items[16].3 = &sigs[0]; // wrong sig in second group of 16

            let mut ok = alloc::vec![false; n];
            VerifyingKey::<P>::verify_batch_each_with_context(&items, &mut ok);
            for (i, &(vk, msg, ctx, sig)) in items.iter().enumerate() {
                let expected = vk.try_verify_with_context(msg, ctx, sig).is_ok();
                assert_eq!(ok[i], expected, "mismatch at i={i}");
            }
            assert!(!ok[1] && !ok[3] && !ok[5] && !ok[7] && !ok[16]);
            assert!(ok[0] && ok[2] && ok[4] && ok[6] && ok[8] && ok[17]);
        }
        check_each::<Shake128s>();
        check_each::<Shake128f>();
        check_each::<Sha2_128f>();
    }
    use signature::*;

    #[test]
    fn test_vk_serialize_deserialize() {
        let mut rng = rand::rng();
        let sk = SigningKey::<Shake128f>::new(&mut rng);
        let vk = sk.verifying_key();
        let vk_bytes: Array<u8, _> = (&vk).into();
        let vk2 = VerifyingKey::<Shake128f>::try_from(vk_bytes.as_slice()).unwrap();
        assert_eq!(vk, vk2);
    }

    #[cfg(feature = "alloc")]
    fn test_verify_batch_param<P: ParameterSet>() {
        use alloc::vec::Vec;

        let mut rng = rand::rng();
        let keys: Vec<_> = (0..4).map(|_| SigningKey::<P>::new(&mut rng)).collect();
        let vks: Vec<_> = keys.iter().map(Keypair::verifying_key).collect();
        let msgs: [&[u8]; 4] = [b"msg 0", b"msg 1", b"msg 2", b"msg 3"];
        let sigs: Vec<_> = keys
            .iter()
            .zip(msgs)
            .map(|(sk, m)| sk.try_sign(m).unwrap())
            .collect();

        // Empty and single-item batches
        assert!(VerifyingKey::<P>::verify_batch(&[]).is_ok());
        assert!(VerifyingKey::<P>::verify_batch(&[(&vks[0], msgs[0], &sigs[0])]).is_ok());

        // Valid mixed-key batch
        let batch: Vec<_> = (0..4).map(|i| (&vks[i], msgs[i], &sigs[i])).collect();
        assert!(VerifyingKey::<P>::verify_batch(&batch).is_ok());

        // Exercise full groups and both one- and two-item tails with empty contexts.
        let mut repeated: Vec<_> = batch.iter().copied().cycle().take(34).collect();
        for i in [0, 15, 16, 31, 32] {
            repeated[i].1 = b"other";
        }
        for n in [0, 1, 15, 16, 17, 32, 33, 34] {
            let mut ok = [false; 34];
            VerifyingKey::<P>::verify_batch_each(&repeated[..n], &mut ok[..n]);
            for (i, &(vk, msg, sig)) in repeated[..n].iter().enumerate() {
                assert_eq!(ok[i], vk.verify(msg, sig).is_ok(), "n={n}, i={i}");
            }
        }

        // Wrong message in one slot must fail
        let mut bad_msg = batch.clone();
        bad_msg[2].1 = b"tampered";
        assert!(VerifyingKey::<P>::verify_batch(&bad_msg).is_err());

        // Wrong verifying key in one slot must fail
        let mut bad_vk = batch.clone();
        bad_vk[1].0 = &vks[0];
        assert!(VerifyingKey::<P>::verify_batch(&bad_vk).is_err());

        // Swapped signature in one slot must fail
        let mut bad_sig = batch;
        bad_sig[3].2 = &sigs[0];
        assert!(VerifyingKey::<P>::verify_batch(&bad_sig).is_err());
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_shake128f() {
        test_verify_batch_param::<Shake128f>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_shake128s() {
        test_verify_batch_param::<Shake128s>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_shake192f() {
        test_verify_batch_param::<Shake192f>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_shake256f() {
        test_verify_batch_param::<Shake256f>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_sha2_128f() {
        test_verify_batch_param::<Sha2_128f>();
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_verify_batch_with_context() {
        let mut rng = rand::rng();
        let sk1 = SigningKey::<Shake128f>::new(&mut rng);
        let sk2 = SigningKey::<Shake128f>::new(&mut rng);
        let vk1 = sk1.verifying_key();
        let vk2 = sk2.verifying_key();
        let sig1 = sk1.try_sign_with_context(b"a", b"ctx1", None).unwrap();
        let sig2 = sk2.try_sign_with_context(b"b", b"ctx2", None).unwrap();

        assert!(
            VerifyingKey::<Shake128f>::verify_batch_with_context(&[
                (&vk1, b"a", b"ctx1", &sig1),
                (&vk2, b"b", b"ctx2", &sig2),
            ])
            .is_ok()
        );
        assert!(
            VerifyingKey::<Shake128f>::verify_batch_with_context(&[
                (&vk1, b"a", b"ctx1", &sig1),
                (&vk2, b"b", b"wrong", &sig2),
            ])
            .is_err()
        );
        let too_long = [0u8; 256];
        assert!(
            VerifyingKey::<Shake128f>::verify_batch_with_context(&[
                (&vk1, b"a", &too_long, &sig1),
                (&vk2, b"b", b"ctx2", &sig2),
            ])
            .is_err()
        );
    }
}
