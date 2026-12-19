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

    /// Verify a batch of `(verifying_key, message, signature)` tuples with empty context.
    ///
    /// For SHAKE parameter sets, this packs FORS leaves, FORS/XMSS Merkle climbs, WOTS+ chains,
    /// and `T_len` compressions across signatures into parallel Keccak lanes.
    ///
    /// # Errors
    /// Returns an error if any signature in the batch is invalid.
    #[cfg(feature = "alloc")]
    pub fn verify_batch(items: &[(&Self, &[u8], &Signature<P>)]) -> Result<(), Error> {
        let with_ctx: alloc::vec::Vec<_> = items
            .iter()
            .map(|&(vk, msg, sig)| (vk, msg, &[][..], sig))
            .collect();
        Self::verify_batch_with_context(&with_ctx)
    }

    /// Verify a batch of `(verifying_key, message, context, signature)` tuples.
    ///
    /// Context strings must each be 255 bytes or less.
    ///
    /// # Errors
    /// Returns an error if any context is too long or any signature in the batch is invalid.
    #[cfg(feature = "alloc")]
    #[allow(
        clippy::too_many_lines,
        clippy::type_complexity,
        clippy::missing_panics_doc
    )]
    pub fn verify_batch_with_context(
        items: &[(&Self, &[u8], &[u8], &Signature<P>)],
    ) -> Result<(), Error> {
        use crate::address::{ForsRoots, WotsHash, WotsPk};
        use crate::util::base_2b;
        use alloc::vec::Vec;

        let b = items.len();
        if b == 0 {
            return Ok(());
        }
        if b == 1 {
            let (vk, msg, ctx, sig) = items[0];
            return vk.try_verify_with_context(msg, ctx, sig);
        }

        // 1. Validate contexts and compute per-signature digests.
        let mut mds = Vec::with_capacity(b);
        let mut idx_trees = Vec::with_capacity(b);
        let mut idx_leafs = Vec::with_capacity(b);
        for &(vk, msg, ctx, sig) in items {
            let Ok(ctx_len) = u8::try_from(ctx.len()) else {
            return Err(Error::new());
        };
            let ctx_len_bytes = ctx_len.to_be_bytes();
            let ctx_msg: [&[&[u8]]; 2] = [&[&[0], &ctx_len_bytes, ctx], &[msg]];
            let digest = P::h_msg(&sig.randomizer, &vk.pk_seed, &vk.pk_root, &ctx_msg);
            let (md, idx_tree, idx_leaf) = split_digest::<P>(&digest);
            mds.push(md.clone());
            idx_trees.push(idx_tree);
            idx_leafs.push(idx_leaf);
        }

        let pk_seeds_sig: Vec<&PkSeed<P::N>> = items.iter().map(|&(vk, ..)| &vk.pk_seed).collect();

        // 2. FORS verification across all B signatures.
        let k = P::K::USIZE;
        let a_u32 = P::A::U32;
        let total_fors = b * k;

        let mut fors_indices = Vec::with_capacity(b);
        let mut fors_pk_seeds = Vec::with_capacity(total_fors);
        let mut fors_adrs = Vec::with_capacity(total_fors);
        let mut fors_vals = Vec::with_capacity(total_fors);

        for (s, &(vk, _, _, sig)) in items.iter().enumerate() {
            let indices = base_2b::<P::K, P::A>(&mds[s]);
            let base_adrs = ForsTree::new(idx_trees[s], idx_leafs[s]);
            for (tree, &idx_val) in indices.iter().enumerate() {
                let leaf =
                    (u32::try_from(tree).expect("tree fits in u32") << a_u32) + u32::from(idx_val);
                let mut adrs = base_adrs.clone();
                adrs.tree_height.set(0);
                adrs.tree_index.set(leaf);
                fors_pk_seeds.push(&vk.pk_seed);
                fors_adrs.push(adrs);
                fors_vals.push(sig.fors_sig.0[tree].sk.clone());
            }
            fors_indices.push(indices);
        }
        P::batch_f(&fors_pk_seeds, &fors_adrs, &mut fors_vals);

        let mut fors_pairs = Vec::with_capacity(2 * total_fors);
        for j in 0..a_u32 {
            fors_pairs.clear();
            let mut pos = 0;
            for (s, &(_, _, _, sig)) in items.iter().enumerate() {
                let indices = &fors_indices[s];
                for (tree, &idx_val) in indices.iter().enumerate() {
                    let auth = &sig.fors_sig.0[tree].auth[j as usize];
                    if (idx_val >> j) & 1 == 0 {
                        fors_pairs.push(fors_vals[pos].clone());
                        fors_pairs.push(auth.clone());
                    } else {
                        fors_pairs.push(auth.clone());
                        fors_pairs.push(fors_vals[pos].clone());
                    }
                    let leaf = (u32::try_from(tree).expect("tree fits in u32") << a_u32)
                        + u32::from(idx_val);
                    fors_adrs[pos].tree_height.set(j + 1);
                    fors_adrs[pos].tree_index.set(leaf >> (j + 1));
                    pos += 1;
                }
            }
            P::batch_h(&fors_pk_seeds, &fors_adrs, &fors_pairs, &mut fors_vals);
        }

        let mut fors_root_adrs: Vec<ForsRoots> = Vec::with_capacity(b);
        let mut fors_root_inputs: Vec<Array<Array<u8, P::N>, P::K>> = Vec::with_capacity(b);
        for s in 0..b {
            let base = ForsTree::new(idx_trees[s], idx_leafs[s]);
            fors_root_adrs.push(base.fors_roots());
            let slice = &fors_vals[s * k..(s + 1) * k];
            fors_root_inputs.push(Array::from_fn(|i| slice[i].clone()));
        }
        let mut nodes: Vec<Array<u8, P::N>> = alloc::vec![Array::default(); b];
        P::batch_t(
            &pk_seeds_sig,
            &fors_root_adrs,
            &fors_root_inputs,
            &mut nodes,
        );

        // 3. Hypertree verification across layers d = 0..D.
        let wots_len = P::WotsSigLen::USIZE;
        let total_chains = b * wots_len;
        let mut chain_pk_seeds = Vec::with_capacity(total_chains);
        let mut chain_adrs = Vec::with_capacity(total_chains);
        let mut chain_vals = Vec::with_capacity(total_chains);
        let mut chain_starts = Vec::with_capacity(total_chains);
        let mut chain_steps = Vec::with_capacity(total_chains);
        let mut wots_pk_adrs: Vec<WotsPk> = Vec::with_capacity(b);
        let mut wots_pk_inputs: Vec<Array<Array<u8, P::N>, P::WotsSigLen>> = Vec::with_capacity(b);
        let mut xmss_tree_adrs = Vec::with_capacity(b);
        let mut xmss_pairs: Vec<Array<u8, P::N>> = Vec::with_capacity(2 * b);
        let mut xmss_idxs: Vec<u32> = Vec::with_capacity(b);

        for d in 0..P::D::U32 {
            chain_pk_seeds.clear();
            chain_adrs.clear();
            chain_vals.clear();
            chain_starts.clear();
            chain_steps.clear();
            wots_pk_adrs.clear();
            xmss_tree_adrs.clear();

            for (s, &(vk, _, _, sig)) in items.iter().enumerate() {
                let mut adrs = WotsHash::default();
                adrs.layer_adrs.set(d);
                adrs.tree_adrs_low.set(idx_trees[s]);
                adrs.key_pair_adrs.set(idx_leafs[s]);
                wots_pk_adrs.push(adrs.pk_adrs());
                xmss_tree_adrs.push(adrs.tree_adrs());

                let msg_chunks = base_2b::<P::WotsMsgLen, U<4>>(nodes[s].as_slice());
                let csum = msg_chunks.iter().map(|&x| 15u16 - x).sum::<u16>() << 4;
                let csum_bytes = csum.to_be_bytes();
                let csum_chunks = base_2b::<U<3>, U<4>>(&csum_bytes);

                let wots_sig = &sig.ht_sig.0[d as usize].sig.0;
                for (c, &digit) in msg_chunks.iter().chain(csum_chunks.iter()).enumerate() {
                    let mut cadrs = adrs.clone();
                    cadrs
                        .chain_adrs
                        .set(u32::try_from(c).expect("chain index fits in u32"));
                    let st = u32::from(digit);
                    chain_pk_seeds.push(&vk.pk_seed);
                    chain_adrs.push(cadrs);
                    chain_vals.push(wots_sig[c].clone());
                    chain_starts.push(st);
                    chain_steps.push(15 - st);
                }
            }

            P::batch_f_chains(
                &chain_pk_seeds,
                &chain_adrs,
                &mut chain_vals,
                &chain_starts,
                &chain_steps,
            );

            wots_pk_inputs.clear();
            for s in 0..b {
                let slice = &chain_vals[s * wots_len..(s + 1) * wots_len];
                wots_pk_inputs.push(Array::from_fn(|i| slice[i].clone()));
            }
            P::batch_t(&pk_seeds_sig, &wots_pk_adrs, &wots_pk_inputs, &mut nodes);

            xmss_idxs.clear();
            xmss_idxs.extend_from_slice(&idx_leafs);
            for j in 0..P::HPrime::U32 {
                xmss_pairs.clear();
                for (s, &(_, _, _, sig)) in items.iter().enumerate() {
                    let (next_idx, rem) = (xmss_idxs[s] >> 1, xmss_idxs[s] & 1);
                    xmss_idxs[s] = next_idx;
                    xmss_tree_adrs[s].tree_height.set(j + 1);
                    xmss_tree_adrs[s].tree_index.set(next_idx);
                    let auth = &sig.ht_sig.0[d as usize].auth[j as usize];
                    if rem == 0 {
                        xmss_pairs.push(nodes[s].clone());
                        xmss_pairs.push(auth.clone());
                    } else {
                        xmss_pairs.push(auth.clone());
                        xmss_pairs.push(nodes[s].clone());
                    }
                }
                P::batch_h(&pk_seeds_sig, &xmss_tree_adrs, &xmss_pairs, &mut nodes);
            }

            if d + 1 < P::D::U32 {
                for s in 0..b {
                    idx_leafs[s] = (idx_trees[s] & ((1 << P::HPrime::U32) - 1))
                        .try_into()
                        .expect("H' is less than 32");
                    idx_trees[s] >>= P::HPrime::U64;
                }
            }
        }

        // 4. Compare recovered roots against expected PK.root for every item.
        if nodes
            .iter()
            .zip(items)
            .all(|(root, &(vk, ..))| root == &vk.pk_root)
        {
            Ok(())
        } else {
            Err(Error::new())
        }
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
