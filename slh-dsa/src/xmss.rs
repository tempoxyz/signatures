use crate::{SkSeed, address, hashes::HInput, wots::KEYS, wots::WotsParams, wots::WotsSig};
use core::fmt::Debug;
use hybrid_array::{Array, ArraySize};
use typenum::Unsigned;

#[derive(Clone, Debug)]
pub(crate) struct XmssSig<P: XmssParams> {
    pub(crate) sig: WotsSig<P>,
    pub(crate) auth: Array<Array<u8, P::N>, P::HPrime>,
}

#[cfg(aeneas)]
impl<P: XmssParams> Default for XmssSig<P> {
    fn default() -> Self {
        Self {
            sig: WotsSig::default(),
            auth: Array::default(),
        }
    }
}

impl<P: XmssParams> PartialEq for XmssSig<P> {
    fn eq(&self, other: &Self) -> bool {
        self.sig == other.sig && self.auth == other.auth
    }
}

impl<P: XmssParams> Eq for XmssSig<P> {}

impl<P: XmssParams> XmssSig<P> {
    pub(crate) const SIZE: usize = WotsSig::<P>::SIZE + P::HPrime::USIZE * P::N::USIZE;

    pub(crate) fn write_to(&self, buf: &mut [u8]) {
        debug_assert!(buf.len() == Self::SIZE, "Xmss serialize length mismatch");

        let (wots, auth) = buf.split_at_mut(WotsSig::<P>::SIZE);
        self.sig.write_to(wots);
        auth.chunks_exact_mut(P::N::USIZE)
            .zip(self.auth.iter())
            .for_each(|(buf, auth)| buf.copy_from_slice(auth.as_slice()));
    }

    #[cfg(feature = "alloc")]
    #[cfg(test)]
    pub(crate) fn to_vec(&self) -> alloc::vec::Vec<u8> {
        let mut buf = alloc::vec![0u8; Self::SIZE];
        self.write_to(&mut buf);
        buf
    }
}

impl<P: XmssParams> TryFrom<&[u8]> for XmssSig<P> {
    // TODO: Real error
    type Error = ();

    fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
        if value.len() != Self::SIZE {
            return Err(());
        }
        let sig = WotsSig::<P>::try_from(&value[..WotsSig::<P>::SIZE])?;
        let mut auth = Array::<Array<u8, P::N>, P::HPrime>::default();
        for i in 0..P::HPrime::USIZE {
            auth[i].copy_from_slice(
                &value[WotsSig::<P>::SIZE + i * P::N::USIZE
                    ..WotsSig::<P>::SIZE + (i + 1) * P::N::USIZE],
            );
        }
        Ok(XmssSig { sig, auth })
    }
}

/// Height of the XMSS subtrees whose leaves and levels are each computed as one batch.
const BATCH_HEIGHT: u32 = KEYS.trailing_zeros();

pub(crate) trait XmssParams: WotsParams + Sized {
    type HPrime: ArraySize + Debug + Eq;

    /// `xmss_node` for `height <= BATCH_HEIGHT`: the WOTS+ keys and then each level of the
    /// subtree are computed as one batch.
    fn xmss_subtree(
        &self,
        sk_seed: &SkSeed<Self::N>,
        node: u32,
        height: u32,
        adrs: &address::WotsHash,
    ) -> Array<u8, Self::N> {
        debug_assert!(height <= BATCH_HEIGHT);
        let leaves = 1usize << height;
        let mut nodes: [Array<u8, Self::N>; KEYS] = core::array::from_fn(|_| Array::default());
        let mut next: [Array<u8, Self::N>; KEYS / 2] = core::array::from_fn(|_| Array::default());

        self.wots_pk_gen_many(sk_seed, adrs, node << height, &mut nodes[..leaves]);

        let mut adrs = adrs.tree_adrs();
        for level in 1..=height {
            let count = leaves >> level;
            let first = node << (height - level);
            adrs.tree_height.set(level);
            self.h_many(
                &adrs,
                |adrs, i| {
                    adrs.tree_index
                        .set(first + u32::try_from(i).expect("i is less than 2^32"));
                    crate::hashes::HInput::Pair(&nodes[2 * i], &nodes[2 * i + 1])
                },
                &mut next[..count],
            );
            nodes[..count].clone_from_slice(&next[..count]);
        }
        let [root, ..] = nodes;
        root
    }

    /// Bottom-up computation of `xmss_node` for heights above [`BATCH_HEIGHT`].
    /// All subtree roots at height [`BATCH_HEIGHT`] are computed first, then
    /// adjacent siblings are hashed together level by level using [`h_many`],
    /// giving the SIMD backend a full batch at every level.
    #[inline(never)]
    fn xmss_node_bottom_up(
        &self,
        sk_seed: &SkSeed<Self::N>,
        node: u32,
        height: u32,
        adrs: &address::WotsHash,
    ) -> Array<u8, Self::N> {
        // Max subtrees: HPrime <= 9, BATCH_HEIGHT = 3 → 2^6 = 64.
        let subtree_count = 1usize << (height - BATCH_HEIGHT);
        debug_assert!(subtree_count <= 64);
        let first_subtree = node << (height - BATCH_HEIGHT);

        let mut nodes: [Array<u8, Self::N>; 64] = core::array::from_fn(|_| Array::default());
        #[allow(clippy::needless_range_loop)]
        for i in 0..subtree_count {
            nodes[i] = self.xmss_subtree(
                sk_seed,
                first_subtree + u32::try_from(i).expect("i < 64"),
                BATCH_HEIGHT,
                adrs,
            );
        }

        let mut next: [Array<u8, Self::N>; 32] = core::array::from_fn(|_| Array::default());
        let mut tree_adrs = adrs.tree_adrs();
        let mut count = subtree_count;
        for level in (BATCH_HEIGHT + 1)..=height {
            count /= 2;
            let first_idx = node << (height - level);
            tree_adrs.tree_height.set(level);
            self.h_many(
                &tree_adrs,
                |adrs, i| {
                    adrs.tree_index
                        .set(first_idx + u32::try_from(i).expect("i < 32"));
                    HInput::Pair(&nodes[2 * i], &nodes[2 * i + 1])
                },
                &mut next[..count],
            );
            nodes[..count].clone_from_slice(&next[..count]);
        }
        nodes[0].clone()
    }

    fn xmss_node(
        &self,
        sk_seed: &SkSeed<Self::N>,
        node: u32,
        height: u32,
        adrs: &address::WotsHash,
    ) -> Array<u8, Self::N> {
        debug_assert!(height <= Self::HPrime::U32);
        debug_assert!(node < (1 << (Self::HPrime::U32 - height)));
        if height <= BATCH_HEIGHT {
            self.xmss_subtree(sk_seed, node, height, adrs)
        } else {
            self.xmss_node_bottom_up(sk_seed, node, height, adrs)
        }
    }

    /// Computes the XMSS authentication path for leaf `idx`. This depends only on
    /// `(sk_seed, idx, adrs)` and is independent of the message being signed.
    fn xmss_auth_path(
        &self,
        sk_seed: &SkSeed<Self::N>,
        idx: u32,
        adrs: &address::WotsHash,
    ) -> Array<Array<u8, Self::N>, Self::HPrime> {
        let mut auth = Array::<Array<u8, Self::N>, Self::HPrime>::default();
        let start_j = if Self::HPrime::U32 >= 3 {
            // Generate all 1 + 2 + 4 = 7 sibling leaves at heights 0..=2 in one 7-key batch.
            let sib0 = idx ^ 1;
            let sib1_node = (idx >> 1) ^ 1;
            let sib1_base = sib1_node << 1;
            let sib2_node = (idx >> 2) ^ 1;
            let sib2_base = sib2_node << 2;
            let indices = [
                sib0,
                sib1_base,
                sib1_base + 1,
                sib2_base,
                sib2_base + 1,
                sib2_base + 2,
                sib2_base + 3,
            ];
            let mut leaves: [Array<u8, Self::N>; 7] = core::array::from_fn(|_| Array::default());
            self.wots_pk_gen_indexed(sk_seed, adrs, &indices, &mut leaves);

            auth[0] = leaves[0].clone();

            // Batch the 3 height-1 parent hashes (auth[1] + the two level-1 nodes of sib2).
            let mut lvl1: [Array<u8, Self::N>; 3] = core::array::from_fn(|_| Array::default());
            let mut tree_adrs = adrs.tree_adrs();
            tree_adrs.tree_height.set(1);
            let lvl1_indices = [sib1_node, sib2_node << 1, (sib2_node << 1) + 1];
            self.h_many(
                &tree_adrs,
                |a, i| {
                    a.tree_index.set(lvl1_indices[i]);
                    crate::hashes::HInput::Pair(&leaves[1 + 2 * i], &leaves[2 + 2 * i])
                },
                &mut lvl1,
            );
            auth[1] = lvl1[0].clone();

            tree_adrs.tree_height.set(2);
            tree_adrs.tree_index.set(sib2_node);
            auth[2] = self.h(&tree_adrs, &lvl1[1], &lvl1[2]);
            3
        } else {
            0
        };

        for j in start_j..Self::HPrime::U32 {
            auth[j as usize] = self.xmss_node(sk_seed, (idx >> j) ^ 1, j, adrs);
        }
        auth
    }

    fn xmss_sign(
        &self,
        m: &Array<u8, Self::N>,
        sk_seed: &SkSeed<Self::N>,
        idx: u32,
        adrs: &address::WotsHash,
    ) -> XmssSig<Self> {
        let mut adrs = adrs.clone();
        adrs.key_pair_adrs.set(idx);

        let sig = self.wots_sign(m, sk_seed, &adrs);
        let auth = self.xmss_auth_path(sk_seed, idx, &adrs);

        XmssSig { sig, auth }
    }

    fn xmss_pk_from_sig(
        &self,
        idx: u32,
        sig: &XmssSig<Self>,
        m: &Array<u8, Self::N>,
        adrs: &address::WotsHash,
    ) -> Array<u8, Self::N>
where {
        let mut adrs = adrs.clone();
        adrs.key_pair_adrs.set(idx);

        let mut node = self.wots_pk_from_sig(&sig.sig, m, &adrs);

        let mut adrs = adrs.tree_adrs();

        let mut idx = idx;
        let mut rem;
        for j in 0..Self::HPrime::U32 {
            adrs.tree_height.set(j + 1);
            (idx, rem) = (idx >> 1, idx & 1);
            adrs.tree_index.set(idx);
            if rem == 0 {
                node = self.h(&adrs, &node, &sig.auth[j as usize]);
            } else {
                node = self.h(&adrs, &sig.auth[j as usize], &node);
            }
        }
        node
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        PkSeed, SkSeed, address::WotsHash, hashes::Shake128f, util::macros::test_parameter_sets,
        xmss::XmssParams,
    };
    use hex_literal::hex;
    use hybrid_array::Array;
    use rand::{Rng, RngExt};
    use typenum::Unsigned;

    #[test]
    fn test_xmss_node_shake128f_kat() {
        let sk_seed = SkSeed(Array([1; 16]));
        let pk_seed = PkSeed(Array([2; 16]));
        let xmss = Shake128f::new_from_pk_seed(&pk_seed);
        let adrs = WotsHash::default();
        let node = xmss.xmss_node(&sk_seed, 0, <Shake128f as XmssParams>::HPrime::U32, &adrs);

        // Generated by https://github.com/mjosaarinen/slh-dsa-py
        let expected = hex!("94e24679fb2460b97332db131c38bec9");
        assert_eq!(node.as_slice(), expected);
    }

    #[test]
    #[cfg(feature = "alloc")]
    fn test_sign_shake128f_kat() {
        let sk_seed = SkSeed(Array([1; 16]));
        let pk_seed = PkSeed(Array([2; 16]));
        let xmss = Shake128f::new_from_pk_seed(&pk_seed);
        let adrs = WotsHash::default();
        let m = Array([3; 16]);
        let idx = 3;
        let sig = xmss.xmss_sign(&m, &sk_seed, idx, &adrs);

        let expected = hex!(
            "
        a77a0b07e558b023f653a954d886ac66ded67b313f9db7fd93da00686be66a3f
        2e2d3e841292bf5a4060d88509e9a2a51e0bbae6835482bceabce76c5653546d
        08c2f5f78e7491f755f35380d965598891131bdd4c57df2397eed8062a1038fb
        10c758bb30c6ea3859db4eb6296269d170d86cc67804dc63a61e5f30af709aad
        2407624eb81549e87c326c2a646c2b995dfad81cc007286b6f50b56f61352fa2
        752a30aa4f63cc367a7a1c57140a086cc43387ce5f530d84538d0c503d051be2
        9c0040486c2953d34e3817bfcb6f198e545476ddd93930af48333b4e7e0eba03
        3bdbc1badca23875d2f4345699075558a68c8f53865c0b2151208a7a5a4b0c7d
        270b71d5688c6d727525e3fd9c75b9656e13394777faee925fe8cda6e2b7c52a
        684f218679a48b942127f89ffaa069db21659a09266e9304ce870c16094bf585
        6ed93c0748b9479a95d4309c74c2da26b2cf2e5f2090f02601b80c3373b14666
        f0bd973d10c7eb649966d1ffd3e87979899812fef1e23f5703a99924001d9ba9
        522ea93575ad20143eeeeff77b8d192870932b1583459271f634a65441fe1907
        370f71e4d9312b930a66e1b85cba8f4a404c703c7c38ada5c6b95824c2c0ff87
        b1e3f258189d949430c516d2c2192ffbb8d687b10228d7ecf47f86c1299825a8
        b6ee7c560f4bd1720aabdca41c8a5569e9917f906efca17d5f080e65e5a16386
        c9bb4f1ad49404340df212e94d77ff5a25b8649b725e1993dc66f37a89058499
        107bb57a4f699688406e89a44776b95bd1af01290496fb4f3abba58eb407eff9
        c1dfd1362d169170f8b7364c6aa8e6507f049484e5d9b934e86d61b1d3155b5a"
        );

        assert_eq!(sig.to_vec(), expected);
    }

    fn test_sign_verify<Xmss: XmssParams>() {
        // Generate random sk_seed, pk_seed, message, index, address
        let mut rng = rand::rng();

        let sk_seed = SkSeed::new(&mut rng);
        let pk_seed = PkSeed::new(&mut rng);
        let xmss = Xmss::new_from_pk_seed(&pk_seed);

        let mut msg = Array::<u8, _>::default();
        rng.fill_bytes(msg.as_mut_slice());

        let idx = rng.random_range(0..(1 << Xmss::HPrime::U32));
        let adrs = WotsHash::default();

        let pk = xmss.xmss_node(&sk_seed, 0, Xmss::HPrime::U32, &adrs);
        let sig = xmss.xmss_sign(&msg, &sk_seed, idx, &adrs);
        let pk_recovered = xmss.xmss_pk_from_sig(idx, &sig, &msg, &adrs);

        assert_eq!(pk, pk_recovered);
    }

    test_parameter_sets!(test_sign_verify);

    fn test_sign_verify_fail<Xmss: XmssParams>() {
        // Generate random sk_seed, pk_seed, message, index, address
        let mut rng = rand::rng();

        let sk_seed = SkSeed::new(&mut rng);
        let pk_seed = PkSeed::new(&mut rng);
        let xmss = Xmss::new_from_pk_seed(&pk_seed);

        let mut msg = Array::<u8, _>::default();
        rng.fill_bytes(msg.as_mut_slice());

        let idx = rng.random_range(0..(1 << Xmss::HPrime::U32));
        let adrs = WotsHash::default();

        let pk = xmss.xmss_node(&sk_seed, 0, Xmss::HPrime::U32, &adrs);
        let sig = xmss.xmss_sign(&msg, &sk_seed, idx, &adrs);

        // Tweak message
        msg[0] ^= 0xff;

        let pk_recovered = xmss.xmss_pk_from_sig(idx, &sig, &msg, &adrs);
        assert_ne!(pk, pk_recovered);
    }

    test_parameter_sets!(test_sign_verify_fail);
}
