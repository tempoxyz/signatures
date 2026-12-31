//! Precomputed top-layer hypertree node cache for faster SLH-DSA signing.

use crate::address::WotsHash;
use crate::signing_key::SkSeed;
use crate::wots::KEYS;
use crate::{ParameterSet, PkSeed};
use alloc::vec;
use alloc::vec::Vec;
use hybrid_array::Array;
use typenum::Unsigned;

/// Precomputed public Merkle tree nodes for the top `layers` layers of an SLH-DSA hypertree.
///
/// Contains only public node values (no secret key material) and is bound to the
/// verifying key (`pk_seed` and `pk_root`).
#[derive(Clone, Debug)]
pub struct HypertreeCache<P: ParameterSet> {
    pub(crate) pk_seed: PkSeed<P::N>,
    pub(crate) pk_root: Array<u8, P::N>,
    /// Number of top hypertree layers cached (`0..=P::D::USIZE`).
    /// Index `k` in `layer_trees` corresponds to hypertree layer `P::D::USIZE - 1 - k`.
    layer_trees: Vec<Vec<Array<u8, P::N>>>,
}

impl<P: ParameterSet> HypertreeCache<P> {
    /// Returns the number of top hypertree layers stored in this cache.
    #[must_use]
    pub fn layers(&self) -> usize {
        self.layer_trees.len()
    }

    /// Number of nodes stored per XMSS tree of height `H'`: `2^(H' + 1) - 1`.
    #[inline]
    fn nodes_per_tree() -> usize {
        (1usize << (P::HPrime::USIZE + 1)) - 1
    }

    /// Offset of level `height` (`0..=H'`) within a single flattened tree.
    #[inline]
    fn level_offset(height: usize) -> usize {
        let total_plus_one = 1usize << (P::HPrime::USIZE + 1);
        total_plus_one - (1usize << (P::HPrime::USIZE + 1 - height))
    }

    /// Precompute all Merkle tree nodes for the top `layers` hypertree layers.
    ///
    /// # Panics
    /// Panics if `layers > P::D::USIZE` or if the number of trees in the requested
    /// layers overflows `usize`.
    pub(crate) fn precompute(
        sk_seed: &SkSeed<P::N>,
        pk_seed: &PkSeed<P::N>,
        pk_root: &Array<u8, P::N>,
        layers: usize,
    ) -> Self {
        assert!(
            layers <= P::D::USIZE,
            "requested cache layers ({layers}) exceeds hypertree depth ({})",
            P::D::USIZE
        );

        let ht = P::new_from_pk_seed(pk_seed);
        let h_prime = P::HPrime::USIZE;
        let leaves_per_tree = 1usize << h_prime;
        let nodes_per_tree = Self::nodes_per_tree();
        let mut layer_trees = Vec::with_capacity(layers);

        for k in 0..layers {
            let layer_idx = P::D::USIZE - 1 - k;
            let shift = k
                .checked_mul(h_prime)
                .expect("hypertree cache layer count overflow");
            assert!(
                shift < usize::BITS as usize,
                "hypertree cache layer count overflow"
            );
            let num_trees = 1usize << shift;
            let total_nodes = num_trees
                .checked_mul(nodes_per_tree)
                .expect("hypertree cache size overflow");
            let mut buf = vec![Array::<u8, P::N>::default(); total_nodes];

            for tree_idx in 0..num_trees {
                let tree_slice =
                    &mut buf[tree_idx * nodes_per_tree..(tree_idx + 1) * nodes_per_tree];
                let mut adrs = WotsHash::default();
                adrs.layer_adrs
                    .set(u32::try_from(layer_idx).expect("layer fits in u32"));
                adrs.tree_adrs_low
                    .set(u64::try_from(tree_idx).expect("tree index fits in u64"));

                // Level 0: generate all leaves in batches of KEYS.
                let leaves = &mut tree_slice[..leaves_per_tree];
                let mut leaf = 0usize;
                while leaf < leaves_per_tree {
                    let count = (leaves_per_tree - leaf).min(KEYS);
                    ht.wots_pk_gen_many(
                        sk_seed,
                        &adrs,
                        u32::try_from(leaf).expect("leaf fits in u32"),
                        &mut leaves[leaf..leaf + count],
                    );
                    leaf += count;
                }

                // Levels 1..=H': compute parents level-by-level with h_many.
                let mut tree_adrs = adrs.tree_adrs();
                for level in 1..=h_prime {
                    let parent_count = leaves_per_tree >> level;
                    let child_off = Self::level_offset(level - 1);
                    let parent_off = Self::level_offset(level);
                    let (prev_levels, cur_and_above) = tree_slice.split_at_mut(parent_off);
                    let children = &prev_levels[child_off..child_off + 2 * parent_count];
                    let parents = &mut cur_and_above[..parent_count];

                    tree_adrs
                        .tree_height
                        .set(u32::try_from(level).expect("level fits in u32"));
                    ht.h_many(
                        &tree_adrs,
                        |a, i| {
                            a.tree_index
                                .set(u32::try_from(i).expect("node fits in u32"));
                            crate::hashes::HInput::Pair(&children[2 * i], &children[2 * i + 1])
                        },
                        parents,
                    );
                }
            }

            layer_trees.push(buf);
        }

        Self {
            pk_seed: pk_seed.clone(),
            pk_root: pk_root.clone(),
            layer_trees,
        }
    }

    /// Look up the authentication path and cached root for `(layer, idx_tree, idx_leaf)`
    /// if `layer` is present in this cache.
    #[allow(clippy::type_complexity)]
    pub(crate) fn lookup_auth_and_root(
        &self,
        layer: usize,
        idx_tree: u64,
        idx_leaf: u32,
    ) -> Option<(Array<Array<u8, P::N>, P::HPrime>, Array<u8, P::N>)> {
        let d = P::D::USIZE;
        if layer >= d {
            return None;
        }
        let k = d - 1 - layer;
        let trees = self.layer_trees.get(k)?;
        let nodes_per_tree = Self::nodes_per_tree();
        let tree_idx = usize::try_from(idx_tree).ok()?;
        let start = tree_idx.checked_mul(nodes_per_tree)?;
        let end = start.checked_add(nodes_per_tree)?;
        let tree_slice = trees.get(start..end)?;

        let mut auth = Array::<Array<u8, P::N>, P::HPrime>::default();
        for h in 0..P::HPrime::USIZE {
            let sib = ((idx_leaf >> h) ^ 1) as usize;
            let off = Self::level_offset(h) + sib;
            auth[h] = tree_slice[off].clone();
        }
        let root = tree_slice[nodes_per_tree - 1].clone();
        Some((auth, root))
    }

    #[cfg(test)]
    pub(crate) fn corrupt_node_for_test(&mut self, k: usize, node_idx: usize) {
        self.layer_trees[k][node_idx][0] ^= 0xff;
    }

    #[cfg(test)]
    pub(crate) fn corrupt_root_for_test(&mut self, k: usize, tree_idx: usize) {
        let npt = Self::nodes_per_tree();
        self.layer_trees[k][tree_idx * npt + npt - 1][0] ^= 0xff;
    }
}

#[cfg(test)]
mod tests {
    use crate::{Shake128f, Shake128s, SigningKey};
    use signature::{Keypair, Signer, Verifier};

    #[test]
    fn hypertree_cache_byte_identical_shake128f() {
        let sk = SigningKey::<Shake128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
        let msg = b"tempo pq hypertree cache test";
        let expected = sk.try_sign(msg).unwrap();

        for layers in [0, 1, 2] {
            let cache = sk.precompute_hypertree(layers);
            assert_eq!(cache.layers(), layers);
            let cached_sig = sk.try_sign_with_cache(msg, &cache).unwrap();
            assert_eq!(cached_sig.to_bytes(), expected.to_bytes());
            sk.verifying_key().verify(msg, &cached_sig).unwrap();
        }
    }

    #[test]
    fn hypertree_cache_byte_identical_shake128s_layer1() {
        let sk = SigningKey::<Shake128s>::slh_keygen_internal(&[4; 16], &[5; 16], &[6; 16]);
        let msg = b"tempo pq 128s cache test";
        let expected = sk
            .try_sign_with_context(msg, b"ctx", Some(&[7; 16]))
            .unwrap();

        let cache = sk.precompute_hypertree(1);
        let cached_sig = sk
            .try_sign_with_cache_and_context(msg, b"ctx", Some(&[7; 16]), &cache)
            .unwrap();
        assert_eq!(cached_sig.to_bytes(), expected.to_bytes());
    }

    #[test]
    fn hypertree_cache_rejects_wrong_key() {
        let sk1 = SigningKey::<Shake128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
        let sk2 = SigningKey::<Shake128f>::slh_keygen_internal(&[9; 16], &[2; 16], &[3; 16]);
        let cache1 = sk1.precompute_hypertree(1);
        assert!(sk2.try_sign_with_cache(b"msg", &cache1).is_err());
    }

    #[test]
    fn hypertree_cache_rejects_corrupted_node_and_root() {
        let sk = SigningKey::<Shake128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
        let msg = b"corrupt test";
        let mut cache = sk.precompute_hypertree(2);
        cache.corrupt_root_for_test(0, 0);
        assert!(sk.try_sign_with_cache(msg, &cache).is_err());

        let mut cache2 = sk.precompute_hypertree(1);
        for leaf in 0..(1usize << 3) {
            cache2.corrupt_node_for_test(0, leaf);
        }
        assert!(sk.try_sign_with_cache(msg, &cache2).is_err());
    }
}
