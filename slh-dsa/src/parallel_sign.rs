//! Fine-grained parallel SLH-DSA signing backed by optional `rayon`.

use crate::ParameterSet;
use crate::address::{ForsTree, HashTree, WotsHash};
use crate::fors::{ForsMTSig, ForsSignature};
use crate::hypertree::HypertreeSig;
use crate::signature_encoding::Signature;
use crate::signing_key::{SigningKey, SkSeed};
use crate::util::{base_2b, split_digest};
use crate::xmss::XmssSig;
use alloc::vec::Vec;
use core::slice::Iter;
use hybrid_array::Array;
use rayon::prelude::*;
use signature::Error;
use typenum::Unsigned;

/// Subtree height for fine-grained XMSS parallel jobs (2^5 = 32 leaves per job).
const XMSS_JOB_HEIGHT: u32 = 5;

#[derive(Clone, Copy)]
enum Job {
    ForsTree {
        tree_idx: u32,
        leaf_in_tree: u16,
    },
    XmssLowAuth {
        layer: usize,
        idx_tree: u64,
        idx_leaf: u32,
    },
    XmssSubtree {
        layer: usize,
        idx_tree: u64,
        node: u32,
    },
    WotsTable {
        layer: usize,
        idx_tree: u64,
        idx_leaf: u32,
    },
}

enum JobOutput<P: ParameterSet> {
    ForsTree(ForsMTSig<P>),
    XmssLowAuth(Vec<Array<u8, P::N>>),
    XmssSubtree(Array<u8, P::N>),
    #[allow(clippy::type_complexity)]
    WotsTable(Array<[Array<u8, P::N>; 16], P::WotsSigLen>, Array<u8, P::N>),
}

fn compute_layer_coords<P: ParameterSet>(mut idx_tree: u64, mut idx_leaf: u32) -> Vec<(u64, u32)> {
    let d = P::D::USIZE;
    let mut coords = Vec::with_capacity(d);
    coords.push((idx_tree, idx_leaf));
    for _ in 1..d {
        idx_leaf = (idx_tree & ((1 << P::HPrime::U32) - 1))
            .try_into()
            .expect("H' is less than 32");
        idx_tree >>= P::HPrime::U64;
        coords.push((idx_tree, idx_leaf));
    }
    coords
}

fn build_jobs<P: ParameterSet>(md: &Array<u8, P::MD>, layer_coords: &[(u64, u32)]) -> Vec<Job> {
    let indices = base_2b::<P::K, P::A>(md);
    let h_prime = P::HPrime::U32;
    let mut jobs = Vec::new();

    for i in 0..P::K::U32 {
        jobs.push(Job::ForsTree {
            tree_idx: i,
            leaf_in_tree: indices[i as usize],
        });
    }

    for (layer, &(idx_tree, idx_leaf)) in layer_coords.iter().enumerate() {
        jobs.push(Job::XmssLowAuth {
            layer,
            idx_tree,
            idx_leaf,
        });

        for auth_height in XMSS_JOB_HEIGHT..h_prime {
            let sib_node = (idx_leaf >> auth_height) ^ 1;
            let num_subtrees = 1usize << (auth_height - XMSS_JOB_HEIGHT);
            let base_node = sib_node << (auth_height - XMSS_JOB_HEIGHT);
            for sub_idx in 0..num_subtrees {
                jobs.push(Job::XmssSubtree {
                    layer,
                    idx_tree,
                    node: base_node + u32::try_from(sub_idx).expect("sub_idx fits in u32"),
                });
            }
        }

        jobs.push(Job::WotsTable {
            layer,
            idx_tree,
            idx_leaf,
        });
    }

    jobs
}

#[allow(clippy::too_many_lines)]
fn run_job<P: ParameterSet>(
    ht: &P,
    sk_seed: &SkSeed<P::N>,
    fors_adrs: &ForsTree,
    job: Job,
) -> JobOutput<P> {
    match job {
        Job::ForsTree {
            tree_idx,
            leaf_in_tree,
        } => {
            let mut mt = ForsMTSig::<P> {
                sk: ht.fors_sk_gen(
                    sk_seed,
                    fors_adrs,
                    (tree_idx << P::A::U32) + u32::from(leaf_in_tree),
                ),
                ..Default::default()
            };
            for j in 0..P::A::U32 {
                let s = (leaf_in_tree >> j) ^ 1;
                mt.auth[j as usize] = ht.fors_node(
                    sk_seed,
                    (tree_idx << (P::A::U32 - j)) + u32::from(s),
                    j,
                    fors_adrs,
                );
            }
            JobOutput::ForsTree(mt)
        }
        Job::XmssLowAuth {
            layer,
            idx_tree,
            idx_leaf,
        } => {
            let mut adrs = WotsHash::default();
            adrs.layer_adrs
                .set(u32::try_from(layer).expect("layer fits in u32"));
            adrs.tree_adrs_low.set(idx_tree);

            let low_h = P::HPrime::U32.min(XMSS_JOB_HEIGHT);
            let mut out = Vec::with_capacity(low_h as usize);
            let start_j = if low_h >= 3 {
                let sib0 = idx_leaf ^ 1;
                let sib1_node = (idx_leaf >> 1) ^ 1;
                let sib1_base = sib1_node << 1;
                let sib2_node = (idx_leaf >> 2) ^ 1;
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
                let mut leaves: [Array<u8, P::N>; 7] = core::array::from_fn(|_| Array::default());
                ht.wots_pk_gen_indexed(sk_seed, &adrs, &indices, &mut leaves);

                let mut lvl1: [Array<u8, P::N>; 3] = core::array::from_fn(|_| Array::default());
                let mut tree_adrs = adrs.tree_adrs();
                tree_adrs.tree_height.set(1);
                let lvl1_indices = [sib1_node, sib2_node << 1, (sib2_node << 1) + 1];
                ht.h_many(
                    &tree_adrs,
                    |a, i, _| {
                        a.tree_index.set(lvl1_indices[i]);
                        (leaves[1 + 2 * i].clone(), leaves[2 + 2 * i].clone())
                    },
                    &mut lvl1,
                );
                tree_adrs.tree_height.set(2);
                tree_adrs.tree_index.set(sib2_node);
                let auth2 = ht.h(&tree_adrs, &lvl1[1], &lvl1[2]);

                out.push(leaves[0].clone());
                out.push(lvl1[0].clone());
                out.push(auth2);
                3
            } else {
                0
            };

            for j in start_j..low_h {
                out.push(ht.xmss_node(sk_seed, (idx_leaf >> j) ^ 1, j, &adrs));
            }
            JobOutput::XmssLowAuth(out)
        }
        Job::XmssSubtree {
            layer,
            idx_tree,
            node,
        } => {
            let mut adrs = WotsHash::default();
            adrs.layer_adrs
                .set(u32::try_from(layer).expect("layer fits in u32"));
            adrs.tree_adrs_low.set(idx_tree);
            JobOutput::XmssSubtree(ht.xmss_node(sk_seed, node, XMSS_JOB_HEIGHT, &adrs))
        }
        Job::WotsTable {
            layer,
            idx_tree,
            idx_leaf,
        } => {
            let mut adrs = WotsHash::default();
            adrs.layer_adrs
                .set(u32::try_from(layer).expect("layer fits in u32"));
            adrs.tree_adrs_low.set(idx_tree);
            adrs.key_pair_adrs.set(idx_leaf);
            let (table, pk) = ht.wots_chain_table(sk_seed, &adrs);
            JobOutput::WotsTable(table, pk)
        }
    }
}

/// The first jobs produce one signature per FORS tree.
fn collect_fors<P: ParameterSet>(
    iter: &mut Iter<'_, JobOutput<P>>,
) -> Result<ForsSignature<P>, Error> {
    let mut fors_sig = ForsSignature::<P>::default();
    for i in 0..P::K::USIZE {
        let Some(JobOutput::ForsTree(mt)) = iter.next() else {
            return Err(Error::new());
        };
        fors_sig.0[i] = mt.clone();
    }
    Ok(fors_sig)
}

/// Consume exactly one sibling's subtree jobs, in submission order.
fn collect_subtrees<P: ParameterSet>(
    iter: &mut Iter<'_, JobOutput<P>>,
    num_subtrees: usize,
) -> Result<Vec<Array<u8, P::N>>, Error> {
    let mut level_nodes = Vec::with_capacity(num_subtrees);
    for _ in 0..num_subtrees {
        let Some(JobOutput::XmssSubtree(n)) = iter.next() else {
            return Err(Error::new());
        };
        level_nodes.push(n.clone());
    }
    Ok(level_nodes)
}

/// Combine the roots from the fixed-height jobs into the upper authentication path.
fn complete_auth_path<P: ParameterSet>(
    ht: &P,
    iter: &mut Iter<'_, JobOutput<P>>,
    tree_adrs: &mut HashTree,
    idx_leaf: u32,
    auth: &mut Array<Array<u8, P::N>, P::HPrime>,
) -> Result<(), Error> {
    for auth_height in XMSS_JOB_HEIGHT..P::HPrime::U32 {
        let sib_node = (idx_leaf >> auth_height) ^ 1;
        let num_subtrees = 1usize << (auth_height - XMSS_JOB_HEIGHT);
        let mut level_nodes = collect_subtrees(iter, num_subtrees)?;
        let mut cur_height = XMSS_JOB_HEIGHT;
        let mut cur_first = sib_node << (auth_height - XMSS_JOB_HEIGHT);
        while level_nodes.len() > 1 {
            cur_height += 1;
            cur_first >>= 1;
            let parent_count = level_nodes.len() / 2;
            let mut parents = alloc::vec![Array::<u8, P::N>::default(); parent_count];
            tree_adrs.tree_height.set(cur_height);
            ht.h_many(
                tree_adrs,
                |a, i, _| {
                    a.tree_index
                        .set(cur_first + u32::try_from(i).expect("i fits in u32"));
                    (level_nodes[2 * i].clone(), level_nodes[2 * i + 1].clone())
                },
                &mut parents,
            );
            level_nodes = parents;
        }
        auth[auth_height as usize] = level_nodes.pop().ok_or_else(Error::new)?;
    }
    Ok(())
}

/// Climb the authentication path from the precomputed WOTS+ public key.
fn layer_root<P: ParameterSet>(
    ht: &P,
    mut tree_adrs: HashTree,
    mut idx: u32,
    mut node: Array<u8, P::N>,
    sig: &XmssSig<P>,
) -> Array<u8, P::N> {
    for j in 0..P::HPrime::U32 {
        tree_adrs.tree_height.set(j + 1);
        let rem = idx & 1;
        idx >>= 1;
        tree_adrs.tree_index.set(idx);
        if rem == 0 {
            node = ht.h(&tree_adrs, &node, &sig.auth[j as usize]);
        } else {
            node = ht.h(&tree_adrs, &sig.auth[j as usize], &node);
        }
    }
    node
}

type SignedLayer<P> = (XmssSig<P>, Array<u8, <P as crate::hashes::HashSuite>::N>);

/// Consume one layer's jobs, leaving the WOTS+ table in the results buffer.
fn collect_layer<P: ParameterSet>(
    ht: &P,
    iter: &mut Iter<'_, JobOutput<P>>,
    tree_adrs: &mut HashTree,
    idx_leaf: u32,
    root: &Array<u8, P::N>,
) -> Result<SignedLayer<P>, Error> {
    let Some(JobOutput::XmssLowAuth(low_nodes)) = iter.next() else {
        return Err(Error::new());
    };
    let mut auth = Array::<Array<u8, P::N>, P::HPrime>::default();
    auth[..low_nodes.len()].clone_from_slice(low_nodes);
    complete_auth_path(ht, iter, tree_adrs, idx_leaf, &mut auth)?;

    let Some(JobOutput::WotsTable(table, pk)) = iter.next() else {
        return Err(Error::new());
    };
    let sig = P::wots_sign_from_table(root, table);
    Ok((XmssSig { sig, auth }, pk.clone()))
}

/// Assemble layers in order: each WOTS+ signature signs the preceding root.
fn assemble_hypertree<P: ParameterSet>(
    ht: &P,
    iter: &mut Iter<'_, JobOutput<P>>,
    layer_coords: &[(u64, u32)],
    mut root: Array<u8, P::N>,
) -> Result<HypertreeSig<P>, Error> {
    let mut ht_layers = Array::<XmssSig<P>, P::D>::default();

    for layer in 0..P::D::USIZE {
        let (l_tree, l_leaf) = layer_coords[layer];
        let mut adrs = WotsHash::default();
        adrs.layer_adrs
            .set(u32::try_from(layer).expect("layer fits in u32"));
        adrs.tree_adrs_low.set(l_tree);
        let mut tree_adrs = adrs.tree_adrs();

        let (xmss_sig, wots_pk) = collect_layer(ht, iter, &mut tree_adrs, l_leaf, &root)?;
        if layer + 1 < P::D::USIZE {
            root = layer_root(ht, tree_adrs, l_leaf, wots_pk, &xmss_sig);
        }

        ht_layers[layer] = xmss_sig;
    }

    Ok(HypertreeSig(ht_layers))
}

impl<P: ParameterSet> SigningKey<P> {
    /// Sign `msg` using fine-grained parallelism on the active `rayon` thread pool.
    ///
    /// Produces a signature byte-identical to `try_sign`. Callers wanting a custom thread pool
    /// can invoke this inside `rayon::ThreadPool::install`.
    ///
    /// # Errors
    /// Returns an error if signing fails.
    pub fn try_sign_parallel(&self, msg: &[u8]) -> Result<Signature<P>, Error> {
        self.try_sign_parallel_with_context(msg, &[], None)
    }

    /// Sign `msg` with `ctx` and optional `opt_rand` using fine-grained parallelism on the
    /// active `rayon` thread pool.
    ///
    /// # Errors
    /// Returns an error if `ctx.len() > 255` or `opt_rand` has the wrong length.
    pub fn try_sign_parallel_with_context(
        &self,
        msg: &[u8],
        ctx: &[u8],
        opt_rand: Option<&[u8]>,
    ) -> Result<Signature<P>, Error> {
        let ctx_len = u8::try_from(ctx.len()).map_err(|_| Error::new())?;
        let ctx_len_bytes = ctx_len.to_be_bytes();
        if opt_rand.is_some_and(|rand| rand.len() != P::N::USIZE) {
            return Err(Error::new());
        }

        let ctx_msg: &[&[&[u8]]] = &[&[&[0], &ctx_len_bytes, ctx], &[msg]];
        let rand = opt_rand
            .unwrap_or(&self.verifying_key.pk_seed.0)
            .try_into()
            .map_err(|_| Error::new())?;

        let sk_seed = &self.sk_seed;
        let pk_seed = &self.verifying_key.pk_seed;
        let ht = P::new_from_pk_seed(pk_seed);

        let randomizer = P::prf_msg(&self.sk_prf, rand, ctx_msg);
        let digest = P::h_msg(&randomizer, pk_seed, &self.verifying_key.pk_root, ctx_msg);
        let (md, idx_tree, idx_leaf) = split_digest::<P>(&digest);
        let fors_adrs = ForsTree::new(idx_tree, idx_leaf);

        let layer_coords = compute_layer_coords::<P>(idx_tree, idx_leaf);
        let jobs = build_jobs::<P>(md, &layer_coords);
        let mut collected = Vec::with_capacity(jobs.len());
        jobs.par_iter()
            .map(|&job| run_job(&ht, sk_seed, &fors_adrs, job))
            .collect_into_vec(&mut collected);

        // Borrow the results so each WOTS+ table stays in its original slot.
        let mut iter = collected.iter();

        let fors_sig = collect_fors(&mut iter)?;
        let fors_pk = ht.fors_pk_from_sig(&fors_sig, md, &fors_adrs);

        let ht_sig = assemble_hypertree(&ht, &mut iter, &layer_coords, fors_pk)?;
        Ok(Signature {
            randomizer,
            fors_sig,
            ht_sig,
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::{Shake128f, Shake128s, SigningKey};
    use signature::{Keypair, Signer, Verifier};

    #[test]
    fn parallel_sign_byte_identical_shake128f_and_128s() {
        let sk_f = SigningKey::<Shake128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
        let msg = b"tempo pq parallel signing test";
        let expected_f = sk_f.try_sign(msg).unwrap();
        let par_f = sk_f.try_sign_parallel(msg).unwrap();
        assert_eq!(par_f.to_bytes(), expected_f.to_bytes());
        sk_f.verifying_key().verify(msg, &par_f).unwrap();

        let sk_s = SigningKey::<Shake128s>::slh_keygen_internal(&[4; 16], &[5; 16], &[6; 16]);
        let expected_s = sk_s
            .try_sign_with_context(msg, b"ctx", Some(&[9; 16]))
            .unwrap();
        let par_s = sk_s
            .try_sign_parallel_with_context(msg, b"ctx", Some(&[9; 16]))
            .unwrap();
        assert_eq!(par_s.to_bytes(), expected_s.to_bytes());
        sk_s.verifying_key()
            .try_verify_with_context(msg, b"ctx", &par_s)
            .unwrap();
    }

    #[test]
    fn parallel_sign_in_custom_rayon_pool_byte_identical() {
        let sk = SigningKey::<Shake128f>::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
        let msg = b"custom rayon pool signing test";
        let expected = sk.try_sign(msg).unwrap();

        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap();
        let sig = pool.install(|| sk.try_sign_parallel(msg).unwrap());
        assert_eq!(sig.to_bytes(), expected.to_bytes());
    }
}
