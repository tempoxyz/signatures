//! Zero-allocation multi-signature SHAKE batch verification with per-item boolean results.
//!
//! Processes signatures in groups of up to 16, keeping intermediate hashes in Keccak `u64` words:
//! - FORS leaf hashes and FORS/XMSS Merkle auth-path climbs run as lane-fed streams;
//! - WOTS+ chains are counting-sorted longest-first across the group and advanced using
//!   `Backend::get_par_f1600_first_block_iter` for the minimum remaining steps between refills;
//! - `T_k` (FORS roots) and `T_len` (WOTS+ PK) absorb in lockstep on lane-sliced full states.

use crate::address::{Address, ForsRoots, ForsTree, WotsHash, WotsPk};
use crate::signature_encoding::Signature;
use crate::util::{base_2b, split_digest};
use crate::verifying_key::VerifyingKey;
use crate::{ParameterSet, VerifyingKeyLen};
use hybrid_array::Array;
use keccak::{Backend, BackendClosure, Keccak, ParLanes1600};
use typenum::Unsigned;

const RATE: usize = 17;
const ADRS: usize = 4;
const GROUP: usize = 16;
/// Maximum WOTS+ length across FIPS 205 (67 for N=32).
const MAX_WOTS_LEN: usize = 67;
/// Maximum FORS tree count across FIPS 205 (35 for 256f).
const MAX_FORS_K: usize = 35;

type Block<B> = [Array<u64, <B as Backend>::ParLanesSize1600>; RATE];

pub(crate) type BatchVerifyItem<'a, P> =
    (&'a VerifyingKey<P>, &'a [u8], &'a [u8], &'a Signature<P>);

#[inline(always)]
#[allow(clippy::inline_always)]
fn load_words(bytes: &[u8], out: &mut [u64]) {
    for (w, chunk) in out.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *w = u64::from_le_bytes(*chunk);
    }
}

#[inline(always)]
#[allow(clippy::inline_always)]
fn store_words(words: &[u64], bytes: &mut [u8]) {
    for (chunk, &w) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        chunk.copy_from_slice(&w.to_le_bytes());
    }
}

/// Computes WOTS+ message + checksum digits (16-ary, `0..16`) into `digits[..len]`.
fn wots_digits<P: ParameterSet>(msg_bytes: &[u8], digits: &mut [u8; MAX_WOTS_LEN]) -> usize {
    let len1 = 2 * P::N::USIZE;
    let mut csum: u32 = 0;
    for (i, &byte) in msg_bytes.iter().take(P::N::USIZE).enumerate() {
        let hi = byte >> 4;
        let lo = byte & 0x0f;
        digits[2 * i] = hi;
        digits[2 * i + 1] = lo;
        csum += u32::from(15 - hi) + u32::from(15 - lo);
    }
    // Checksum is always 3 nibbles (len2 = 3 for all FIPS 205 parameter sets).
    let len = len1 + 3;
    digits[len1] = ((csum >> 8) & 0x0f) as u8;
    digits[len1 + 1] = ((csum >> 4) & 0x0f) as u8;
    digits[len1 + 2] = (csum & 0x0f) as u8;
    len
}

/// Absorbs `count` parallel `T_L` calls (`PK.seed || ADRS || M[0..L]`) in lockstep on
/// lane-sliced full Keccak states, writing each `W`-word digest into `out[s][..W]`.
#[allow(clippy::needless_range_loop)]
fn lockstep_t<B: Backend, const W: usize, A: Address>(
    count: usize,
    pk_seeds: &[[u64; 4]; GROUP],
    adrs_list: &[A; GROUP],
    num_chunks: usize,
    get_chunk: impl Fn(usize, usize) -> [u64; 4],
    out: &mut [[u64; 4]; GROUP],
) {
    let permute = B::get_par_f1600_lanes();
    let lanes_w = B::ParLanesSize1600::USIZE;

    let mut base = 0;
    while base < count {
        let n = (count - base).min(lanes_w);
        let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());
        let mut pos = 0usize;

        let push_word =
            |lanes: &mut ParLanes1600<B>, pos: &mut usize, word_fn: &dyn Fn(usize) -> u64| {
                for l in 0..n {
                    lanes[*pos][l] ^= word_fn(base + l);
                }
                *pos += 1;
                if *pos == RATE {
                    permute(lanes);
                    *pos = 0;
                }
            };

        // PK.seed (W words)
        for k in 0..W {
            push_word(&mut lanes, &mut pos, &|s| pk_seeds[s][k]);
        }
        // ADRS (4 words)
        let mut adrs_words = [[0u64; ADRS]; GROUP];
        for s in base..base + n {
            load_words(adrs_list[s].as_ref(), &mut adrs_words[s]);
        }
        for k in 0..ADRS {
            push_word(&mut lanes, &mut pos, &|s| adrs_words[s][k]);
        }
        // Message chunks (num_chunks * W words)
        for c in 0..num_chunks {
            let mut chunk_words = [[0u64; 4]; GROUP];
            for s in base..base + n {
                chunk_words[s] = get_chunk(s, c);
            }
            for k in 0..W {
                push_word(&mut lanes, &mut pos, &|s| chunk_words[s][k]);
            }
        }

        // SHAKE256 padding: 0x1f at pos, 0x80 at byte 135 (word RATE - 1, bit 63)
        for l in 0..n {
            lanes[pos][l] ^= 0x1f;
            lanes[RATE - 1][l] ^= 0x80u64 << 56;
        }
        permute(&mut lanes);

        for l in 0..n {
            for k in 0..W {
                out[base + l][k] = lanes[k][l];
            }
        }
        base += n;
    }
}

struct ShakeBatchVerify<'a, P: ParameterSet + VerifyingKeyLen> {
    items: &'a [BatchVerifyItem<'a, P>],
    ok: &'a mut [bool],
}

impl<P: ParameterSet + VerifyingKeyLen> ShakeBatchVerify<'_, P> {
    #[allow(clippy::too_many_lines, clippy::large_stack_arrays)]
    fn run_group<B: Backend, const W: usize, const AT: usize, const CTR: usize>(
        group: &[BatchVerifyItem<'_, P>],
        out: &mut [bool],
    ) {
        let lanes_w = B::ParLanesSize1600::USIZE;
        if group.len() <= 1 || lanes_w == 1 {
            for i in 0..group.len() {
                let (vk, msg, ctx, sig) = group[i];
                out[i] = vk.try_verify_with_context(msg, ctx, sig).is_ok();
            }
            return;
        }

        // 1. Validate context lengths and compute h_msg for valid items.
        let mut valid_idx = [0usize; GROUP];
        let mut n_valid = 0usize;
        let mut mds: [Array<u8, P::MD>; GROUP] = core::array::from_fn(|_| Array::default());
        let mut idx_trees = [0u64; GROUP];
        let mut idx_leaves = [0u32; GROUP];
        let mut pk_seeds = [[0u64; 4]; GROUP];

        out.fill(false);
        for (orig_i, &(vk, msg, ctx, sig)) in group.iter().enumerate() {
            let Ok(ctx_len) = u8::try_from(ctx.len()) else {
                continue;
            };
            let ctx_len_bytes = ctx_len.to_be_bytes();
            let ctx_msg: [&[&[u8]]; 2] = [&[&[0], &ctx_len_bytes, ctx], &[msg]];
            let digest = P::h_msg(&sig.randomizer, &vk.pk_seed, &vk.pk_root, &ctx_msg);
            let (md, idx_tree, idx_leaf) = split_digest::<P>(&digest);

            let s = n_valid;
            valid_idx[s] = orig_i;
            mds[s] = md.clone();
            idx_trees[s] = idx_tree;
            idx_leaves[s] = idx_leaf;
            load_words(&vk.pk_seed.0, &mut pk_seeds[s][..W]);
            n_valid += 1;
        }

        if n_valid == 0 {
            return;
        }
        if n_valid == 1 {
            let i = valid_idx[0];
            let (vk, msg, ctx, sig) = group[i];
            out[i] = vk.try_verify_with_context(msg, ctx, sig).is_ok();
            return;
        }

        let fb_f = B::get_par_f1600_first_block::<RATE, W>();
        let fb_h = B::get_par_f1600_first_block::<RATE, W>();
        let fb_iter = B::get_par_f1600_first_block_iter::<RATE, W, AT, CTR>();

        // 2. FORS leaf hashing + FORS Merkle climbs (streams).
        let k_trees = P::K::USIZE;
        let a_height = P::A::U32;
        let mut fors_indices: [Array<u16, P::K>; GROUP] =
            core::array::from_fn(|_| Array::default());
        for s in 0..n_valid {
            fors_indices[s] = base_2b::<P::K, P::A>(&mds[s]);
        }

        let mut fors_roots = [[[0u64; 4]; MAX_FORS_K]; GROUP];
        let total_fors = n_valid * k_trees;

        // 2a. Hash all FORS leaves F(PK.seed, ForsTree(h=0, leaf), sk_val) into fors_roots[s][t].
        {
            let mut block: Block<B> = core::array::from_fn(|_| Array::default());
            let mut digest: [Array<u64, B::ParLanesSize1600>; W] =
                core::array::from_fn(|_| Array::default());
            for l in 0..lanes_w {
                block[W + ADRS + W][l] = 0x1f;
                block[RATE - 1][l] ^= 0x80u64 << 56;
            }
            let mut stream = 0;
            while stream < total_fors {
                let n = (total_fors - stream).min(lanes_w);
                for l in 0..n {
                    let id = stream + l;
                    let s = id / k_trees;
                    let t = id % k_trees;
                    let sig = group[valid_idx[s]].3;
                    let leaf = (u32::try_from(t).expect("t fits u32") << a_height)
                        + u32::from(fors_indices[s][t]);
                    let mut adrs = ForsTree::new(idx_trees[s], idx_leaves[s]);
                    adrs.tree_height.set(0);
                    adrs.tree_index.set(leaf);
                    let mut aw = [0u64; ADRS];
                    load_words(adrs.as_ref(), &mut aw);
                    let mut mw = [0u64; 4];
                    load_words(&sig.fors_sig.0[t].sk, &mut mw[..W]);
                    for j in 0..W {
                        block[j][l] = pk_seeds[s][j];
                    }
                    for j in 0..ADRS {
                        block[W + j][l] = aw[j];
                    }
                    for j in 0..W {
                        block[W + ADRS + j][l] = mw[j];
                    }
                }
                fb_f(&block, &mut digest);
                for l in 0..n {
                    let id = stream + l;
                    let s = id / k_trees;
                    let t = id % k_trees;
                    for j in 0..W {
                        fors_roots[s][t][j] = digest[j][l];
                    }
                }
                stream += n;
            }
        }

        // 2b. Climb FORS Merkle paths as streams: each lane holds one (s, t) from height 1..=A.
        if a_height > 0 {
            #[derive(Clone, Copy)]
            struct ClimbLane {
                s: usize,
                t: usize,
                node_idx: u32,
                height: u32,
                active: bool,
            }
            let mut lane_state: Array<ClimbLane, B::ParLanesSize1600> =
                Array::from_fn(|_| ClimbLane {
                    s: 0,
                    t: 0,
                    node_idx: 0,
                    height: 0,
                    active: false,
                });
            let mut block: Block<B> = core::array::from_fn(|_| Array::default());
            let mut digest: [Array<u64, B::ParLanesSize1600>; W] =
                core::array::from_fn(|_| Array::default());
            for l in 0..lanes_w {
                block[W + ADRS + 2 * W][l] = 0x1f;
                block[RATE - 1][l] ^= 0x80u64 << 56;
            }

            let mut next_stream = 0usize;
            let load_stream = |l: usize,
                               id: usize,
                               lane_state: &mut Array<ClimbLane, B::ParLanesSize1600>,
                               block: &mut Block<B>| {
                let s = id / k_trees;
                let t = id % k_trees;
                let leaf = (u32::try_from(t).expect("t fits u32") << a_height)
                    + u32::from(fors_indices[s][t]);
                lane_state[l] = ClimbLane {
                    s,
                    t,
                    node_idx: leaf,
                    height: 0,
                    active: true,
                };
                for j in 0..W {
                    block[j][l] = pk_seeds[s][j];
                }
            };

            let mut active = 0usize;
            for l in 0..lanes_w {
                if next_stream < total_fors {
                    load_stream(l, next_stream, &mut lane_state, &mut block);
                    next_stream += 1;
                    active += 1;
                }
            }

            while active > 0 {
                for l in 0..lanes_w {
                    if !lane_state[l].active {
                        continue;
                    }
                    let st = lane_state[l];
                    let sig = group[valid_idx[st.s]].3;
                    let parent_idx = st.node_idx >> 1;
                    let is_right = (st.node_idx & 1) == 1;
                    let mut adrs = ForsTree::new(idx_trees[st.s], idx_leaves[st.s]);
                    adrs.tree_height.set(st.height + 1);
                    adrs.tree_index.set(parent_idx);
                    let mut aw = [0u64; ADRS];
                    load_words(adrs.as_ref(), &mut aw);
                    for j in 0..ADRS {
                        block[W + j][l] = aw[j];
                    }
                    let mut sib = [0u64; 4];
                    load_words(
                        &sig.fors_sig.0[st.t].auth[st.height as usize],
                        &mut sib[..W],
                    );
                    let cur = fors_roots[st.s][st.t];
                    let (left, right) = if is_right { (sib, cur) } else { (cur, sib) };
                    for j in 0..W {
                        block[W + ADRS + j][l] = left[j];
                        block[W + ADRS + W + j][l] = right[j];
                    }
                }
                fb_h(&block, &mut digest);
                for l in 0..lanes_w {
                    if !lane_state[l].active {
                        continue;
                    }
                    let st = &mut lane_state[l];
                    for j in 0..W {
                        fors_roots[st.s][st.t][j] = digest[j][l];
                    }
                    st.node_idx >>= 1;
                    st.height += 1;
                    if st.height == a_height {
                        if next_stream < total_fors {
                            load_stream(l, next_stream, &mut lane_state, &mut block);
                            next_stream += 1;
                        } else {
                            st.active = false;
                            active -= 1;
                        }
                    }
                }
            }
        }

        // 3. T_k: compress FORS roots per signature in lockstep.
        let mut fors_roots_adrs: [ForsRoots; GROUP] = core::array::from_fn(|s| {
            if s < n_valid {
                ForsTree::new(idx_trees[s], idx_leaves[s]).fors_roots()
            } else {
                ForsTree::new(0, 0).fors_roots()
            }
        });
        let _ = &mut fors_roots_adrs;
        let mut cur_node = [[0u64; 4]; GROUP];
        lockstep_t::<B, W, ForsRoots>(
            n_valid,
            &pk_seeds,
            &fors_roots_adrs,
            k_trees,
            |s, c| fors_roots[s][c],
            &mut cur_node,
        );

        // 4. Hypertree layers 0..D.
        let d_layers = P::D::USIZE;
        let h_prime = P::HPrime::U32;
        let leaf_mask = (1u64 << h_prime) - 1;
        let wots_len = 2 * P::N::USIZE + 3;

        let mut layer_trees = idx_trees;
        let mut layer_leaves = idx_leaves;
        let mut wots_pks = [[[0u64; 4]; MAX_WOTS_LEN]; GROUP];

        for layer in 0..d_layers {
            if layer > 0 {
                for s in 0..n_valid {
                    layer_leaves[s] = u32::try_from(layer_trees[s] & leaf_mask).expect("fits u32");
                    layer_trees[s] >>= h_prime;
                }
            }

            // 4a. Load WOTS+ sig values and counting-sort chains longest-first across the group.
            let mut starts = [[0u8; MAX_WOTS_LEN]; GROUP];
            let mut bucket_counts = [0usize; 16];
            for s in 0..n_valid {
                let mut msg_bytes = [0u8; 32];
                store_words(&cur_node[s][..W], &mut msg_bytes[..8 * W]);
                let len = wots_digits::<P>(&msg_bytes[..8 * W], &mut starts[s]);
                debug_assert_eq!(len, wots_len);
                let wots_sig = &group[valid_idx[s]].3.ht_sig.0[layer].sig;
                for c in 0..wots_len {
                    load_words(&wots_sig.0[c], &mut wots_pks[s][c][..W]);
                    let steps = usize::from(15 - starts[s][c]);
                    if steps > 0 {
                        bucket_counts[steps] += 1;
                    }
                }
            }

            let mut offsets = [0usize; 16];
            let mut total_active = 0usize;
            for steps in (1..=15).rev() {
                offsets[steps] = total_active;
                total_active += bucket_counts[steps];
            }
            let mut order = [0u16; GROUP * MAX_WOTS_LEN];
            let mut cursor = offsets;
            for (s, row) in starts.iter().enumerate().take(n_valid) {
                for (c, &start) in row.iter().enumerate().take(wots_len) {
                    let steps = usize::from(15 - start);
                    if steps > 0 {
                        let id = u16::try_from(s * wots_len + c).expect("fits u16");
                        order[cursor[steps]] = id;
                        cursor[steps] += 1;
                    }
                }
            }

            // Run WOTS+ chains using B2's first_block_iter for min_left steps between refills.
            if total_active > 0 {
                #[derive(Clone, Copy)]
                struct ChainSlot {
                    s: usize,
                    c: usize,
                    left: u8,
                    active: bool,
                }
                let mut slots: Array<ChainSlot, B::ParLanesSize1600> =
                    Array::from_fn(|_| ChainSlot {
                        s: 0,
                        c: 0,
                        left: 0,
                        active: false,
                    });
                let mut block: Block<B> = core::array::from_fn(|_| Array::default());
                for l in 0..lanes_w {
                    block[W + ADRS + W][l] = 0x1f;
                    block[RATE - 1][l] ^= 0x80u64 << 56;
                }

                let load_chain =
                    |l: usize,
                     id: u16,
                     slots: &mut Array<ChainSlot, B::ParLanesSize1600>,
                     block: &mut Block<B>,
                     wots_pks: &[[[u64; 4]; MAX_WOTS_LEN]; GROUP]| {
                        let idx = usize::from(id);
                        let s = idx / wots_len;
                        let c = idx % wots_len;
                        let start = starts[s][c];
                        let left = 15 - start;
                        slots[l] = ChainSlot {
                            s,
                            c,
                            left,
                            active: true,
                        };
                        let mut adrs = WotsHash::default();
                        adrs.layer_adrs
                            .set(u32::try_from(layer).expect("layer fits u32"));
                        adrs.tree_adrs_low.set(layer_trees[s]);
                        adrs.key_pair_adrs.set(layer_leaves[s]);
                        adrs.chain_adrs.set(u32::try_from(c).expect("c fits u32"));
                        adrs.hash_adrs.set(u32::from(start));
                        let mut aw = [0u64; ADRS];
                        load_words(adrs.as_ref(), &mut aw);
                        for j in 0..W {
                            block[j][l] = pk_seeds[s][j];
                        }
                        for j in 0..ADRS {
                            block[W + j][l] = aw[j];
                        }
                        for j in 0..W {
                            block[W + ADRS + j][l] = wots_pks[s][c][j];
                        }
                    };

                let mut next_pos = 0usize;
                let mut active = 0usize;
                for l in 0..lanes_w {
                    if next_pos < total_active {
                        load_chain(l, order[next_pos], &mut slots, &mut block, &wots_pks);
                        next_pos += 1;
                        active += 1;
                    }
                }

                while active > 0 {
                    let mut min_left = u8::MAX;
                    for l in 0..lanes_w {
                        if slots[l].active && slots[l].left < min_left {
                            min_left = slots[l].left;
                        }
                    }
                    // hash_adrs is big-endian u32 in bytes 28..32 (byte 31 = MSB of word W+3).
                    // Incrementing hash_adrs by 1 adds (1u64 << 56) to little-endian word W+3.
                    fb_iter(&mut block, 1u64 << 56, usize::from(min_left));

                    for l in 0..lanes_w {
                        if !slots[l].active {
                            continue;
                        }
                        slots[l].left -= min_left;
                        if slots[l].left == 0 {
                            let s = slots[l].s;
                            let c = slots[l].c;
                            for j in 0..W {
                                wots_pks[s][c][j] = block[W + ADRS + j][l];
                            }
                            if next_pos < total_active {
                                load_chain(l, order[next_pos], &mut slots, &mut block, &wots_pks);
                                next_pos += 1;
                            } else {
                                slots[l].active = false;
                                active -= 1;
                            }
                        }
                    }
                }
            }

            // 4b. T_len: compress WOTS+ public keys into XMSS leaf nodes in lockstep.
            let wots_pk_adrs: [WotsPk; GROUP] = core::array::from_fn(|s| {
                if s < n_valid {
                    let mut adrs = WotsHash::default();
                    adrs.layer_adrs
                        .set(u32::try_from(layer).expect("layer fits u32"));
                    adrs.tree_adrs_low.set(layer_trees[s]);
                    adrs.key_pair_adrs.set(layer_leaves[s]);
                    adrs.pk_adrs()
                } else {
                    WotsHash::default().pk_adrs()
                }
            });
            lockstep_t::<B, W, WotsPk>(
                n_valid,
                &pk_seeds,
                &wots_pk_adrs,
                wots_len,
                |s, c| wots_pks[s][c],
                &mut cur_node,
            );

            // 4c. Climb XMSS auth paths as streams across the group.
            if h_prime > 0 {
                let mut block: Block<B> = core::array::from_fn(|_| Array::default());
                let mut digest: [Array<u64, B::ParLanesSize1600>; W] =
                    core::array::from_fn(|_| Array::default());
                for l in 0..lanes_w {
                    block[W + ADRS + 2 * W][l] = 0x1f;
                    block[RATE - 1][l] ^= 0x80u64 << 56;
                }
                let mut base = 0;
                while base < n_valid {
                    let n = (n_valid - base).min(lanes_w);
                    let mut node_idx = [0u32; GROUP];
                    for l in 0..n {
                        let s = base + l;
                        node_idx[s] = layer_leaves[s];
                        for j in 0..W {
                            block[j][l] = pk_seeds[s][j];
                        }
                    }
                    for h in 0..h_prime {
                        for l in 0..n {
                            let s = base + l;
                            let parent_idx = node_idx[s] >> 1;
                            let is_right = (node_idx[s] & 1) == 1;
                            let mut wh = WotsHash::default();
                            wh.layer_adrs
                                .set(u32::try_from(layer).expect("layer fits u32"));
                            wh.tree_adrs_low.set(layer_trees[s]);
                            let mut ta = wh.tree_adrs();
                            ta.tree_height.set(h + 1);
                            ta.tree_index.set(parent_idx);
                            let mut aw = [0u64; ADRS];
                            load_words(ta.as_ref(), &mut aw);
                            for j in 0..ADRS {
                                block[W + j][l] = aw[j];
                            }
                            let mut sib = [0u64; 4];
                            load_words(
                                &group[valid_idx[s]].3.ht_sig.0[layer].auth[h as usize],
                                &mut sib[..W],
                            );
                            let cur = cur_node[s];
                            let (left, right) = if is_right { (sib, cur) } else { (cur, sib) };
                            for j in 0..W {
                                block[W + ADRS + j][l] = left[j];
                                block[W + ADRS + W + j][l] = right[j];
                            }
                        }
                        fb_h(&block, &mut digest);
                        for l in 0..n {
                            let s = base + l;
                            for j in 0..W {
                                cur_node[s][j] = digest[j][l];
                            }
                            node_idx[s] >>= 1;
                        }
                    }
                    base += n;
                }
            }
        }

        // 5. Compare final hypertree root against each verifying key's pk_root.
        for s in 0..n_valid {
            let orig_i = valid_idx[s];
            let mut root_bytes = [0u8; 32];
            store_words(&cur_node[s][..W], &mut root_bytes[..8 * W]);
            out[orig_i] = group[orig_i].0.pk_root.as_slice() == &root_bytes[..8 * W];
        }
    }
}

impl<P: ParameterSet + VerifyingKeyLen> BackendClosure for ShakeBatchVerify<'_, P> {
    fn call_once<B: Backend>(self) {
        let mut start = 0;
        while start < self.items.len() {
            let end = start + (self.items.len() - start).min(GROUP);
            let group = &self.items[start..end];
            let out = &mut self.ok[start..end];
            match P::N::USIZE {
                16 => Self::run_group::<B, 2, 6, 5>(group, out),
                24 => Self::run_group::<B, 3, 7, 6>(group, out),
                32 => Self::run_group::<B, 4, 8, 7>(group, out),
                _ => unreachable!("N is 16, 24, or 32"),
            }
            start = end;
        }
    }
}

/// Runs the SHAKE lane-sliced batch verifier over `items`, writing per-item results into `ok`.
pub(crate) fn verify_shake_batch_each<P: ParameterSet + VerifyingKeyLen>(
    items: &[BatchVerifyItem<'_, P>],
    ok: &mut [bool],
) {
    Keccak::new().with_backend(ShakeBatchVerify { items, ok });
}
