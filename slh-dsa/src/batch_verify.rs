//! Zero-allocation multi-signature SHAKE batch verification with per-item boolean results.
//!
//! Processes signatures in groups of up to 16, keeping intermediate hashes in Keccak `u64` words:
//! - FORS leaf hashes and FORS/XMSS Merkle auth-path climbs run as lane-fed streams;
//! - WOTS+ chains are counting-sorted longest-first across the group and advanced using
//!   `Backend::get_par_f1600_first_block_iter` for the minimum remaining steps between refills;
//! - `T_k` (FORS roots) and `T_len` (WOTS+ PK) absorb in lockstep on lane-sliced full states.

use crate::address::{Address, ForsRoots, ForsTree, WotsHash, WotsPk};
use crate::hashes::{ADRS, Block, RATE, advance_chains, first_block, load, permute_lanes, store};
use crate::signature_encoding::Signature;
use crate::util::{base_2b, split_digest};
use crate::verifying_key::VerifyingKey;
use crate::{ParameterSet, VerifyingKeyLen};
use hybrid_array::Array;
use keccak::{Backend, BackendClosure, Keccak, ParLanes1600};
use typenum::Unsigned;

const GROUP: usize = 16;
/// Maximum WOTS+ length across FIPS 205 (67 for N=32).
const MAX_WOTS_LEN: usize = 67;
/// Maximum FORS tree count across FIPS 205 (35 for 256f).
const MAX_FORS_K: usize = 35;

pub(crate) type BatchVerifyItem<'a, P> =
    (&'a VerifyingKey<P>, &'a [u8], &'a [u8], &'a Signature<P>);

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

/// Copy one contiguous input into the word-major block.
#[inline]
fn write_lane<B: Backend>(block: &mut Block<B>, l: usize, offset: usize, words: &[u64]) {
    for j in 0..words.len() {
        block[offset + j][l] = words[j];
    }
}

/// Read a lane from a digest or from the in-place chain block.
#[inline]
fn read_lane<B: Backend>(rows: &[Array<u64, B::ParLanesSize1600>], l: usize, words: &mut [u64]) {
    for j in 0..words.len() {
        words[j] = rows[j][l];
    }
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
    let lanes_w = B::ParLanesSize1600::USIZE;

    let mut base = 0;
    while base < count {
        let n = (count - base).min(lanes_w);
        let mut lanes: ParLanes1600<B> = core::array::from_fn(|_| Array::default());
        // The seed and address fit in the first block for all parameter sets.
        for l in 0..n {
            let s = base + l;
            let mut address = [0u64; ADRS];
            load(adrs_list[s].as_ref(), &mut address);
            for k in 0..W {
                lanes[k][l] = pk_seeds[s][k];
            }
            for k in 0..ADRS {
                lanes[W + k][l] = address[k];
            }
        }
        let mut pos = W + ADRS;
        // Message chunks (num_chunks * W words)
        for c in 0..num_chunks {
            let mut chunk_words = [[0u64; 4]; GROUP];
            for s in base..base + n {
                chunk_words[s] = get_chunk(s, c);
            }
            for k in 0..W {
                for l in 0..n {
                    lanes[pos][l] ^= chunk_words[base + l][k];
                }
                pos += 1;
                if pos == RATE {
                    permute_lanes::<B>(&mut lanes);
                    pos = 0;
                }
            }
        }

        // SHAKE256 padding: 0x1f at pos, 0x80 at byte 135 (word RATE - 1, bit 63)
        for l in 0..n {
            lanes[pos][l] ^= 0x1f;
            lanes[RATE - 1][l] ^= 0x80u64 << 56;
        }
        permute_lanes::<B>(&mut lanes);

        for l in 0..n {
            read_lane::<B>(&lanes, l, &mut out[base + l][..W]);
        }
        base += n;
    }
}

type Nodes = [[u64; 4]; GROUP];
type WotsKeys = [[[u64; 4]; MAX_WOTS_LEN]; GROUP];

/// Coordinates of the active signatures, indexed in compacted order.
/// Only the tree and leaf indices change between hypertree layers.
#[derive(Default)]
struct GroupState {
    count: usize,
    valid_idx: [usize; GROUP],
    idx_trees: [u64; GROUP],
    idx_leaves: [u32; GROUP],
    pk_seeds: Nodes,
}

struct ShakeBatchVerify<'a, P: ParameterSet + VerifyingKeyLen> {
    items: &'a [BatchVerifyItem<'a, P>],
    ok: &'a mut [bool],
}

impl<P: ParameterSet + VerifyingKeyLen> ShakeBatchVerify<'_, P> {
    #[allow(clippy::large_stack_arrays)]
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

        // Validate context lengths and compute h_msg for valid items.
        let mut state = GroupState::default();
        let mut mds: [Array<u8, P::MD>; GROUP] = core::array::from_fn(|_| Array::default());

        out.fill(false);
        for (orig_i, &(vk, msg, ctx, sig)) in group.iter().enumerate() {
            let Ok(ctx_len) = u8::try_from(ctx.len()) else {
                continue;
            };
            let ctx_len_bytes = ctx_len.to_be_bytes();
            let ctx_msg: [&[&[u8]]; 2] = [&[&[0], &ctx_len_bytes, ctx], &[msg]];
            let digest = P::h_msg(&sig.randomizer, &vk.pk_seed, &vk.pk_root, &ctx_msg);
            let (md, idx_tree, idx_leaf) = split_digest::<P>(&digest);

            let s = state.count;
            state.valid_idx[s] = orig_i;
            mds[s] = md.clone();
            state.idx_trees[s] = idx_tree;
            state.idx_leaves[s] = idx_leaf;
            load(&vk.pk_seed.0, &mut state.pk_seeds[s][..W]);
            state.count += 1;
        }

        if state.count == 0 {
            return;
        }
        if state.count == 1 {
            let i = state.valid_idx[0];
            let (vk, msg, ctx, sig) = group[i];
            out[i] = vk.try_verify_with_context(msg, ctx, sig).is_ok();
            return;
        }

        let mut cur_node = Self::fors_public_keys::<B, W>(group, &state, &mds);
        let h_prime = P::HPrime::U32;
        let leaf_mask = (1u64 << h_prime) - 1;
        let mut wots_pks = [[[0u64; 4]; MAX_WOTS_LEN]; GROUP];
        for layer in 0..P::D::USIZE {
            if layer > 0 {
                for s in 0..state.count {
                    state.idx_leaves[s] =
                        u32::try_from(state.idx_trees[s] & leaf_mask).expect("fits u32");
                    state.idx_trees[s] >>= h_prime;
                }
            }
            Self::wots_leaves::<B, W, AT, CTR>(group, &state, layer, &mut wots_pks, &mut cur_node);
            Self::climb_xmss::<B, W>(group, &state, layer, &mut cur_node);
        }

        // Compare final hypertree root against each verifying key's pk_root.
        for s in 0..state.count {
            let orig_i = state.valid_idx[s];
            let mut root_bytes = [0u8; 32];
            store(&cur_node[s][..W], &mut root_bytes[..8 * W]);
            out[orig_i] = group[orig_i].0.pk_root.as_slice() == &root_bytes[..8 * W];
        }
    }

    /// Recover the FORS public key for each valid item.
    #[allow(clippy::too_many_lines, clippy::large_stack_arrays)]
    fn fors_public_keys<B: Backend, const W: usize>(
        group: &[BatchVerifyItem<'_, P>],
        state: &GroupState,
        mds: &[Array<u8, P::MD>; GROUP],
    ) -> Nodes {
        let lanes_w = B::ParLanesSize1600::USIZE;
        let k_trees = P::K::USIZE;
        let a_height = P::A::U32;
        let mut fors_indices: [Array<u16, P::K>; GROUP] =
            core::array::from_fn(|_| Array::default());
        for s in 0..state.count {
            fors_indices[s] = base_2b::<P::K, P::A>(&mds[s]);
        }

        let mut fors_roots = [[[0u64; 4]; MAX_FORS_K]; GROUP];
        let total_fors = state.count * k_trees;

        // Hash all FORS leaves F(PK.seed, ForsTree(h=0, leaf), sk_val) into fors_roots[s][t].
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
                    let leaf = (u32::try_from(t).expect("t fits u32") << a_height)
                        + u32::from(fors_indices[s][t]);
                    let mut adrs = ForsTree::new(state.idx_trees[s], state.idx_leaves[s]);
                    adrs.tree_height.set(0);
                    adrs.tree_index.set(leaf);
                    let mut aw = [0u64; ADRS];
                    load(adrs.as_ref(), &mut aw);
                    let mut mw = [0u64; 4];
                    load(&group[state.valid_idx[s]].3.fors_sig.0[t].sk, &mut mw[..W]);
                    write_lane::<B>(&mut block, l, 0, &state.pk_seeds[s][..W]);
                    write_lane::<B>(&mut block, l, W, &aw);
                    write_lane::<B>(&mut block, l, W + ADRS, &mw[..W]);
                }
                first_block::<B, W>(&block, &mut digest);
                for l in 0..n {
                    let id = stream + l;
                    let s = id / k_trees;
                    let t = id % k_trees;
                    read_lane::<B>(&digest, l, &mut fors_roots[s][t][..W]);
                }
                stream += n;
            }
        }

        // Climb FORS Merkle paths as streams: each lane holds one (s, t) from height 1..=A.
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
                write_lane::<B>(block, l, 0, &state.pk_seeds[s][..W]);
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
                    let parent_idx = st.node_idx >> 1;
                    let is_right = (st.node_idx & 1) == 1;
                    let mut adrs = ForsTree::new(state.idx_trees[st.s], state.idx_leaves[st.s]);
                    adrs.tree_height.set(st.height + 1);
                    adrs.tree_index.set(parent_idx);
                    let mut aw = [0u64; ADRS];
                    load(adrs.as_ref(), &mut aw);
                    write_lane::<B>(&mut block, l, W, &aw);
                    let mut sib = [0u64; 4];
                    load(
                        &group[state.valid_idx[st.s]].3.fors_sig.0[st.t].auth[st.height as usize],
                        &mut sib[..W],
                    );
                    let cur = fors_roots[st.s][st.t];
                    let (left, right) = if is_right { (sib, cur) } else { (cur, sib) };
                    write_lane::<B>(&mut block, l, W + ADRS, &left[..W]);
                    write_lane::<B>(&mut block, l, W + ADRS + W, &right[..W]);
                }
                first_block::<B, W>(&block, &mut digest);
                for l in 0..lanes_w {
                    if !lane_state[l].active {
                        continue;
                    }
                    let st = &mut lane_state[l];
                    read_lane::<B>(&digest, l, &mut fors_roots[st.s][st.t][..W]);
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

        // T_k: compress FORS roots per signature in lockstep.
        let fors_roots_adrs: [ForsRoots; GROUP] = core::array::from_fn(|s| {
            if s < state.count {
                ForsTree::new(state.idx_trees[s], state.idx_leaves[s]).fors_roots()
            } else {
                ForsTree::new(0, 0).fors_roots()
            }
        });
        let mut cur_node = [[0u64; 4]; GROUP];
        lockstep_t::<B, W, ForsRoots>(
            state.count,
            &state.pk_seeds,
            &fors_roots_adrs,
            k_trees,
            |s, c| fors_roots[s][c],
            &mut cur_node,
        );

        cur_node
    }

    /// Recover WOTS+ public keys and compress them into the leaves of one XMSS layer.
    #[allow(clippy::too_many_lines)]
    fn wots_leaves<B: Backend, const W: usize, const AT: usize, const CTR: usize>(
        group: &[BatchVerifyItem<'_, P>],
        state: &GroupState,
        layer: usize,
        wots_pks: &mut WotsKeys,
        cur_node: &mut Nodes,
    ) {
        let lanes_w = B::ParLanesSize1600::USIZE;
        let wots_len = 2 * P::N::USIZE + 3;
        // Load WOTS+ sig values and counting-sort chains longest-first across the group.
        let mut starts = [[0u8; MAX_WOTS_LEN]; GROUP];
        let mut bucket_counts = [0usize; 16];
        for s in 0..state.count {
            let mut msg_bytes = [0u8; 32];
            store(&cur_node[s][..W], &mut msg_bytes[..8 * W]);
            let len = wots_digits::<P>(&msg_bytes[..8 * W], &mut starts[s]);
            debug_assert_eq!(len, wots_len);
            for c in 0..wots_len {
                load(
                    &group[state.valid_idx[s]].3.ht_sig.0[layer].sig.0[c],
                    &mut wots_pks[s][c][..W],
                );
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
        #[allow(clippy::needless_range_loop)]
        for s in 0..state.count {
            for c in 0..wots_len {
                let steps = usize::from(15 - starts[s][c]);
                if steps > 0 {
                    let id = u16::try_from(s * wots_len + c).expect("fits u16");
                    order[cursor[steps]] = id;
                    cursor[steps] += 1;
                }
            }
        }

        // Run WOTS+ chains up to the next lane refill.
        if total_active > 0 {
            #[derive(Clone, Copy)]
            struct ChainSlot {
                s: usize,
                c: usize,
                left: u8,
                active: bool,
            }
            let mut slots: Array<ChainSlot, B::ParLanesSize1600> = Array::from_fn(|_| ChainSlot {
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

            let load_chain = |l: usize,
                              id: u16,
                              slots: &mut Array<ChainSlot, B::ParLanesSize1600>,
                              block: &mut Block<B>,
                              wots_pks: &WotsKeys| {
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
                adrs.tree_adrs_low.set(state.idx_trees[s]);
                adrs.key_pair_adrs.set(state.idx_leaves[s]);
                adrs.chain_adrs.set(u32::try_from(c).expect("c fits u32"));
                adrs.hash_adrs.set(u32::from(start));
                let mut aw = [0u64; ADRS];
                load(adrs.as_ref(), &mut aw);
                write_lane::<B>(block, l, 0, &state.pk_seeds[s][..W]);
                write_lane::<B>(block, l, W, &aw);
                write_lane::<B>(block, l, W + ADRS, &wots_pks[s][c][..W]);
            };

            let mut next_pos = 0usize;
            let mut active = 0usize;
            for l in 0..lanes_w {
                if next_pos < total_active {
                    load_chain(l, order[next_pos], &mut slots, &mut block, wots_pks);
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
                advance_chains::<B, W, AT, CTR>(&mut block, u32::from(min_left));

                for l in 0..lanes_w {
                    if !slots[l].active {
                        continue;
                    }
                    slots[l].left -= min_left;
                    if slots[l].left == 0 {
                        let s = slots[l].s;
                        let c = slots[l].c;
                        read_lane::<B>(&block[W + ADRS..], l, &mut wots_pks[s][c][..W]);
                        if next_pos < total_active {
                            load_chain(l, order[next_pos], &mut slots, &mut block, wots_pks);
                            next_pos += 1;
                        } else {
                            slots[l].active = false;
                            active -= 1;
                        }
                    }
                }
            }
        }

        // T_len: compress WOTS+ public keys into XMSS leaf nodes in lockstep.
        let wots_pk_adrs: [WotsPk; GROUP] = core::array::from_fn(|s| {
            if s < state.count {
                let mut adrs = WotsHash::default();
                adrs.layer_adrs
                    .set(u32::try_from(layer).expect("layer fits u32"));
                adrs.tree_adrs_low.set(state.idx_trees[s]);
                adrs.key_pair_adrs.set(state.idx_leaves[s]);
                adrs.pk_adrs()
            } else {
                WotsHash::default().pk_adrs()
            }
        });
        lockstep_t::<B, W, WotsPk>(
            state.count,
            &state.pk_seeds,
            &wots_pk_adrs,
            wots_len,
            |s, c| wots_pks[s][c],
            cur_node,
        );
    }

    /// Climb all authentication paths at this layer in lockstep.
    fn climb_xmss<B: Backend, const W: usize>(
        group: &[BatchVerifyItem<'_, P>],
        state: &GroupState,
        layer: usize,
        cur_node: &mut Nodes,
    ) {
        let lanes_w = B::ParLanesSize1600::USIZE;
        let h_prime = P::HPrime::U32;
        if h_prime > 0 {
            let mut block: Block<B> = core::array::from_fn(|_| Array::default());
            let mut digest: [Array<u64, B::ParLanesSize1600>; W] =
                core::array::from_fn(|_| Array::default());
            for l in 0..lanes_w {
                block[W + ADRS + 2 * W][l] = 0x1f;
                block[RATE - 1][l] ^= 0x80u64 << 56;
            }
            let mut base = 0;
            while base < state.count {
                let n = (state.count - base).min(lanes_w);
                let mut node_idx = [0u32; GROUP];
                for l in 0..n {
                    let s = base + l;
                    node_idx[s] = state.idx_leaves[s];
                    write_lane::<B>(&mut block, l, 0, &state.pk_seeds[s][..W]);
                }
                for h in 0..h_prime {
                    for l in 0..n {
                        let s = base + l;
                        let parent_idx = node_idx[s] >> 1;
                        let is_right = (node_idx[s] & 1) == 1;
                        let mut wh = WotsHash::default();
                        wh.layer_adrs
                            .set(u32::try_from(layer).expect("layer fits u32"));
                        wh.tree_adrs_low.set(state.idx_trees[s]);
                        let mut ta = wh.tree_adrs();
                        ta.tree_height.set(h + 1);
                        ta.tree_index.set(parent_idx);
                        let mut aw = [0u64; ADRS];
                        load(ta.as_ref(), &mut aw);
                        write_lane::<B>(&mut block, l, W, &aw);
                        let mut sib = [0u64; 4];
                        load(
                            &group[state.valid_idx[s]].3.ht_sig.0[layer].auth[h as usize],
                            &mut sib[..W],
                        );
                        let cur = cur_node[s];
                        let (left, right) = if is_right { (sib, cur) } else { (cur, sib) };
                        write_lane::<B>(&mut block, l, W + ADRS, &left[..W]);
                        write_lane::<B>(&mut block, l, W + ADRS + W, &right[..W]);
                    }
                    first_block::<B, W>(&block, &mut digest);
                    for l in 0..n {
                        let s = base + l;
                        read_lane::<B>(&digest, l, &mut cur_node[s][..W]);
                        node_idx[s] >>= 1;
                    }
                }
                base += n;
            }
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
