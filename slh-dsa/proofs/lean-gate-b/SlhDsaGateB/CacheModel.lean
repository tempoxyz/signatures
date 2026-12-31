import SlhDsaGateB.RustModel

/-!
# SLH-DSA Gate B — Lean Transcription of cache.rs, ht_sign_with_cache and parallel_sign.rs

Same trust boundary as RustModel.lean. Additionally:
- HypertreeCache fields are modeled as plain data (pk_seed, pk_root, layer_trees as flat lists);
  any value is allowed, so theorems about arbitrary caches cover corrupted or modified caches.
- Indexing tree_slice[off] in lookup_auth_and_root panics in Rust when out of range; the model
  reads with getElem! and every soundness theorem takes LookupWF (every returned node is an
  n-byte Array, as the Rust type Array<u8, P::N> guarantees) as its only cache hypothesis.
- precompute's write side (split_at_mut at level_offset) is modeled by appending the levels in
  order; level_offset is proven to be the start of each level (levelOffset_eq_sum).
- rayon's par_iter().map().collect() preserves job order (collect into Vec is ordered).
-/

namespace SlhDsaGateB.Rust

open Spec.Fips205

/-! ## cache.rs -/

/-- HypertreeCache::nodes_per_tree: 2^(H' + 1) - 1. -/
def nodesPerTree (p : Params) : Nat := (1 <<< (p.hp + 1)) - 1

/-- HypertreeCache::level_offset(height). -/
def levelOffset (p : Params) (height : Nat) : Nat := (1 <<< (p.hp + 1)) - (1 <<< (p.hp + 1 - height))

/-- precompute's leaf loop: while leaf < L { count = min(L - leaf, KEYS);
wots_pk_gen_many(sk_seed, adrs, leaf, leaves[leaf..leaf + count]); leaf += count }. -/
def leafLoop (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (L : Nat) : Nat → Nat → List Bytes
  | 0, _ => []
  | fuel + 1, leaf =>
    if leaf < L then
      let count := min (L - leaf) KEYS
      wotsPkGenMany p pkSeed skSeed adrs leaf count ++ leafLoop p pkSeed skSeed adrs L fuel (leaf + count)
    else []

/-- One flattened tree of precompute: level 0 leaves, then levels 1..=H' with h_many
(tree_height = level, tree_index = i). -/
def precomputeTree (p : Params) (pkSeed skSeed : Bytes) (layerIdx treeIdx : Nat) : List Bytes :=
  let adrs := { Adrs.zero with layer := layerIdx, tree := treeIdx }
  let leavesPerTree := 1 <<< p.hp
  let leaves := leafLoop p pkSeed skSeed adrs leavesPerTree leavesPerTree 0
  let t := treeAdrs adrs
  let lvls := (List.range p.hp).foldl (fun (lvls : List (List Bytes)) l =>
      lvls ++ [hLevel p pkSeed t (l + 1) 0 lvls.getLast!]) [leaves]
  lvls.flatten

/-- HypertreeCache { pk_seed, pk_root, layer_trees }. Index k of layer_trees is hypertree layer
D - 1 - k; each entry is the flat buffer of all trees of that layer. -/
structure HypertreeCache where
  pkSeed : Bytes
  pkRoot : Bytes
  layerTrees : List (List Bytes)

/-- HypertreeCache::precompute(sk_seed, pk_seed, pk_root, layers) (layers <= D asserted). -/
def precompute (p : Params) (skSeed pkSeed pkRoot : Bytes) (layers : Nat) : HypertreeCache :=
  { pkSeed, pkRoot,
    layerTrees := (List.range layers).map fun k =>
      (List.range (1 <<< (k * p.hp))).flatMap fun treeIdx =>
        precomputeTree p pkSeed skSeed (p.d - 1 - k) treeIdx }

/-- HypertreeCache::lookup_auth_and_root(layer, idx_tree, idx_leaf). -/
def lookupAuthAndRoot (p : Params) (c : HypertreeCache) (layer idxTree idxLeaf : Nat) :
    Option (List Bytes × Bytes) :=
  if p.d ≤ layer then none
  else
    match c.layerTrees[p.d - 1 - layer]? with
    | none => none
    | some trees =>
      let npt := nodesPerTree p
      let start := idxTree * npt
      if start + npt ≤ trees.length then
        let slice := (trees.drop start).take npt
        some ((List.range p.hp).map (fun h => slice[levelOffset p h + ((idxLeaf >>> h) ^^^ 1)]!),
          slice[npt - 1]!)
      else none

/-! ## hypertree.rs ht_sign_with_cache -/

/-- One iteration j of ht_sign_with_cache over the state (sig so far, root, idx_tree, idx_leaf). -/
def htCacheStep (p : Params) (pkSeed skSeed pkRoot : Bytes) (c : HypertreeCache)
    (st : List XmssSig × Bytes × Nat × Nat) (j : Nat) : Except Unit (List XmssSig × Bytes × Nat × Nat) :=
  let idxTree := if 0 < j then st.2.2.1 >>> p.hp else st.2.2.1
  let idxLeaf := if 0 < j then st.2.2.1 &&& ((1 <<< p.hp) - 1) else st.2.2.2
  let adrs := { Adrs.zero with layer := j, tree := idxTree, keypair := idxLeaf }
  let root := st.2.1
  let isTop := j + 1 = p.d
  match lookupAuthAndRoot p c j idxTree idxLeaf with
  | some (auth, cachedRoot) =>
    let xs : XmssSig := { sig := wotsSign p pkSeed root skSeed adrs, auth }
    let computed := xmssPkFromSig p pkSeed idxLeaf xs root adrs
    if computed ≠ cachedRoot ∨ (isTop ∧ computed ≠ pkRoot) then .error ()
    else .ok (st.1 ++ [xs], computed, idxTree, idxLeaf)
  | none =>
    let xs := xmssSign p pkSeed root skSeed idxLeaf adrs
    .ok (st.1 ++ [xs], (if ¬ isTop then xmssPkFromSig p pkSeed idxLeaf xs root adrs else root), idxTree, idxLeaf)

/-- ht_sign_with_cache(m, sk_seed, idx_tree, idx_leaf, pk_root, cache). -/
def htSignWithCache (p : Params) (pkSeed m skSeed : Bytes) (idxTree idxLeaf : Nat) (pkRoot : Bytes)
    (c : HypertreeCache) : Except Unit (List XmssSig) :=
  ((List.range p.d).foldlM (htCacheStep p pkSeed skSeed pkRoot c) ([], m, idxTree, idxLeaf)).map (·.1)

/-! ## signing_key.rs try_sign_with_cache_and_context -/

/-- SigningKey::precompute_hypertree(layers). -/
def SigningKey.precomputeHypertree (p : Params) (sk : SigningKey) (layers : Nat) : HypertreeCache :=
  precompute p sk.skSeed sk.pkSeed sk.pkRoot layers

/-- try_sign_with_cache_and_context(msg, ctx, opt_rand, cache). -/
def trySignWithCacheAndContext (p : Params) (batch : Bool) (sk : SigningKey) (msg ctx : Bytes)
    (optRand : Option Bytes) (c : HypertreeCache) : Except Unit Sig :=
  if 255 < ctx.length then .error ()
  else if randLenBad p optRand then .error ()
  else if c.pkSeed ≠ sk.pkSeed ∨ c.pkRoot ≠ sk.pkRoot then .error ()
  else
    let m := ctxMsg ctx msg
    let rand := optRand.getD sk.pkSeed
    let randomizer := PRFmsg p sk.skPrf rand m
    let digest := Hmsg p randomizer sk.pkSeed sk.pkRoot m
    let (md, idxTree, idxLeaf) := splitDigest p digest
    let adrs := forsTreeNew idxTree idxLeaf
    let forsSig := forsSign p sk.pkSeed batch md sk.skSeed adrs
    let forsPk := forsPkFromSig p sk.pkSeed forsSig md adrs
    match htSignWithCache p sk.pkSeed forsPk sk.skSeed idxTree idxLeaf sk.pkRoot c with
    | .error e => .error e
    | .ok htSig => .ok { randomizer, forsSig, htSig }


/-! ## parallel_sign.rs -/

/-- parallel_sign.rs: const XMSS_JOB_HEIGHT: u32 = 5. -/
def XMSS_JOB_HEIGHT : Nat := 5

/-- One "for _ in 1..d" iteration of compute_layer_coords over (coords, idx_tree). -/
def coordStep (p : Params) (st : List (Nat × Nat) × Nat) (_ : Nat) : List (Nat × Nat) × Nat :=
  let leaf := st.2 &&& ((1 <<< p.hp) - 1)
  let tree := st.2 >>> p.hp
  (st.1 ++ [(tree, leaf)], tree)

/-- compute_layer_coords(idx_tree, idx_leaf): (idx_tree, idx_leaf) of every hypertree layer. -/
def computeLayerCoords (p : Params) (idxTree idxLeaf : Nat) : List (Nat × Nat) :=
  ((List.range (p.d - 1)).foldl (coordStep p) ([(idxTree, idxLeaf)], idxTree)).1

/-- parallel_sign.rs enum Job. -/
inductive Job where
  | forsTree (treeIdx leafInTree : Nat)
  | xmssLowAuth (layer idxTree idxLeaf : Nat)
  | xmssSubtree (layer idxTree node : Nat)
  | wotsTable (layer idxTree idxLeaf : Nat)

/-- parallel_sign.rs enum JobOutput. -/
inductive JobOutput where
  | forsTree (mt : ForsMTSig)
  | xmssLowAuth (nodes : List Bytes)
  | xmssSubtree (node : Bytes)
  | wotsTable (table : List (List Bytes)) (pk : Bytes)

/-- The XmssSubtree jobs of one layer: for auth_height in XMSS_JOB_HEIGHT..H', the
2^(auth_height - 5) height-5 subtrees under the sibling node. -/
def subtreeJobs (p : Params) (layer idxTree idxLeaf : Nat) : List Job :=
  (List.range (p.hp - XMSS_JOB_HEIGHT)).flatMap fun ah' =>
    let ah := ah' + XMSS_JOB_HEIGHT
    let sibNode := (idxLeaf >>> ah) ^^^ 1
    let numSubtrees := 1 <<< (ah - XMSS_JOB_HEIGHT)
    let baseNode := sibNode <<< (ah - XMSS_JOB_HEIGHT)
    (List.range numSubtrees).map fun s => Job.xmssSubtree layer idxTree (baseNode + s)

/-- The jobs of one hypertree layer, in push order. -/
def layerJobs (p : Params) (layer idxTree idxLeaf : Nat) : List Job :=
  [Job.xmssLowAuth layer idxTree idxLeaf] ++ subtreeJobs p layer idxTree idxLeaf ++
    [Job.wotsTable layer idxTree idxLeaf]

/-- build_jobs(md, layer_coords). -/
def buildJobs (p : Params) (md : Bytes) (coords : List (Nat × Nat)) : List Job :=
  let indices := base2b md p.a p.k
  (List.range p.k).map (fun i => Job.forsTree i indices[i]!) ++
    (List.range coords.length).flatMap fun layer => layerJobs p layer coords[layer]!.1 coords[layer]!.2

/-- run_job(ht, sk_seed, fors_adrs, job). -/
def runJob (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (forsAdrs : Adrs) : Job → JobOutput
  | .forsTree treeIdx leafInTree =>
    .forsTree { sk := forsSkGen p pkSeed skSeed forsAdrs ((treeIdx <<< p.a) + leafInTree),
                auth := (List.range p.a).map fun j =>
                  forsNode p pkSeed skSeed batch forsAdrs j ((treeIdx <<< (p.a - j)) + ((leafInTree >>> j) ^^^ 1)) }
  | .xmssLowAuth layer idxTree idxLeaf =>
    let adrs := { Adrs.zero with layer := layer, tree := idxTree }
    let lowH := min p.hp XMSS_JOB_HEIGHT
    if 3 ≤ lowH then
      .xmssLowAuth (authFast3 p pkSeed skSeed idxLeaf adrs ++
        (List.range (lowH - 3)).map fun j => xmssNode p pkSeed skSeed ((idxLeaf >>> (j + 3)) ^^^ 1) (j + 3) adrs)
    else
      .xmssLowAuth ((List.range lowH).map fun j => xmssNode p pkSeed skSeed ((idxLeaf >>> j) ^^^ 1) j adrs)
  | .xmssSubtree layer idxTree node =>
    .xmssSubtree (xmssNode p pkSeed skSeed node XMSS_JOB_HEIGHT { Adrs.zero with layer := layer, tree := idxTree })
  | .wotsTable layer idxTree idxLeaf =>
    let r := wotsChainTable p pkSeed skSeed { Adrs.zero with layer := layer, tree := idxTree, keypair := idxLeaf }
    .wotsTable r.1 r.2

/-- The first k outputs must be ForsTree outputs (fors_sig.0[i] = mt), else Err. -/
def takeFors : Nat → List JobOutput → Except Unit (List ForsMTSig × List JobOutput)
  | 0, outs => .ok ([], outs)
  | k + 1, .forsTree mt :: outs => do
    let (ts, rest) ← takeFors k outs
    pure (mt :: ts, rest)
  | _ + 1, _ => .error ()

/-- Collect num_subtrees XmssSubtree outputs (level_nodes.push(n)), else Err. -/
def takeSubtrees : Nat → List JobOutput → Except Unit (List Bytes × List JobOutput)
  | 0, outs => .ok ([], outs)
  | k + 1, .xmssSubtree n :: outs => do
    let (ns, rest) ← takeSubtrees k outs
    pure (n :: ns, rest)
  | _ + 1, _ => .error ()

/-- The "while level_nodes.len() > 1" loop: cur_height += 1, cur_first >>= 1, parents with
h_many(tree_height = cur_height, tree_index = cur_first + i). -/
def combineLoop (p : Params) (pkSeed : Bytes) (t : Adrs) : Nat → Nat → Nat → List Bytes → List Bytes
  | 0, _, _, lvl => lvl
  | fuel + 1, h, first, lvl =>
    if 1 < lvl.length then combineLoop p pkSeed t fuel (h + 1) (first >>> 1) (hLevel p pkSeed t (h + 1) (first >>> 1) lvl)
    else lvl

/-- The high authentication nodes auth[XMSS_JOB_HEIGHT..H'] of one layer from the subtree outputs. -/
def highAuth (p : Params) (pkSeed : Bytes) (t : Adrs) (idxLeaf : Nat) :
    Nat → List JobOutput → Except Unit (List Bytes × List JobOutput)
  | 0, outs => .ok ([], outs)
  | n + 1, outs => do
    -- auth_height = H' - (n + 1) + XMSS_JOB_HEIGHT counts up
    let ah := p.hp - (n + 1)
    let sibNode := (idxLeaf >>> ah) ^^^ 1
    let numSubtrees := 1 <<< (ah - XMSS_JOB_HEIGHT)
    let (levelNodes, rest) ← takeSubtrees numSubtrees outs
    let lvl := combineLoop p pkSeed t (ah - XMSS_JOB_HEIGHT) XMSS_JOB_HEIGHT (sibNode <<< (ah - XMSS_JOB_HEIGHT)) levelNodes
    match lvl.getLast? with
    | none => .error ()
    | some node => do
      let (more, rest') ← highAuth p pkSeed t idxLeaf n rest
      pure (node :: more, rest')

/-- One iteration of the assembly loop over layer_coords. -/
def assembleLayer (p : Params) (pkSeed : Bytes) (st : List XmssSig × Bytes × List JobOutput)
    (layer : Nat) (coord : Nat × Nat) : Except Unit (List XmssSig × Bytes × List JobOutput) :=
  match st.2.2 with
  | .xmssLowAuth lowNodes :: rest => do
    let adrs := { Adrs.zero with layer := layer, tree := coord.1 }
    let treeA := treeAdrs adrs
    let (high, rest) ← highAuth p pkSeed treeA coord.2 (p.hp - XMSS_JOB_HEIGHT) rest
    let auth := lowNodes ++ high
    match rest with
    | .wotsTable table wotsPk :: rest =>
      let wotsSig := wotsSignFromTable p st.2.1 table
      let xs : XmssSig := { sig := wotsSig, auth }
      let root := if layer + 1 < p.d then climbR p pkSeed treeA auth wotsPk coord.2 p.hp else st.2.1
      pure (st.1 ++ [xs], root, rest)
    | _ => .error ()
  | _ => .error ()

/-- try_sign_parallel_with_context(msg, ctx, opt_rand); rayon's ordered collect is modeled as
jobs.map run_job. -/
def trySignParallelWithContext (p : Params) (batch : Bool) (sk : SigningKey) (msg ctx : Bytes)
    (optRand : Option Bytes) : Except Unit Sig :=
  if 255 < ctx.length then .error ()
  else if randLenBad p optRand then .error ()
  else
    let m := ctxMsg ctx msg
    let rand := optRand.getD sk.pkSeed
    let randomizer := PRFmsg p sk.skPrf rand m
    let digest := Hmsg p randomizer sk.pkSeed sk.pkRoot m
    let (md, idxTree, idxLeaf) := splitDigest p digest
    let forsAdrs := forsTreeNew idxTree idxLeaf
    let coords := computeLayerCoords p idxTree idxLeaf
    let jobs := buildJobs p md coords
    let collected := jobs.map (runJob p sk.pkSeed sk.skSeed batch forsAdrs)
    match takeFors p.k collected with
    | .error e => .error e
    | .ok (forsSig, rest) =>
      let forsPk := forsPkFromSig p sk.pkSeed forsSig md forsAdrs
      match (List.range coords.length).foldlM (fun st layer => assembleLayer p sk.pkSeed st layer coords[layer]!)
          ([], forsPk, rest) with
      | .error e => .error e
      | .ok (htSig, _, _) => .ok { randomizer, forsSig, htSig }

end SlhDsaGateB.Rust
