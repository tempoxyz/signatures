import Spec.Fips205

/-!
# SLH-DSA Gate B — Lean Transcription of the Shipped Rust Signing Code

A line-by-line functional transcription of the signing-side control flow of the shipped crate:

- slh-dsa/src/wots.rs: wots_pk_gen_many, wots_pk_gen_indexed, wots_sign, wots_pk_from_sig,
  wots_chain_table, wots_sign_from_table
- slh-dsa/src/xmss.rs: xmss_subtree (BATCH_HEIGHT = KEYS.trailing_zeros() = 3),
  xmss_node_bottom_up, xmss_node, xmss_auth_path (three-level fast path), xmss_sign,
  xmss_pk_from_sig (idx >> 1 / idx & 1 climb)
- slh-dsa/src/hypertree.rs: ht_sign (top-layer root skipped)
- slh-dsa/src/fors.rs: fors_sk_gen, fors_leaf, fors_subtree (BATCH_HEIGHT = 5),
  fors_node_bottom_up (MAX_FORS_BU = 8), fors_node (batch_fors_subtrees() as a parameter),
  fors_sign, fors_pk_from_sig (level-outer, tree-inner loop)
- slh-dsa/src/util.rs: split_digest (mask with checked_shl / wrapping_sub)
- slh-dsa/src/signing_key.rs: from_seed_parts, to_bytes, raw_slh_sign_internal,
  raw_try_sign_with_context
- slh-dsa/src/signature_encoding.rs: Signature::to_bytes (R || FORS || HT)

Trust boundary (modeling assumptions, stated once):
1. The per-backend hash primitives (self.f / h / t / prf_sk / prf_msg / h_msg and their batch
   forms f_many / h_many / t_many / prf_sk_many / f_chains) compute the FIPS 205 tweakable hashes
   Spec.Fips205.{F, H, T, PRF, PRFmsg, Hmsg} elementwise. Batch APIs are modeled as their
   elementwise meaning (List.map over the batch index); the flat key-major index
   i -> (i / len, i % len) of wots_pk_gen_many is modeled as nested maps.
2. Rust address structs map to Spec.Fips205.Adrs field-for-field (WotsHash, WotsPrf, WotsPk,
   HashTree, ForsTree, ForsPrf, ForsRoots); prf_adrs / pk_adrs / tree_adrs / fors_roots are
   the explicit field updates below.
3. Fixed-width integers (u16/u32/u64/usize) are modeled as Nat. All values stay below
   2^32 (indices < 2^h' and < k * 2^a) except idx_tree, which split_digest masks into u64.
4. base_2b and the WOTS+ checksum computation are Spec.Fips205.base2b / wotsDigits.
5. Hybrid arrays are lists of exactly the declared length; stale slots of the fixed-size
   scratch arrays (nodes[count..]) are never read and are not modeled.
-/

namespace SlhDsaGateB.Rust

open Spec.Fips205

/-! ## Constants and address helpers -/

/-- wots.rs: const W: u32 = 16. -/
def W : Nat := 16
/-- wots.rs: pub(crate) const KEYS: usize = 8. -/
def KEYS : Nat := 8
/-- xmss.rs: const BATCH_HEIGHT: u32 = KEYS.trailing_zeros(). -/
def XMSS_BATCH_HEIGHT : Nat := 3
/-- fors.rs: const BATCH_HEIGHT: u32 = 5. -/
def FORS_BATCH_HEIGHT : Nat := 5
/-- fors.rs: const MAX_FORS_BU: u32 = 8. -/
def MAX_FORS_BU : Nat := 8

/-- address.rs WotsHash::prf_adrs. -/
def prfAdrs (a : Adrs) : Adrs := { a with typ := WOTS_PRF, word2 := 0, word3 := 0 }
/-- address.rs WotsHash::pk_adrs. -/
def pkAdrs (a : Adrs) : Adrs := { a with typ := WOTS_PK, word2 := 0, word3 := 0 }
/-- address.rs WotsHash::tree_adrs. -/
def treeAdrs (a : Adrs) : Adrs := { a with typ := TREE, keypair := 0, word2 := 0, word3 := 0 }
/-- address.rs ForsTree::new(tree_adrs_low, key_pair_adrs). -/
def forsTreeNew (idxTree idxLeaf : Nat) : Adrs :=
  { Adrs.zero with tree := idxTree, typ := FORS_TREE, keypair := idxLeaf }
/-- address.rs ForsTree::prf_adrs. -/
def forsPrfAdrs (a : Adrs) : Adrs := { a with layer := 0, typ := FORS_PRF, word2 := 0 }
/-- address.rs ForsTree::fors_roots. -/
def forsRootsAdrs (a : Adrs) : Adrs := { a with layer := 0, typ := FORS_ROOTS, word2 := 0, word3 := 0 }

/-! ## WOTS+ (wots.rs) -/

/-- The public key of one WOTS+ key pair as computed inside wots_pk_gen_many /
wots_pk_gen_indexed: prf_sk_many over prf_adrs, f_chains from 0 for W - 1 steps, t_many. -/
def wotsKeyPk (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (kp : Nat) : Bytes :=
  let a := { adrs with keypair := kp }
  let keys := (List.range p.len).map fun ch =>
    chain p (PRF p pkSeed skSeed { prfAdrs a with word2 := ch }) 0 (W - 1) pkSeed { a with word2 := ch }
  T p pkSeed (pkAdrs a) keys.flatten

/-- wots_pk_gen_many(sk_seed, adrs, first, pk[..count]). -/
def wotsPkGenMany (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (first count : Nat) : List Bytes :=
  (List.range count).map fun k => wotsKeyPk p pkSeed skSeed adrs (first + k)

/-- wots_pk_gen_indexed(sk_seed, adrs, key_indices, pk). -/
def wotsPkGenIndexed (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (idxs : List Nat) : List Bytes :=
  idxs.map fun k => wotsKeyPk p pkSeed skSeed adrs k

/-- wots_sign(m, sk_seed, adrs): prf_sk_many then f_chains(start = 0, steps = msg || csum). -/
def wotsSign (p : Params) (pkSeed : Bytes) (m skSeed : Bytes) (adrs : Adrs) : List Bytes :=
  let digits := wotsDigits p m
  (List.range p.len).map fun i =>
    chain p (PRF p pkSeed skSeed { prfAdrs adrs with word2 := i }) 0 digits[i]! pkSeed { adrs with word2 := i }

/-- wots_pk_from_sig(sig, m, adrs): f_chains(start = digits, steps = W - 1 - digits), then t. -/
def wotsPkFromSig (p : Params) (pkSeed : Bytes) (sig : List Bytes) (m : Bytes) (adrs : Adrs) : Bytes :=
  let digits := wotsDigits p m
  let tmp := (List.range p.len).map fun i =>
    chain p sig[i]! digits[i]! (W - 1 - digits[i]!) pkSeed { adrs with word2 := i }
  T p pkSeed (pkAdrs adrs) tmp.flatten

/-- wots_chain_table initialisation: cur = prf_sk_many(...), table[i][0] = cur[i]. -/
def wotsChainInit (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) : List (List Bytes) × List Bytes :=
  let cur0 := (List.range p.len).map fun i => PRF p pkSeed skSeed { prfAdrs adrs with word2 := i }
  ((List.range p.len).map fun i => [cur0[i]!], cur0)

/-- One "for step in 0..(W - 1)" iteration of wots_chain_table: f_chains(start = step, steps = 1),
then table[i][step + 1] = cur[i]. -/
def wotsChainStep (p : Params) (pkSeed : Bytes) (adrs : Adrs) (st : List (List Bytes) × List Bytes) (step : Nat) :
    List (List Bytes) × List Bytes :=
  let cur := (List.range p.len).map fun i => chain p st.2[i]! step 1 pkSeed { adrs with word2 := i }
  ((List.range p.len).map fun i => st.1[i]! ++ [cur[i]!], cur)

/-- wots_chain_table(sk_seed, adrs): table[i][s] is chain i after s steps (s in 0..W),
built one f_chains step at a time; pk is t over the final chain values. -/
def wotsChainTable (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) : List (List Bytes) × Bytes :=
  let st := (List.range (W - 1)).foldl (wotsChainStep p pkSeed adrs) (wotsChainInit p pkSeed skSeed adrs)
  (st.1, T p pkSeed (pkAdrs adrs) st.2.flatten)

/-- wots_sign_from_table(m, table): sig[i] = table[i][digit_i]. -/
def wotsSignFromTable (p : Params) (m : Bytes) (table : List (List Bytes)) : List Bytes :=
  let digits := wotsDigits p m
  (List.range p.len).map fun i => table[i]![digits[i]!]!

/-! ## Merkle level computation (h_many over a level) -/

/-- One h_many level: parents[i] = H(adrs{tree_height = level, tree_index = first + i},
nodes[2i] || nodes[2i + 1]) for i < nodes.len() / 2. -/
def hLevel (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (level first : Nat) (nodes : List Bytes) :
    List Bytes :=
  (List.range (nodes.length / 2)).map fun i =>
    H p pkSeed { tadrs with word2 := level, word3 := first + i } (nodes[2 * i]! ++ nodes[2 * i + 1]!)

/-- The "for level in (base+1)..=height" loop shared by xmss_subtree, xmss_node_bottom_up,
fors_subtree, fors_node_bottom_up and HypertreeCache::precompute: level base + l + 1 uses
first = node << (height - level). -/
def levels (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (node base cnt : Nat) (nodes : List Bytes) :
    List Bytes :=
  (List.range cnt).foldl (fun nodes l =>
    hLevel p pkSeed tadrs (base + l + 1) (node <<< (cnt - (l + 1))) nodes) nodes

/-! ## XMSS (xmss.rs) -/

/-- xmss_subtree(sk_seed, node, height, adrs). -/
def xmssSubtree (p : Params) (pkSeed skSeed : Bytes) (node height : Nat) (adrs : Adrs) : Bytes :=
  let leaves := wotsPkGenMany p pkSeed skSeed adrs (node <<< height) (1 <<< height)
  (levels p pkSeed (treeAdrs adrs) node 0 height leaves)[0]!

/-- xmss_node_bottom_up(sk_seed, node, height, adrs). -/
def xmssNodeBottomUp (p : Params) (pkSeed skSeed : Bytes) (node height : Nat) (adrs : Adrs) : Bytes :=
  let subtreeCount := 1 <<< (height - XMSS_BATCH_HEIGHT)
  let firstSubtree := node <<< (height - XMSS_BATCH_HEIGHT)
  let nodes := (List.range subtreeCount).map fun i =>
    xmssSubtree p pkSeed skSeed (firstSubtree + i) XMSS_BATCH_HEIGHT adrs
  (levels p pkSeed (treeAdrs adrs) node XMSS_BATCH_HEIGHT (height - XMSS_BATCH_HEIGHT) nodes)[0]!

/-- xmss_node(sk_seed, node, height, adrs). -/
def xmssNode (p : Params) (pkSeed skSeed : Bytes) (node height : Nat) (adrs : Adrs) : Bytes :=
  if height ≤ XMSS_BATCH_HEIGHT then xmssSubtree p pkSeed skSeed node height adrs
  else xmssNodeBottomUp p pkSeed skSeed node height adrs

/-- The three-level fast path shared verbatim by xmss_auth_path and parallel_sign.rs
Job::XmssLowAuth: 7 indexed leaves (wots_pk_gen_indexed), 3 level-1 nodes (h_many) and one
level-2 node; returns [auth[0], auth[1], auth[2]]. -/
def authFast3 (p : Params) (pkSeed skSeed : Bytes) (idx : Nat) (adrs : Adrs) : List Bytes :=
    let sib0 := idx ^^^ 1
    let sib1Node := (idx >>> 1) ^^^ 1
    let sib1Base := sib1Node <<< 1
    let sib2Node := (idx >>> 2) ^^^ 1
    let sib2Base := sib2Node <<< 2
    let indices := [sib0, sib1Base, sib1Base + 1, sib2Base, sib2Base + 1, sib2Base + 2, sib2Base + 3]
    let leaves := wotsPkGenIndexed p pkSeed skSeed adrs indices
    let t := treeAdrs adrs
    let lvl1Indices := [sib1Node, sib2Node <<< 1, (sib2Node <<< 1) + 1]
    let lvl1 := (List.range 3).map fun i =>
      H p pkSeed { t with word2 := 1, word3 := lvl1Indices[i]! } (leaves[1 + 2 * i]! ++ leaves[2 + 2 * i]!)
    let auth2 := H p pkSeed { t with word2 := 2, word3 := sib2Node } (lvl1[1]! ++ lvl1[2]!)
    [leaves[0]!, lvl1[0]!, auth2]

/-- xmss_auth_path(sk_seed, idx, adrs), including the three-level fast path for H' >= 3. -/
def xmssAuthPath (p : Params) (pkSeed skSeed : Bytes) (idx : Nat) (adrs : Adrs) : List Bytes :=
  if 3 ≤ p.hp then
    authFast3 p pkSeed skSeed idx adrs ++
      (List.range (p.hp - 3)).map fun j => xmssNode p pkSeed skSeed ((idx >>> (j + 3)) ^^^ 1) (j + 3) adrs
  else
    (List.range p.hp).map fun j => xmssNode p pkSeed skSeed ((idx >>> j) ^^^ 1) j adrs

/-- xmss.rs XmssSig { sig, auth }. -/
structure XmssSig where
  sig : List Bytes
  auth : List Bytes
  deriving Inhabited

/-- XmssSig::write_to: WOTS+ chains then the authentication path. -/
def XmssSig.bytes (s : XmssSig) : Bytes := s.sig.flatten ++ s.auth.flatten

/-- xmss_sign(m, sk_seed, idx, adrs). -/
def xmssSign (p : Params) (pkSeed m skSeed : Bytes) (idx : Nat) (adrs : Adrs) : XmssSig :=
  let a := { adrs with keypair := idx }
  { sig := wotsSign p pkSeed m skSeed a, auth := xmssAuthPath p pkSeed skSeed idx a }

/-- The climb loop of xmss_pk_from_sig: (idx, rem) = (idx >> 1, idx & 1). -/
def climbR (p : Params) (pkSeed : Bytes) (t : Adrs) (auth : List Bytes) (node : Bytes) (idx height : Nat) :
    Bytes :=
  ((List.range height).foldl (fun (st : Bytes × Nat) j =>
      let idx' := st.2 >>> 1
      let rem := st.2 &&& 1
      let a := { t with word2 := j + 1, word3 := idx' }
      if rem = 0 then (H p pkSeed a (st.1 ++ auth[j]!), idx')
      else (H p pkSeed a (auth[j]! ++ st.1), idx'))
    (node, idx)).1

/-- xmss_pk_from_sig(idx, sig, m, adrs). -/
def xmssPkFromSig (p : Params) (pkSeed : Bytes) (idx : Nat) (s : XmssSig) (m : Bytes) (adrs : Adrs) :
    Bytes :=
  let a := { adrs with keypair := idx }
  let node := wotsPkFromSig p pkSeed s.sig m a
  climbR p pkSeed (treeAdrs a) s.auth node idx p.hp

/-! ## Hypertree (hypertree.rs) -/

/-- One iteration j = j' + 1 of the "for j in 1..D" loop of ht_sign over the state
(signatures so far, root, idx_tree). -/
def htSignStep (p : Params) (pkSeed skSeed : Bytes) (st : List XmssSig × Bytes × Nat) (j' : Nat) :
    List XmssSig × Bytes × Nat :=
  let j := j' + 1
  let leaf := st.2.2 &&& ((1 <<< p.hp) - 1)
  let tree := st.2.2 >>> p.hp
  let adrs := { Adrs.zero with layer := j, tree := tree }
  let s := xmssSign p pkSeed st.2.1 skSeed leaf adrs
  let root := if j ≠ p.d - 1 then xmssPkFromSig p pkSeed leaf s st.2.1 adrs else st.2.1
  (st.1 ++ [s], root, tree)

/-- ht_sign(m, sk_seed, idx_tree, idx_leaf): layer 0, then j in 1..D with
idx_leaf = idx_tree & ((1 << H') - 1), idx_tree >>= H', and the root recomputed only when
j != D - 1. -/
def htSign (p : Params) (pkSeed m skSeed : Bytes) (idxTree idxLeaf : Nat) : List XmssSig :=
  let adrs0 := { Adrs.zero with tree := idxTree }
  let s0 := xmssSign p pkSeed m skSeed idxLeaf adrs0
  let root0 := xmssPkFromSig p pkSeed idxLeaf s0 m adrs0
  ((List.range (p.d - 1)).foldl (htSignStep p pkSeed skSeed) ([s0], root0, idxTree)).1

/-- HypertreeSig::write_to. -/
def htBytes (sigs : List XmssSig) : Bytes := sigs.flatMap XmssSig.bytes

/-! ## FORS (fors.rs) -/

/-- fors_sk_gen(sk_seed, adrs, idx). -/
def forsSkGen (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (idx : Nat) : Bytes :=
  PRF p pkSeed skSeed { forsPrfAdrs adrs with word3 := idx }

/-- fors_leaf(sk_seed, i, adrs). -/
def forsLeaf (p : Params) (pkSeed skSeed : Bytes) (i : Nat) (adrs : Adrs) : Bytes :=
  F p pkSeed { adrs with word2 := 0, word3 := i } (forsSkGen p pkSeed skSeed adrs i)

/-- fors_subtree(sk_seed, i, z, adrs): prf_sk_many + f_many over the 2^z leaves, then levels. -/
def forsSubtree (p : Params) (pkSeed skSeed : Bytes) (i z : Nat) (adrs : Adrs) : Bytes :=
  let first := i <<< z
  let leaves := (List.range (1 <<< z)).map fun leaf =>
    F p pkSeed { adrs with word2 := 0, word3 := first + leaf }
      (PRF p pkSeed skSeed { forsPrfAdrs adrs with word3 := first + leaf })
  (levels p pkSeed adrs i 0 z leaves)[0]!

/-- fors_node(sk_seed, i, z, adrs) with fors_node_bottom_up inlined; batch is
self.batch_fors_subtrees(). -/
def forsNode (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (adrs : Adrs) (z i : Nat) : Bytes :=
  if z = 0 then forsLeaf p pkSeed skSeed i adrs
  else if z ≤ FORS_BATCH_HEIGHT ∧ batch = true then forsSubtree p pkSeed skSeed i z adrs
  else if FORS_BATCH_HEIGHT < z ∧ batch = true then
    -- fors_node_bottom_up(sk_seed, i, z, adrs)
    let baseHeight := max (z - MAX_FORS_BU) FORS_BATCH_HEIGHT
    let subtreeCount := 1 <<< (z - baseHeight)
    let first := i <<< (z - baseHeight)
    let nodes := (List.range subtreeCount).map fun s =>
      let si := first + s
      if baseHeight = 0 then forsLeaf p pkSeed skSeed si adrs
      else if baseHeight ≤ FORS_BATCH_HEIGHT ∧ batch = true then forsSubtree p pkSeed skSeed si baseHeight adrs
      else
        H p pkSeed { adrs with word2 := baseHeight, word3 := si }
          (forsNode p pkSeed skSeed batch adrs (baseHeight - 1) (2 * si) ++
            forsNode p pkSeed skSeed batch adrs (baseHeight - 1) (2 * si + 1))
    (levels p pkSeed adrs i baseHeight (z - baseHeight) nodes)[0]!
  else
    H p pkSeed { adrs with word2 := z, word3 := i }
      (forsNode p pkSeed skSeed batch adrs (z - 1) (2 * i) ++ forsNode p pkSeed skSeed batch adrs (z - 1) (2 * i + 1))
termination_by z
decreasing_by all_goals (simp only [MAX_FORS_BU, FORS_BATCH_HEIGHT] at *; omega)

/-- fors.rs ForsMTSig { sk, auth }. -/
structure ForsMTSig where
  sk : Bytes
  auth : List Bytes
  deriving Inhabited

/-- ForsSignature::write_to: per tree sk || auth. -/
def forsBytes (sig : List ForsMTSig) : Bytes := sig.flatMap fun t => t.sk ++ t.auth.flatten

/-- fors_sign(md, sk_seed, adrs). -/
def forsSign (p : Params) (pkSeed : Bytes) (batch : Bool) (md skSeed : Bytes) (adrs : Adrs) : List ForsMTSig :=
  let indices := base2b md p.a p.k
  (List.range p.k).map fun i =>
    { sk := forsSkGen p pkSeed skSeed adrs ((i <<< p.a) + indices[i]!),
      auth := (List.range p.a).map fun j =>
        forsNode p pkSeed skSeed batch adrs j ((i <<< (p.a - j)) + ((indices[i]! >>> j) ^^^ 1)) }

/-- fors_pk_from_sig(sig, md, adrs): all k trees climbed together, one level per h_many batch. -/
def forsPkFromSig (p : Params) (pkSeed : Bytes) (sig : List ForsMTSig) (md : Bytes) (adrs : Adrs) : Bytes :=
  let indices := base2b md p.a p.k
  let leaf := fun (tree : Nat) => (tree <<< p.a) + indices[tree]!
  let roots0 := (List.range p.k).map fun tree =>
    F p pkSeed { adrs with word2 := 0, word3 := leaf tree } sig[tree]!.sk
  let roots := (List.range p.a).foldl (fun (roots : List Bytes) j =>
      (List.range p.k).map fun tree =>
        let a := { adrs with word2 := j + 1, word3 := leaf tree >>> (j + 1) }
        let auth := sig[tree]!.auth[j]!
        if (indices[tree]! >>> j) &&& 1 = 0 then H p pkSeed a (roots[tree]! ++ auth)
        else H p pkSeed a (auth ++ roots[tree]!))
    roots0
  T p pkSeed (forsRootsAdrs adrs) roots.flatten

/-! ## Digest splitting and the signing key (util.rs, signing_key.rs) -/

/-- split_digest(digest): (md, idx_tree, idx_leaf). -/
def splitDigest (p : Params) (digest : Bytes) : Bytes × Nat × Nat :=
  let md := digest.take p.mdBytes
  let idxTreeSize := (p.h - p.hp + 7) / 8
  let idxLeafSize := (p.hp + 7) / 8
  let idxTreeBytes := (digest.drop p.mdBytes).take idxTreeSize
  let idxLeafBytes := (digest.drop (p.mdBytes + idxTreeSize)).take idxLeafSize
  -- 1u64.checked_shl(H - H').unwrap_or(0).wrapping_sub(1)
  let mask := if p.h - p.hp < 64 then 2 ^ (p.h - p.hp) - 1 else 2 ^ 64 - 1
  (md, toInt idxTreeBytes &&& mask, toInt idxLeafBytes &&& ((1 <<< p.hp) - 1))

/-- SigningKey { sk_seed, sk_prf, verifying_key: { pk_seed, pk_root } }. -/
structure SigningKey where
  skSeed : Bytes
  skPrf : Bytes
  pkSeed : Bytes
  pkRoot : Bytes

/-- SigningKey::from_seed_parts: pk_root = xmss_node(sk_seed, 0, H', adrs{layer = D - 1}). -/
def fromSeedParts (p : Params) (skSeed skPrf pkSeed : Bytes) : SigningKey :=
  let adrs := { Adrs.zero with layer := p.d - 1 }
  { skSeed, skPrf, pkSeed, pkRoot := xmssNode p pkSeed skSeed 0 p.hp adrs }

/-- SigningKey::to_bytes. -/
def SigningKey.toBytes (sk : SigningKey) : Bytes := sk.skSeed ++ sk.skPrf ++ sk.pkSeed ++ sk.pkRoot
/-- VerifyingKey::to_bytes. -/
def SigningKey.vkBytes (sk : SigningKey) : Bytes := sk.pkSeed ++ sk.pkRoot

/-- signature_encoding.rs Signature { randomizer, fors_sig, ht_sig }. -/
structure Sig where
  randomizer : Bytes
  forsSig : List ForsMTSig
  htSig : List XmssSig

/-- Signature::to_bytes / to_vec. -/
def Sig.bytes (s : Sig) : Bytes := s.randomizer ++ forsBytes s.forsSig ++ htBytes s.htSig

/-- raw_slh_sign_internal(msg, opt_rand). -/
def rawSlhSignInternal (p : Params) (batch : Bool) (sk : SigningKey) (msg : Bytes)
    (optRand : Option Bytes) : Sig :=
  let rand := optRand.getD sk.pkSeed
  let randomizer := PRFmsg p sk.skPrf rand msg
  let digest := Hmsg p randomizer sk.pkSeed sk.pkRoot msg
  let (md, idxTree, idxLeaf) := splitDigest p digest
  let adrs := forsTreeNew idxTree idxLeaf
  let forsSig := forsSign p sk.pkSeed batch md sk.skSeed adrs
  let forsPk := forsPkFromSig p sk.pkSeed forsSig md adrs
  let htSig := htSign p sk.pkSeed forsPk sk.skSeed idxTree idxLeaf
  { randomizer, forsSig, htSig }

/-- The context-prefixed message [0] || [ctx_len] || ctx || msg. -/
def ctxMsg (ctx msg : Bytes) : Bytes := [0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg

/-- opt_rand.is_some_and(|rand| rand.len() != P::N::USIZE). -/
def randLenBad (p : Params) : Option Bytes → Bool
  | some r => r.length != p.n
  | none => false

/-- raw_try_sign_with_context(msg, ctx, opt_rand): u8::try_from(ctx.len()) and the opt_rand
length check, then raw_slh_sign_internal. -/
def trySignWithContext (p : Params) (batch : Bool) (sk : SigningKey) (msg ctx : Bytes)
    (optRand : Option Bytes) : Except Unit Sig :=
  if 255 < ctx.length then .error ()
  else if randLenBad p optRand then .error ()
  else .ok (rawSlhSignInternal p batch sk (ctxMsg ctx msg) optRand)

end SlhDsaGateB.Rust
