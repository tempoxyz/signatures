import SlhDsaGateB.RefinesFips
import SlhDsaGateB.CacheModel

/-!
# SLH-DSA Gate B — Hypertree Cache and Parallel Signing

Models: CacheModel.lean (cache.rs, ht_sign_with_cache, try_sign_with_cache_and_context) and
ParallelModel (below, parallel_sign.rs).

Proves:
(a) cached_sign_eq_plain: with the cache precomputed honestly from sk (layers <= D, as
    asserted by cache.rs precompute),
    cached signing returns exactly the plain signature (same Ok/Err outcome, same bytes).
(b) parallel_sign_eq_plain: parallel FORS + hypertree signing returns exactly the plain
    signature bytes.
(c) Cache soundness and its exact limit:
    - cache_ok_verifies: for ANY cache value (bound to pk_seed/pk_root), an Ok result from
      cached signing verifies under the verifying key. The shipped check therefore never lets a
      corrupted cache produce an invalid signature.
    - cache_rejects_*: wrong pk_seed / pk_root binding, and a corrupted cached root at any
      cached layer (with its authentication path intact), are rejected.
    - cache_top_binding: an accepted top layer's cached authentication path climbs from the real
      WOTS+ leaf to PK.root.
    - cache_accepts_self_consistent_lower_layer (exact shape of the check below the top layer):
      at any non-top layer, ANY authentication path is accepted as long as the cached root
      equals the root it climbs to from the real WOTS+ leaf, and that climbed root becomes the
      message the layer-(j+1) WOTS+ key signs.
    - ht_alt_lower_layer_accepted / cache_alt_lower_layer_accepted (concrete instance for all 12
      parameter sets): below the top layer, ht_sign_with_cache checks computed == cached_root,
      which binds each lower cached layer to its own stored root rather than to pk_root. A cache
      bound to (pk_seed, pk_root), satisfying LookupWF and equal to the honest two-layer cache
      except for one layer-(D-2) tree (one level-0 authentication node modified, that tree's
      stored root replaced by the root the modified path climbs to) still satisfies the check:
      cached signing returns Ok, the signature verifies under Spec.Fips205.verify, and its bytes
      differ from the plain signature (they carry the modified authentication node).
      Scope: the model quantifies over arbitrary cache values; in slh-dsa/src/cache.rs,
      HypertreeCache.layer_trees is private and only constructed by precompute. cache_top_binding
      proves an accepted top-layer path climbs from the real WOTS+ leaf to PK.root; concluding
      that it is the honest path requires collision / second-preimage resistance of H, which is
      not formalized here.
-/

namespace SlhDsaGateB

open Spec.Fips205

/-! ## Honest cache contents -/

theorem leafLoop_eq (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (L : Nat) :
    ∀ fuel leaf, L - leaf ≤ fuel → Rust.leafLoop p pkSeed skSeed adrs L fuel leaf =
      (List.range (L - leaf)).map fun k => Rust.wotsKeyPk p pkSeed skSeed adrs (leaf + k) := by
  intro fuel
  induction fuel with
  | zero => intro leaf h; rw [show L - leaf = 0 by omega]; rfl
  | succ fuel ih =>
    intro leaf h
    unfold Rust.leafLoop
    split
    · rename_i hl
      simp only
      have hc : 1 ≤ min (L - leaf) Rust.KEYS := by simp [Rust.KEYS]; omega
      have hc2 : min (L - leaf) Rust.KEYS ≤ L - leaf := Nat.min_le_left _ _
      generalize min (L - leaf) Rust.KEYS = c at hc hc2 ⊢
      rw [ih _ (by omega), show L - leaf = c + (L - (leaf + c)) by omega,
        List.range_add, List.map_append, List.map_map, Rust.wotsPkGenMany]
      simp only [Function.comp_def, Nat.add_assoc]
    · rw [show L - leaf = 0 by omega]; rfl

theorem hLevel_tree0 (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (N : Nat → Nat → Bytes)
    (hN : ∀ z t, N (z + 1) t =
      H p pkSeed { tadrs with word2 := z + 1, word3 := t } (N z (2 * t) ++ N z (2 * t + 1)))
    (z K : Nat) :
    Rust.hLevel p pkSeed tadrs (z + 1) 0 ((List.range (2 ^ (K + 1))).map fun i => N z i) =
      (List.range (2 ^ K)).map fun i => N (z + 1) i := by
  have := hLevel_tree p pkSeed tadrs N hN z 0 K
  simpa using this

/-- The honest level-l node list of an XMSS tree. -/
def specLevel (p : Params) (skSeed pkSeed : Bytes) (A : Adrs) (l : Nat) : List Bytes :=
  (List.range (2 ^ (p.hp - l))).map fun i => Spec.Fips205.xmssNode p skSeed i l pkSeed A

theorem precomputeTree_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (layerIdx treeIdx : Nat) :
    Rust.precomputeTree p pkSeed skSeed layerIdx treeIdx =
      ((List.range (p.hp + 1)).map
        (specLevel p skSeed pkSeed { Adrs.zero with layer := layerIdx, tree := treeIdx })).flatten := by
  unfold Rust.precomputeTree
  simp only
  generalize hA : ({ Adrs.zero with layer := layerIdx, tree := treeIdx } : Adrs) = A
  have hAw : WotsHashAdrs A := by rw [← hA]; exact ⟨rfl, rfl, rfl⟩
  have hleaves : Rust.leafLoop p pkSeed skSeed A (1 <<< p.hp) (1 <<< p.hp) 0 = specLevel p skSeed pkSeed A 0 := by
    rw [leafLoop_eq p pkSeed skSeed A _ _ 0 (Nat.sub_le _ _)]
    unfold specLevel
    rw [Nat.one_shiftLeft, Nat.sub_zero, Nat.sub_zero]
    apply List.map_congr_left
    intro k _
    rw [wotsKeyPk_eq p hr pkSeed skSeed A hAw, Nat.zero_add]
  rw [hleaves]
  have key : ∀ m ≤ p.hp, (List.range m).foldl (fun (lvls : List (List Bytes)) l =>
      lvls ++ [Rust.hLevel p pkSeed (Rust.treeAdrs A) (l + 1) 0 lvls.getLast!]) [specLevel p skSeed pkSeed A 0] =
      (List.range (m + 1)).map (specLevel p skSeed pkSeed A) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hl : Rust.hLevel p pkSeed (Rust.treeAdrs A) (m + 1) 0
          ((List.range (m + 1)).map (specLevel p skSeed pkSeed A)).getLast! = specLevel p skSeed pkSeed A (m + 1) := by
        rw [List.getLast!_eq_getLast?_getD, List.range_succ, List.map_append]
        simp only [List.map_cons, List.map_nil, List.getLast?_concat, Option.getD_some]
        unfold specLevel
        rw [show p.hp - m = (p.hp - (m + 1)) + 1 by omega,
          hLevel_tree0 p pkSeed (Rust.treeAdrs A) (fun z t => Spec.Fips205.xmssNode p skSeed t z pkSeed A)
            (fun z t => rfl) m (p.hp - (m + 1))]
      rw [hl, List.range_succ (n := m + 1), List.map_append]
      rfl
  rw [key p.hp (Nat.le_refl _)]

theorem flatten_getElem! {α : Type} [Inhabited α] (f : Nat → List α) :
    ∀ h c s, h < c → s < (f h).length →
      ((List.range c).map f).flatten[((List.range h).map fun i => (f i).length).sum + s]! = (f h)[s]! := by
  intro h
  induction h generalizing f with
  | zero =>
    intro c s hc hs
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.flatten_cons, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      List.getElem!_eq_getElem?_getD, List.getElem?_append_left hs]
  | succ h ih =>
    intro c s hc hs
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.map_map]
    have := ih (fun i => f (i + 1)) c' s (by omega) hs
    try simp only [Function.comp_def] at this ⊢
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_assoc,
      Nat.add_sub_cancel_left, ← List.getElem!_eq_getElem?_getD]
    exact this

theorem levelOffset_eq_sum (p : Params) :
    ∀ h ≤ p.hp + 1, Rust.levelOffset p h = ((List.range h).map fun i => 2 ^ (p.hp - i)).sum := by
  intro h
  induction h with
  | zero => intro _; simp only [Rust.levelOffset, Nat.sub_zero, Nat.sub_self, List.range_zero, List.map_nil, List.sum_nil]
  | succ h ih =>
    intro hh
    rw [List.range_succ, List.map_append, List.sum_append, ← ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Rust.levelOffset,
      Nat.one_shiftLeft]
    have e1 : 2 ^ (p.hp + 1 - h) = 2 * 2 ^ (p.hp - h) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 2 ^ (p.hp + 1 - h) ≤ 2 ^ (p.hp + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show p.hp + 1 - (h + 1) = p.hp - h by omega]
    omega

theorem specLevel_length (p : Params) (skSeed pkSeed : Bytes) (A : Adrs) (l : Nat) :
    (specLevel p skSeed pkSeed A l).length = 2 ^ (p.hp - l) := by simp [specLevel]

theorem precomputeTree_length (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (layerIdx treeIdx : Nat) :
    (Rust.precomputeTree p pkSeed skSeed layerIdx treeIdx).length = Rust.nodesPerTree p := by
  rw [precomputeTree_eq p hr, List.length_flatten, List.map_map]
  have : (List.map (List.length ∘ specLevel p skSeed pkSeed { Adrs.zero with layer := layerIdx, tree := treeIdx })
      (List.range (p.hp + 1))) = (List.range (p.hp + 1)).map fun i => 2 ^ (p.hp - i) := by
    apply List.map_congr_left; intro i _; simp [Function.comp, specLevel_length]
  rw [this, ← levelOffset_eq_sum p (p.hp + 1) (Nat.le_refl _)]
  simp [Rust.levelOffset, Rust.nodesPerTree, Nat.one_shiftLeft]

theorem sibling_lt (t K : Nat) (hK : 0 < K) (ht : t < 2 ^ K) : sibling t < 2 ^ K := by
  have e : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold sibling; split <;> omega

/-- Honest cache lookup: for a cached layer j and in-range tree / leaf indices, the cache returns
the FIPS 205 authentication path and the XMSS root of that tree. -/
theorem lookup_honest (p : Params) (hr : RWF p) (skSeed pkSeed pkRoot : Bytes) (layers : Nat)
    (j t leaf : Nat) (hj : j < p.d) (hk : p.d - 1 - j < layers)
    (ht : t < 2 ^ ((p.d - 1 - j) * p.hp)) (hleaf : leaf < 2 ^ p.hp) :
    Rust.lookupAuthAndRoot p (Rust.precompute p skSeed pkSeed pkRoot layers) j t leaf =
      some ((List.range p.hp).map (fun h => Spec.Fips205.xmssNode p skSeed (sibling (leaf / 2 ^ h)) h pkSeed
          { Adrs.zero with layer := j, tree := t }),
        Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := j, tree := t }) := by
  unfold Rust.lookupAuthAndRoot Rust.precompute
  rw [ite_eq_right (by omega)]
  simp only
  rw [List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some]
  have hlen : ∀ i < 1 <<< ((p.d - 1 - j) * p.hp),
      (Rust.precomputeTree p pkSeed skSeed (p.d - 1 - (p.d - 1 - j)) i).length = Rust.nodesPerTree p :=
    fun i _ => precomputeTree_length p hr _ _ _ _
  rw [length_flatMap_range _ _ _ hlen]
  have hnum : t + 1 ≤ 1 <<< ((p.d - 1 - j) * p.hp) := by rw [Nat.one_shiftLeft]; omega
  have hle : t * Rust.nodesPerTree p + Rust.nodesPerTree p ≤ (1 <<< ((p.d - 1 - j) * p.hp)) * Rust.nodesPerTree p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hnum
  rw [ite_eq_left hle, slice_flatMap_range _ _ _ hlen t (by omega), show p.d - 1 - (p.d - 1 - j) = j by omega,
    precomputeTree_eq p hr]
  generalize hA : ({ Adrs.zero with layer := j, tree := t } : Adrs) = A
  have hsum : ∀ h ≤ p.hp + 1, Rust.levelOffset p h =
      ((List.range h).map fun i => (specLevel p skSeed pkSeed A i).length).sum := by
    intro h hh
    rw [levelOffset_eq_sum p h hh]
    congr 1; apply List.map_congr_left; intro i _; rw [specLevel_length]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro h hh
      rw [List.mem_range] at hh
      have hdiv : leaf / 2 ^ h < 2 ^ (p.hp - h) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, show p.hp - h + h = p.hp by omega]
        exact hleaf
      have hs := sibling_lt _ _ (by omega) hdiv
      rw [Nat.shiftRight_eq_div_pow, xor_one, hsum h (by omega),
        flatten_getElem! _ h (p.hp + 1) _ (by omega) (by rw [specLevel_length]; exact hs)]
      unfold specLevel
      rw [getElem!_map_range _ _ _ hs]
    · have hnpt : Rust.nodesPerTree p - 1 = Rust.levelOffset p p.hp + 0 := by
        simp only [Rust.nodesPerTree, Rust.levelOffset, Nat.one_shiftLeft, show p.hp + 1 - p.hp = 1 by omega]
        have : 2 ≤ 2 ^ (p.hp + 1) := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ p.hp + 1 by omega); simpa using this
        omega
      rw [hnpt, hsum p.hp (by omega), flatten_getElem! _ p.hp (p.hp + 1) 0 (by omega)
        (by rw [specLevel_length]; exact Nat.two_pow_pos _)]
      unfold specLevel
      rw [getElem!_map_range _ _ _ (by simp)]

theorem lookup_none (p : Params) (skSeed pkSeed pkRoot : Bytes) (layers : Nat) (j t leaf : Nat)
    (hk : layers ≤ p.d - 1 - j) :
    Rust.lookupAuthAndRoot p (Rust.precompute p skSeed pkSeed pkRoot layers) j t leaf = none := by
  unfold Rust.lookupAuthAndRoot Rust.precompute
  split
  · rfl
  · simp only
    rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    rfl


/-! ## Per-layer behaviour of ht_sign_with_cache -/

theorem xmssSignR_kp (p : Params) (pkSeed m skSeed : Bytes) (idx a b c k k' e f : Nat) :
    Rust.xmssSign p pkSeed m skSeed idx ⟨a, b, c, k, e, f⟩ = Rust.xmssSign p pkSeed m skSeed idx ⟨a, b, c, k', e, f⟩ := rfl

theorem xmssPkFromSigR_kp (p : Params) (pkSeed : Bytes) (idx : Nat) (s : Rust.XmssSig) (m : Bytes)
    (a b c k k' e f : Nat) :
    Rust.xmssPkFromSig p pkSeed idx s m ⟨a, b, c, k, e, f⟩ = Rust.xmssPkFromSig p pkSeed idx s m ⟨a, b, c, k', e, f⟩ := rfl

theorem specXmssNode_kp (p : Params) (skSeed : Bytes) (i z : Nat) (pkSeed : Bytes) (a b c k e f : Nat) :
    Spec.Fips205.xmssNode p skSeed i z pkSeed ⟨a, b, c, k, e, f⟩ =
      Spec.Fips205.xmssNode p skSeed i z pkSeed ⟨a, b, c, 0, e, f⟩ :=
  specXmssNode_keypair p skSeed pkSeed ⟨a, b, c, 0, e, f⟩ k z i

theorem mask_mod (p : Params) (t : Nat) : t &&& ((1 <<< p.hp) - 1) = t % 2 ^ p.hp := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-- The cached branch with an honest authentication path builds the same XMSS signature
object as xmss_sign. -/
theorem cached_xs_eq (p : Params) (hr : RWF p) (pkSeed root skSeed : Bytes) (j t l : Nat) :
    ({ sig := Rust.wotsSign p pkSeed root skSeed ⟨j, t, 0, l, 0, 0⟩,
       auth := (List.range p.hp).map (fun h => Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ h)) h pkSeed
          ⟨j, t, 0, 0, 0, 0⟩) } : Rust.XmssSig) =
      Rust.xmssSign p pkSeed root skSeed l ⟨j, t, 0, l, 0, 0⟩ := by
  simp only [Rust.xmssSign]
  rw [xmssAuthPath_eq p hr pkSeed skSeed _ ⟨rfl, rfl, rfl⟩]
  simp only [specXmssNode_kp]

/-- Honest-cache step: one iteration of ht_sign_with_cache with the cache precomputed from the
signing key produces the xmss_sign signature of the current node and (below the top) the FIPS 205
root; it never errors. -/
theorem htCacheStep_honest (p : Params) (hr : RWF p) (skSeed pkSeed : Bytes) (layers : Nat)
    (sigs : List Rust.XmssSig) (node : Bytes) (pt pl j t l : Nat) (hj : j < p.d)
    (ht : (if 0 < j then pt >>> p.hp else pt) = t) (hl : (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) = l)
    (htb : t < 2 ^ ((p.d - 1 - j) * p.hp)) (hlb : l < 2 ^ p.hp) (htop : j = p.d - 1 → t = 0) :
    ∃ root', Rust.htCacheStep p pkSeed skSeed
        (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩)
        (Rust.precompute p skSeed pkSeed (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) layers)
        (sigs, node, pt, pl) j =
      .ok (sigs ++ [Rust.xmssSign p pkSeed node skSeed l ⟨j, t, 0, 0, 0, 0⟩], root', t, l) ∧
      (j < p.d - 1 → root' = Spec.Fips205.xmssPkFromSig p l
        (Spec.Fips205.xmssSign p node skSeed l pkSeed ⟨j, t, 0, 0, 0, 0⟩) node pkSeed ⟨j, t, 0, 0, 0, 0⟩) := by
  have hn := hr.wf.n_le
  unfold Rust.htCacheStep
  simp only [Adrs.zero]
  rw [ht, hl]
  by_cases hc : p.d - 1 - j < layers
  · rw [lookup_honest p hr skSeed pkSeed _ layers j t l hj hc htb hlb]
    simp only [Adrs.zero]
    simp only [cached_xs_eq p hr]
    rw [xmssPkFromSig_xmssSignR p hr _ _ _ _ _ (by exact ⟨rfl, rfl, rfl⟩)]
    rw [xmss_correct p hn _ _ _ _ _ hlb, specXmssNode_kp]
    have hcheck : ¬ (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨j, t, 0, 0, 0, 0⟩ ≠
        Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨j, t, 0, 0, 0, 0⟩ ∨
        (j + 1 = p.d ∧ Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨j, t, 0, 0, 0, 0⟩ ≠
          Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩)) := by
      intro h
      rcases h with h | ⟨h1, h2⟩
      · exact h rfl
      · apply h2
        have := htop (by omega)
        subst this
        rw [show j = p.d - 1 by omega]
    rw [ite_eq_right hcheck, xmssSignR_kp p pkSeed node skSeed l j t 0 l 0 0 0]
    refine ⟨_, rfl, fun _ => ?_⟩
    rw [xmss_correct p hn _ _ _ _ _ hlb]
  · rw [lookup_none p skSeed pkSeed _ layers j t l (by omega)]
    simp only
    refine ⟨if ¬ j + 1 = p.d then Rust.xmssPkFromSig p pkSeed l
      (Rust.xmssSign p pkSeed node skSeed l ⟨j, t, 0, l, 0, 0⟩) node ⟨j, t, 0, l, 0, 0⟩ else node, ?_, fun hjt => ?_⟩
    · rw [xmssSignR_kp p pkSeed node skSeed l j t 0 l 0 0 0]
    · rw [ite_eq_left (by omega), xmssSignR_kp p pkSeed node skSeed l j t 0 l 0 0 0,
        xmssPkFromSigR_kp p pkSeed l _ node j t 0 l 0 0 0, xmssPkFromSig_xmssSignR p hr]
      exact ⟨rfl, rfl, rfl⟩


theorem div_tree_bound (p : Params) (idxTree m : Nat) (hm : m < p.d) (htree : idxTree < 2 ^ (p.hp * (p.d - 1))) :
    idxTree / 2 ^ (p.hp * m) < 2 ^ ((p.d - 1 - m) * p.hp) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have : (p.d - 1 - m) * p.hp + p.hp * m = p.hp * (p.d - 1) := by
    rw [Nat.mul_comm, ← Nat.mul_add]; congr 1; omega
  rw [this]; exact htree

theorem shiftRight_div (t hp m : Nat) : (t / 2 ^ (hp * m)) >>> hp = t / 2 ^ (hp * (m + 1)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ]

/-- With an honestly precomputed cache, ht_sign_with_cache never errors and returns exactly the
FIPS 205 ht_sign bytes. -/
theorem htSignWithCache_honest (p : Params) (hr : RWF p) (skSeed pkSeed m : Bytes) (layers : Nat)
    (idxTree idxLeaf : Nat) (htree : idxTree < 2 ^ (p.hp * (p.d - 1))) (hleaf : idxLeaf < 2 ^ p.hp) :
    ∃ sigs, Rust.htSignWithCache p pkSeed m skSeed idxTree idxLeaf
        (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩)
        (Rust.precompute p skSeed pkSeed (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) layers) =
        .ok sigs ∧ Rust.htBytes sigs = Spec.Fips205.htSign p m skSeed pkSeed idxTree idxLeaf := by
  have hd2 := hr.d_two
  generalize hR : Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩ = pkRoot
  have key : ∀ k < p.d, ∃ sigs root tr lf,
      (List.range (k + 1)).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot
        (Rust.precompute p skSeed pkSeed pkRoot layers)) ([], m, idxTree, idxLeaf) = .ok (sigs, root, tr, lf) ∧
      Rust.htBytes sigs = ((List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf)).1 ∧
      (k < p.d - 1 → root = ((List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf)).2.1) ∧
      ((List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf)).2.2.1 = tr >>> p.hp ∧
      ((List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf)).2.2.2 = tr % 2 ^ p.hp ∧
      tr = idxTree / 2 ^ (p.hp * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨root', hstep, hroot⟩ := htCacheStep_honest p hr skSeed pkSeed layers [] m idxTree idxLeaf 0 idxTree idxLeaf
        (by omega) (by simp) (by simp) (by have := div_tree_bound p idxTree 0 (by omega) htree; simpa using this)
        hleaf (by omega)
      rw [hR] at hstep
      refine ⟨[] ++ [Rust.xmssSign p pkSeed m skSeed idxLeaf ⟨0, idxTree, 0, 0, 0, 0⟩], root', idxTree, idxLeaf,
        ?_, ?_, ?_, ?_, ?_, by simp⟩
      · simp only [Nat.zero_add, List.range_one, List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
        rw [hstep]; rfl
      · simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, htStep, List.nil_append, Rust.htBytes,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [xmssSignR_bytes p hr _ _ _ _ _ ⟨rfl, rfl, rfl⟩]
        rfl
      · intro h0
        rw [hroot (by omega)]
        rfl
      · rfl
      · rfl
    | succ k ih =>
      intro hk
      obtain ⟨sigs, root, tr, lf, hfold, hb, hroot, ht1, ht2, htr⟩ := ih (by omega)
      have hlb : tr &&& ((1 <<< p.hp) - 1) < 2 ^ p.hp := by
        rw [mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      obtain ⟨root', hstep, hroot'⟩ := htCacheStep_honest p hr skSeed pkSeed layers sigs root tr lf (k + 1)
        (tr >>> p.hp) (tr &&& ((1 <<< p.hp) - 1)) hk (by simp) (by simp)
        (by rw [htr, shiftRight_div]; exact div_tree_bound p idxTree (k + 1) hk htree) hlb
        (by
          intro h
          rw [htr, shiftRight_div, Nat.div_eq_of_lt]
          rw [show p.hp * (k + 1) = p.hp * (p.d - 1) by rw [h]]
          exact htree)
      rw [hR] at hstep
      refine ⟨sigs ++ [Rust.xmssSign p pkSeed root skSeed (tr &&& ((1 <<< p.hp) - 1)) ⟨k + 1, tr >>> p.hp, 0, 0, 0, 0⟩],
        root', tr >>> p.hp, tr &&& ((1 <<< p.hp) - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ (n := k + 1), List.foldlM_append, hfold]
        simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
        rw [hstep]; rfl
      · rw [List.range_succ (n := k + 1), List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        generalize hS : (List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf) = S at hb hroot ht1 ht2
        obtain ⟨acc, nd, st, sl⟩ := S
        simp only at hb hroot ht1 ht2
        simp only [htStep, Adrs.zero, htBytes_append]
        rw [hb, ← hroot (by omega), ht1, ht2, ← mask_mod, xmssSignR_bytes p hr _ _ _ _ _ ⟨rfl, rfl, rfl⟩]
      · intro hk2
        rw [hroot' (by omega), List.range_succ (n := k + 1), List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        generalize hS : (List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf) = S at hb hroot ht1 ht2
        obtain ⟨acc, nd, st, sl⟩ := S
        simp only at hb hroot ht1 ht2
        simp only [htStep, Adrs.zero]
        rw [← hroot (by omega), ht1, ht2, ← mask_mod]
      · rw [List.range_succ (n := k + 1), List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, htStep]
        rw [ht1]
      · rw [List.range_succ (n := k + 1), List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, htStep]
        rw [ht1, Nat.shiftRight_eq_div_pow]
      · rw [htr, shiftRight_div]
  obtain ⟨sigs, root, tr, lf, hfold, hb, -⟩ := key (p.d - 1) (by omega)
  refine ⟨sigs, ?_, ?_⟩
  · unfold Rust.htSignWithCache
    rw [show p.d = p.d - 1 + 1 by omega, hfold]
    rfl
  · rw [hb]
    unfold Spec.Fips205.htSign
    rw [show p.d - 1 + 1 = p.d by omega]


theorem fromSeedParts_root' (p : Params) (hr : RWF p) (skSeed skPrf pkSeed : Bytes) :
    (Rust.fromSeedParts p skSeed skPrf pkSeed).pkRoot =
      Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩ :=
  fromSeedParts_root p hr skSeed skPrf pkSeed

/-- **(a) cached_sign_eq_plain**: for all 12 parameter sets and every cached layer count
layers <= D (the range allowed by assert!(layers <= P::D) in cache.rs precompute; the model omits
the assert, so the statement is proved for every layers value), signing with a cache precomputed honestly from the signing key (precompute_hypertree) returns
exactly what plain signing returns: the same error / success outcome and the same signature
bytes. -/
theorem cached_sign_eq_plain (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg ctx : Bytes) (optRand : Option Bytes) (layers : Nat) :
    (Rust.trySignWithCacheAndContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand
        ((Rust.fromSeedParts p skSeed skPrf pkSeed).precomputeHypertree p layers)).map Rust.Sig.bytes =
      (Rust.trySignWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand).map
        Rust.Sig.bytes := by
  have hr := rwf_all p hp
  unfold Rust.trySignWithCacheAndContext Rust.trySignWithContext Rust.SigningKey.precomputeHypertree
  split
  · rfl
  split
  · rfl
  rw [ite_eq_right (fun h => by rcases h with h | h <;> exact h rfl)]
  simp only [Rust.rawSlhSignInternal, splitDigestR_eq p hr]
  generalize hdig : Hmsg p (PRFmsg p (Rust.fromSeedParts p skSeed skPrf pkSeed).skPrf
    (optRand.getD (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed) (Rust.ctxMsg ctx msg))
    (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed (Rust.fromSeedParts p skSeed skPrf pkSeed).pkRoot
    (Rust.ctxMsg ctx msg) = digest
  have hroot := fromSeedParts_root' p hr skSeed skPrf pkSeed
  have hsk : (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed = skSeed := rfl
  have hpk : (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed = pkSeed := rfl
  rw [hroot, hsk, hpk]
  obtain ⟨sigs, hsigs, hb⟩ := htSignWithCache_honest p hr skSeed pkSeed
    (Rust.forsPkFromSig p pkSeed (Rust.forsSign p pkSeed batch (digest.take p.mdBytes) skSeed
      (Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest))) (digest.take p.mdBytes)
      (Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest))) layers
    (digestTree p digest) (digestLeaf p digest) (digestTree_lt p hr.wf digest) (digestLeaf_lt p hr.wf digest)
  rw [hsigs]
  simp only [Except.map, Rust.Sig.bytes]
  rw [hb, htSignR_eq p hr]


/-! ## (c) Soundness of the shipped check for arbitrary caches -/

/-- Every node a lookup returns for an in-range leaf index is an n-byte value (the Rust type
Array<u8, P::N>; out-of-range indexing panics rather than returning). The only hypothesis on an
arbitrary cache. -/
def LookupWF (p : Params) (c : Rust.HypertreeCache) : Prop :=
  ∀ j t l auth r, l < 2 ^ p.hp → Rust.lookupAuthAndRoot p c j t l = some (auth, r) → Shape p auth p.hp

theorem specXmssPkFromSig_kp (p : Params) (idx : Nat) (s m pkSeed : Bytes) (a b c k e f : Nat) :
    Spec.Fips205.xmssPkFromSig p idx s m pkSeed ⟨a, b, c, k, e, f⟩ =
      Spec.Fips205.xmssPkFromSig p idx s m pkSeed ⟨a, b, c, 0, e, f⟩ := rfl

/-- Arbitrary-cache step: whatever the cache contains, a successful iteration of
ht_sign_with_cache appends a well-shaped XMSS signature whose FIPS 205 xmss_pkFromSig is the new
root (below the top), and at the top layer either that value is PK.root (cached branch, enforced
by the check) or the signature is the honest xmss_sign (uncached branch). -/
theorem htCacheStep_sound (p : Params) (hr : RWF p) (pkSeed skSeed pkRoot : Bytes) (c : Rust.HypertreeCache)
    (hwf : LookupWF p c) (sigs : List Rust.XmssSig) (node : Bytes) (pt pl j : Nat)
    (sigs' : List Rust.XmssSig) (root' : Bytes) (t l : Nat)
    (hlb : (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) < 2 ^ p.hp)
    (h : Rust.htCacheStep p pkSeed skSeed pkRoot c (sigs, node, pt, pl) j = .ok (sigs', root', t, l)) :
    ∃ xs : Rust.XmssSig, sigs' = sigs ++ [xs] ∧ Shape p xs.sig p.len ∧ Shape p xs.auth p.hp ∧
      t = (if 0 < j then pt >>> p.hp else pt) ∧ l = (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) ∧
      (¬ j + 1 = p.d → root' = Spec.Fips205.xmssPkFromSig p l xs.bytes node pkSeed ⟨j, t, 0, 0, 0, 0⟩) ∧
      (j + 1 = p.d → Spec.Fips205.xmssPkFromSig p l xs.bytes node pkSeed ⟨j, t, 0, 0, 0, 0⟩ = pkRoot ∨
        xs = Rust.xmssSign p pkSeed node skSeed l ⟨j, t, 0, l, 0, 0⟩) := by
  have hn := hr.wf.n_le
  unfold Rust.htCacheStep at h
  simp only [Adrs.zero] at h
  generalize hT : (if 0 < j then pt >>> p.hp else pt) = T at h
  generalize hL : (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) = L at h hlb
  cases hlk : Rust.lookupAuthAndRoot p c j T L with
  | some ar =>
    obtain ⟨auth, cr⟩ := ar
    rw [hlk] at h
    simp only at h
    split at h
    · cases h
    · rename_i hchk
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      have hsa := hwf j T L auth cr hlb hlk
      have hss := wotsSignR_shape p hn pkSeed node skSeed ⟨j, T, 0, L, 0, 0⟩
      refine ⟨_, rfl, hss, hsa, (by first | rfl | exact hT.symm), (by first | rfl | exact hL.symm), fun _ => ?_, fun htop => Or.inl ?_⟩
      · rw [xmssPkFromSigR_eq p hr pkSeed L _ hss hsa node _ ⟨rfl, rfl, rfl⟩]
        rfl
      · have : Rust.xmssPkFromSig p pkSeed L { sig := Rust.wotsSign p pkSeed node skSeed ⟨j, T, 0, L, 0, 0⟩, auth }
            node ⟨j, T, 0, L, 0, 0⟩ = pkRoot := by
          exact Decidable.byContradiction fun hne => hchk (Or.inr ⟨htop, hne⟩)
        rw [← this, xmssPkFromSigR_eq p hr pkSeed L _ hss hsa node _ ⟨rfl, rfl, rfl⟩]
        rfl
  | none =>
    rw [hlk] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4
    have hsh := xmssSignR_shapes p hr pkSeed node skSeed L ⟨j, T, 0, L, 0, 0⟩ ⟨rfl, rfl, rfl⟩
    refine ⟨_, rfl, hsh.1, hsh.2, (by first | rfl | exact hT.symm), (by first | rfl | exact hL.symm), fun hnt => ?_, fun _ => Or.inr rfl⟩
    rw [ite_eq_left hnt, xmssPkFromSigR_eq p hr pkSeed L _ hsh.1 hsh.2 node _ ⟨rfl, rfl, rfl⟩]
    rfl

theorem except_bind_ok {α β : Type} (x : Except Unit α) (f : α → Except Unit β) (b : β)
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem xmssSig_bytes_length (p : Params) (xs : Rust.XmssSig) (h1 : Shape p xs.sig p.len) (h2 : Shape p xs.auth p.hp) :
    xs.bytes.length = p.xmssSigBytes := by
  simp only [Rust.XmssSig.bytes, List.length_append, h1.flatten_length, h2.flatten_length, Params.xmssSigBytes,
    Nat.add_mul]

/-- d-layer induction for an arbitrary cache: the verifier, run on any extension of the bytes
produced so far, reproduces the signer's root chain. -/
theorem htCache_fold_sound (p : Params) (hr : RWF p) (pkSeed skSeed pkRoot m : Bytes) (c : Rust.HypertreeCache)
    (hwf : LookupWF p c) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp) :
    ∀ k < p.d, ∀ sigs root tr lf,
      (List.range (k + 1)).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot c) ([], m, idxTree, idxLeaf) =
        .ok (sigs, root, tr, lf) →
      (Rust.htBytes sigs).length = (k + 1) * p.xmssSigBytes ∧
      tr = idxTree / 2 ^ (p.hp * k) ∧ (0 < k → lf < 2 ^ p.hp) ∧ (k = 0 → lf = idxLeaf) ∧
      ∀ rest, ∃ last, ((List.range (k + 1)).foldl (vstep p (Rust.htBytes sigs ++ rest) pkSeed) (m, idxTree, idxLeaf)) =
        (last, tr >>> p.hp, tr % 2 ^ p.hp) ∧
        (k + 1 < p.d → last = root) ∧
        (k + 1 = p.d → last = pkRoot ∨
          ∃ node xs, sigs = sigs.dropLast ++ [xs] ∧ xs = Rust.xmssSign p pkSeed node skSeed lf ⟨k, tr, 0, lf, 0, 0⟩ ∧
            last = Spec.Fips205.xmssPkFromSig p lf xs.bytes node pkSeed ⟨k, tr, 0, 0, 0, 0⟩) := by
  intro k
  induction k with
  | zero =>
    intro _ sigs root tr lf h
    simp only [Nat.zero_add, List.range_one, List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i st hst
      obtain ⟨s1, r1, t1, l1⟩ := st
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      obtain ⟨xs, hsigs, hs1, hs2, ht, hl, hroot, htop⟩ := htCacheStep_sound p hr pkSeed skSeed pkRoot c hwf
        [] m idxTree idxLeaf 0 _ _ _ _ (by simpa using hleaf) hst
      simp only [Nat.lt_irrefl, ↓reduceIte] at ht hl
      subst hsigs
      subst t1
      subst l1
      have hxl := xmssSig_bytes_length p xs hs1 hs2
      refine ⟨by simp [Rust.htBytes, hxl], by simp, by omega, fun _ => rfl, fun rest => ?_⟩
      refine ⟨Spec.Fips205.xmssPkFromSig p idxLeaf xs.bytes m pkSeed ⟨0, idxTree, 0, 0, 0, 0⟩, ?_, ?_, ?_⟩
      · simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, vstep, Rust.htBytes,
          Nat.zero_mul, List.drop_zero]
        simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.take_left' hxl]
        rfl
      · intro hlt; exact (hroot (by omega)).symm
      · intro htp
        rcases htop (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨m, xs, by simp, h, rfl⟩
  | succ k ih =>
    intro hk sigs root tr lf h
    rw [List.range_succ (n := k + 1), List.foldlM_append] at h
    obtain ⟨st, hst, hstep⟩ := except_bind_ok _ _ _ h
    obtain ⟨s1, r1, t1, l1⟩ := st
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at hstep
    split at hstep
    · cases hstep
    · rename_i st2 hst2
      obtain ⟨s2, r2, t2, l2⟩ := st2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hstep
      obtain ⟨h1, h2, h3, h4⟩ := hstep
      subst h1 h2 h3 h4
      obtain ⟨hlen, htr, -, -, hv⟩ := ih (by omega) s1 r1 t1 l1 hst
      obtain ⟨xs, hsigs, hs1, hs2, ht, hl, hroot, htop⟩ := htCacheStep_sound p hr pkSeed skSeed pkRoot c hwf
        s1 r1 t1 l1 (k + 1) _ _ _ _ (by
          simp only [show 0 < k + 1 by omega, ↓reduceIte, mask_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)) hst2
      simp only [show 0 < k + 1 by omega, ↓reduceIte] at ht hl
      subst hsigs ht hl
      have hxl := xmssSig_bytes_length p xs hs1 hs2
      refine ⟨by simp [htBytes_append, hlen, hxl, Nat.succ_mul], by rw [htr, shiftRight_div],
        fun _ => by rw [mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _), fun h => by omega, fun rest => ?_⟩
      obtain ⟨last, hfold, hlast, -⟩ := hv (xs.bytes ++ rest)
      have hr1 : last = r1 := hlast (by omega)
      subst hr1
      refine ⟨Spec.Fips205.xmssPkFromSig p (t1 &&& ((1 <<< p.hp) - 1)) xs.bytes last pkSeed
        ⟨k + 1, t1 >>> p.hp, 0, 0, 0, 0⟩, ?_, ?_, ?_⟩
      · rw [List.range_succ (n := k + 1), List.foldl_append, htBytes_append, List.append_assoc, hfold]
        simp only [List.foldl_cons, List.foldl_nil, vstep]
        rw [List.drop_left' (by rw [hlen]), List.take_left' hxl, mask_mod, Nat.shiftRight_eq_div_pow]
        rfl
      · intro hlt; exact (hroot (by omega)).symm
      · intro htp
        rcases htop htp with h | h
        · exact Or.inl h
        · exact Or.inr ⟨last, xs, by simp, h, rfl⟩

/-- **Cache soundness (hypertree level)**: for ANY cache satisfying LookupWF, if
ht_sign_with_cache returns Ok, the produced hypertree signature verifies against PK.root
(the honest root of the signing key). -/
theorem htSignWithCache_sound (p : Params) (hr : RWF p) (pkSeed skSeed m : Bytes) (c : Rust.HypertreeCache)
    (hwf : LookupWF p c) (idxTree idxLeaf : Nat) (htree : idxTree < 2 ^ (p.hp * (p.d - 1)))
    (hleaf : idxLeaf < 2 ^ p.hp) (sigs : List Rust.XmssSig)
    (h : Rust.htSignWithCache p pkSeed m skSeed idxTree idxLeaf
      (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) c = .ok sigs) :
    htVerify p m (Rust.htBytes sigs) pkSeed idxTree idxLeaf
      (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) = true := by
  have hn := hr.wf.n_le
  have hd2 := hr.d_two
  unfold Rust.htSignWithCache at h
  generalize hF : (List.range p.d).foldlM (Rust.htCacheStep p pkSeed skSeed
    (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) c) ([], m, idxTree, idxLeaf) = F at h
  cases F with
  | error e => cases h
  | ok st =>
    obtain ⟨s1, r1, t1, l1⟩ := st
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    rw [show p.d = (p.d - 1) + 1 by omega] at hF
    obtain ⟨hlen, htr, hlf, -, hv⟩ := htCache_fold_sound p hr pkSeed skSeed _ m c hwf idxTree idxLeaf hleaf (p.d - 1)
      (by omega) s1 r1 t1 l1 hF
    obtain ⟨last, hfold, -, htop⟩ := hv []
    rw [List.append_nil] at hfold
    rw [htVerify_eq, show p.d = (p.d - 1) + 1 by omega, hfold]
    simp only
    rcases htop (by omega) with h | ⟨node, xs, -, hxs, hlast⟩
    · rw [h]; exact beq_self_eq_true _
    · have ht0 : t1 = 0 := by rw [htr]; exact Nat.div_eq_of_lt htree
      subst hxs hlast
      rw [xmssSignR_kp p pkSeed node skSeed l1 (p.d - 1) t1 0 l1 0 0 0,
        xmssSignR_bytes p hr _ _ _ _ _ ⟨rfl, rfl, rfl⟩, xmss_correct p hn _ _ _ _ _ (hlf (by omega)), ht0]
      exact beq_self_eq_true _


theorem htSignWithCache_length (p : Params) (hr : RWF p) (pkSeed skSeed m pkRoot : Bytes) (c : Rust.HypertreeCache)
    (hwf : LookupWF p c) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp) (sigs : List Rust.XmssSig)
    (h : Rust.htSignWithCache p pkSeed m skSeed idxTree idxLeaf pkRoot c = .ok sigs) :
    (Rust.htBytes sigs).length = p.d * p.xmssSigBytes := by
  have hd2 := hr.d_two
  unfold Rust.htSignWithCache at h
  generalize hF : (List.range p.d).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot c) ([], m, idxTree, idxLeaf) = F at h
  cases F with
  | error e => cases h
  | ok st =>
    obtain ⟨s1, r1, t1, l1⟩ := st
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    rw [show p.d = (p.d - 1) + 1 by omega] at hF
    have := (htCache_fold_sound p hr pkSeed skSeed pkRoot m c hwf idxTree idxLeaf hleaf (p.d - 1) (by omega) s1 r1 t1 l1 hF).1
    rw [this, show p.d - 1 + 1 = p.d by omega]

/-- verifyInternal of R || FORS || HT for a signing-key signature reduces to htVerify of the
hypertree part on the FORS public key the signer computed. -/
theorem verifyInternal_of_parts (p : Params) (hr : RWF p) (batch : Bool) (skSeed skPrf pkSeed : Bytes)
    (h3 : pkSeed.length = p.n) (m : Bytes)
    (optRand : Option Bytes) (htSig : Bytes) (hlen : htSig.length = p.d * p.xmssSigBytes) :
    let sk := Rust.fromSeedParts p skSeed skPrf pkSeed
    let r := PRFmsg p sk.skPrf (optRand.getD sk.pkSeed) m
    let digest := Hmsg p r sk.pkSeed sk.pkRoot m
    let adrs := Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest)
    let forsSig := Rust.forsSign p sk.pkSeed batch (digest.take p.mdBytes) sk.skSeed adrs
    let forsPk := Rust.forsPkFromSig p sk.pkSeed forsSig (digest.take p.mdBytes) adrs
    htVerify p forsPk htSig pkSeed (digestTree p digest) (digestLeaf p digest) sk.pkRoot = true →
    verifyInternal p sk.vkBytes m (r ++ Rust.forsBytes forsSig ++ htSig) = true := by
  intro sk r digest adrs forsSig forsPk hht
  have hn := hr.wf.n_le
  have hA : ForsAdrs adrs := rfl
  have hroot := fromSeedParts_root p hr skSeed skPrf pkSeed
  have h4 : sk.pkRoot.length = p.n := by
    show (Rust.fromSeedParts p skSeed skPrf pkSeed).pkRoot.length = p.n
    rw [hroot]; exact xmssNode_length p hn _ _ _ _ _
  have hrl : r.length = p.n := PRFmsg_length p hn _ _ _
  have hfl : (Rust.forsBytes forsSig).length = p.forsSigBytes := by
    show (Rust.forsBytes (Rust.forsSign p pkSeed batch _ skSeed adrs)).length = _
    rw [forsSignR_bytes p pkSeed batch _ skSeed adrs hA, forsSign_length p hn]
  unfold verifyInternal
  rw [show sk.vkBytes = encodePk ⟨sk.pkSeed, sk.pkRoot⟩ from rfl, decodePk_encodePk p _ h3 h4,
    show r ++ Rust.forsBytes forsSig ++ htSig = encodeSig ⟨r, Rust.forsBytes forsSig, htSig⟩ from rfl,
    decodeSig_encodeSig p _ hrl hfl (by
      simp only [encodeSig, List.length_append, hrl, hfl, hlen, hr.wf.sig_bytes])]
  simp only
  have e := forsPkFromSigR_eq p sk.pkSeed forsSig
    (forsSignR_shape p hn sk.pkSeed batch (digest.take p.mdBytes) sk.skSeed adrs hA) (digest.take p.mdBytes) adrs hA
  have hht' : htVerify p forsPk htSig pkSeed (digestTree p digest) (digestLeaf p digest) sk.pkRoot = true := hht
  simp only [forsPk] at hht'
  rw [e] at hht'
  exact hht'

/-- **Cache soundness**: for all 12 parameter sets and ANY cache value (only LookupWF, the Rust
type invariant), if try_sign_with_cache_and_context returns Ok, the signature verifies under
the signing key's verifying key with the same message and context. A corrupted, stale or
modified cache can make cached signing fail, but never makes it emit an invalid signature. -/
theorem cache_ok_verifies (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg ctx : Bytes) (optRand : Option Bytes) (h3 : pkSeed.length = p.n)
    (c : Rust.HypertreeCache) (hwf : LookupWF p c) (sig : Rust.Sig)
    (h : Rust.trySignWithCacheAndContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand c =
      .ok sig) :
    verify p (Rust.fromSeedParts p skSeed skPrf pkSeed).vkBytes msg ctx sig.bytes = true := by
  have hr := rwf_all p hp
  unfold Rust.trySignWithCacheAndContext at h
  split at h
  · cases h
  rename_i hctx
  split at h
  · cases h
  split at h
  · cases h
  simp only [splitDigestR_eq p hr] at h
  split at h
  · cases h
  rename_i htSig hht
  simp only [Except.ok.injEq] at h
  subst h
  unfold verify
  rw [ite_eq_right (by omega)]
  have hroot := fromSeedParts_root' p hr skSeed skPrf pkSeed
  have hlen := htSignWithCache_length p hr _ _ _ _ c hwf _ _ (digestLeaf_lt p hr.wf _) htSig hht
  apply verifyInternal_of_parts p hr batch skSeed skPrf pkSeed h3 _ optRand _ hlen
  rw [hroot] at hht ⊢
  exact htSignWithCache_sound p hr _ _ _ c hwf _ _ (digestTree_lt p hr.wf _) (digestLeaf_lt p hr.wf _) htSig hht

/-- Cache binding check: a cache whose pk_seed or pk_root differs from the signing key's is
rejected (for valid ctx / opt_rand). -/
theorem cache_rejects_wrong_binding (p : Params) (batch : Bool) (sk : Rust.SigningKey) (msg ctx : Bytes)
    (optRand : Option Bytes) (c : Rust.HypertreeCache) (hctx : ctx.length ≤ 255)
    (hrand : Rust.randLenBad p optRand = false) (hbind : c.pkSeed ≠ sk.pkSeed ∨ c.pkRoot ≠ sk.pkRoot) :
    Rust.trySignWithCacheAndContext p batch sk msg ctx optRand c = .error () := by
  unfold Rust.trySignWithCacheAndContext
  rw [ite_eq_right (by omega), ite_eq_right (by simp [hrand]), ite_eq_left hbind]

/-- A corrupted cached root is caught: if at a cached layer the cache returns the honest
authentication path but a root different from that tree's real root, the step errors
(no hash assumption needed). -/
theorem cache_rejects_corrupted_root (p : Params) (hr : RWF p) (pkSeed skSeed pkRoot : Bytes)
    (c : Rust.HypertreeCache) (sigs : List Rust.XmssSig) (node : Bytes) (pt pl j t l : Nat)
    (ht : (if 0 < j then pt >>> p.hp else pt) = t) (hl : (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) = l)
    (hlb : l < 2 ^ p.hp) (r : Bytes)
    (hlk : Rust.lookupAuthAndRoot p c j t l = some ((List.range p.hp).map (fun h =>
      Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ h)) h pkSeed ⟨j, t, 0, 0, 0, 0⟩), r))
    (hbad : r ≠ Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨j, t, 0, 0, 0, 0⟩) :
    Rust.htCacheStep p pkSeed skSeed pkRoot c (sigs, node, pt, pl) j = .error () := by
  have hn := hr.wf.n_le
  unfold Rust.htCacheStep
  simp only [Adrs.zero]
  rw [ht, hl, hlk]
  simp only [cached_xs_eq p hr]
  rw [xmssPkFromSig_xmssSignR p hr _ _ _ _ _ (by exact ⟨rfl, rfl, rfl⟩), xmss_correct p hn _ _ _ _ _ hlb,
    specXmssNode_kp, ite_eq_left (Or.inl (Ne.symm hbad))]

/-- Top-layer binding: an accepted cached top layer's authentication path climbs from the REAL
WOTS+ leaf of the signing key (its wots_pkGen) to PK.root. Corrupting a top-layer node is caught
unless the corrupted path still reaches PK.root, i.e. unless it exhibits a second preimage /
collision of H on the path. -/
theorem cache_top_binding (p : Params) (hr : RWF p) (pkSeed skSeed pkRoot : Bytes)
    (c : Rust.HypertreeCache) (hwf : LookupWF p c) (sigs : List Rust.XmssSig) (node : Bytes) (pt pl t l : Nat)
    (auth : List Bytes) (r : Bytes) (st' : List Rust.XmssSig × Bytes × Nat × Nat)
    (ht : pt >>> p.hp = t) (hl : pt &&& ((1 <<< p.hp) - 1) = l) (hd : 0 < p.d - 1)
    (hlk : Rust.lookupAuthAndRoot p c (p.d - 1) t l = some (auth, r))
    (hok : Rust.htCacheStep p pkSeed skSeed pkRoot c (sigs, node, pt, pl) (p.d - 1) = .ok st') :
    climb p (wotsPkGen p skSeed pkSeed (wotsLeafAdrs ⟨p.d - 1, t, 0, 0, 0, 0⟩ l)) l l auth.flatten p.hp pkSeed
      (Adrs.setTypeAndClear ⟨p.d - 1, t, 0, 0, 0, 0⟩ TREE) = pkRoot := by
  have hn := hr.wf.n_le
  obtain ⟨s', r', t', l'⟩ := st'
  have hs := htCacheStep_sound p hr pkSeed skSeed pkRoot c hwf sigs node pt pl (p.d - 1) _ _ _ _
    (by simp only [show 0 < p.d - 1 from hd, ↓reduceIte, mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hok
  obtain ⟨xs, hsigs, hs1, hs2, ht', hl', -, htop⟩ := hs
  simp only [show 0 < p.d - 1 from hd, ↓reduceIte] at ht' hl'
  rw [ht] at ht'; rw [hl] at hl'
  subst ht' hl'
  unfold Rust.htCacheStep at hok
  simp only [Adrs.zero, show 0 < p.d - 1 from hd, ↓reduceIte, ht, hl, hlk] at hok
  split at hok
  · cases hok
  · rename_i hchk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨h1, -⟩ := hok
    have hxs : xs = { sig := Rust.wotsSign p pkSeed node skSeed ⟨p.d - 1, t', 0, l', 0, 0⟩, auth } := by
      rw [hsigs] at h1; simpa using h1.symm
    have hpk : Rust.xmssPkFromSig p pkSeed l' { sig := Rust.wotsSign p pkSeed node skSeed ⟨p.d - 1, t', 0, l', 0, 0⟩, auth }
        node ⟨p.d - 1, t', 0, l', 0, 0⟩ = pkRoot :=
      Decidable.byContradiction fun hne => hchk (Or.inr ⟨by omega, hne⟩)
    subst hxs
    rw [xmssPkFromSigR_eq p hr pkSeed l' _ hs1 hs2 node _ ⟨rfl, rfl, rfl⟩] at hpk
    simp only [Spec.Fips205.xmssPkFromSig, Rust.XmssSig.bytes] at hpk
    rw [List.take_left' hs1.flatten_length, List.drop_left' hs1.flatten_length,
      List.take_of_length_le (Nat.le_of_eq hs2.flatten_length)] at hpk
    simp only [] at hpk
    rw [wotsSignR_eq] at hpk
    have hw := wots_correct p hn node skSeed pkSeed ⟨p.d - 1, t', 0, l', 0, 0⟩
    have key : climb p (wotsPkGen p skSeed pkSeed ⟨p.d - 1, t', 0, l', 0, 0⟩) l' l' auth.flatten p.hp pkSeed
        (Adrs.setTypeAndClear ⟨p.d - 1, t', 0, l', 0, 0⟩ TREE) = pkRoot := by
      rw [← hw]; exact hpk
    exact key

/-- **Exact shape of the shipped check below the top layer**: at any non-top layer j,
for ANY authentication path auth' a cache returns, the check passes whenever the cached root
equals the root that auth' climbs to from the real WOTS+ leaf, and the layer-(j+1) message
becomes that climbed root. The check relates auth' only to the cached root, not to pk_root. -/
theorem cache_accepts_self_consistent_lower_layer (p : Params) (pkSeed skSeed pkRoot : Bytes)
    (c : Rust.HypertreeCache) (sigs : List Rust.XmssSig) (node : Bytes) (pt pl j t l : Nat) (auth' : List Bytes)
    (ht : (if 0 < j then pt >>> p.hp else pt) = t) (hl : (if 0 < j then pt &&& ((1 <<< p.hp) - 1) else pl) = l)
    (hj : j + 1 < p.d)
    (hlk : Rust.lookupAuthAndRoot p c j t l = some (auth',
      Rust.xmssPkFromSig p pkSeed l { sig := Rust.wotsSign p pkSeed node skSeed ⟨j, t, 0, l, 0, 0⟩, auth := auth' }
        node ⟨j, t, 0, l, 0, 0⟩)) :
    Rust.htCacheStep p pkSeed skSeed pkRoot c (sigs, node, pt, pl) j =
      .ok (sigs ++ [{ sig := Rust.wotsSign p pkSeed node skSeed ⟨j, t, 0, l, 0, 0⟩, auth := auth' }],
        Rust.xmssPkFromSig p pkSeed l { sig := Rust.wotsSign p pkSeed node skSeed ⟨j, t, 0, l, 0, 0⟩, auth := auth' }
          node ⟨j, t, 0, l, 0, 0⟩, t, l) := by
  unfold Rust.htCacheStep
  simp only [Adrs.zero]
  rw [ht, hl, hlk]
  simp only
  rw [ite_eq_right (fun h => by rcases h with h | ⟨h, _⟩ <;> first | exact h rfl | omega)]


/-! ## (b) Parallel signing -/

theorem takeFors_map (L : List Rust.ForsMTSig) (rest : List Rust.JobOutput) :
    Rust.takeFors L.length (L.map Rust.JobOutput.forsTree ++ rest) = .ok (L, rest) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.length_cons, List.map_cons, List.cons_append, Rust.takeFors, ih]; rfl

theorem takeSubtrees_map (L : List Bytes) (rest : List Rust.JobOutput) :
    Rust.takeSubtrees L.length (L.map Rust.JobOutput.xmssSubtree ++ rest) = .ok (L, rest) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.length_cons, List.map_cons, List.cons_append, Rust.takeSubtrees, ih]; rfl

theorem combineLoop_tree (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (N : Nat → Nat → Bytes)
    (hN : ∀ z t, N (z + 1) t =
      H p pkSeed { tadrs with word2 := z + 1, word3 := t } (N z (2 * t) ++ N z (2 * t + 1))) :
    ∀ cnt base node, Rust.combineLoop p pkSeed tadrs cnt base (node <<< cnt)
      ((List.range (2 ^ cnt)).map fun i => N base (node * 2 ^ cnt + i)) = [N (base + cnt) node] := by
  intro cnt
  induction cnt with
  | zero => intro base node; simp [Rust.combineLoop]
  | succ c ih =>
    intro base node
    unfold Rust.combineLoop
    have h1 : 1 < ((List.range (2 ^ (c + 1))).map fun i => N base (node * 2 ^ (c + 1) + i)).length := by
      simp only [List.length_map, List.length_range]
      exact Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ c + 1 by omega))
    rw [ite_eq_left h1, show (node <<< (c + 1)) >>> 1 = node * 2 ^ c by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_one,
        Nat.mul_div_cancel _ (by decide)],
      hLevel_tree p pkSeed tadrs N hN base node c]
    have := ih (base + 1) node
    rw [Nat.shiftLeft_eq] at this
    rw [this, show base + 1 + c = base + (c + 1) by omega]

/-- The subtree jobs of the layers from auth height H' - n upward. -/
def segJobs (p : Params) (layer t l n : Nat) : List Rust.Job :=
  (List.range n).flatMap fun i =>
    let ah := p.hp - n + i
    (List.range (1 <<< (ah - Rust.XMSS_JOB_HEIGHT))).map fun s =>
      Rust.Job.xmssSubtree layer t ((((l >>> ah) ^^^ 1) <<< (ah - Rust.XMSS_JOB_HEIGHT)) + s)

theorem subtreeJobs_eq (p : Params) (layer t l : Nat) :
    Rust.subtreeJobs p layer t l = segJobs p layer t l (p.hp - Rust.XMSS_JOB_HEIGHT) := by
  unfold Rust.subtreeJobs segJobs
  apply flatMap_range_congr
  intro i hi
  simp only [Rust.XMSS_JOB_HEIGHT] at hi ⊢
  rw [show p.hp - (p.hp - 5) + i = i + 5 by omega]

theorem highAuth_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (layer t l : Nat)
    (batch : Bool) (fa : Adrs) :
    ∀ n ≤ p.hp - Rust.XMSS_JOB_HEIGHT, ∀ rest,
      Rust.highAuth p pkSeed (Rust.treeAdrs ⟨layer, t, 0, 0, 0, 0⟩) l n
        ((segJobs p layer t l n).map (Rust.runJob p pkSeed skSeed batch fa) ++ rest) =
      .ok ((List.range n).map (fun i => Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ (p.hp - n + i)))
        (p.hp - n + i) pkSeed ⟨layer, t, 0, 0, 0, 0⟩), rest) := by
  intro n
  induction n with
  | zero => intro _ rest; rfl
  | succ n ih =>
    intro hn rest
    have hah : 5 ≤ p.hp - (n + 1) := by simp only [Rust.XMSS_JOB_HEIGHT] at hn; omega
    generalize hsib : sibling (l / 2 ^ (p.hp - (n + 1))) = sib
    have hsegs : segJobs p layer t l (n + 1) =
        ((List.range (2 ^ (p.hp - (n + 1) - 5))).map fun s =>
          Rust.Job.xmssSubtree layer t (sib * 2 ^ (p.hp - (n + 1) - 5) + s)) ++ segJobs p layer t l n := by
      unfold segJobs
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      congr 1
      · simp only [Nat.add_zero, Nat.shiftRight_eq_div_pow, xor_one, hsib, Nat.shiftLeft_eq,
          Rust.XMSS_JOB_HEIGHT, Nat.one_mul]
      · apply flatMap_range_congr
        intro i _
        rw [show p.hp - (n + 1) + (i + 1) = p.hp - n + i by omega]
    rw [hsegs, List.map_append, List.append_assoc, List.map_map]
    have hseg : ((List.range (2 ^ (p.hp - (n + 1) - 5))).map
        (Rust.runJob p pkSeed skSeed batch fa ∘ fun s =>
          Rust.Job.xmssSubtree layer t (sib * 2 ^ (p.hp - (n + 1) - 5) + s))) =
        ((List.range (2 ^ (p.hp - (n + 1) - 5))).map fun s =>
          Spec.Fips205.xmssNode p skSeed (sib * 2 ^ (p.hp - (n + 1) - 5) + s) 5 pkSeed ⟨layer, t, 0, 0, 0, 0⟩).map
          Rust.JobOutput.xmssSubtree := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      simp only [Function.comp, Rust.runJob, Rust.XMSS_JOB_HEIGHT]
      rw [xmssNodeR_eq p hr pkSeed skSeed _ ⟨rfl, rfl, rfl⟩]
      rfl
    rw [hseg]
    unfold Rust.highAuth
    simp only [bind, Except.bind]
    have hlen : (1 <<< (p.hp - (n + 1) - Rust.XMSS_JOB_HEIGHT)) = (((List.range (2 ^ (p.hp - (n + 1) - 5))).map fun s =>
        Spec.Fips205.xmssNode p skSeed (sib * 2 ^ (p.hp - (n + 1) - 5) + s) 5 pkSeed ⟨layer, t, 0, 0, 0, 0⟩).length) := by
      simp [Rust.XMSS_JOB_HEIGHT, Nat.one_shiftLeft]
    rw [hlen, takeSubtrees_map]
    simp only
    rw [Nat.shiftRight_eq_div_pow, xor_one, hsib]
    have hc := combineLoop_tree p pkSeed (Rust.treeAdrs ⟨layer, t, 0, 0, 0, 0⟩)
      (fun z t' => Spec.Fips205.xmssNode p skSeed t' z pkSeed ⟨layer, t, 0, 0, 0, 0⟩) (fun z t' => rfl)
      (p.hp - (n + 1) - 5) 5 sib
    rw [show Rust.XMSS_JOB_HEIGHT = 5 from rfl, hc, show 5 + (p.hp - (n + 1) - 5) = p.hp - (n + 1) by omega]
    simp only [List.getLast?_singleton]
    rw [ih (by omega) rest]
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, hsib, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [show p.hp - (n + 1) + (i + 1) = p.hp - n + i by omega]

theorem authFast3_eq (p : Params) (hr : RWF p) (h3 : 3 ≤ p.hp) (pkSeed skSeed : Bytes) (a : Adrs)
    (ha : WotsHashAdrs a) (idx : Nat) :
    Rust.authFast3 p pkSeed skSeed idx a =
      (List.range 3).map fun j => Spec.Fips205.xmssNode p skSeed (sibling (idx / 2 ^ j)) j pkSeed a := by
  have h := xmssAuthPath_eq p hr pkSeed skSeed a ha idx
  unfold Rust.xmssAuthPath at h
  rw [ite_eq_left h3] at h
  have h' := congrArg (List.take 3) h
  rw [List.take_left' (by rfl), ← List.map_take, List.take_range, Nat.min_eq_left h3] at h'
  exact h'

/-- Job::XmssLowAuth outputs the FIPS 205 AUTH nodes of heights 0 .. min(H', 5). -/
theorem lowAuth_eq (p : Params) (hr : RWF p) (h3 : 3 ≤ p.hp) (pkSeed skSeed : Bytes) (batch : Bool) (fa : Adrs)
    (layer t l : Nat) :
    Rust.runJob p pkSeed skSeed batch fa (.xmssLowAuth layer t l) =
      .xmssLowAuth ((List.range (min p.hp Rust.XMSS_JOB_HEIGHT)).map fun j =>
        Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ j)) j pkSeed ⟨layer, t, 0, 0, 0, 0⟩) := by
  simp only [Rust.runJob, Adrs.zero]
  rw [ite_eq_left (by simp [Rust.XMSS_JOB_HEIGHT]; omega), authFast3_eq p hr h3 pkSeed skSeed _ ⟨rfl, rfl, rfl⟩]
  congr 1
  rw [show min p.hp Rust.XMSS_JOB_HEIGHT = 3 + (min p.hp Rust.XMSS_JOB_HEIGHT - 3) by
    simp [Rust.XMSS_JOB_HEIGHT]; omega, List.range_add, List.map_append, List.map_map,
    show 3 + (min p.hp Rust.XMSS_JOB_HEIGHT - 3) - 3 = min p.hp Rust.XMSS_JOB_HEIGHT - 3 by omega]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  rw [xmssNodeR_eq p hr pkSeed skSeed _ ⟨rfl, rfl, rfl⟩, Nat.shiftRight_eq_div_pow, xor_one, Nat.add_comm j 3]

/-- Chain value i after q steps. -/
def cv (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) (i q : Nat) : Bytes :=
  chain p (PRF p pkSeed skSeed { Rust.prfAdrs adrs with word2 := i }) 0 q pkSeed { adrs with word2 := i }

theorem wotsChain_fold (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) :
    ∀ m, (List.range m).foldl (Rust.wotsChainStep p pkSeed adrs) (Rust.wotsChainInit p pkSeed skSeed adrs) =
      ((List.range p.len).map fun i => (List.range (m + 1)).map (cv p pkSeed skSeed adrs i),
        (List.range p.len).map fun i => cv p pkSeed skSeed adrs i m) := by
  intro m
  induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Rust.wotsChainInit, Prod.mk.injEq]
    constructor
    · apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [getElem!_map_range _ _ _ hi]; rfl
    · rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Rust.wotsChainStep, Prod.mk.injEq]
    have hcur : ((List.range p.len).map fun i =>
        chain p ((List.range p.len).map fun i => cv p pkSeed skSeed adrs i m)[i]! m 1 pkSeed { adrs with word2 := i }) =
        (List.range p.len).map fun i => cv p pkSeed skSeed adrs i (m + 1) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [getElem!_map_range _ _ _ hi]
      have := chain_chain p (PRF p pkSeed skSeed { Rust.prfAdrs adrs with word2 := i }) 0 m 1 pkSeed
        { adrs with word2 := i }
      rw [Nat.zero_add] at this
      exact this
    rw [hcur]
    refine ⟨?_, rfl⟩
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [getElem!_map_range _ _ _ hi, getElem!_map_range _ _ _ hi, List.range_succ (n := m + 1), List.map_append]
    rfl

theorem wotsSignFromTable_eq (p : Params) (hr : RWF p) (pkSeed m skSeed : Bytes) (adrs : Adrs) :
    Rust.wotsSignFromTable p m (Rust.wotsChainTable p pkSeed skSeed adrs).1 = Rust.wotsSign p pkSeed m skSeed adrs := by
  simp only [Rust.wotsChainTable, wotsChain_fold, Rust.wotsSignFromTable, Rust.wotsSign]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hd := wotsDigits_lt p m i
  rw [hr.w_eq] at hd
  rw [getElem!_map_range _ _ _ hi, getElem!_map_range _ _ _ (by simp only [Rust.W] at hd ⊢; omega)]
  rfl

theorem wotsChainTable_pk (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (adrs : Adrs) :
    (Rust.wotsChainTable p pkSeed skSeed adrs).2 = wotsPkGen p skSeed pkSeed adrs := by
  simp only [Rust.wotsChainTable, wotsChain_fold, wotsPkGen, wotsSk, flatten_map_range_eq, ← hr.w_eq]
  rfl

/-- The (idx_tree, idx_leaf) schedule of FIPS 205 ht_sign at layer j. -/
def coordOf (p : Params) (idxTree idxLeaf j : Nat) : Nat × Nat :=
  (idxTree / 2 ^ (p.hp * j), if j = 0 then idxLeaf else (idxTree / 2 ^ (p.hp * (j - 1))) % 2 ^ p.hp)

theorem computeLayerCoords_eq (p : Params) (hd : 0 < p.d) (idxTree idxLeaf : Nat) :
    Rust.computeLayerCoords p idxTree idxLeaf = (List.range p.d).map (coordOf p idxTree idxLeaf) := by
  unfold Rust.computeLayerCoords
  have key : ∀ m, (List.range m).foldl (Rust.coordStep p) ([(idxTree, idxLeaf)], idxTree) =
      ((List.range (m + 1)).map (coordOf p idxTree idxLeaf), idxTree / 2 ^ (p.hp * m)) := by
    intro m
    induction m with
    | zero => simp [coordOf]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, Rust.coordStep, mask_mod, shiftRight_div]
      rw [List.range_succ (n := m + 1), List.map_append]
      simp only [List.map_cons, List.map_nil, coordOf, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
  rw [key, show p.d - 1 + 1 = p.d by omega]

/-- One layer of the parallel assembly consumes exactly that layer's job outputs and builds the
xmss_sign signature of the current node, and (below the top) the plain xmss_pk_from_sig root. -/
theorem assembleLayer_eq (p : Params) (hr : RWF p) (h3 : 3 ≤ p.hp) (pkSeed skSeed : Bytes) (batch : Bool)
    (fa : Adrs) (sigs : List Rust.XmssSig) (root : Bytes) (j t l : Nat) (rest : List Rust.JobOutput) :
    Rust.assembleLayer p pkSeed (sigs, root,
        (Rust.layerJobs p j t l).map (Rust.runJob p pkSeed skSeed batch fa) ++ rest) j (t, l) =
      .ok (sigs ++ [Rust.xmssSign p pkSeed root skSeed l ⟨j, t, 0, 0, 0, 0⟩],
        (if j + 1 < p.d then Rust.xmssPkFromSig p pkSeed l (Rust.xmssSign p pkSeed root skSeed l ⟨j, t, 0, 0, 0, 0⟩)
          root ⟨j, t, 0, 0, 0, 0⟩ else root), rest) := by
  have hn := hr.wf.n_le
  unfold Rust.layerJobs
  rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, lowAuth_eq p hr h3,
    subtreeJobs_eq, List.append_assoc, List.append_assoc]
  unfold Rust.assembleLayer
  simp only [Adrs.zero, List.cons_append, bind, Except.bind]
  simp only [List.nil_append]
  rw [highAuth_eq p hr pkSeed skSeed j t l batch fa _ (Nat.le_refl _)]
  simp only [Rust.runJob, Adrs.zero]
  -- the authentication path
  have hauth : ((List.range (min p.hp Rust.XMSS_JOB_HEIGHT)).map fun j' =>
      Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ j')) j' pkSeed ⟨j, t, 0, 0, 0, 0⟩) ++
      ((List.range (p.hp - Rust.XMSS_JOB_HEIGHT)).map fun i =>
        Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ (p.hp - (p.hp - Rust.XMSS_JOB_HEIGHT) + i)))
          (p.hp - (p.hp - Rust.XMSS_JOB_HEIGHT) + i) pkSeed ⟨j, t, 0, 0, 0, 0⟩) =
      (List.range p.hp).map fun j' => Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ j')) j' pkSeed
        ⟨j, t, 0, 0, 0, 0⟩ := by
    simp only [Rust.XMSS_JOB_HEIGHT]
    by_cases h5 : 5 ≤ p.hp
    · rw [Nat.min_eq_right h5, show p.hp - (p.hp - 5) = 5 by omega]
      conv => rhs; rw [show p.hp = 5 + (p.hp - 5) by omega, List.range_add, List.map_append, List.map_map]
      rfl
    · rw [Nat.min_eq_left (by omega), show p.hp - 5 = 0 by omega]
      simp
  rw [hauth]
  have hxs : Rust.XmssSig.mk (Rust.wotsSignFromTable p root (Rust.wotsChainTable p pkSeed skSeed ⟨j, t, 0, l, 0, 0⟩).1)
      ((List.range p.hp).map fun j' => Spec.Fips205.xmssNode p skSeed (sibling (l / 2 ^ j')) j' pkSeed
        ⟨j, t, 0, 0, 0, 0⟩) = Rust.xmssSign p pkSeed root skSeed l ⟨j, t, 0, 0, 0, 0⟩ := by
    rw [wotsSignFromTable_eq p hr, cached_xs_eq p hr, xmssSignR_kp p pkSeed root skSeed l j t 0 l 0 0 0]
  simp only [hxs, pure, Except.pure]
  by_cases hlt : j + 1 < p.d
  · simp only [hlt, ↓reduceIte]
    rw [← hxs]
    simp only [Rust.xmssPkFromSig]
    rw [wotsChainTable_pk p hr, wotsSignFromTable_eq p hr]
    have hsh : Shape p (Rust.wotsSign p pkSeed root skSeed ⟨j, t, 0, l, 0, 0⟩) p.len := wotsSignR_shape p hn _ _ _ _
    rw [wotsPkFromSigR_eq p hr pkSeed _ hsh, wotsSignR_eq, wots_correct p hn]
    rfl
  · simp only [hlt, ↓reduceIte]

/-- The remaining job outputs for layers m .. D - 1. -/
def remainingOuts (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (fa : Adrs) (coords : List (Nat × Nat))
    (m : Nat) : List Rust.JobOutput :=
  ((List.range (p.d - m)).flatMap fun i => Rust.layerJobs p (m + i) coords[m + i]!.1 coords[m + i]!.2).map
    (Rust.runJob p pkSeed skSeed batch fa)

theorem remainingOuts_succ (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (fa : Adrs) (coords : List (Nat × Nat))
    (m : Nat) (hm : m < p.d) :
    remainingOuts p pkSeed skSeed batch fa coords m =
      (Rust.layerJobs p m coords[m]!.1 coords[m]!.2).map (Rust.runJob p pkSeed skSeed batch fa) ++
        remainingOuts p pkSeed skSeed batch fa coords (m + 1) := by
  unfold remainingOuts
  rw [show p.d - m = (p.d - (m + 1)) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.map_append, Nat.add_zero]
  congr 2
  apply flatMap_range_congr
  intro i _
  try simp only [Function.comp]
  rw [show m + (i + 1) = m + 1 + i by omega]

/-- The parallel assembly over all D layers yields exactly the FIPS 205 ht_sign bytes. -/
theorem parallel_layers_eq (p : Params) (hr : RWF p) (h3 : 3 ≤ p.hp) (pkSeed skSeed : Bytes) (batch : Bool)
    (fa : Adrs) (m0 : Bytes) (idxTree idxLeaf : Nat) :
    ∃ sigs root, (List.range p.d).foldlM (fun st layer =>
        Rust.assembleLayer p pkSeed st layer ((List.range p.d).map (coordOf p idxTree idxLeaf))[layer]!)
        ([], m0, remainingOuts p pkSeed skSeed batch fa ((List.range p.d).map (coordOf p idxTree idxLeaf)) 0) =
        .ok (sigs, root, remainingOuts p pkSeed skSeed batch fa ((List.range p.d).map (coordOf p idxTree idxLeaf)) p.d) ∧
      Rust.htBytes sigs = Spec.Fips205.htSign p m0 skSeed pkSeed idxTree idxLeaf := by
  generalize hco : (List.range p.d).map (coordOf p idxTree idxLeaf) = coords
  have hcoord : ∀ m < p.d, coords[m]! = coordOf p idxTree idxLeaf m := by
    intro m hm; rw [← hco, getElem!_map_range _ _ _ hm]
  have key : ∀ m ≤ p.d, ∃ sigs root,
      (List.range m).foldlM (fun st layer => Rust.assembleLayer p pkSeed st layer coords[layer]!)
        ([], m0, remainingOuts p pkSeed skSeed batch fa coords 0) =
        .ok (sigs, root, remainingOuts p pkSeed skSeed batch fa coords m) ∧
      Rust.htBytes sigs = ((List.range m).foldl (htStep p skSeed pkSeed) ([], m0, idxTree, idxLeaf)).1 ∧
      (m < p.d → root = ((List.range m).foldl (htStep p skSeed pkSeed) ([], m0, idxTree, idxLeaf)).2.1) ∧
      ((List.range m).foldl (htStep p skSeed pkSeed) ([], m0, idxTree, idxLeaf)).2.2 = coordOf p idxTree idxLeaf m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], m0, rfl, rfl, fun _ => rfl, by simp [coordOf]⟩
    | succ m ih =>
      intro hm
      obtain ⟨sigs, root, hfold, hb, hroot, hc⟩ := ih (by omega)
      generalize hS : (List.range m).foldl (htStep p skSeed pkSeed) ([], m0, idxTree, idxLeaf) = S at hb hroot hc
      obtain ⟨acc, nd, st, sl⟩ := S
      simp only at hb hroot hc
      have hrt := hroot (by omega)
      subst hb hrt
      have hcm := hcoord m (by omega)
      rw [← hc] at hcm
      refine ⟨sigs ++ [Rust.xmssSign p pkSeed root skSeed sl ⟨m, st, 0, 0, 0, 0⟩],
        (if m + 1 < p.d then Rust.xmssPkFromSig p pkSeed sl (Rust.xmssSign p pkSeed root skSeed sl ⟨m, st, 0, 0, 0, 0⟩)
          root ⟨m, st, 0, 0, 0, 0⟩ else root), ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.foldlM_append, hfold]
        simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
        rw [remainingOuts_succ p pkSeed skSeed batch fa coords m (by omega), hcm, assembleLayer_eq p hr h3]
        rfl
      · rw [List.range_succ, List.foldl_append, hS]
        simp only [List.foldl_cons, List.foldl_nil, htStep, Adrs.zero, htBytes_append]
        rw [xmssSignR_bytes p hr _ _ _ _ _ ⟨rfl, rfl, rfl⟩]
      · intro hlt
        rw [List.range_succ, List.foldl_append, hS, ite_eq_left hlt]
        simp only [List.foldl_cons, List.foldl_nil, htStep, Adrs.zero]
        rw [xmssPkFromSig_xmssSignR p hr _ _ _ _ _ ⟨rfl, rfl, rfl⟩]
      · rw [List.range_succ, List.foldl_append, hS]
        simp only [List.foldl_cons, List.foldl_nil, htStep]
        have : st = idxTree / 2 ^ (p.hp * m) := by
          have := congrArg Prod.fst hc; simpa [coordOf] using this
        simp only [coordOf, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, this, shiftRight_div]
  obtain ⟨sigs, root, hfold, hb, -⟩ := key p.d (Nat.le_refl _)
  exact ⟨sigs, root, hfold, hb⟩

theorem forsJobs_out (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (md : Bytes) (fa : Adrs) :
    ((List.range p.k).map (fun i => Rust.Job.forsTree i (base2b md p.a p.k)[i]!)).map
      (Rust.runJob p pkSeed skSeed batch fa) =
      (Rust.forsSign p pkSeed batch md skSeed fa).map Rust.JobOutput.forsTree := by
  simp only [Rust.forsSign, List.map_map]
  rfl

/-- **(b) parallel_sign_eq_plain**: for all 12 parameter sets and either value of
batch_fors_subtrees(), parallel signing (try_sign_parallel_with_context: FORS tree jobs,
XmssLowAuth / XmssSubtree / WotsTable jobs, ordered collect and reassembly) returns exactly
what plain signing returns: the same error / success outcome and the same signature bytes. -/
theorem parallel_sign_eq_plain (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg ctx : Bytes) (optRand : Option Bytes) :
    (Rust.trySignParallelWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand).map
        Rust.Sig.bytes =
      (Rust.trySignWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand).map
        Rust.Sig.bytes := by
  have hr := rwf_all p hp
  have h3 : 3 ≤ p.hp := by
    simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd : 0 < p.d := hr.wf.d_pos
  unfold Rust.trySignParallelWithContext Rust.trySignWithContext
  split
  · rfl
  split
  · rfl
  simp only [Rust.rawSlhSignInternal, splitDigestR_eq p hr]
  generalize Hmsg p _ _ _ _ = digest
  generalize hfa : Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest) = fa
  rw [computeLayerCoords_eq p hd]
  simp only [Rust.buildJobs, List.map_append, List.length_map, List.length_range]
  rw [forsJobs_out]
  have hk : p.k = (Rust.forsSign p (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed batch (digest.take p.mdBytes)
      (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed fa).length := by simp [Rust.forsSign]
  conv => lhs; rw [hk]
  rw [takeFors_map]
  simp only
  have hrem : ((List.range p.d).flatMap fun layer =>
      Rust.layerJobs p layer ((List.range p.d).map (coordOf p (digestTree p digest) (digestLeaf p digest)))[layer]!.1
        ((List.range p.d).map (coordOf p (digestTree p digest) (digestLeaf p digest)))[layer]!.2).map
      (Rust.runJob p (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed
        batch fa) =
      remainingOuts p (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed
        batch fa ((List.range p.d).map (coordOf p (digestTree p digest) (digestLeaf p digest))) 0 := by
    unfold remainingOuts
    simp only [Nat.sub_zero, Nat.zero_add]
  rw [hrem]
  obtain ⟨sigs, root, hfold, hb⟩ := parallel_layers_eq p hr h3 (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed
    (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed batch fa
    (Rust.forsPkFromSig p (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed
      (Rust.forsSign p (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed batch (digest.take p.mdBytes)
        (Rust.fromSeedParts p skSeed skPrf pkSeed).skSeed fa) (digest.take p.mdBytes) fa)
    (digestTree p digest) (digestLeaf p digest)
  rw [hfold]
  simp only [Except.map, Rust.Sig.bytes]
  rw [hb, htSignR_eq p hr]

/-! ## (c) Concrete instance: a modified self-consistent lower layer satisfies the check -/

theorem offset_lt (p : Params) (h l : Nat) (hh : h < p.hp) (hl : l < 2 ^ p.hp) :
    Rust.levelOffset p h + sibling (l / 2 ^ h) < Rust.nodesPerTree p := by
  have hdiv : l / 2 ^ h < 2 ^ (p.hp - h) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, show p.hp - h + h = p.hp by omega]; exact hl
  have hs := sibling_lt _ _ (by omega) hdiv
  simp only [Rust.levelOffset, Rust.nodesPerTree, Nat.one_shiftLeft]
  have e1 : 2 ^ (p.hp + 1 - h) = 2 * 2 ^ (p.hp - h) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ (p.hp + 1 - h) ≤ 2 ^ (p.hp + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have e3 : 2 ≤ 2 ^ (p.hp - h) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ p.hp - h by omega); simpa using this
  omega

/-- Any cache whose stored nodes are all n bytes satisfies LookupWF. -/
theorem lookupWF_of_nodes (p : Params) (c : Rust.HypertreeCache)
    (hc : ∀ buf ∈ c.layerTrees, ∀ x ∈ buf, x.length = p.n) : LookupWF p c := by
  intro j t l auth r hl hlk
  unfold Rust.lookupAuthAndRoot at hlk
  split at hlk
  · cases hlk
  split at hlk
  · cases hlk
  rename_i trees htr
  simp only at hlk
  split at hlk
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨rfl, -⟩ := hlk
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨h, hh, rfl⟩ := hx
    have hbuf := hc trees (List.mem_of_getElem? htr)
    have hslen : ((trees.drop (t * Rust.nodesPerTree p)).take (Rust.nodesPerTree p)).length = Rust.nodesPerTree p := by
      simp only [List.length_take, List.length_drop]; omega
    have ho := offset_lt p h l hh hl
    rw [Nat.shiftRight_eq_div_pow, xor_one]
    apply hbuf
    apply List.mem_of_mem_drop
    apply List.mem_of_mem_take
    exact getElem!_mem' _ _ (by rw [hslen]; exact ho)
  · cases hlk

theorem htCacheStep_congr (p : Params) (pkSeed skSeed pkRoot : Bytes) (c1 c2 : Rust.HypertreeCache)
    (st : List Rust.XmssSig × Bytes × Nat × Nat) (j : Nat)
    (h : ∀ t l, Rust.lookupAuthAndRoot p c1 j t l = Rust.lookupAuthAndRoot p c2 j t l) :
    Rust.htCacheStep p pkSeed skSeed pkRoot c1 st j = Rust.htCacheStep p pkSeed skSeed pkRoot c2 st j := by
  unfold Rust.htCacheStep
  simp only [h]

theorem foldlM_congr_lookup (p : Params) (pkSeed skSeed pkRoot : Bytes) (c1 c2 : Rust.HypertreeCache)
    (init : List Rust.XmssSig × Bytes × Nat × Nat) (J : Nat)
    (h : ∀ j < J, ∀ t l, Rust.lookupAuthAndRoot p c1 j t l = Rust.lookupAuthAndRoot p c2 j t l) :
    (List.range J).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot c1) init =
      (List.range J).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot c2) init := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [List.range_succ, List.foldlM_append, List.foldlM_append, ih (fun j hj => h j (by omega))]
    congr 1
    funext st
    simp only [List.foldlM_cons, List.foldlM_nil]
    rw [htCacheStep_congr p pkSeed skSeed pkRoot c1 c2 st J (h J (by omega))]

/-- The alternative layer-(D-2) tree: the honest tree with the level-0 node at position s replaced
by g and the root replaced by r. -/
def altTree (p : Params) (skSeed pkSeed : Bytes) (A : Adrs) (s : Nat) (g r : Bytes) : List Bytes :=
  ((List.range (p.hp + 1)).map fun lv =>
    if lv = 0 then (specLevel p skSeed pkSeed A 0).set s g
    else if lv = p.hp then [r] else specLevel p skSeed pkSeed A lv).flatten

/-- A two-layer cache that is honest except for one tree of layer D - 2. -/
def altCache (p : Params) (skSeed pkSeed pkRoot : Bytes) (t0 s : Nat) (g r : Bytes) : Rust.HypertreeCache :=
  { pkSeed, pkRoot,
    layerTrees := [(List.range (1 <<< (0 * p.hp))).flatMap fun t => Rust.precomputeTree p pkSeed skSeed (p.d - 1 - 0) t,
      (List.range (1 <<< (1 * p.hp))).flatMap fun t =>
        if t = t0 then altTree p skSeed pkSeed { Adrs.zero with layer := p.d - 1 - 1, tree := t0 } s g r
        else Rust.precomputeTree p pkSeed skSeed (p.d - 1 - 1) t] }

theorem lookup_congr (p : Params) (c1 c2 : Rust.HypertreeCache) (j t l : Nat)
    (h : c1.layerTrees[p.d - 1 - j]? = c2.layerTrees[p.d - 1 - j]?) :
    Rust.lookupAuthAndRoot p c1 j t l = Rust.lookupAuthAndRoot p c2 j t l := by
  unfold Rust.lookupAuthAndRoot
  rw [h]

theorem altTree_level_length (p : Params) (skSeed pkSeed : Bytes) (A : Adrs) (s : Nat) (g r : Bytes) (lv : Nat)
    (hlv : lv ≤ p.hp) :
    ((fun lv => if lv = 0 then (specLevel p skSeed pkSeed A 0).set s g
      else if lv = p.hp then [r] else specLevel p skSeed pkSeed A lv) lv).length = 2 ^ (p.hp - lv) := by
  simp only
  split
  · rename_i h0; subst h0; rw [List.length_set, specLevel_length]
  · split
    · rename_i _ h1; subst h1; simp
    · rw [specLevel_length]

theorem altTree_length (p : Params) (skSeed pkSeed : Bytes) (A : Adrs) (s : Nat) (g r : Bytes) :
    (altTree p skSeed pkSeed A s g r).length = Rust.nodesPerTree p := by
  unfold altTree
  rw [List.length_flatten, List.map_map]
  have : (List.map (List.length ∘ fun lv => if lv = 0 then (specLevel p skSeed pkSeed A 0).set s g
      else if lv = p.hp then [r] else specLevel p skSeed pkSeed A lv) (List.range (p.hp + 1))) =
      (List.range (p.hp + 1)).map fun i => 2 ^ (p.hp - i) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    exact altTree_level_length p skSeed pkSeed A s g r i (by omega)
  rw [this, ← levelOffset_eq_sum p (p.hp + 1) (Nat.le_refl _)]
  simp [Rust.levelOffset, Rust.nodesPerTree, Nat.one_shiftLeft]

/-- The alternative cache returns, for the selected (layer D - 2, tree t0, leaf l0), the honest
authentication path with its level-0 node replaced by g, together with the stored root r. -/
theorem lookup_alt (p : Params) (hr : RWF p) (skSeed pkSeed pkRoot : Bytes) (t0 l0 : Nat) (g r : Bytes)
    (ht0 : t0 < 2 ^ p.hp) (hl0 : l0 < 2 ^ p.hp) (h3 : 0 < p.hp) :
    Rust.lookupAuthAndRoot p (altCache p skSeed pkSeed pkRoot t0 (sibling l0) g r) (p.d - 2) t0 l0 =
      some ((List.range p.hp).map (fun h => if h = 0 then g else
          Spec.Fips205.xmssNode p skSeed (sibling (l0 / 2 ^ h)) h pkSeed ⟨p.d - 2, t0, 0, 0, 0, 0⟩), r) := by
  have hd2 := hr.d_two
  unfold Rust.lookupAuthAndRoot altCache
  rw [ite_eq_right (by omega), show p.d - 1 - (p.d - 2) = 1 by omega]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hlen : ∀ i < 1 <<< (1 * p.hp), (if i = t0 then altTree p skSeed pkSeed
      { Adrs.zero with layer := p.d - 1 - 1, tree := t0 } (sibling l0) g r
      else Rust.precomputeTree p pkSeed skSeed (p.d - 1 - 1) i).length = Rust.nodesPerTree p := by
    intro i _; split
    · exact altTree_length p skSeed pkSeed _ _ g r
    · exact precomputeTree_length p hr _ _ _ _
  rw [length_flatMap_range _ _ _ hlen]
  have hnum : t0 + 1 ≤ 1 <<< (1 * p.hp) := by rw [Nat.one_shiftLeft, Nat.one_mul]; omega
  have hle : t0 * Rust.nodesPerTree p + Rust.nodesPerTree p ≤ (1 <<< (1 * p.hp)) * Rust.nodesPerTree p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hnum
  rw [ite_eq_left hle, slice_flatMap_range _ _ _ hlen t0 (by omega), ite_eq_left rfl]
  simp only [Adrs.zero, show p.d - 1 - 1 = p.d - 2 by omega]
  generalize hA : (⟨p.d - 2, t0, 0, 0, 0, 0⟩ : Adrs) = A
  generalize hF : (fun lv => if lv = 0 then (specLevel p skSeed pkSeed A 0).set (sibling l0) g
      else if lv = p.hp then [r] else specLevel p skSeed pkSeed A lv) = F
  have hFl : ∀ lv ≤ p.hp, (F lv).length = 2 ^ (p.hp - lv) := by
    intro lv hlv; rw [← hF]; exact altTree_level_length p skSeed pkSeed A (sibling l0) g r lv hlv
  have hsum : ∀ h ≤ p.hp + 1, Rust.levelOffset p h = ((List.range h).map fun i => (F i).length).sum := by
    intro h hh
    rw [levelOffset_eq_sum p h hh]
    congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; rw [hFl i (by omega)]
  unfold altTree
  rw [hF]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro h hh
      rw [List.mem_range] at hh
      have hdiv : l0 / 2 ^ h < 2 ^ (p.hp - h) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, show p.hp - h + h = p.hp by omega]
        exact hl0
      have hs := sibling_lt _ _ (by omega) hdiv
      rw [Nat.shiftRight_eq_div_pow, xor_one, hsum h (by omega),
        flatten_getElem! _ h (p.hp + 1) _ (by omega) (by rw [hFl h (by omega)]; exact hs)]
      rw [← hF]
      simp only
      split
      · rename_i h0
        subst h0
        simp only [Nat.pow_zero, Nat.div_one]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by rw [specLevel_length]; simpa using hs)]
        rfl
      · rename_i h0
        rw [ite_eq_right (by omega)]
        unfold specLevel
        rw [getElem!_map_range _ _ _ hs]
    · have hnpt : Rust.nodesPerTree p - 1 = Rust.levelOffset p p.hp + 0 := by
        simp only [Rust.nodesPerTree, Rust.levelOffset, Nat.one_shiftLeft, show p.hp + 1 - p.hp = 1 by omega]
        have : 2 ≤ 2 ^ (p.hp + 1) := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ p.hp + 1 by omega); simpa using this
        omega
      rw [hnpt, hsum p.hp (by omega), flatten_getElem! _ p.hp (p.hp + 1) 0 (by omega)
        (by rw [hFl p.hp (by omega)]; simp)]
      rw [← hF]
      simp only [show ¬ p.hp = 0 by omega, ↓reduceIte, List.getElem!_cons_zero]

theorem specLevel_mem_length (p : Params) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (A : Adrs) (lv : Nat) :
    ∀ x ∈ specLevel p skSeed pkSeed A lv, x.length = p.n := by
  intro x hx
  simp only [specLevel, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact xmssNode_length p hn _ _ _ _ _

theorem precomputeTree_mem_length (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (l t : Nat) :
    ∀ x ∈ Rust.precomputeTree p pkSeed skSeed l t, x.length = p.n := by
  intro x hx
  rw [precomputeTree_eq p hr] at hx
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨_, ⟨lv, _, rfl⟩, hx⟩ := hx
  exact specLevel_mem_length p hr.wf.n_le skSeed pkSeed _ lv x hx

theorem altTree_mem_length (p : Params) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (A : Adrs) (s : Nat) (g r : Bytes)
    (hg : g.length = p.n) (hrl : r.length = p.n) :
    ∀ x ∈ altTree p skSeed pkSeed A s g r, x.length = p.n := by
  intro x hx
  simp only [altTree, List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨_, ⟨lv, _, rfl⟩, hx⟩ := hx
  split at hx
  · rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact specLevel_mem_length p hn skSeed pkSeed A 0 x h
    · rw [h]; exact hg
  · split at hx
    · simp only [List.mem_singleton] at hx; rw [hx]; exact hrl
    · exact specLevel_mem_length p hn skSeed pkSeed A lv x hx

theorem climbR_length (p : Params) (hn : p.n ≤ 32) (pkSeed : Bytes) (t : Adrs) (auth : List Bytes) (node : Bytes)
    (idx height : Nat) (hh : 0 < height) : (Rust.climbR p pkSeed t auth node idx height).length = p.n := by
  unfold Rust.climbR
  obtain ⟨h', rfl⟩ : ∃ h', height = h' + 1 := ⟨height - 1, by omega⟩
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> exact H_length p hn _ _ _

theorem htBytes_ne_of_auth0 (p : Params) (pre : List Rust.XmssSig) (x1 x2 y1 y2 : Rust.XmssSig)
    (hs1 : x1.sig.flatten.length = x2.sig.flatten.length) (hb : x1.bytes.length = x2.bytes.length)
    (ha : x1.auth.flatten.take p.n ≠ x2.auth.flatten.take p.n) :
    Rust.htBytes (pre ++ [x1] ++ [y1]) ≠ Rust.htBytes (pre ++ [x2] ++ [y2]) := by
  intro h
  rw [htBytes_append, htBytes_append, htBytes_append, htBytes_append, List.append_assoc, List.append_assoc] at h
  have h' := List.append_cancel_left h
  have h2 := (List.append_inj h' hb).1
  simp only [Rust.XmssSig.bytes] at h2
  have h3 := (List.append_inj h2 hs1).2
  exact ha (by rw [h3])

/-- **Concrete instance (hypertree level)**: for every parameter set with D >= 3 (all 12
shipped sets), every signing key and every message / index, there is a cache value that is bound
to (PK.seed, PK.root), passes LookupWF, and is honest everywhere except one tree of layer D - 2,
for which ht_sign_with_cache returns Ok, the hypertree signature verifies, and yet its bytes differ
from the plain (FIPS 205) ht_sign bytes. -/
theorem ht_alt_lower_layer_accepted (p : Params) (hr : RWF p) (hhp : 0 < p.hp) (hd3 : 3 ≤ p.d) (hn0 : 0 < p.n)
    (skSeed pkSeed m : Bytes) (idxTree idxLeaf : Nat)
    (htree : idxTree < 2 ^ (p.hp * (p.d - 1))) (hleaf : idxLeaf < 2 ^ p.hp) :
    ∃ c : Rust.HypertreeCache, c.pkSeed = pkSeed ∧
      c.pkRoot = Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩ ∧ LookupWF p c ∧
      ∃ sigs, Rust.htSignWithCache p pkSeed m skSeed idxTree idxLeaf
          (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) c = .ok sigs ∧
        htVerify p m (Rust.htBytes sigs) pkSeed idxTree idxLeaf
          (Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩) = true ∧
        Rust.htBytes sigs ≠ Spec.Fips205.htSign p m skSeed pkSeed idxTree idxLeaf := by
  have hn := hr.wf.n_le
  generalize hR : Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed ⟨p.d - 1, 0, 0, 0, 0, 0⟩ = pkRoot
  have hRl : pkRoot.length = p.n := hR ▸ xmssNode_length p hn _ _ _ _ _
  -- the honest two-layer cache
  have hH2wf : LookupWF p (Rust.precompute p skSeed pkSeed pkRoot 2) := by
    apply lookupWF_of_nodes
    intro buf hbuf x hx
    simp only [Rust.precompute, List.mem_map, List.mem_range] at hbuf
    obtain ⟨k, _, rfl⟩ := hbuf
    simp only [List.mem_flatMap, List.mem_range] at hx
    obtain ⟨t, _, hx⟩ := hx
    exact precomputeTree_mem_length p hr pkSeed skSeed _ _ x hx
  obtain ⟨sigsH, hH, hbH⟩ := htSignWithCache_honest p hr skSeed pkSeed m 2 idxTree idxLeaf htree hleaf
  rw [hR] at hH
  unfold Rust.htSignWithCache at hH
  rw [show p.d = (p.d - 3 + 1) + 1 + 1 by omega, List.range_succ, List.range_succ, List.foldlM_append,
    List.foldlM_append] at hH
  generalize hF0 : (List.range (p.d - 3 + 1)).foldlM (Rust.htCacheStep p pkSeed skSeed pkRoot
    (Rust.precompute p skSeed pkSeed pkRoot 2)) ([], m, idxTree, idxLeaf) = F0 at hH
  cases F0 with
  | error e => cases hH
  | ok st0 =>
  obtain ⟨pre, root, tr, lf⟩ := st0
  obtain ⟨-, htr, -, -, -⟩ := htCache_fold_sound p hr pkSeed skSeed pkRoot m _ hH2wf idxTree idxLeaf hleaf
    (p.d - 3) (by omega) pre root tr lf hF0
  -- coordinates of layer D - 2
  have hj : p.d - 3 + 1 = p.d - 2 := by omega
  have ht0 : tr >>> p.hp < 2 ^ p.hp := by
    rw [htr, shiftRight_div]
    have := div_tree_bound p idxTree (p.d - 3 + 1) (by omega) htree
    rwa [show (p.d - 1 - (p.d - 3 + 1)) * p.hp = p.hp by
      rw [show p.d - 1 - (p.d - 3 + 1) = 1 by omega, Nat.one_mul]] at this
  have hl0 : tr &&& ((1 <<< p.hp) - 1) < 2 ^ p.hp := by rw [mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize ht0d : tr >>> p.hp = t0 at ht0
  generalize hl0d : tr &&& ((1 <<< p.hp) - 1) = l0 at hl0
  -- honest step at layer D - 2
  obtain ⟨rootH, hstepH, -⟩ := htCacheStep_honest p hr skSeed pkSeed 2 pre root tr lf (p.d - 2) t0 l0 (by omega)
    (by rw [ite_eq_left (by omega)]; exact ht0d) (by rw [ite_eq_left (by omega)]; exact hl0d)
    (by rw [show (p.d - 1 - (p.d - 2)) * p.hp = p.hp by
      rw [show p.d - 1 - (p.d - 2) = 1 by omega, Nat.one_mul]]; exact ht0) hl0 (by omega)
  rw [hR] at hstepH
  -- the alternative cache
  generalize hh0 : Spec.Fips205.xmssNode p skSeed (sibling (l0 / 2 ^ 0)) 0 pkSeed ⟨p.d - 2, t0, 0, 0, 0, 0⟩ = h0
  generalize hg : (if h0 = List.replicate p.n (0 : UInt8) then List.replicate p.n (1 : UInt8)
    else List.replicate p.n (0 : UInt8) : Bytes) = g
  have hgl : g.length = p.n := by rw [← hg]; split <;> simp
  have hgne : g ≠ h0 := by
    rw [← hg]
    split
    · rename_i h; rw [h]; intro he
      have hpos : 0 < p.n := hn0
      have := congrArg (fun l => l[0]?) he
      simp [hpos] at this
    · rename_i h; exact fun he => h he.symm
  generalize hfa : ((List.range p.hp).map fun h => if h = 0 then g else
    Spec.Fips205.xmssNode p skSeed (sibling (l0 / 2 ^ h)) h pkSeed ⟨p.d - 2, t0, 0, 0, 0, 0⟩) = fauth
  generalize hrf : Rust.xmssPkFromSig p pkSeed l0
    { sig := Rust.wotsSign p pkSeed root skSeed ⟨p.d - 2, t0, 0, l0, 0, 0⟩, auth := fauth } root
    ⟨p.d - 2, t0, 0, l0, 0, 0⟩ = r'
  have hrl : r'.length = p.n := by rw [← hrf]; exact climbR_length p hn _ _ _ _ _ _ hhp
  let c := altCache p skSeed pkSeed pkRoot t0 (sibling l0) g r'
  have hcwf : LookupWF p c := by
    apply lookupWF_of_nodes
    intro buf hbuf x hx
    simp only [c, altCache, List.mem_cons, List.not_mem_nil, or_false] at hbuf
    rcases hbuf with rfl | rfl
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨t, _, hx⟩ := hx
      exact precomputeTree_mem_length p hr pkSeed skSeed _ _ x hx
    · simp only [List.mem_flatMap, List.mem_range] at hx
      obtain ⟨t, _, hx⟩ := hx
      split at hx
      · exact altTree_mem_length p hn skSeed pkSeed _ _ g r' hgl hrl x hx
      · exact precomputeTree_mem_length p hr pkSeed skSeed _ _ x hx
  have hlowc : ∀ j < p.d - 2, ∀ t l, Rust.lookupAuthAndRoot p c j t l =
      Rust.lookupAuthAndRoot p (Rust.precompute p skSeed pkSeed pkRoot 2) j t l := by
    intro j hj t l
    apply lookup_congr
    simp only [c, altCache, Rust.precompute]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have htopc : ∀ t l, Rust.lookupAuthAndRoot p c (p.d - 1) t l =
      Rust.lookupAuthAndRoot p (Rust.precompute p skSeed pkSeed pkRoot 2) (p.d - 1) t l := by
    intro t l
    apply lookup_congr
    simp only [c, altCache, Rust.precompute, Nat.sub_self, List.getElem?_cons_zero]
    rw [List.getElem?_map, List.getElem?_range (by decide)]
    rfl
  have hmidc : Rust.lookupAuthAndRoot p c (p.d - 2) t0 l0 = some (fauth, r') := by
    rw [← hfa]
    exact lookup_alt p hr skSeed pkSeed pkRoot t0 l0 g r' ht0 hl0 hhp
  -- run on the alternative cache
  have hstepF := cache_accepts_self_consistent_lower_layer p pkSeed skSeed pkRoot c pre root tr lf (p.d - 2) t0 l0 fauth
    (by rw [ite_eq_left (by omega)]; exact ht0d) (by rw [ite_eq_left (by omega)]; exact hl0d) (by omega)
    (by rw [hmidc, hrf])
  rw [hrf] at hstepF
  have htop0 : t0 >>> p.hp = 0 := by
    rw [← ht0d, htr, shiftRight_div, shiftRight_div, Nat.div_eq_of_lt]
    rw [show p.hp * (p.d - 3 + 1 + 1) = p.hp * (p.d - 1) by congr 1; omega]; exact htree
  obtain ⟨rootT, hstepT, -⟩ := htCacheStep_honest p hr skSeed pkSeed 2
    (pre ++ [{ sig := Rust.wotsSign p pkSeed root skSeed ⟨p.d - 2, t0, 0, l0, 0, 0⟩, auth := fauth }]) r' t0 l0 (p.d - 1)
    (t0 >>> p.hp) (t0 &&& ((1 <<< p.hp) - 1)) (by omega) (by rw [ite_eq_left (by omega)]) (by rw [ite_eq_left (by omega)])
    (by rw [htop0]; exact Nat.two_pow_pos _) (by rw [mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun _ => htop0)
  rw [hR, ← htCacheStep_congr p pkSeed skSeed pkRoot c _ _ (p.d - 1) htopc] at hstepT
  refine ⟨c, rfl, rfl, hcwf,
    pre ++ [{ sig := Rust.wotsSign p pkSeed root skSeed ⟨p.d - 2, t0, 0, l0, 0, 0⟩, auth := fauth }] ++
      [Rust.xmssSign p pkSeed r' skSeed (t0 &&& ((1 <<< p.hp) - 1)) ⟨p.d - 1, t0 >>> p.hp, 0, 0, 0, 0⟩], ?_, ?_, ?_⟩
  · unfold Rust.htSignWithCache
    rw [show p.d = (p.d - 3 + 1) + 1 + 1 by omega, List.range_succ, List.range_succ, List.foldlM_append,
      List.foldlM_append, foldlM_congr_lookup p pkSeed skSeed pkRoot c _ _ _ (fun j hj t l => hlowc j (by omega) t l),
      hF0]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
    rw [show p.d - 3 + 1 + 1 + 1 = p.d by omega, hj, hstepF]
    simp only
    simp only [pure, Except.pure]
    rw [show p.d - 3 + 2 = p.d - 1 by omega, hstepT]
    rfl
  · rw [← hR]
    apply htSignWithCache_sound p hr pkSeed skSeed m c hcwf idxTree idxLeaf htree hleaf
    rw [hR]
    unfold Rust.htSignWithCache
    rw [show p.d = (p.d - 3 + 1) + 1 + 1 by omega, List.range_succ, List.range_succ, List.foldlM_append,
      List.foldlM_append, foldlM_congr_lookup p pkSeed skSeed pkRoot c _ _ _ (fun j hj t l => hlowc j (by omega) t l),
      hF0]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
    rw [show p.d - 3 + 1 + 1 + 1 = p.d by omega, hj, hstepF]
    simp only
    simp only [pure, Except.pure]
    rw [show p.d - 3 + 2 = p.d - 1 by omega, hstepT]
    rfl
  · rw [← hbH]
    -- the honest run
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at hH
    rw [hj, hstepH] at hH
    simp only [pure, Except.pure] at hH
    generalize hT : Rust.htCacheStep p pkSeed skSeed pkRoot (Rust.precompute p skSeed pkSeed pkRoot 2)
      (pre ++ [Rust.xmssSign p pkSeed root skSeed l0 ⟨p.d - 2, t0, 0, 0, 0, 0⟩], rootH, t0, l0) (p.d - 3 + 2) = T at hH
    cases T with
    | error e => cases hH
    | ok st3 =>
    obtain ⟨s3, r3, t3, l3⟩ := st3
    simp only [Except.map, Except.ok.injEq] at hH
    subst hH
    obtain ⟨xsT, hs3, -⟩ := htCacheStep_sound p hr pkSeed skSeed pkRoot _ hH2wf _ rootH t0 l0 (p.d - 3 + 2) _ _ _ _
      (by rw [ite_eq_left (by omega), mask_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hT
    rw [hs3]
    have hshF : Shape p fauth p.hp := by
      rw [← hfa]; exact shape_map_range p _ _ fun h _ => by
        split
        · exact hgl
        · exact xmssNode_length p hn _ _ _ _ _
    have hshH := xmssSignR_shapes p hr pkSeed root skSeed l0 ⟨p.d - 2, t0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
    have hsF := wotsSignR_shape p hn pkSeed root skSeed ⟨p.d - 2, t0, 0, l0, 0, 0⟩
    apply htBytes_ne_of_auth0 p pre _ _ _ _
    · rw [hsF.flatten_length, hshH.1.flatten_length]
    · rw [xmssSig_bytes_length p _ hsF hshF, xmssSig_bytes_length p _ hshH.1 hshH.2]
    · have hfh : fauth = g :: (List.range (p.hp - 1)).map (fun h => Spec.Fips205.xmssNode p skSeed
          (sibling (l0 / 2 ^ (h + 1))) (h + 1) pkSeed ⟨p.d - 2, t0, 0, 0, 0, 0⟩) := by
        rw [← hfa, show p.hp = (p.hp - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [↓reduceIte, show p.hp - 1 + 1 - 1 = p.hp - 1 by omega]
        congr 1
      have hah : (Rust.xmssSign p pkSeed root skSeed l0 ⟨p.d - 2, t0, 0, 0, 0, 0⟩).auth =
          h0 :: (List.range (p.hp - 1)).map (fun h => Spec.Fips205.xmssNode p skSeed
            (sibling (l0 / 2 ^ (h + 1))) (h + 1) pkSeed ⟨p.d - 2, t0, 0, l0, 0, 0⟩) := by
        simp only [Rust.xmssSign]
        rw [xmssAuthPath_eq p hr pkSeed skSeed _ ⟨rfl, rfl, rfl⟩, show p.hp = (p.hp - 1) + 1 by omega,
          List.range_succ_eq_map, List.map_cons, List.map_map, ← hh0]
        simp only [specXmssNode_kp]
        rw [show p.hp - 1 + 1 - 1 = p.hp - 1 by omega]
        rfl
      simp only [hfh, hah, List.flatten_cons]
      rw [List.take_left' hgl, List.take_left' (by rw [← hh0]; exact xmssNode_length p hn _ _ _ _ _)]
      exact hgne

/-- **Concrete instance (signature level)**: for all 12 shipped parameter sets, every signing
key, message, context and opt_rand, there is a cache value bound to the key's (pk_seed, pk_root),
satisfying LookupWF, equal to the honest two-layer cache except for one tree of layer D - 2 (one
authentication node modified and that tree's stored root replaced by the root the modified path
climbs to), for which try_sign_with_cache_and_context returns Ok, the signature verifies under
Spec.Fips205.verify, and the signature bytes differ from the plain signature. Below the top
layer the check computed == cached_root binds a cached layer to its own stored root rather than
to pk_root. In slh-dsa/src/cache.rs, layer_trees is private and only constructed by precompute. -/
theorem cache_alt_lower_layer_accepted (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg ctx : Bytes) (optRand : Option Bytes) (h3 : pkSeed.length = p.n)
    (hctx : ctx.length ≤ 255) (hrand : Rust.randLenBad p optRand = false) :
    ∃ c : Rust.HypertreeCache, c.pkSeed = (Rust.fromSeedParts p skSeed skPrf pkSeed).pkSeed ∧
      c.pkRoot = (Rust.fromSeedParts p skSeed skPrf pkSeed).pkRoot ∧ LookupWF p c ∧
      ∃ sig, Rust.trySignWithCacheAndContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand c =
          .ok sig ∧
        verify p (Rust.fromSeedParts p skSeed skPrf pkSeed).vkBytes msg ctx sig.bytes = true ∧
        ∃ sigP, Rust.trySignWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand = .ok sigP ∧
          sig.bytes ≠ sigP.bytes := by
  have hr := rwf_all p hp
  have hpar : 0 < p.hp ∧ 3 ≤ p.d ∧ 0 < p.n := by
    simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hroot := fromSeedParts_root' p hr skSeed skPrf pkSeed
  generalize hsk : Rust.fromSeedParts p skSeed skPrf pkSeed = sk at hroot
  have hskS : sk.skSeed = skSeed := by rw [← hsk]; rfl
  have hpkS : sk.pkSeed = pkSeed := by rw [← hsk]; rfl
  generalize hdig : Hmsg p (PRFmsg p sk.skPrf (optRand.getD sk.pkSeed) (Rust.ctxMsg ctx msg)) sk.pkSeed sk.pkRoot
    (Rust.ctxMsg ctx msg) = digest
  generalize hfa : Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest) = fa
  generalize hfs : Rust.forsSign p sk.pkSeed batch (digest.take p.mdBytes) sk.skSeed fa = forsSig
  generalize hfp : Rust.forsPkFromSig p sk.pkSeed forsSig (digest.take p.mdBytes) fa = forsPk
  obtain ⟨c, hcs, hcr, hcwf, sigs, hht, -, hne⟩ := ht_alt_lower_layer_accepted p hr hpar.1 hpar.2.1 hpar.2.2 skSeed pkSeed
    forsPk (digestTree p digest) (digestLeaf p digest) (digestTree_lt p hr.wf _) (digestLeaf_lt p hr.wf _)
  have hcs' : c.pkSeed = sk.pkSeed := by rw [hcs, hpkS]
  have hcr' : c.pkRoot = sk.pkRoot := by rw [hcr, hroot]
  have hok : Rust.trySignWithCacheAndContext p batch sk msg ctx optRand c =
      .ok { randomizer := PRFmsg p sk.skPrf (optRand.getD sk.pkSeed) (Rust.ctxMsg ctx msg), forsSig, htSig := sigs } := by
    unfold Rust.trySignWithCacheAndContext
    rw [ite_eq_right (by omega), ite_eq_right (by simp [hrand]), ite_eq_right (fun h => by rcases h with h | h <;> simp_all)]
    simp only [splitDigestR_eq p hr]
    rw [hdig, hfa, hfs, hfp, hroot, hskS, hpkS]
    rw [hroot, hskS, hpkS] at *
    rw [hht]
  refine ⟨c, hcs', hcr', hcwf, _, hok, ?_, ?_⟩
  · rw [← hsk] at hok ⊢
    exact cache_ok_verifies p hp batch skSeed skPrf pkSeed msg ctx optRand h3 c hcwf _ hok
  · refine ⟨Rust.rawSlhSignInternal p batch sk (Rust.ctxMsg ctx msg) optRand, ?_, ?_⟩
    · unfold Rust.trySignWithContext
      rw [ite_eq_right (by omega), ite_eq_right (by simp [hrand])]
    · simp only [Rust.Sig.bytes, Rust.rawSlhSignInternal, splitDigestR_eq p hr]
      rw [hdig, hfa, hfs, hfp]
      intro h
      have h' := List.append_cancel_left h
      apply hne
      rw [h', htSignR_eq p hr, hskS, hpkS]

end SlhDsaGateB
