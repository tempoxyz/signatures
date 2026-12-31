import SlhDsaGateB.SignCorrect
import SlhDsaGateB.RustModel

/-!
# SLH-DSA Gate B — The Shipped Rust Signing Code Refines FIPS 205

Proves that the Lean transcription of the shipped Rust code (SlhDsaGateB.Rust, see
RustModel.lean for the transcription and its trust boundary) computes exactly the FIPS 205
executable specification Spec.Fips205 for all 12 parameter sets:

- xmss_subtree / xmss_node_bottom_up / xmss_node = FIPS 205 xmss_node (Algorithm 9)
- the three-level xmss_auth_path fast path = FIPS 205 AUTH (Algorithm 10)
- wots_sign / xmss_sign / xmss_pk_from_sig = Algorithms 7, 10, 11
- ht_sign (top-layer root skipped) = Algorithm 12
- fors_node (subtree / bottom-up batching, either batch_fors_subtrees() value),
  fors_sign, fors_pk_from_sig (level-outer loop) = Algorithms 15, 16, 17
- split_digest = Algorithm 19 lines 7-12
- keygen_refines_fips: SigningKey::from_seed_parts bytes = keyGenInternal
- sign_refines_fips: raw_slh_sign_internal bytes = signInternal, and
  try_sign_with_context = slh_sign (Algorithm 22) whenever it returns Ok.
-/

namespace SlhDsaGateB

open Spec.Fips205

/-! ## Refinement well-formedness -/

/-- Arithmetic facts about a parameter set used by the refinement proofs. -/
structure RWF (p : Params) : Prop where
  wf : WF p
  lgw : p.lgw = 4
  tree_bits_le : p.h - p.hp ≤ 64
  d_two : 2 ≤ p.d

theorem rwf_all : ∀ p ∈ allParams, RWF p := by
  intro p hp
  have hw := wf_all p hp
  simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨hw, by decide, by decide, by decide⟩

theorem RWF.w_eq {p : Params} (h : RWF p) : p.w = Rust.W := by
  simp [Params.w, h.lgw, Rust.W]

/-! ## Basic list facts -/

theorem getElem!_map_range {α : Type} [Inhabited α] (m : Nat) (f : Nat → α) (i : Nat) (hi : i < m) :
    ((List.range m).map f)[i]! = f i := by
  simp [hi]

theorem flatten_map_range_eq {α : Type} (m : Nat) (f : Nat → List α) :
    ((List.range m).map f).flatten = (List.range m).flatMap f := List.flatMap_def.symm

/-! ## Merkle levels (h_many) -/

theorem hLevel_tree (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (N : Nat → Nat → Bytes)
    (hN : ∀ z t, N (z + 1) t =
      H p pkSeed { tadrs with word2 := z + 1, word3 := t } (N z (2 * t) ++ N z (2 * t + 1)))
    (z b K : Nat) :
    Rust.hLevel p pkSeed tadrs (z + 1) (b * 2 ^ K)
      ((List.range (2 ^ (K + 1))).map fun i => N z (b * 2 ^ (K + 1) + i)) =
      (List.range (2 ^ K)).map fun i => N (z + 1) (b * 2 ^ K + i) := by
  unfold Rust.hLevel
  rw [List.length_map, List.length_range, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [getElem!_map_range _ _ _ (by omega), getElem!_map_range _ _ _ (by omega), hN z (b * 2 ^ K + i)]
  have e0 : b * (2 ^ K * 2) = 2 * (b * 2 ^ K) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
  rw [e0, show 2 * (b * 2 ^ K) + 2 * i = 2 * (b * 2 ^ K + i) by omega,
    show 2 * (b * 2 ^ K) + (2 * i + 1) = 2 * (b * 2 ^ K + i) + 1 by omega]

theorem levels_tree (p : Params) (pkSeed : Bytes) (tadrs : Adrs) (N : Nat → Nat → Bytes)
    (hN : ∀ z t, N (z + 1) t =
      H p pkSeed { tadrs with word2 := z + 1, word3 := t } (N z (2 * t) ++ N z (2 * t + 1)))
    (node base cnt : Nat) :
    Rust.levels p pkSeed tadrs node base cnt
      ((List.range (2 ^ cnt)).map fun i => N base (node * 2 ^ cnt + i)) = [N (base + cnt) node] := by
  unfold Rust.levels
  have key : ∀ m ≤ cnt, (List.range m).foldl (fun nodes l =>
      Rust.hLevel p pkSeed tadrs (base + l + 1) (node <<< (cnt - (l + 1))) nodes)
      ((List.range (2 ^ cnt)).map fun i => N base (node * 2 ^ cnt + i)) =
      (List.range (2 ^ (cnt - m))).map fun i => N (base + m) (node * 2 ^ (cnt - m) + i) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have e : cnt - m = (cnt - (m + 1)) + 1 := by omega
      rw [e, Nat.shiftLeft_eq, show base + m + 1 = (base + m) + 1 by omega,
        hLevel_tree p pkSeed tadrs N hN (base + m) node (cnt - (m + 1))]
      rfl
  rw [key cnt (Nat.le_refl _)]
  simp

/-! ## WOTS+ and XMSS -/

/-- A WotsHash address with zero chain / hash address (all call sites). -/
def WotsHashAdrs (a : Adrs) : Prop := a.typ = 0 ∧ a.word2 = 0 ∧ a.word3 = 0

theorem wotsHashAdrs_eta (a : Adrs) (h : WotsHashAdrs a) :
    a = ⟨a.layer, a.tree, 0, a.keypair, 0, 0⟩ := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := a
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem wotsHashAdrs_keypair (a : Adrs) (h : WotsHashAdrs a) (k : Nat) :
    WotsHashAdrs { a with keypair := k } := h

/-- Spec xmss_node ignores the key-pair field of its address argument. -/
theorem specXmssNode_keypair (p : Params) (skSeed pkSeed : Bytes) (a : Adrs) (k z : Nat) :
    ∀ i, Spec.Fips205.xmssNode p skSeed i z pkSeed { a with keypair := k } =
      Spec.Fips205.xmssNode p skSeed i z pkSeed a := by
  induction z with
  | zero => intro i; rfl
  | succ z ih => intro i; simp only [Spec.Fips205.xmssNode, ih]; rfl

theorem wotsKeyPk_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (a : Adrs) (ha : WotsHashAdrs a)
    (kp : Nat) : Rust.wotsKeyPk p pkSeed skSeed a kp = Spec.Fips205.xmssNode p skSeed kp 0 pkSeed a := by
  rw [wotsHashAdrs_eta a ha]
  simp only [Rust.wotsKeyPk, Spec.Fips205.xmssNode, wotsPkGen, ← hr.w_eq]
  rfl

theorem shape_map {α : Type} (m : Nat) (f : Nat → α) : ((List.range m).map f).length = m := by simp

theorem xmssSubtree_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (a : Adrs) (ha : WotsHashAdrs a)
    (node height : Nat) :
    Rust.xmssSubtree p pkSeed skSeed node height a = Spec.Fips205.xmssNode p skSeed node height pkSeed a := by
  unfold Rust.xmssSubtree Rust.wotsPkGenMany
  have hl : ((List.range (1 <<< height)).map fun k =>
      Rust.wotsKeyPk p pkSeed skSeed a ((node <<< height) + k)) =
      (List.range (2 ^ height)).map fun i => Spec.Fips205.xmssNode p skSeed (node * 2 ^ height + i) 0 pkSeed a := by
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
    apply List.map_congr_left
    intro k _
    exact wotsKeyPk_eq p hr pkSeed skSeed a ha _
  simp only
  rw [hl, levels_tree p pkSeed (Rust.treeAdrs a) (fun z t => Spec.Fips205.xmssNode p skSeed t z pkSeed a)
    (fun z t => rfl) node 0 height]
  simp

theorem xmssNodeR_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (a : Adrs) (ha : WotsHashAdrs a)
    (node height : Nat) :
    Rust.xmssNode p pkSeed skSeed node height a = Spec.Fips205.xmssNode p skSeed node height pkSeed a := by
  unfold Rust.xmssNode
  split
  · exact xmssSubtree_eq p hr pkSeed skSeed a ha node height
  · rename_i hh
    unfold Rust.xmssNodeBottomUp
    simp only [Rust.XMSS_BATCH_HEIGHT] at hh ⊢
    have hl : ((List.range (1 <<< (height - 3))).map fun i =>
        Rust.xmssSubtree p pkSeed skSeed ((node <<< (height - 3)) + i) 3 a) =
        (List.range (2 ^ (height - 3))).map fun i =>
          Spec.Fips205.xmssNode p skSeed (node * 2 ^ (height - 3) + i) 3 pkSeed a := by
      rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
      apply List.map_congr_left
      intro k _
      exact xmssSubtree_eq p hr pkSeed skSeed a ha _ 3
    rw [hl, levels_tree p pkSeed (Rust.treeAdrs a) (fun z t => Spec.Fips205.xmssNode p skSeed t z pkSeed a)
      (fun z t => rfl) node 3 (height - 3)]
    simp only [List.getElem!_cons_zero]
    congr 1
    omega

theorem xor_one (t : Nat) : t ^^^ 1 = sibling t := by
  unfold sibling
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    split
    · rename_i h
      have h2 : (t + 1) % 2 = 1 := by omega
      simp [h, h2]
    · rename_i h
      have h1 : t % 2 = 1 := by omega
      have h2 : (t - 1) % 2 = 0 := by omega
      simp [h1, h2]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl,
      Nat.zero_testBit, Bool.xor_false]
    split <;> (congr 1; omega)

/-- xmss_auth_path (including the H' >= 3 fast path) returns the FIPS 205 AUTH nodes. -/
theorem xmssAuthPath_eq (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (a : Adrs) (ha : WotsHashAdrs a)
    (idx : Nat) :
    Rust.xmssAuthPath p pkSeed skSeed idx a =
      (List.range p.hp).map fun j => Spec.Fips205.xmssNode p skSeed (sibling (idx / 2 ^ j)) j pkSeed a := by
  unfold Rust.xmssAuthPath
  split
  · rename_i h3
    simp only [Rust.authFast3, Rust.wotsPkGenIndexed, List.map_cons, List.map_nil, wotsKeyPk_eq p hr pkSeed skSeed a ha]
    have hr3 : List.range p.hp = List.range 3 ++ (List.range (p.hp - 3)).map (3 + ·) := by
      rw [← List.range_add]; congr 1; omega
    rw [hr3, List.map_append, List.map_map]
    simp only [xmssNodeR_eq p hr pkSeed skSeed a ha, xor_one, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ,
      Nat.pow_zero, Nat.div_one, Nat.pow_one]
    refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩⟩
    · show _ = Spec.Fips205.xmssNode p skSeed (sibling (idx / 2)) (0 + 1) pkSeed a
      simp only [Spec.Fips205.xmssNode]
      rw [Nat.mul_comm (sibling (idx / 2)) 2]
      rfl
    · show _ = Spec.Fips205.xmssNode p skSeed (sibling (idx / 4)) (1 + 1) pkSeed a
      simp only [Spec.Fips205.xmssNode, show (2 : Nat) ^ 2 = 4 from rfl]
      generalize sibling (idx / 4) = q
      simp only [show q * 4 = 2 * (2 * q) by omega,
        show 2 * (2 * q) + 2 = 2 * (2 * q + 1) by omega, show 2 * (2 * q) + 3 = 2 * (2 * q + 1) + 1 by omega,
        Nat.mul_comm q 2]
      rfl
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.add_comm j 3]
  · apply List.map_congr_left
    intro j _
    rw [xmssNodeR_eq p hr pkSeed skSeed a ha, xor_one, Nat.shiftRight_eq_div_pow]


/-! ## Shapes of byte-block lists -/

/-- A list of exactly m blocks of n bytes. -/
def Shape (p : Params) (l : List Bytes) (m : Nat) : Prop := l.length = m ∧ ∀ x ∈ l, x.length = p.n

theorem list_eq_map_range {α : Type} [Inhabited α] (l : List α) :
    l = (List.range l.length).map fun i => l[i]! :=
  List.ext_getElem (by simp) (fun i h1 _ => by simp [List.getElem?_eq_getElem h1])

theorem getElem!_mem' {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem Shape.block {p : Params} {l : List Bytes} {m : Nat} (h : Shape p l m) (i : Nat) (hi : i < m) :
    block p l.flatten i = l[i]! := by
  rw [show l.flatten = ((List.range l.length).map fun i => l[i]!).flatten from
    congrArg _ (list_eq_map_range l), flatten_map_range_eq]
  exact block_flatMap_range p _ _ (fun j hj => h.2 _ (getElem!_mem' l j hj)) i (by rw [h.1]; exact hi)

theorem Shape.flatten_length {p : Params} {l : List Bytes} {m : Nat} (h : Shape p l m) :
    l.flatten.length = m * p.n := by
  rw [show l.flatten = ((List.range l.length).map fun i => l[i]!).flatten from
    congrArg _ (list_eq_map_range l), flatten_map_range_eq]
  rw [length_flatMap_range _ p.n _ fun j hj => h.2 _ (getElem!_mem' l j hj), h.1]

theorem shape_map_range (p : Params) (m : Nat) (f : Nat → Bytes) (h : ∀ i < m, (f i).length = p.n) :
    Shape p ((List.range m).map f) m := by
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact h i hi

/-! ## WOTS+ signing and XMSS signing / verification -/

theorem prfAdrs_eq (a : Adrs) : Rust.prfAdrs a = wotsPrfAdrs a := rfl

theorem wotsSignR_eq (p : Params) (pkSeed m skSeed : Bytes) (a : Adrs) :
    (Rust.wotsSign p pkSeed m skSeed a).flatten = Spec.Fips205.wotsSign p m skSeed pkSeed a := by
  unfold Rust.wotsSign Spec.Fips205.wotsSign wotsSk
  rw [← List.flatMap_def, prfAdrs_eq]

theorem wotsSignR_shape (p : Params) (hn : p.n ≤ 32) (pkSeed m skSeed : Bytes) (a : Adrs) :
    Shape p (Rust.wotsSign p pkSeed m skSeed a) p.len :=
  shape_map_range p _ _ fun _ _ => chain_length p hn _ (PRF_length p hn _ _ _) _ _ _ _

theorem xmssAuthPath_shape (p : Params) (hr : RWF p) (pkSeed skSeed : Bytes) (a : Adrs)
    (ha : WotsHashAdrs a) (idx : Nat) : Shape p (Rust.xmssAuthPath p pkSeed skSeed idx a) p.hp := by
  rw [xmssAuthPath_eq p hr pkSeed skSeed a ha]
  exact shape_map_range p _ _ fun _ _ => xmssNode_length p hr.wf.n_le _ _ _ _ _

theorem xmssSignR_bytes (p : Params) (hr : RWF p) (pkSeed m skSeed : Bytes) (idx : Nat) (A : Adrs)
    (hA : WotsHashAdrs A) :
    (Rust.xmssSign p pkSeed m skSeed idx A).bytes = Spec.Fips205.xmssSign p m skSeed idx pkSeed A := by
  simp only [Rust.xmssSign, Rust.XmssSig.bytes, Spec.Fips205.xmssSign, xmssAuth]
  rw [wotsSignR_eq p pkSeed m skSeed _, xmssAuthPath_eq p hr pkSeed skSeed _ (wotsHashAdrs_keypair A hA idx), flatten_map_range_eq]
  simp only [specXmssNode_keypair]
  have e : ({ A with keypair := idx } : Adrs) = wotsLeafAdrs A idx := by
    rw [wotsHashAdrs_eta A hA]; rfl
  rw [e]

theorem climbR_eq (p : Params) (pkSeed : Bytes) (t : Adrs) (auth : List Bytes) (hauth : Shape p auth p.hp)
    (node : Bytes) (idx : Nat) :
    Rust.climbR p pkSeed t auth node idx p.hp = climb p node idx idx auth.flatten p.hp pkSeed t := by
  rw [climb_eq_fold]
  unfold Rust.climbR
  have key : ∀ m ≤ p.hp,
      (List.range m).foldl (fun (st : Bytes × Nat) j =>
        let idx' := st.2 >>> 1
        let rem := st.2 &&& 1
        let a := { t with word2 := j + 1, word3 := idx' }
        if rem = 0 then (H p pkSeed a (st.1 ++ auth[j]!), idx')
        else (H p pkSeed a (auth[j]! ++ st.1), idx')) (node, idx) =
      (List.range m).foldl (climbStep p idx auth.flatten pkSeed t) (node, idx) ∧
      ((List.range m).foldl (climbStep p idx auth.flatten pkSeed t) (node, idx)).2 = idx / 2 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [h1]
      generalize (List.range m).foldl (climbStep p idx auth.flatten pkSeed t) (node, idx) = st at h2
      obtain ⟨x, q⟩ := st
      simp only at h2
      subst h2
      simp only [climbStep, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.and_one_is_mod,
        hauth.block m (by omega), div_pow_succ]
      by_cases he : idx / 2 ^ m % 2 = 0
      · simp [he]
      · simp only [he, ↓reduceIte]
        rw [show (idx / 2 ^ m - 1) / 2 = idx / 2 ^ m / 2 by omega]
        exact ⟨rfl, rfl⟩
  rw [(key p.hp (Nat.le_refl _)).1]

theorem wotsPkFromSigR_eq (p : Params) (hr : RWF p) (pkSeed : Bytes) (sig : List Bytes)
    (hs : Shape p sig p.len) (m : Bytes) (a : Adrs) :
    Rust.wotsPkFromSig p pkSeed sig m a = Spec.Fips205.wotsPkFromSig p sig.flatten m pkSeed a := by
  simp only [Rust.wotsPkFromSig, Spec.Fips205.wotsPkFromSig, flatten_map_range_eq]
  have hl : ((List.range p.len).flatMap fun i =>
      chain p sig[i]! (wotsDigits p m)[i]! (Rust.W - 1 - (wotsDigits p m)[i]!) pkSeed { a with word2 := i }) =
      (List.range p.len).flatMap fun i =>
        chain p (block p sig.flatten i) (wotsDigits p m)[i]! (p.w - 1 - (wotsDigits p m)[i]!) pkSeed
          { a with word2 := i } := by
    apply flatMap_range_congr
    intro i hi
    rw [hs.block i hi, hr.w_eq]
  rw [hl]
  rfl

theorem xmssPkFromSigR_eq (p : Params) (hr : RWF p) (pkSeed : Bytes) (idx : Nat) (s : Rust.XmssSig)
    (hs : Shape p s.sig p.len) (ha : Shape p s.auth p.hp) (m : Bytes) (A : Adrs) (hA : WotsHashAdrs A) :
    Rust.xmssPkFromSig p pkSeed idx s m A = Spec.Fips205.xmssPkFromSig p idx s.bytes m pkSeed A := by
  simp only [Rust.xmssPkFromSig, Spec.Fips205.xmssPkFromSig, Rust.XmssSig.bytes]
  rw [List.take_left' (hs.flatten_length), List.drop_left' (hs.flatten_length),
    List.take_of_length_le (Nat.le_of_eq ha.flatten_length),
    wotsPkFromSigR_eq p hr pkSeed s.sig hs m _, climbR_eq p pkSeed _ s.auth ha]
  rw [wotsHashAdrs_eta A hA]
  rfl

/-! ## Hypertree signing (top-layer root skipped) -/

theorem xmssSignR_shapes (p : Params) (hr : RWF p) (pkSeed m skSeed : Bytes) (idx : Nat) (A : Adrs)
    (hA : WotsHashAdrs A) :
    Shape p (Rust.xmssSign p pkSeed m skSeed idx A).sig p.len ∧
    Shape p (Rust.xmssSign p pkSeed m skSeed idx A).auth p.hp :=
  ⟨wotsSignR_shape p hr.wf.n_le _ _ _ _,
    xmssAuthPath_shape p hr pkSeed skSeed _ (wotsHashAdrs_keypair A hA idx) idx⟩

theorem xmssPkFromSig_xmssSignR (p : Params) (hr : RWF p) (pkSeed m skSeed : Bytes) (idx : Nat) (A : Adrs)
    (hA : WotsHashAdrs A) :
    Rust.xmssPkFromSig p pkSeed idx (Rust.xmssSign p pkSeed m skSeed idx A) m A =
    Spec.Fips205.xmssPkFromSig p idx (Spec.Fips205.xmssSign p m skSeed idx pkSeed A) m pkSeed A := by
  have hsh := xmssSignR_shapes p hr pkSeed m skSeed idx _ hA
  rw [xmssPkFromSigR_eq p hr pkSeed idx _ hsh.1 hsh.2 m _ hA, xmssSignR_bytes p hr pkSeed m skSeed idx _ hA]

theorem htBytes_append (a : List Rust.XmssSig) (s : Rust.XmssSig) :
    Rust.htBytes (a ++ [s]) = Rust.htBytes a ++ s.bytes := by
  simp [Rust.htBytes, List.flatMap_append]

/-- ht_sign (with its top-layer root skipped) produces exactly FIPS 205 ht_sign bytes. -/
theorem htSignR_eq (p : Params) (hr : RWF p) (pkSeed m skSeed : Bytes) (idxTree idxLeaf : Nat) :
    Rust.htBytes (Rust.htSign p pkSeed m skSeed idxTree idxLeaf) =
      Spec.Fips205.htSign p m skSeed pkSeed idxTree idxLeaf := by
  obtain ⟨e, he⟩ : ∃ e, p.d = e + 2 := ⟨p.d - 2, by have := hr.d_two; omega⟩
  have mask : ∀ t, t &&& ((1 <<< p.hp) - 1) = t % 2 ^ p.hp := by
    intro t; rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  unfold Rust.htSign Spec.Fips205.htSign
  simp only
  generalize hinit : (([Rust.xmssSign p pkSeed m skSeed idxLeaf { Adrs.zero with tree := idxTree }],
      Rust.xmssPkFromSig p pkSeed idxLeaf
        (Rust.xmssSign p pkSeed m skSeed idxLeaf { Adrs.zero with tree := idxTree }) m
        { Adrs.zero with tree := idxTree }, idxTree) : List Rust.XmssSig × Bytes × Nat) = init
  have base : (List.range 1).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf) =
      (Rust.htBytes init.1, init.2.1, init.2.2 >>> p.hp, init.2.2 % 2 ^ p.hp) := by
    subst hinit
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, htStep, List.nil_append, Rust.htBytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xmssSignR_bytes p hr, xmssPkFromSig_xmssSignR p hr]
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | rfl
  -- invariant: Rust after k iterations (k ≤ e) ~ spec after k + 1 steps
  have key : ∀ k ≤ e,
      (List.range (k + 1)).foldl (htStep p skSeed pkSeed) ([], m, idxTree, idxLeaf) =
        (Rust.htBytes ((List.range k).foldl (Rust.htSignStep p pkSeed skSeed) init).1,
          ((List.range k).foldl (Rust.htSignStep p pkSeed skSeed) init).2.1,
          ((List.range k).foldl (Rust.htSignStep p pkSeed skSeed) init).2.2 >>> p.hp,
          ((List.range k).foldl (Rust.htSignStep p pkSeed skSeed) init).2.2 % 2 ^ p.hp) := by
    intro k
    induction k with
    | zero => intro _; simpa using base
    | succ k ih =>
      intro hk
      rw [List.range_succ (n := k + 1), List.foldl_append, ih (by omega), List.range_succ (n := k),
        List.foldl_append]
      generalize (List.range k).foldl (Rust.htSignStep p pkSeed skSeed) init = rs
      obtain ⟨sigs, root, tree⟩ := rs
      simp only [List.foldl_cons, List.foldl_nil, htStep, Rust.htSignStep]
      have hne : ¬ (k + 1 = p.d - 1) := by omega
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [mask, htBytes_append, xmssSignR_bytes p hr, xmssPkFromSig_xmssSignR p hr]
      all_goals exact ⟨rfl, rfl, rfl⟩
  rw [he, show e + 2 - 1 = e + 1 by omega, List.range_succ (n := e + 1), List.foldl_append, key e (Nat.le_refl _),
    List.range_succ (n := e), List.foldl_append]
  generalize (List.range e).foldl (Rust.htSignStep p pkSeed skSeed) init = rs
  obtain ⟨sigs, root, tree⟩ := rs
  simp only [List.foldl_cons, List.foldl_nil, htStep, Rust.htSignStep, mask, htBytes_append]
  rw [xmssSignR_bytes p hr]
  exact ⟨rfl, rfl, rfl⟩


/-! ## FORS -/

/-- A FORS address (layer 0, ForsTree::new). -/
def ForsAdrs (a : Adrs) : Prop := a.layer = 0

theorem forsPrf_eq (a : Adrs) (ha : ForsAdrs a) (idx : Nat) :
    ({ Rust.forsPrfAdrs a with word3 := idx } : Adrs) =
      { a.setTypeAndClear FORS_PRF with keypair := a.keypair, word3 := idx } := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := a
  unfold ForsAdrs at ha
  simp only at ha
  subst ha
  rfl

theorem forsSkGenR_eq (p : Params) (pkSeed skSeed : Bytes) (a : Adrs) (ha : ForsAdrs a) (idx : Nat) :
    Rust.forsSkGen p pkSeed skSeed a idx = Spec.Fips205.forsSkGen p skSeed pkSeed a idx := by
  unfold Rust.forsSkGen Spec.Fips205.forsSkGen
  rw [forsPrf_eq a ha]

theorem forsLeafR_eq (p : Params) (pkSeed skSeed : Bytes) (a : Adrs) (ha : ForsAdrs a) (i : Nat) :
    Rust.forsLeaf p pkSeed skSeed i a = Spec.Fips205.forsNode p skSeed i 0 pkSeed a := by
  unfold Rust.forsLeaf
  rw [forsSkGenR_eq p pkSeed skSeed a ha]
  rfl

theorem forsSubtreeR_eq (p : Params) (pkSeed skSeed : Bytes) (a : Adrs) (ha : ForsAdrs a) (i z : Nat) :
    Rust.forsSubtree p pkSeed skSeed i z a = Spec.Fips205.forsNode p skSeed i z pkSeed a := by
  unfold Rust.forsSubtree
  have hl : ((List.range (1 <<< z)).map fun leaf =>
      F p pkSeed { a with word2 := 0, word3 := (i <<< z) + leaf }
        (PRF p pkSeed skSeed { Rust.forsPrfAdrs a with word3 := (i <<< z) + leaf })) =
      (List.range (2 ^ z)).map fun j => Spec.Fips205.forsNode p skSeed (i * 2 ^ z + j) 0 pkSeed a := by
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
    apply List.map_congr_left
    intro j _
    rw [forsPrf_eq a ha]
    rfl
  simp only
  rw [hl, levels_tree p pkSeed a (fun z t => Spec.Fips205.forsNode p skSeed t z pkSeed a) (fun z t => rfl) i 0 z]
  simp

/-- fors_node (fors_subtree / fors_node_bottom_up batching, for either value of
batch_fors_subtrees()) computes FIPS 205 fors_node. -/
theorem forsNodeR_eq (p : Params) (pkSeed skSeed : Bytes) (batch : Bool) (a : Adrs) (ha : ForsAdrs a) :
    ∀ z i, Rust.forsNode p pkSeed skSeed batch a z i = Spec.Fips205.forsNode p skSeed i z pkSeed a := by
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
    intro i
    rw [Rust.forsNode]
    split
    · rename_i hz; subst hz; exact forsLeafR_eq p pkSeed skSeed a ha i
    split
    · exact forsSubtreeR_eq p pkSeed skSeed a ha i z
    split
    · rename_i hz0 _ hb
      have hM : Rust.MAX_FORS_BU = 8 := rfl
      have hF : Rust.FORS_BATCH_HEIGHT = 5 := rfl
      have hbh5 : 5 ≤ (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) := by omega
      have hbhz : (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) ≤ z := by omega
      refine Eq.trans (congrArg (fun L => (Rust.levels p pkSeed a i (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) (z - max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) L)[0]!)
        (List.map_congr_left (g := fun s =>
          Spec.Fips205.forsNode p skSeed (i * 2 ^ (z - max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) + s) (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) pkSeed a) ?_)) ?_
      · intro s _
        rw [Nat.shiftLeft_eq]
        simp only [show ¬ (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT = 0) by omega, ↓reduceIte]
        by_cases hc : max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT ≤ Rust.FORS_BATCH_HEIGHT ∧ batch = true
        · rw [ite_eq_left hc]; exact forsSubtreeR_eq p pkSeed skSeed a ha _ _
        · rw [ite_eq_right hc, ih _ (by omega), ih _ (by omega)]
          obtain ⟨c, hc⟩ : ∃ c, max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT = c + 1 := ⟨max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT - 1, by omega⟩
          rw [hc]
          rfl
      · rw [Nat.one_shiftLeft, levels_tree p pkSeed a (fun z t => Spec.Fips205.forsNode p skSeed t z pkSeed a)
          (fun z t => rfl) i (max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT) (z - max (z - Rust.MAX_FORS_BU) Rust.FORS_BATCH_HEIGHT)]
        simp only [List.getElem!_cons_zero]
        congr 1
        omega
    · rename_i hz0 _ _
      rw [ih (z - 1) (by omega), ih (z - 1) (by omega)]
      obtain ⟨c, hc⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
      subst hc
      rfl

theorem forsBytes_map (sig : List Rust.ForsMTSig) :
    Rust.forsBytes sig = (List.range sig.length).flatMap fun i => sig[i]!.sk ++ sig[i]!.auth.flatten := by
  conv => lhs; rw [list_eq_map_range sig]
  simp only [Rust.forsBytes, List.flatMap_map]
  try simp

theorem forsSignR_bytes (p : Params) (pkSeed : Bytes) (batch : Bool) (md skSeed : Bytes) (a : Adrs)
    (ha : ForsAdrs a) :
    Rust.forsBytes (Rust.forsSign p pkSeed batch md skSeed a) = Spec.Fips205.forsSign p md skSeed pkSeed a := by
  simp only [Rust.forsBytes, Rust.forsSign, Spec.Fips205.forsSign, List.flatMap_map]
  apply flatMap_range_congr
  intro i _
  rw [forsSkGenR_eq p pkSeed skSeed a ha, Nat.shiftLeft_eq, forsAuth, flatten_map_range_eq]
  congr 1
  apply flatMap_range_congr
  intro j _
  rw [forsNodeR_eq p pkSeed skSeed batch a ha, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, xor_one]

/-- A FORS signature object of the declared shape (k trees of an n-byte secret and a
a-node authentication path). -/
def ForsShape (p : Params) (sig : List Rust.ForsMTSig) : Prop :=
  sig.length = p.k ∧ ∀ t ∈ sig, t.sk.length = p.n ∧ Shape p t.auth p.a

theorem forsSignR_shape (p : Params) (hn : p.n ≤ 32) (pkSeed : Bytes) (batch : Bool) (md skSeed : Bytes)
    (a : Adrs) (ha : ForsAdrs a) : ForsShape p (Rust.forsSign p pkSeed batch md skSeed a) := by
  refine ⟨by simp [Rust.forsSign], ?_⟩
  intro t ht
  simp only [Rust.forsSign, List.mem_map, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  refine ⟨PRF_length p hn _ _ _, shape_map_range p _ _ fun j _ => ?_⟩
  rw [forsNodeR_eq p pkSeed skSeed batch a ha]
  exact forsNode_length p hn _ _ _ _ _

theorem forsPkFromSigR_eq (p : Params) (pkSeed : Bytes) (sig : List Rust.ForsMTSig) (hs : ForsShape p sig)
    (md : Bytes) (a : Adrs) (ha : ForsAdrs a) :
    Rust.forsPkFromSig p pkSeed sig md a = Spec.Fips205.forsPkFromSig p (Rust.forsBytes sig) md pkSeed a := by
  have hk := hs.1
  have hsh : ∀ i < p.k, sig[i]!.sk.length = p.n ∧ Shape p sig[i]!.auth p.a :=
    fun i hi => hs.2 _ (getElem!_mem' sig i (by omega))
  unfold Rust.forsPkFromSig Spec.Fips205.forsPkFromSig
  simp only
  generalize hidx : base2b md p.a p.k = indices
  -- per-tree Rust roots
  let R : Nat → Nat → Bytes := fun tree m =>
    ((List.range m).foldl (climbStep p indices[tree]! sig[tree]!.auth.flatten pkSeed a)
      (F p pkSeed { a with word2 := 0, word3 := (tree <<< p.a) + indices[tree]! } sig[tree]!.sk,
        (tree <<< p.a) + indices[tree]!)).1
  have hR : ∀ m ≤ p.a, ∀ tree < p.k,
      ((List.range m).foldl (climbStep p indices[tree]! sig[tree]!.auth.flatten pkSeed a)
        (F p pkSeed { a with word2 := 0, word3 := (tree <<< p.a) + indices[tree]! } sig[tree]!.sk,
          (tree <<< p.a) + indices[tree]!)).2 = ((tree <<< p.a) + indices[tree]!) / 2 ^ m := by
    intro m
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro hm tree htree
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have h := ih (by omega) tree htree
      generalize (List.range m).foldl _ _ = st at h
      obtain ⟨x, q⟩ := st
      simp only at h
      subst h
      have hlt : indices[tree]! < 2 ^ p.a := by
        rw [← hidx]; exact getElem!_lt _ _ (Nat.two_pow_pos _) (base2b_lt _ _ _) tree
      have hpar := div_pow_parity tree indices[tree]! p.a m (by omega)
      unfold climbStep
      rw [div_pow_succ]
      split
      · simp
      · rename_i hc
        simp only [Nat.shiftLeft_eq] at hc hpar ⊢
        generalize (tree * 2 ^ p.a + indices[tree]!) / 2 ^ m = q at hpar ⊢
        generalize indices[tree]! / 2 ^ m = r at hpar hc
        omega
  have hfold : ∀ m ≤ p.a,
      (List.range m).foldl (fun (roots : List Bytes) j =>
        (List.range p.k).map fun tree =>
          if (indices[tree]! >>> j) &&& 1 = 0 then
            H p pkSeed { a with word2 := j + 1, word3 := ((tree <<< p.a) + indices[tree]!) >>> (j + 1) }
              (roots[tree]! ++ sig[tree]!.auth[j]!)
          else H p pkSeed { a with word2 := j + 1, word3 := ((tree <<< p.a) + indices[tree]!) >>> (j + 1) }
              (sig[tree]!.auth[j]! ++ roots[tree]!))
        ((List.range p.k).map fun tree =>
          F p pkSeed { a with word2 := 0, word3 := (tree <<< p.a) + indices[tree]! } sig[tree]!.sk) =
      (List.range p.k).map fun tree => R tree m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      apply List.map_congr_left
      intro tree htree
      rw [List.mem_range] at htree
      rw [getElem!_map_range _ _ _ htree]
      simp only [R]
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have h := hR m (by omega) tree htree
      generalize (List.range m).foldl _ _ = st at h
      obtain ⟨x, q⟩ := st
      simp only at h
      subst h
      have hlt : indices[tree]! < 2 ^ p.a := by
        rw [← hidx]; exact getElem!_lt _ _ (Nat.two_pow_pos _) (base2b_lt _ _ _) tree
      have hpar := div_pow_parity tree indices[tree]! p.a m (by omega)
      unfold climbStep
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, (hsh tree htree).2.block m (by omega),
        div_pow_succ]
      by_cases hc : indices[tree]! / 2 ^ m % 2 = 0
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
        rw [show (((tree <<< p.a) + indices[tree]!) / 2 ^ m - 1) / 2 =
          ((tree <<< p.a) + indices[tree]!) / 2 ^ m / 2 by
            simp only [Nat.shiftLeft_eq] at hpar ⊢
            generalize (tree * 2 ^ p.a + indices[tree]!) / 2 ^ m = q at hpar ⊢
            generalize indices[tree]! / 2 ^ m = r at hpar hc
            omega]
  rw [hfold p.a (Nat.le_refl _)]
  have hroots : ((List.range p.k).map fun tree => R tree p.a).flatten =
      (List.range p.k).flatMap fun i =>
        climb p (F p pkSeed { a with word2 := 0, word3 := i * 2 ^ p.a + indices[i]! }
          (block p (Rust.forsBytes sig) (i * (p.a + 1)))) indices[i]! (i * 2 ^ p.a + indices[i]!)
          (((Rust.forsBytes sig).drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n)) p.a pkSeed a := by
    rw [flatten_map_range_eq]
    apply flatMap_range_congr
    intro i hi
    have hb := forsBytes_map sig
    rw [hk] at hb
    have hlen : ∀ j < p.k, (sig[j]!.sk ++ sig[j]!.auth.flatten).length = (1 + p.a) * p.n := by
      intro j hj
      rw [List.length_append, (hsh j hj).1, (hsh j hj).2.flatten_length, Nat.add_mul, Nat.one_mul]
    have ht := slice_flatMap_range p.k ((1 + p.a) * p.n) _ hlen i hi
    rw [← hb] at ht
    have hle : p.n ≤ (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hsk : block p (Rust.forsBytes sig) (i * (p.a + 1)) = sig[i]!.sk := by
      unfold block
      have tp : ∀ l : Bytes, l.take p.n = (l.take ((1 + p.a) * p.n)).take p.n := by
        intro l; rw [List.take_take, Nat.min_eq_left hle]
      rw [show i * (p.a + 1) * p.n = i * ((1 + p.a) * p.n) by rw [Nat.add_comm p.a 1, Nat.mul_assoc],
        tp, ht]
      exact List.take_left' (hsh i hi).1
    have hauth : ((Rust.forsBytes sig).drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n) =
        sig[i]!.auth.flatten := by
      rw [show (i * (p.a + 1) + 1) * p.n = i * ((1 + p.a) * p.n) + p.n by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm p.a 1, Nat.mul_assoc], ← List.drop_drop,
        show p.a * p.n = (1 + p.a) * p.n - p.n by rw [Nat.add_mul, Nat.one_mul]; omega,
        ← List.drop_take, ht, List.drop_left' (hsh i hi).1]
    rw [hsk, hauth, climb_eq_fold]
    simp only [R, Nat.shiftLeft_eq]
  rw [hroots]
  obtain ⟨l, t, ty, k, w2, w3⟩ := a
  unfold ForsAdrs at ha
  simp only at ha
  subst ha
  rfl


/-! ## Digest splitting -/

theorem splitDigestR_eq (p : Params) (hr : RWF p) (digest : Bytes) :
    Rust.splitDigest p digest = (digest.take p.mdBytes, digestTree p digest, digestLeaf p digest) := by
  have hpe := hr.wf.hp_eq
  have hle := hr.tree_bits_le
  have hmask : (if p.h - p.hp < 64 then 2 ^ (p.h - p.hp) - 1 else 2 ^ 64 - 1) = 2 ^ (p.h - p.hp) - 1 := by
    split
    · rfl
    · rw [show p.h - p.hp = 64 by omega]
  simp only [Rust.splitDigest, digestTree, digestLeaf, Params.treeBytes, Params.leafBytes, hmask,
    Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, hpe]

/-! ## Key generation and signing -/

theorem fromSeedParts_root (p : Params) (hr : RWF p) (skSeed skPrf pkSeed : Bytes) :
    (Rust.fromSeedParts p skSeed skPrf pkSeed).pkRoot =
      Spec.Fips205.xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 } :=
  xmssNodeR_eq p hr pkSeed skSeed _ ⟨rfl, rfl, rfl⟩ 0 p.hp

/-- **keygen_refines_fips**: SigningKey::from_seed_parts (slh_keygen_internal / from_seed)
serializes to exactly the FIPS 205 slh_keygen_internal (SK, PK) bytes, for all 12
parameter sets. -/
theorem keygen_refines_fips (p : Params) (hp : p ∈ allParams) (skSeed skPrf pkSeed : Bytes) :
    (Rust.fromSeedParts p skSeed skPrf pkSeed).toBytes = (keyGenInternal p skSeed skPrf pkSeed).1 ∧
    (Rust.fromSeedParts p skSeed skPrf pkSeed).vkBytes = (keyGenInternal p skSeed skPrf pkSeed).2 := by
  have hr := rwf_all p hp
  have hroot := fromSeedParts_root p hr skSeed skPrf pkSeed
  simp only [Rust.SigningKey.toBytes, Rust.SigningKey.vkBytes, keyGenInternal, encodeSk, encodePk, hroot]
  exact ⟨rfl, rfl⟩

/-- raw_slh_sign_internal produces exactly the FIPS 205 slh_sign_internal bytes. -/
theorem rawSign_refines (p : Params) (hr : RWF p) (batch : Bool) (sk : Rust.SigningKey)
    (h1 : sk.skSeed.length = p.n) (h2 : sk.skPrf.length = p.n) (h3 : sk.pkSeed.length = p.n)
    (msg : Bytes) (optRand : Option Bytes) :
    (Rust.rawSlhSignInternal p batch sk msg optRand).bytes =
      signInternal p sk.toBytes msg (optRand.getD sk.pkSeed) := by
  have hn := hr.wf.n_le
  have hsk : skParts p sk.toBytes = ⟨sk.skSeed, sk.skPrf, sk.pkSeed, sk.pkRoot⟩ :=
    skParts_encodeSk p ⟨sk.skSeed, sk.skPrf, sk.pkSeed, sk.pkRoot⟩ h1 h2 h3
  unfold Rust.rawSlhSignInternal signInternal
  rw [hsk]
  simp only [splitDigestR_eq p hr]
  generalize hdig : Hmsg p (PRFmsg p sk.skPrf (optRand.getD sk.pkSeed) msg) sk.pkSeed sk.pkRoot msg = digest
  have hfa : Rust.forsTreeNew (digestTree p digest) (digestLeaf p digest) =
      { { Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE with
        keypair := digestLeaf p digest } := rfl
  rw [hfa]
  have hA : ForsAdrs { { Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE with
    keypair := digestLeaf p digest } := rfl
  generalize { { Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE with
    keypair := digestLeaf p digest } = adrs at hA ⊢
  simp only [Rust.Sig.bytes, encodeSig]
  rw [forsPkFromSigR_eq p sk.pkSeed _ (forsSignR_shape p hn sk.pkSeed batch _ sk.skSeed adrs hA) _ adrs hA,
    forsSignR_bytes p sk.pkSeed batch _ sk.skSeed adrs hA, htSignR_eq p hr]

/-- **sign_refines_fips**: for all 12 parameter sets, the shipped raw_slh_sign_internal
(slh_sign_internal) on a SigningKey produced by from_seed_parts serializes to exactly the
FIPS 205 slh_sign_internal bytes under the keyGenInternal secret key, and
try_sign_with_context (the Signer path) returns Ok exactly when ctx has at most 255 bytes
and opt_rand (if given) has n bytes, in which case its bytes are the FIPS 205 slh_sign output. -/
theorem sign_refines_fips (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg ctx : Bytes) (optRand : Option Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    (Rust.rawSlhSignInternal p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg optRand).bytes =
      signInternal p (keyGenInternal p skSeed skPrf pkSeed).1 msg (optRand.getD pkSeed) ∧
    ((∃ sig, Rust.trySignWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand =
        .ok sig) ↔ (ctx.length ≤ 255 ∧ Rust.randLenBad p optRand = false)) ∧
    (∀ sig, Rust.trySignWithContext p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg ctx optRand =
        .ok sig →
      sign p (keyGenInternal p skSeed skPrf pkSeed).1 msg ctx (optRand.getD pkSeed) = some sig.bytes) := by
  have hr := rwf_all p hp
  have hraw : ∀ m, (Rust.rawSlhSignInternal p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) m optRand).bytes =
      signInternal p (keyGenInternal p skSeed skPrf pkSeed).1 m (optRand.getD pkSeed) := by
    intro m
    rw [rawSign_refines p hr batch _ h1 h2 h3 m optRand, (keygen_refines_fips p hp skSeed skPrf pkSeed).1]
    rfl
  refine ⟨hraw msg, ?_, ?_⟩
  · unfold Rust.trySignWithContext
    constructor
    · rintro ⟨sig, hs⟩
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i h1 h2; exact ⟨by omega, by simpa using h2⟩
    · rintro ⟨hc, hb⟩
      refine ⟨Rust.rawSlhSignInternal p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) (Rust.ctxMsg ctx msg)
        optRand, ?_⟩
      rw [ite_eq_right (by omega), ite_eq_right (by simp [hb])]
  · intro sig hs
    unfold Rust.trySignWithContext at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · cases hs
        unfold sign
        rw [ite_eq_right (by omega)]
        simp only [Option.some.injEq]
        rw [hraw]
        rfl

/-- The shipped Rust signer's output verifies under the shipped keys (sign_refines_fips composed
with sign_correct), for all 12 parameter sets. -/
theorem rust_sign_verifies (p : Params) (hp : p ∈ allParams) (batch : Bool)
    (skSeed skPrf pkSeed msg : Bytes) (optRand : Option Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    verifyInternal p (Rust.fromSeedParts p skSeed skPrf pkSeed).vkBytes msg
      (Rust.rawSlhSignInternal p batch (Rust.fromSeedParts p skSeed skPrf pkSeed) msg optRand).bytes = true := by
  rw [(sign_refines_fips p hp batch skSeed skPrf pkSeed msg [] optRand h1 h2 h3).1,
    (keygen_refines_fips p hp skSeed skPrf pkSeed).2]
  exact sign_correct p hp skSeed skPrf pkSeed msg _ h1 h2 h3

end SlhDsaGateB
