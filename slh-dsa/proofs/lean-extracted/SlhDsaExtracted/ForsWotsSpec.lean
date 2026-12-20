import SlhDsaExtracted.ChainsSpec
import HashSig.SLHDSA.Fors

/-!
# SLH-DSA-SHAKE-128s FORS and WOTS+ Verification Refinement Proofs

Proves panic freedom and exact VCVio refinement for the extracted
`fors_pk_from_sig.default` and `wots_pk_from_sig.default` functions against
`SLHDSA.forsPkFromSig` and `SLHDSA.wotsPkFromSig` at
`approvedPrimitives .SLHDSA_SHAKE_128s`.
-/

namespace SlhDsaExtracted.ForsWotsSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SLHDSA SLHDSA.Concrete
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.HashSuiteSpec
open SlhDsaExtracted.UtilSpec
open SlhDsaExtracted.ChainsSpec

set_option maxHeartbeats 1600000

/-- Map an extracted `WotsSig` to VCVio's `WotsSig`. -/
def toVcvioWots (w : slh_dsa.wots.WotsSig) :
    SLHDSA.WotsSig FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  Vector.ofFn fun i : Fin 35 => arrayToBytes (w.val[i.val]'(by rw [w.property]; exact i.isLt))

private abbrev p128s : Params := FipsParameterSet.SLHDSA_SHAKE_128s.params
private abbrev prims128s : SLHDSA.Primitives p128s := approvedPrimitives .SLHDSA_SHAKE_128s

/-! ### Generic helpers -/

private theorem loop_step_cont {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a a' : α} {r : Result β}
    (hstep : body a = ok (cont a')) (hrest : loop body a' = r) :
    loop body a = r := by
  rw [loop.eq_1, hstep, bind_ok]; dsimp only; exact hrest

private theorem loop_step_done {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β}
    (hstep : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, hstep, bind_ok]

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem cloneListLen_eq_of_id {T : Type _} [Aeneas.Std.Mono.MonoClone T]
    (hcl : ∀ x : T, Aeneas.Std.Mono.MonoClone.clone x = ok x) :
    ∀ (l : List T), Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone l = ok ⟨l, rfl⟩
  | [] => rfl
  | x :: xs => by
    unfold Aeneas.Std.Mono.cloneListLen
    rw [hcl x, bind_ok, cloneListLen_eq_of_id hcl xs, bind_ok]

private theorem ha_clone_u8_array (a : Array Std.U8 16#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  dsimp only [Aeneas.Std.Mono.instMonoCloneArray]
  rw [cloneListLen_eq_of_id (fun _ : Std.U8 => rfl) a.val, bind_ok]
  congr 1
  exact (Array.eq_iff _ _).mpr (by simp)

private theorem ha_clone_wots_sig (a : Array (Array Std.U8 16#usize) 35#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  dsimp only [Aeneas.Std.Mono.instMonoCloneArray]
  rw [cloneListLen_eq_of_id ha_clone_u8_array a.val, bind_ok]
  congr 1
  exact (Array.eq_iff _ _).mpr (by simp)

private theorem ha_index_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
  simp [List.getElem?_eq_getElem (by rw [a.property]; exact hi : i.val < a.val.length)]

private theorem array_val_from {T : Type _} {N : Usize}
    (xs : List T) (h : xs.length = N.val) :
    (Array.from xs h).val = xs := Array.from_val xs h

private theorem array_index_mut_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi),
          fun x => Array.from (a.val.set i.val x) (by simp [a.property])) := by
  obtain ⟨⟨v, back⟩, hres, hv, hback⟩ :=
    of_wp (e := Array.index_mut_usize a i)
      (P := fun q => q.1 = a.val[i.val]'(by rw [a.property]; exact hi) ∧
        ∀ x, q.2 x = Array.from (a.val.set i.val x) (by simp [a.property]))
      (by
        step as ⟨v, hv1, hv2⟩
        refine ⟨hv1, fun x => (Array.eq_iff _ _).mpr ?_⟩
        simp [hv2, Array.from_val])
  rw [hres]; congr 1; exact Prod.ext hv (funext hback)

private theorem ha_index_mut_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi),
          fun x => Array.from (a.val.set i.val x) (by simp [a.property])) :=
  array_index_mut_usize_eq a i hi

private theorem fors_tree_clone_eq (a : slh_dsa.address.ForsTree) :
    slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
  simp [bind_ok]

private theorem range_next_usize_some {s e : Usize} (h : s.val < e.val) :
    ∃ s1 : Usize, s1.val = s.val + 1 ∧
      Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) := by
  have he : e.val < 2 ^ System.Platform.numBits := e.hBounds
  obtain ⟨s1, hs1_eq, hs1_val⟩ :=
    of_wp (e := s + 1#usize) (P := fun u => u.val = s.val + 1) (by step; omega)
  refine ⟨s1, hs1_val, ?_⟩
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : s < e := h
  simp [hlt, hs1_eq, bind_ok]

private theorem range_next_usize_none {s e : Usize} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : ¬ (s < e) := h
  simp [hlt]

private theorem range_next_u32_some {s e : U32} (h : s.val < e.val) :
    ∃ s1 : U32, s1.val = s.val + 1 ∧
      Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) := by
  have he : e.val < 2 ^ 32 := e.hBounds
  obtain ⟨s1, hs1_eq, hs1_val⟩ :=
    of_wp (e := s + 1#u32) (P := fun u => u.val = s.val + 1) (by step; omega)
  refine ⟨s1, hs1_val, ?_⟩
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : s < e := h
  simp [hlt, hs1_eq, bind_ok]

private theorem range_next_u32_none {s e : U32} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : ¬ (s < e) := h
  simp [hlt]

/-! ### PerfectMerkleTree.climb step lemma -/

theorem climb_nil {Y : Type _} (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) :
    PerfectMerkleTree.climb nodeHash idx node [] = node := rfl

private theorem getPutativeRoot_congr_idx {Y : Type _} {s : BinaryTree.Skeleton}
    (h : BinaryTree.SkeletonInternalIndex s → Y → Y → Y)
    {i₁ i₂ : BinaryTree.SkeletonLeafIndex s} (hi : i₁ = i₂) (leaf : Y)
    (p₁ : List.Vector Y i₁.depth) (p₂ : List.Vector Y i₂.depth)
    (hp : p₁.toList = p₂.toList) :
    AddressedMerkleTree.getPutativeRootAddressedWithHash h i₁ leaf p₁ =
    AddressedMerkleTree.getPutativeRootAddressedWithHash h i₂ leaf p₂ := by
  subst hi; congr 1; exact Subtype.ext hp

theorem climb_snoc {Y : Type _} (nodeHash : ℕ → ℕ → Y → Y → Y)
    (idx : ℕ) (node : Y) (auth : List Y) (sib : Y) :
    PerfectMerkleTree.climb nodeHash idx node (auth ++ [sib]) =
      if (idx / 2 ^ auth.length) % 2 = 0 then
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1))
          (PerfectMerkleTree.climb nodeHash idx node auth) sib
      else
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1))
          sib (PerfectMerkleTree.climb nodeHash idx node auth) := by
  set z := auth.length with hz
  rw [PerfectMerkleTree.climb_eq nodeHash idx node (auth ++ [sib]) (z := z + 1) (by simp [hz])]
  rw [PerfectMerkleTree.climb_eq nodeHash idx node auth (z := z) hz]
  have hdiv : idx / 2 ^ (z + 1) = idx / 2 ^ z / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (idx / 2 ^ z) 2
  by_cases h : (idx / 2 ^ z) % 2 = 0
  · simp only [h, ↓reduceIte]
    have heven : 2 * (idx / 2 ^ (z + 1)) = idx / 2 ^ z := by omega
    have hidx : BinaryTree.SkeletonLeafIndex.ofNat (z + 1) idx =
        .ofLeft (BinaryTree.SkeletonLeafIndex.ofNat z idx) := by
      simp [BinaryTree.SkeletonLeafIndex.ofNat, h]
    have hlen : (sib :: auth.reverse).length =
        (BinaryTree.SkeletonLeafIndex.ofLeft (right := BinaryTree.Skeleton.perfect z)
          (BinaryTree.SkeletonLeafIndex.ofNat z idx)).depth := by
      rw [← hidx]; simp [hz]
    have hcongr := getPutativeRoot_congr_idx
      (PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))) hidx node
      ⟨(auth ++ [sib]).reverse, by simp [hz]⟩ ⟨sib :: auth.reverse, hlen⟩ (by simp)
    rw [hcongr]
    simp only [AddressedMerkleTree.getPutativeRootAddressedWithHash,
      List.Vector.head, List.Vector.tail]
    have htop : PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        .ofInternal = nodeHash (z + 1) (idx / 2 ^ (z + 1)) := rfl
    have hsub : (fun a => PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        (.ofLeft a)) = PerfectMerkleTree.nodeHashAt nodeHash z (idx / 2 ^ z) := by
      funext a
      simp only [PerfectMerkleTree.nodeHashAt, BinaryTree.SkeletonInternalIndex.natAddr, heven]
    rw [htop, hsub]
  · simp only [h, ↓reduceIte]
    have hodd : 2 * (idx / 2 ^ (z + 1)) + 1 = idx / 2 ^ z := by omega
    have hidx : BinaryTree.SkeletonLeafIndex.ofNat (z + 1) idx =
        .ofRight (BinaryTree.SkeletonLeafIndex.ofNat z idx) := by
      simp [BinaryTree.SkeletonLeafIndex.ofNat, h]
    have hlen : (sib :: auth.reverse).length =
        (BinaryTree.SkeletonLeafIndex.ofRight (left := BinaryTree.Skeleton.perfect z)
          (BinaryTree.SkeletonLeafIndex.ofNat z idx)).depth := by
      rw [← hidx]; simp [hz]
    have hcongr := getPutativeRoot_congr_idx
      (PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))) hidx node
      ⟨(auth ++ [sib]).reverse, by simp [hz]⟩ ⟨sib :: auth.reverse, hlen⟩ (by simp)
    rw [hcongr]
    simp only [AddressedMerkleTree.getPutativeRootAddressedWithHash,
      List.Vector.head, List.Vector.tail]
    have htop : PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        .ofInternal = nodeHash (z + 1) (idx / 2 ^ (z + 1)) := rfl
    have hsub : (fun a => PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        (.ofRight a)) = PerfectMerkleTree.nodeHashAt nodeHash z (idx / 2 ^ z) := by
      funext a
      simp only [PerfectMerkleTree.nodeHashAt, BinaryTree.SkeletonInternalIndex.natAddr, hodd]
    rw [htop, hsub]

/-! ### Part 1: FORS `fors_pk_from_sig.default` -/

private theorem fors_loop0_spec
    (sig : slh_dsa.fors.ForsSignature) :
    ∀ (k : Nat) (s : Usize) (roots : Array (Array Std.U8 16#usize) 14#usize),
      s.val + k = 14 →
      (∀ i (_hi : i < s.val) (hi14 : i < 14),
        roots.val[i]'(by rw [roots.property]; simp; exact hi14) =
          (sig.val[i]'(by rw [sig.property]; simp; exact hi14)).sk) →
      ∃ roots' : Array (Array Std.U8 16#usize) 14#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
          { start := s, «end» := 14#usize } sig roots = ok (sig, roots') ∧
        ∀ i (hi : i < 14),
          roots'.val[i]'(by rw [roots'.property]; simp; exact hi) =
            (sig.val[i]'(by rw [sig.property]; simp; exact hi)).sk := by
  intro k
  induction k with
  | zero =>
    intro s roots hs hinv
    refine ⟨roots, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
    apply loop_step_done
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s roots hs hinv
    have hs_lt : s.val < 14 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 14#usize) (by simp; omega)
    set roots1 : Array (Array Std.U8 16#usize) 14#usize :=
      Array.from (roots.val.set s.val (sig.val[s.val]'(by rw [sig.property]; simp; exact hs_lt)).sk)
        (by simp [roots.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi14 : i < 14),
        roots1.val[i]'(by rw [roots1.property]; simp; exact hi14) =
          (sig.val[i]'(by rw [sig.property]; simp; exact hi14)).sk := by
      intro i hi hi14
      simp only [roots1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [roots.property]; exact hs_lt)]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi14
    obtain ⟨roots', hrun, hpost⟩ := ih s1 roots1 (by omega) hinv'
    refine ⟨roots', ?_, hpost⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
    apply loop_step_cont (a' := ({ start := s1, «end» := 14#usize }, sig, roots1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [ha_index_usize_eq sig s (by simp; omega), bind_ok]
      rw [ha_clone_u8_array, bind_ok]
      rw [ha_index_mut_usize_eq roots s (by simp; omega), bind_ok_pair]
    · exact hrun

private theorem fors_loop1_loop0_spec
    (sig : slh_dsa.fors.ForsSignature)
    (indices : Array Std.U16 14#usize)
    (roots : Array (Array Std.U8 16#usize) 14#usize)
    (j : Std.U32) (hj : j.val < 12) :
    ∀ (k : Nat) (s : Usize) (pairs : Array (Array Std.U8 16#usize) 70#usize),
      s.val + k = 14 →
      (∀ t (_ht : t < s.val) (ht14 : t < 14),
        let idx := (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
          rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
        let rt := roots.val[t]'(by rw [roots.property]; simp; exact ht14)
        if (idx / 2 ^ j.val) % 2 = 0 then
          pairs.val[2 * t]'(by rw [pairs.property]; simp; omega) = rt ∧
          pairs.val[2 * t + 1]'(by rw [pairs.property]; simp; omega) = auth
        else
          pairs.val[2 * t]'(by rw [pairs.property]; simp; omega) = auth ∧
          pairs.val[2 * t + 1]'(by rw [pairs.property]; simp; omega) = rt) →
      ∃ pairs' : Array (Array Std.U8 16#usize) 70#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0
          { start := s, «end» := 14#usize } sig indices roots pairs j = ok (sig, pairs') ∧
        ∀ t (ht : t < 14),
          let idx := (indices.val[t]'(by rw [indices.property]; simp; exact ht)).val
          let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht)).auth.val[j.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht)).auth.property]; simp; exact hj))
          let rt := roots.val[t]'(by rw [roots.property]; simp; exact ht)
          if (idx / 2 ^ j.val) % 2 = 0 then
            pairs'.val[2 * t]'(by rw [pairs'.property]; simp; omega) = rt ∧
            pairs'.val[2 * t + 1]'(by rw [pairs'.property]; simp; omega) = auth
          else
            pairs'.val[2 * t]'(by rw [pairs'.property]; simp; omega) = auth ∧
            pairs'.val[2 * t + 1]'(by rw [pairs'.property]; simp; omega) = rt := by
  intro k
  induction k with
  | zero =>
    intro s pairs hs hinv
    refine ⟨pairs, ?_, fun t ht => hinv t (by omega) ht⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0
    apply loop_step_done
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s pairs hs hinv
    have hs_lt : s.val < 14 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 14#usize) (by simp; omega)
    set fm := sig.val[s.val]'(by rw [sig.property]; simp; exact hs_lt)
    have hcast_j : (UScalar.cast .Usize j : Usize).val = j.val := by scalar_tac
    set i1 := indices.val[s.val]'(by rw [indices.property]; simp; exact hs_lt)
    obtain ⟨i2, hi2_eq, hi2_val⟩ :=
      of_wp (e := i1 >>> j) (P := fun u : U16 => u.val = i1.val / 2 ^ j.val) (by
        have : j.val < 16 := by omega
        step as ⟨u, hu⟩
        rw [hu]; exact Nat.shiftRight_eq_div_pow _ _)
    have hand_val : (i2 &&& 1#u16).val = (i1.val / 2 ^ j.val) % 2 := by
      have : (i2 &&& 1#u16).val = i2.val &&& 1 := by
        rw [UScalar.val_and]; rfl
      rw [this, hi2_val, Nat.and_one_is_mod]
    obtain ⟨i4, hi4_eq, hi4_val⟩ :=
      of_wp (e := 2#usize * s) (P := fun u : Usize => u.val = 2 * s.val) (by step; omega)
    obtain ⟨i5, hi5_eq, hi5_val⟩ :=
      of_wp (e := i4 + 1#usize) (P := fun u : Usize => u.val = 2 * s.val + 1) (by step; omega)
    have hcond_iff : (i2 &&& 1#u16 = 0#u16) ↔ (i1.val / 2 ^ j.val) % 2 = 0 := by
      constructor
      · intro h; rw [← hand_val, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hand_val, h]; rfl
    set auth_j := fm.auth.val[(UScalar.cast .Usize j : Usize).val]'(by rw [fm.auth.property]; simp; omega)
    have hauth_eq : auth_j = fm.auth.val[j.val]'(by rw [fm.auth.property]; simp; exact hj) := by
      simp only [auth_j, hcast_j]
    set rt_s := roots.val[s.val]'(by rw [roots.property]; simp; exact hs_lt)
    by_cases hbit : (i1.val / 2 ^ j.val) % 2 = 0
    · have hbit_u16 : i2 &&& 1#u16 = 0#u16 := hcond_iff.mpr hbit
      set pairs1 : Array (Array Std.U8 16#usize) 70#usize :=
        Array.from (pairs.val.set i4.val rt_s) (by simp [pairs.property])
      set pairs2 : Array (Array Std.U8 16#usize) 70#usize :=
        Array.from (pairs1.val.set i5.val auth_j) (by simp [pairs1.property])
      have hinv' : ∀ t (ht : t < s1.val) (ht14 : t < 14),
          let idx := (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
          let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
          let rt := roots.val[t]'(by rw [roots.property]; simp; exact ht14)
          if (idx / 2 ^ j.val) % 2 = 0 then
            pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) = rt ∧
            pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) = auth
          else
            pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) = auth ∧
            pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) = rt := by
        intro t ht ht14
        dsimp only
        by_cases heq : t = s.val
        · subst heq
          simp only [i1, hbit, ↓reduceIte]
          constructor
          · simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp [pairs.property]; omega)]
          · simp only [pairs2, pairs1, array_val_from, hi5_val]
            rw [List.getElem_set_self (by simp [pairs.property]; omega), hauth_eq]
        · have ht_lt : t < s.val := by omega
          have h1 : pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) =
              pairs.val[2 * t]'(by rw [pairs.property]; simp; omega) := by
            simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have h2 : pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) =
              pairs.val[2 * t + 1]'(by rw [pairs.property]; simp; omega) := by
            simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have hprev := hinv t ht_lt ht14
          dsimp only at hprev
          split_ifs at hprev ⊢ <;> rw [h1, h2] <;> exact hprev
      obtain ⟨pairs', hrun, hpost⟩ := ih s1 pairs2 (by omega) hinv'
      refine ⟨pairs', ?_, hpost⟩
      unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0
      apply loop_step_cont (a' := ({ start := s1, «end» := 14#usize }, sig, pairs2))
      · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [ha_index_usize_eq sig s (by simp; omega), bind_ok]
        simp only [lift, bind_ok]
        rw [ha_index_usize_eq fm.auth (UScalar.cast .Usize j) (by simp; omega), bind_ok]
        rw [ha_index_usize_eq indices s (by simp; omega), bind_ok]
        rw [hi2_eq, bind_ok]
        simp only [hbit_u16, ↓reduceIte]
        rw [ha_index_usize_eq roots s (by simp; omega), bind_ok]
        rw [ha_clone_u8_array, bind_ok]
        rw [hi4_eq, bind_ok]
        rw [array_index_mut_usize_eq pairs i4 (by simp; omega), bind_ok_pair]
        rw [ha_clone_u8_array, bind_ok]
        rw [hi5_eq, bind_ok]
        rw [array_index_mut_usize_eq pairs1 i5 (by simp; omega), bind_ok_pair]
      · exact hrun
    · have hbit_u16 : ¬ (i2 &&& 1#u16 = 0#u16) := mt hcond_iff.mp hbit
      set pairs1 : Array (Array Std.U8 16#usize) 70#usize :=
        Array.from (pairs.val.set i4.val auth_j) (by simp [pairs.property])
      set pairs2 : Array (Array Std.U8 16#usize) 70#usize :=
        Array.from (pairs1.val.set i5.val rt_s) (by simp [pairs1.property])
      have hinv' : ∀ t (ht : t < s1.val) (ht14 : t < 14),
          let idx := (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
          let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
          let rt := roots.val[t]'(by rw [roots.property]; simp; exact ht14)
          if (idx / 2 ^ j.val) % 2 = 0 then
            pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) = rt ∧
            pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) = auth
          else
            pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) = auth ∧
            pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) = rt := by
        intro t ht ht14
        dsimp only
        by_cases heq : t = s.val
        · subst heq
          simp only [i1, hbit, ↓reduceIte]
          constructor
          · simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp [pairs.property]; omega), hauth_eq]
          · simp only [pairs2, pairs1, array_val_from, hi5_val]
            rw [List.getElem_set_self (by simp [pairs.property]; omega)]
        · have ht_lt : t < s.val := by omega
          have h1 : pairs2.val[2 * t]'(by rw [pairs2.property]; simp; omega) =
              pairs.val[2 * t]'(by rw [pairs.property]; simp; omega) := by
            simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have h2 : pairs2.val[2 * t + 1]'(by rw [pairs2.property]; simp; omega) =
              pairs.val[2 * t + 1]'(by rw [pairs.property]; simp; omega) := by
            simp only [pairs2, pairs1, array_val_from, hi5_val, hi4_val]
            rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have hprev := hinv t ht_lt ht14
          dsimp only at hprev
          split_ifs at hprev ⊢ <;> rw [h1, h2] <;> exact hprev
      obtain ⟨pairs', hrun, hpost⟩ := ih s1 pairs2 (by omega) hinv'
      refine ⟨pairs', ?_, hpost⟩
      unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0
      apply loop_step_cont (a' := ({ start := s1, «end» := 14#usize }, sig, pairs2))
      · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1_loop0.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [ha_index_usize_eq sig s (by simp; omega), bind_ok]
        simp only [lift, bind_ok]
        rw [ha_index_usize_eq fm.auth (UScalar.cast .Usize j) (by simp; omega), bind_ok]
        rw [ha_index_usize_eq indices s (by simp; omega), bind_ok]
        rw [hi2_eq, bind_ok]
        simp only [hbit_u16, ↓reduceIte]
        rw [ha_clone_u8_array, bind_ok]
        rw [hi4_eq, bind_ok]
        rw [array_index_mut_usize_eq pairs i4 (by simp; omega), bind_ok_pair]
        rw [ha_index_usize_eq roots s (by simp; omega), bind_ok]
        rw [ha_clone_u8_array, bind_ok]
        rw [hi5_eq, bind_ok]
        rw [array_index_mut_usize_eq pairs1 i5 (by simp; omega), bind_ok_pair]
      · exact hrun

private theorem fors_global_idx_bit (tree idx j : Nat) (hj : j < 12) :
    ((tree * 4096 + idx) / 2 ^ j) % 2 = (idx / 2 ^ j) % 2 := by
  have h4096 : (4096 : Nat) = 2 ^ 12 := by decide
  have hpow : 2 ^ 12 = 2 ^ j * 2 ^ (12 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (tree * 4096 + idx) / 2 ^ j = tree * 2 ^ (12 - j) + idx / 2 ^ j := by
    rw [h4096, hpow]
    have hmul : tree * (2 ^ j * 2 ^ (12 - j)) = (tree * 2 ^ (12 - j)) * 2 ^ j := by ring
    rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ j), Nat.add_comm]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (12 - j) := by
    obtain ⟨m, hm⟩ : ∃ m, 12 - j = m + 1 := ⟨11 - j, by omega⟩
    rw [hm, Nat.pow_succ]; exact dvd_mul_left 2 _
  rcases heven with ⟨q, hq⟩
  rw [hq]
  have : tree * (2 * q) = (tree * q) * 2 := by ring
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right]

private theorem fors_node_adrs_eq (vAdrs : Adrs)
    (htype : vAdrs.type = 3) (z t : Nat) :
    forsNodeAdrs vAdrs z t = ((vAdrs.setTreeHeight z).setTreeIndex t) := by
  unfold forsNodeAdrs Adrs.setTypeAndClear Adrs.setKeyPairAddress Adrs.getKeyPairAddress
    Adrs.setTreeHeight Adrs.setTreeIndex AddrType.toCode
  cases vAdrs
  simp only at htype ⊢
  simp [htype]

private theorem forsNodeHash_eq_shakeH (pkSeed : prims128s.PkSeed) (vAdrs : Adrs)
    (hvtype : vAdrs.type = 3) (h idx : Nat) (l r : prims128s.Y) :
    forsNodeHash prims128s pkSeed vAdrs h idx l r =
      shakeH pkSeed ((vAdrs.setTreeHeight h).setTreeIndex idx) l r := by
  rw [forsNodeHash_eq_h, fors_node_adrs_eq vAdrs hvtype h idx]
  unfold Primitives.H prims128s approvedPrimitives shakePrimitives shakeThash shakeH
  simp only [FipsParameterSet.hashFamily, FipsParameterSet.params, concatBytes, List.foldl,
    shakeAddressKey, shakeAddress, bytesToByteArray, Adrs.toVector, ByteArray.empty_append,
    ByteArray.append_assoc]

private theorem climb_snoc_len {α : Type _} (nodeHash : Nat → Nat → α → α → α)
    (idx : Nat) (leaf : α) (auth : List α) (sib : α) (h : Nat) (hh : auth.length = h) :
    PerfectMerkleTree.climb nodeHash idx leaf (auth ++ [sib]) =
      if (idx / 2 ^ h) % 2 = 0 then
        nodeHash (h + 1) (idx / 2 ^ (h + 1)) (PerfectMerkleTree.climb nodeHash idx leaf auth) sib
      else
        nodeHash (h + 1) (idx / 2 ^ (h + 1)) sib (PerfectMerkleTree.climb nodeHash idx leaf auth) := by
  subst hh
  exact climb_snoc nodeHash idx leaf auth sib

private theorem fors_loop1_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.fors.ForsSignature)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (indices : Array Std.U16 14#usize) :
    ∀ (k : Nat) (s : U32) (u_ht : zerocopy.byteorder.U32)
      (roots : Array (Array Std.U8 16#usize) 14#usize)
      (pairs : Array (Array Std.U8 16#usize) 70#usize),
      s.val + k = 12 →
      (∀ t (ht_t : t < 14),
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val
        let leaf := shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
          (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk)
        let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes).take s.val
        arrayToBytes (roots.val[t]'(by rw [roots.property]; simp; exact ht_t)) =
          PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx leaf auth) →
      ∃ (u_out : zerocopy.byteorder.U32) (roots' : Array (Array Std.U8 16#usize) 14#usize),
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
          { start := 0#usize, «end» := 14#usize }
          { start := s, «end» := 12#u32 }
          ht sig adrs.layer_adrs adrs.tree_adrs_high adrs.tree_adrs_low
          adrs.type_const adrs.key_pair_adrs u_ht adrs.tree_index
          indices roots pairs = ok (u_out, roots') ∧
        ∀ t (ht_t : t < 14),
          let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val
          let leaf := shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
            (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk)
          let auth := (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes
          arrayToBytes (roots'.val[t]'(by rw [roots'.property]; simp; exact ht_t)) =
            PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
              idx leaf auth := by
  intro k
  induction k with
  | zero =>
    intro s u_ht roots pairs hs hroots
    refine ⟨u_ht, roots, ?_, fun t ht_t => ?_⟩
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
      apply loop_step_done
      unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1.body
      dsimp only
      rw [range_next_u32_none (by simp; omega), bind_ok_pair]
    · have h := hroots t ht_t
      have hlen : ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes).length = 12 := by
        simp [(sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.property]
      have htake : ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes).take s.val =
          (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes :=
        List.take_of_length_le (by omega)
      simpa [htake] using h
  | succ k ih =>
    intro s u_ht roots pairs hs hroots
    have hs_lt : s.val < 12 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_u32_some (s := s) (e := 12#u32) (by simp; omega)
    have hadd_s : s + 1#u32 = ok s1 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := s + 1#u32) (P := fun u : U32 => u.val = s.val + 1) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; omega
    obtain ⟨pairs1, hpairs1_eq, hpairs1_spec⟩ :=
      fors_loop1_loop0_spec sig indices roots s hs_lt 14 0#usize pairs (by simp)
        (fun t ht => by simp at ht)
    have h14 : typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
      unfold typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have h28 : (2#usize * 14#usize : Result Usize) = ok 28#usize := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 2#usize * 14#usize) (P := fun u : Usize => u.val = 28) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    set pairs_sl : Slice (Array Std.U8 16#usize) :=
      Slice.from (pairs1.val.take 28) (by simp [pairs1.property]; scalar_tac)
    have hrange : Aeneas.Std.Mono.array_index_range_to pairs1 { «end» := 28#usize } = ok pairs_sl := by
      obtain ⟨sl, hsl_eq, hsl_val⟩ := of_wp
        (e := Aeneas.Std.Mono.array_index_range_to pairs1 { «end» := 28#usize })
        (P := fun sl => sl.val = pairs1.val.take 28)
        (by
          unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
          step as ⟨u, hu⟩
          simp [hu, List.slice, Array.to_slice, Slice.from_val])
      rw [hsl_eq]; congr 1
      exact (Slice.eq_iff _ _).mpr (by simpa [pairs_sl] using hsl_val)
    set roots_sl : Slice (Array Std.U8 16#usize) :=
      Slice.from roots.val (by simp [roots.property]; scalar_tac)
    have hmany := h_many_refines_vcvio pk_seed ht hinv
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := adrs.type_const,
        key_pair_adrs := adrs.key_pair_adrs, tree_height := ⟨s1⟩,
        tree_index := adrs.tree_index }
      (vAdrs.setTreeHeight s1.val)
      (by simpa [Adrs.setTreeHeight] using hlayer)
      htree_hi
      (by simpa [Adrs.setTreeHeight] using htree_lo)
      (by simpa [Adrs.setTreeHeight, hvtype] using htype)
      (by simpa [Adrs.setTreeHeight] using hkp)
      (by simp [Adrs.setTreeHeight])
      indices s hs_lt pairs_sl roots_sl
      (by simp [roots_sl, roots.property])
      (by simp [pairs_sl, roots_sl, pairs1.property, roots.property])
    rcases hmany with ⟨s2, hs2_len, hs2_eq, hs2_spec⟩
    have hs2_len14 : s2.val.length = 14 := by
      rw [hs2_len]; simp [roots_sl, roots.property]
    set roots1 : Array (Array Std.U8 16#usize) 14#usize := Array.from s2.val (by simp [hs2_len14])
    have hroots1 : ∀ t (ht_t : t < 14),
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val
        let leaf := shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
          (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk)
        let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes).take s1.val
        arrayToBytes (roots1.val[t]'(by rw [roots1.property]; simp; exact ht_t)) =
          PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx leaf auth := by
      intro t ht_t
      dsimp only
      set auth_full : List (SLHDSA.Bytes 16) :=
        (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes
      have hauth_len : auth_full.length = 12 := by
        simp [auth_full, (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.property]
      have htake_succ : auth_full.take s1.val =
          auth_full.take s.val ++ [auth_full[s.val]'(by omega)] := by
        rw [hs1_val, List.take_succ_eq_append_getElem (by omega)]
      have htake_len : (auth_full.take s.val).length = s.val := by
        simp [hauth_len]; omega
      have hcl := climb_snoc_len (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
        (t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val)
        (shakeF (arrayToBytes pk_seed)
          (forsNodeAdrs vAdrs 0 (t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val))
          (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk))
        (auth_full.take s.val) (auth_full[s.val]'(by omega)) s.val htake_len
      rw [htake_succ]
      refine Eq.trans ?_ hcl.symm
      have hs2_t := hs2_spec t (by simp [roots_sl, roots.property]; exact ht_t)
      have hr1_t : roots1.val[t]'(by rw [roots1.property]; simp; exact ht_t) = s2.val[t]'(by omega) := by
        simp [roots1]
      rw [hr1_t, hs2_t]
      have hp_t := hpairs1_spec t ht_t
      have hbit_eq : ((t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val) / 2 ^ s.val) % 2 =
          ((indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val / 2 ^ s.val) % 2 :=
        fors_global_idx_bit t _ s.val hs_lt
      have hp0 : pairs_sl.val[2 * t]'(by simp [pairs_sl, pairs1.property]; omega) =
          pairs1.val[2 * t]'(by rw [pairs1.property]; simp; omega) := by
        simp [pairs_sl]
      have hp1 : pairs_sl.val[2 * t + 1]'(by simp [pairs_sl, pairs1.property]; omega) =
          pairs1.val[2 * t + 1]'(by rw [pairs1.property]; simp; omega) := by
        simp [pairs_sl]
      have hprev := hroots t ht_t
      have hauth_el : auth_full[s.val]'(by omega) =
          arrayToBytes ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val[s.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.property]; simp; exact hs_lt)) := by
        simp [auth_full]
      have hnode_eq : ∀ l r,
          forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs
            (s.val + 1)
            ((t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val) / 2 ^ (s.val + 1)) l r =
          shakeH (arrayToBytes pk_seed)
            ((vAdrs.setTreeHeight s1.val).setTreeIndex
              ((t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val) / 2 ^ (s.val + 1))) l r := by
        intro l r
        rw [hs1_val]
        exact forsNodeHash_eq_shakeH (arrayToBytes pk_seed) vAdrs hvtype (s.val + 1) _ l r
      rw [hbit_eq, hp0, hp1]
      split_ifs with hbit
      · simp only [hbit, ↓reduceIte] at hp_t
        rw [hp_t.1, hp_t.2, hprev, ← hauth_el]
        exact (hnode_eq _ _).symm
      · simp only [hbit, ↓reduceIte] at hp_t
        rw [hp_t.1, hp_t.2, hprev, ← hauth_el]
        exact (hnode_eq _ _).symm
    obtain ⟨u_out, roots', hrun, hpost⟩ := ih s1 ⟨s1⟩ roots1 pairs1 (by omega) hroots1
    refine ⟨u_out, roots', ?_, hpost⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
    apply loop_step_cont (a' := ({ start := s1, «end» := 12#u32 }, sig, ⟨s1⟩, roots1, pairs1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [hpairs1_eq, bind_ok_pair, hadd_s, bind_ok]
      unfold zerocopy.byteorder.U32BigEndian.set
      rw [bind_ok, h14, h28, bind_ok, hrange, bind_ok]
      unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
      rw [bind_ok_pair]
      have hroots_sl_eq : roots.to_slice = roots_sl := rfl
      rw [hroots_sl_eq, hs2_eq, bind_ok]
      have hback : roots.from_slice s2 = roots1 := by
        unfold Array.from_slice
        simp [roots1, hs2_len14]
      rw [hback]
    · exact hrun

/-- Extracted `fors_pk_from_sig.default` never panics and computes `SLHDSA.forsPkFromSig`
at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
theorem fors_pk_from_sig_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.fors.ForsSignature)
    (md : Array Std.U8 21#usize)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (hlayer0 : vAdrs.layer = 0)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.fors.ForsParams.fors_pk_from_sig.default ht sig md adrs = ok out ∧
      arrayToBytes out =
        SLHDSA.forsPkFromSig prims128s (toVcvioFors sig) (md.val.map u8ToByte)
          (arrayToBytes pk_seed) vAdrs := by
  unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default
    Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.range_into_iter
    Aeneas.Std.Mono.ha_default
  rw [fors_tree_clone_eq, bind_ok, bind_ok]
  rcases base_2b_refines_vcvio md.to_slice
    (by simp [Array.to_slice, md.property]) with ⟨indices, hind_eq, hind_map⟩
  rw [hind_eq, bind_ok]
  have h14 : typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
    unfold typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h12 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 12#u32 := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  rw [h14, h12]
  simp only [bind_ok]
  have hroots0 : (Aeneas.Std.Mono.MonoDefault.default : Result (Array (Array Std.U8 16#usize) 14#usize)) =
      ok (Array.repeat 14#usize (Array.repeat 16#usize 0#u8)) := by
    simp [Aeneas.Std.Mono.MonoDefault.default, bind_ok]
  rw [hroots0, bind_ok]
  set roots0 : Array (Array Std.U8 16#usize) 14#usize := Array.repeat 14#usize (Array.repeat 16#usize 0#u8)
  obtain ⟨roots1, hroots1_eq, hroots1_spec⟩ :=
    fors_loop0_spec sig 14 0#usize roots0 (by simp) (fun i hi => by simp at hi)
  rw [hroots1_eq, bind_ok]
  unfold zerocopy.byteorder.U32BigEndian.set Aeneas.Std.Mono.ha_as_mut_slice
  simp only [bind_ok, Array.to_slice_mut]
  set roots1_sl : Slice (Array Std.U8 16#usize) :=
    Slice.from roots1.val (by simp [roots1.property]; scalar_tac)
  obtain ⟨s2, hs2_len, hs2_eq, hs2_spec⟩ :=
    f_many_refines_vcvio pk_seed ht hinv
      { adrs with tree_height := ⟨0#u32⟩ } (vAdrs.setTreeHeight 0)
      (by simpa [Adrs.setTreeHeight] using hlayer)
      htree_hi
      (by simpa [Adrs.setTreeHeight] using htree_lo)
      (by simpa [Adrs.setTreeHeight, hvtype] using htype)
      (by simpa [Adrs.setTreeHeight] using hkp)
      (by simp [Adrs.setTreeHeight])
      indices roots1_sl (by simp [roots1_sl, roots1.property])
  change ∃ out, (do
    let s2 ← slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many ht
      { adrs with tree_height := ⟨0#u32⟩ } indices roots1_sl
    _) = ok out ∧ _
  rw [hs2_eq, bind_ok]
  have hs2_len14 : s2.val.length = 14 := by
    rw [hs2_len]; simp [roots1_sl, roots1.property]
  set roots2 : Array (Array Std.U8 16#usize) 14#usize := Array.from s2.val (by simp [hs2_len14])
  have hback : roots1.from_slice s2 = roots2 := by
    unfold Array.from_slice
    simp [roots2, hs2_len14]
  rw [hback]
  have hpairs0 : (Aeneas.Std.Mono.MonoDefault.default : Result (Array (Array Std.U8 16#usize) 70#usize)) =
      ok (Array.repeat 70#usize (Array.repeat 16#usize 0#u8)) := by
    simp [Aeneas.Std.Mono.MonoDefault.default, bind_ok]
  rw [hpairs0, bind_ok]
  set pairs0 : Array (Array Std.U8 16#usize) 70#usize :=
    Array.repeat 70#usize (Array.repeat 16#usize 0#u8)
  have hroots2_init : ∀ t (ht_t : t < 14),
      let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val
      let leaf := shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
        (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk)
      let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).auth.val.map arrayToBytes).take (0#u32).val
      arrayToBytes (roots2.val[t]'(by rw [roots2.property]; simp; exact ht_t)) =
        PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
          idx leaf auth := by
    intro t ht_t
    dsimp only
    rw [show (0#u32 : U32).val = 0 from rfl, List.take_zero]
    have hcl0 := climb_nil (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
      (t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val)
      (shakeF (arrayToBytes pk_seed)
        (forsNodeAdrs vAdrs 0 (t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht_t)).val))
        (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht_t)).sk))
    refine Eq.trans ?_ hcl0.symm
    have h := hs2_spec t (by simp [roots1_sl, roots1.property]; exact ht_t)
    have hr2 : roots2.val[t]'(by rw [roots2.property]; simp; exact ht_t) = s2.val[t]'(by omega) := by
      simp [roots2]
    rw [hr2, h]
    have hr1 : roots1_sl.val[t]'(by simp [roots1_sl, roots1.property]; exact ht_t) =
        roots1.val[t]'(by rw [roots1.property]; simp; exact ht_t) := by simp [roots1_sl]
    rw [hr1, hroots1_spec t ht_t, fors_node_adrs_eq vAdrs hvtype 0 _]
    rfl
  obtain ⟨u1, roots3, hloop1_eq, hroots3_spec⟩ :=
    fors_loop1_spec pk_seed ht hinv sig adrs vAdrs
      hlayer htree_hi htree_lo htype hvtype hkp indices
      12 0#u32 ⟨0#u32⟩ roots2 pairs0 (by simp) hroots2_init
  rw [hloop1_eq, bind_ok_pair]
  have hfr : slh_dsa.address.ForsTree.fors_roots { adrs with tree_height := u1 } =
      ok { layer_adrs := ⟨0#u32⟩, tree_adrs_high := adrs.tree_adrs_high,
           tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨4#u32⟩,
           key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } := by
    unfold slh_dsa.address.ForsTree.fors_roots Aeneas.Std.Mono.into
      slh_dsa.address.ForsRoots.Insts.Slh_dsaAddressAddress.TYPE_CONST
    simp [Aeneas.Std.Mono.MonoFrom.fromVal, bind_ok]
  rw [hfr, bind_ok]
  have hadrs_fr : ∀ s, zerocopy.IntoBytes.as_bytes.default
      { layer_adrs := ⟨0#u32⟩, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨4#u32⟩,
        key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } = ok s →
      listU8ToByteArray s.val = shakeAddress (forsPkAdrs vAdrs) := by
    apply adrs_fors_roots_refines_vcvio
    · simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, hlayer0]
    · exact htree_hi
    · simpa [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress] using htree_lo
    · simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, AddrType.toCode]
    · simpa [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress] using hkp
    · rfl
    · simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
    · simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  obtain ⟨out, hout_eq, hout_spec⟩ :=
    t_refines_vcvio pk_seed ht hinv _ roots3 (forsPkAdrs vAdrs) hadrs_fr
  refine ⟨out, hout_eq, ?_⟩
  refine hout_spec.trans ?_
  have hspec := forsPkFromSig_eq_tl prims128s (toVcvioFors sig) (List.map u8ToByte md.val) (arrayToBytes pk_seed) vAdrs
  rw [hspec]
  change shakeTl (arrayToBytes pk_seed) (forsPkAdrs vAdrs) (roots3.val.map arrayToBytes) =
    shakeTl (arrayToBytes pk_seed) (forsPkAdrs vAdrs) _
  congr 1
  apply List.ext_getElem
  · exact Eq.trans (by rw [List.length_map, roots3.property]; rfl) Vector.length_toList.symm
  · intro t ht1 ht2
    have ht14 : t < 14 := by simp [roots3.property] at ht1; exact ht1
    rw [List.getElem_map]
    refine Eq.trans ?_ (Eq.trans (Vector.getElem_toList ..) (Vector.getElem_ofFn ..)).symm
    dsimp only
    have hind_t : (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val =
        forsIdx p128s (md.val.map u8ToByte) t := by
      unfold forsIdx
      have hlen_b : (base2b (md.val.map u8ToByte) 12 14).length = 14 := base2b_length _ _ _
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa [p128s, FipsParameterSet.params] using ht14)]
      simp only [Option.getD_some]
      have := congrArg (fun l => l[t]?) hind_map
      simp [indices.property, ht14, hlen_b] at this
      exact this
    have hspec := hroots3_spec t ht14
    rw [hspec]
    have htree_eq : (toVcvioFors sig)[t]'(by simpa [p128s, FipsParameterSet.params] using ht14) =
        toVcvioForsTree (sig.val[t]'(by rw [sig.property]; simp; exact ht14)) :=
      Vector.getElem_ofFn ..
    have hsk : ((toVcvioFors sig)[t]'(by simpa [p128s, FipsParameterSet.params] using ht14)).sk =
        arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk :=
      congrArg ForsTreeSigCore.sk htree_eq
    have hauth : ((toVcvioFors sig)[t]'(by simpa [p128s, FipsParameterSet.params] using ht14)).auth.toList =
        (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes := by
      rw [congrArg (fun x => x.auth.toList) htree_eq]
      unfold toVcvioForsTree
      dsimp only
      apply List.ext_getElem
      · exact Eq.trans Vector.length_toList
          (Eq.trans (by rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; rfl)
            (List.length_map ..).symm)
      · intro i hi1 hi2
        refine Eq.trans (Eq.trans (Vector.getElem_toList ..) (Vector.getElem_ofFn ..)) ?_
        exact (List.getElem_map ..).symm
    rw [hsk, hauth, hind_t]
    rfl

/-! ### Part 2: WOTS+ `wots_pk_from_sig.default` -/

private theorem wots_loop0_spec (msg : Array Std.U16 32#usize)
    (hmsg_lt : ∀ i (hi : i < 32), (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val < 16) :
    ∀ (k : Nat) (s : Usize) (acc : U16),
      s.val + k = 32 →
      acc.val ≤ 15 * s.val →
      ∃ csum : U16,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
          { start := s, «end» := 32#usize } msg acc = ok csum ∧
        csum.val = acc.val + ((msg.val.drop s.val).map (fun u => 15 - u.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro s acc hs hacc
    have hdrop : msg.val.drop s.val = [] := List.drop_eq_nil_iff.mpr (by rw [msg.property]; simp; omega)
    refine ⟨acc, ?_, by simp [hdrop]⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s acc hs hacc
    have hs_lt : s.val < 32 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 32#usize) (by simp; omega)
    have hlogw : slh_dsa.wots.LOG_W = 4#usize := by unfold slh_dsa.wots.LOG_W; rfl
    have hshl : (1#u16 <<< 4#usize : Result U16) = ok 16#u16 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 1#u16 <<< 4#usize) (P := fun u : U16 => u.val = 16) (by
          step as ⟨u, hu⟩; simp [hu, U16.size, U16.numBits])
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    have hsub1 : (16#u16 - 1#u16 : Result U16) = ok 15#u16 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 16#u16 - 1#u16) (P := fun u : U16 => u.val = 15) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    set m_s := msg.val[s.val]'(by rw [msg.property]; simp; exact hs_lt)
    have hm_lt : m_s.val < 16 := hmsg_lt s.val hs_lt
    obtain ⟨d, hd_eq, hd_val⟩ :=
      of_wp (e := 15#u16 - m_s) (P := fun u : U16 => u.val = 15 - m_s.val) (by step; omega)
    obtain ⟨acc1, hacc1_eq, hacc1_val⟩ :=
      of_wp (e := acc + d) (P := fun u : U16 => u.val = acc.val + (15 - m_s.val)) (by step; omega)
    obtain ⟨csum, hcsum_eq, hcsum_val⟩ := ih s1 acc1 (by omega) (by omega)
    refine ⟨csum, ?_, ?_⟩
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
      apply loop_step_cont (a' := ({ start := s1, «end» := 32#usize }, acc1))
      · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [hlogw, hshl, bind_ok, hsub1, bind_ok]
        rw [ha_index_usize_eq msg s (by simp; omega), bind_ok]
        rw [hd_eq, bind_ok, hacc1_eq, bind_ok]
      · exact hcsum_eq
    · have hdrop : msg.val.drop s.val = m_s :: msg.val.drop s1.val := by
        rw [hs1_val, List.drop_eq_getElem_cons (by rw [msg.property]; simp; exact hs_lt)]
      rw [hdrop, List.map_cons, List.sum_cons]
      omega

private theorem wots_loop1_spec (msg : Array Std.U16 32#usize) :
    ∀ (k : Nat) (s : Usize) (start : Array Std.U32 35#usize),
      s.val + k = 32 →
      (∀ i (_hi : i < s.val) (hi32 : i < 32),
        (start.val[i]'(by rw [start.property]; simp; omega)).val =
          (msg.val[i]'(by rw [msg.property]; simp; exact hi32)).val) →
      ∃ start' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
          { start := s, «end» := 32#usize } msg start = ok start' ∧
        ∀ i (hi : i < 32),
          (start'.val[i]'(by rw [start'.property]; simp; omega)).val =
            (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val := by
  intro k
  induction k with
  | zero =>
    intro s start hs hinv
    refine ⟨start, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s start hs hinv
    have hs_lt : s.val < 32 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 32#usize) (by simp; omega)
    set m_s := msg.val[s.val]'(by rw [msg.property]; simp; exact hs_lt)
    have hcast : (core.convert.num.FromU32U16.from m_s).val = m_s.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]
      scalar_tac
    set start1 : Array Std.U32 35#usize :=
      Array.from (start.val.set s.val (core.convert.num.FromU32U16.from m_s)) (by simp [start.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi32 : i < 32),
        (start1.val[i]'(by rw [start1.property]; simp; omega)).val =
          (msg.val[i]'(by rw [msg.property]; simp; exact hi32)).val := by
      intro i hi hi32
      simp only [start1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [start.property]; omega), hcast]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi32
    obtain ⟨start', hrun, hpost⟩ := ih s1 start1 (by omega) hinv'
    refine ⟨start', ?_, hpost⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
    apply loop_step_cont (a' := ({ start := s1, «end» := 32#usize }, start1))
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [ha_index_usize_eq msg s (by simp; omega), bind_ok]
      simp only [lift, bind_ok]
      rw [ha_index_mut_usize_eq start s (by simp; omega), bind_ok_pair]
    · exact hrun

private theorem wots_loop2_spec (csum_chunks : Array Std.U16 3#usize) :
    ∀ (k : Nat) (s : Usize) (start : Array Std.U32 35#usize),
      s.val + k = 3 →
      (∀ i (_hi : i < s.val) (hi3 : i < 3),
        (start.val[32 + i]'(by rw [start.property]; simp; omega)).val =
          (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi3)).val) →
      ∃ start' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
          { start := s, «end» := 3#usize } csum_chunks start = ok start' ∧
        (∀ i (hi : i < 32),
          start'.val[i]'(by rw [start'.property]; simp; omega) =
            start.val[i]'(by rw [start.property]; simp; omega)) ∧
        (∀ i (hi : i < 3),
          (start'.val[32 + i]'(by rw [start'.property]; simp; omega)).val =
            (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi)).val) := by
  intro k
  induction k with
  | zero =>
    intro s start hs hinv
    refine ⟨start, ?_, fun _ _ => rfl, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s start hs hinv
    have hs_lt : s.val < 3 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 3#usize) (by simp; omega)
    have h32 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 32#usize := by
      unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    obtain ⟨i3, hi3_eq, hi3_val⟩ :=
      of_wp (e := 32#usize + s) (P := fun u : Usize => u.val = 32 + s.val) (by step; omega)
    set c_s := csum_chunks.val[s.val]'(by rw [csum_chunks.property]; simp; exact hs_lt)
    have hcast : (core.convert.num.FromU32U16.from c_s).val = c_s.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]
      scalar_tac
    set start1 : Array Std.U32 35#usize :=
      Array.from (start.val.set i3.val (core.convert.num.FromU32U16.from c_s)) (by simp [start.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi3 : i < 3),
        (start1.val[32 + i]'(by rw [start1.property]; simp; omega)).val =
          (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi3)).val := by
      intro i hi hi3
      simp only [start1, array_val_from, hi3_val]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [start.property]; omega), hcast]
      · rw [List.getElem_set_ne (by omega)]; exact hinv i (by omega) hi3
    obtain ⟨start', hrun, hkeep, hpost⟩ := ih s1 start1 (by omega) hinv'
    refine ⟨start', ?_, fun i hi => ?_, hpost⟩
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
      apply loop_step_cont (a' := ({ start := s1, «end» := 3#usize }, start1))
      · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [ha_index_usize_eq csum_chunks s (by simp; omega), bind_ok]
        simp only [lift, bind_ok]
        rw [h32, hi3_eq, bind_ok]
        rw [ha_index_mut_usize_eq start i3 (by simp; omega), bind_ok_pair]
      · exact hrun
    · rw [hkeep i hi]
      simp only [start1, array_val_from, hi3_val]
      rw [List.getElem_set_ne (by omega)]

private theorem wots_loop3_spec (start : Array Std.U32 35#usize)
    (hstart_lt : ∀ i (hi : i < 35), (start.val[i]'(by rw [start.property]; simp; exact hi)).val < 16) :
    ∀ (k : Nat) (s : Usize) (steps : Array Std.U32 35#usize),
      s.val + k = 35 →
      (∀ i (_hi : i < s.val) (hi35 : i < 35),
        (steps.val[i]'(by rw [steps.property]; simp; exact hi35)).val =
          15 - (start.val[i]'(by rw [start.property]; simp; exact hi35)).val) →
      ∃ steps' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
          { start := s, «end» := 35#usize } start steps = ok steps' ∧
        ∀ i (hi : i < 35),
          (steps'.val[i]'(by rw [steps'.property]; simp; exact hi)).val =
            15 - (start.val[i]'(by rw [start.property]; simp; exact hi)).val := by
  intro k
  induction k with
  | zero =>
    intro s steps hs hinv
    refine ⟨steps, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s steps hs hinv
    have hs_lt : s.val < 35 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 35#usize) (by simp; omega)
    have hw : slh_dsa.wots.W = 16#u32 := by unfold slh_dsa.wots.W; rfl
    have hsub1 : (16#u32 - 1#u32 : Result U32) = ok 15#u32 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 16#u32 - 1#u32) (P := fun u : U32 => u.val = 15) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    set st_s := start.val[s.val]'(by rw [start.property]; simp; exact hs_lt)
    have hst_lt : st_s.val < 16 := hstart_lt s.val hs_lt
    obtain ⟨d, hd_eq, hd_val⟩ :=
      of_wp (e := 15#u32 - st_s) (P := fun u : U32 => u.val = 15 - st_s.val) (by step; omega)
    set steps1 : Array Std.U32 35#usize :=
      Array.from (steps.val.set s.val d) (by simp [steps.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi35 : i < 35),
        (steps1.val[i]'(by rw [steps1.property]; simp; exact hi35)).val =
          15 - (start.val[i]'(by rw [start.property]; simp; exact hi35)).val := by
      intro i hi hi35
      simp only [steps1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [steps.property]; exact hs_lt), hd_val]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi35
    obtain ⟨steps', hrun, hpost⟩ := ih s1 steps1 (by omega) hinv'
    refine ⟨steps', ?_, hpost⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
    apply loop_step_cont (a' := ({ start := s1, «end» := 35#usize }, steps1))
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [hw, hsub1, bind_ok]
      rw [ha_index_usize_eq start s (by simp; omega), bind_ok]
      rw [hd_eq, bind_ok]
      rw [ha_index_mut_usize_eq steps s (by simp; omega), bind_ok_pair]
    · exact hrun

private theorem wots_checksum_eq_vcvio (digits : List ℕ) :
    (digits.map (fun d => 15 - d)).sum = WotsChecksum.wotsChecksumValue 16 digits := by
  unfold WotsChecksum.wotsChecksumValue
  induction digits with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rfl

private theorem u16_to_be_bytes_eq_toByte (x : U16) :
    (core.num.U16.to_be_bytes x).val.map u8ToByte =
      SLHDSA.toByte x.val 2 := by
  have h1 : ((core.num.U16.to_be_bytes x).val.map u8ToByte).length = 2 := by
    simp [(core.num.U16.to_be_bytes x).property]
  have h2 : (SLHDSA.toByte x.val 2).length = 2 := by
    simp [SLHDSA.toByte_length]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi_lt : i < 2 := by omega
  unfold core.num.U16.to_be_bytes SLHDSA.toByte VCVio.Algorithms.Encoding.natToBytesBE u8ToByte
  have hbe : x.bv.toBEBytes = [((x.bv >>> 8).setWidth 8).setWidth 8, x.bv.setWidth 8] := by
    unfold BitVec.toBEBytes BitVec.toLEBytes
    simp [BitVec.toLEBytes]
  have hrange2 : List.range 2 = [0, 1] := rfl
  simp only [Array.from_val, hbe, hrange2, List.map_cons, List.map_nil]
  have hx : x.val < 65536 := by scalar_tac
  interval_cases i
  · apply UInt8.toNat_inj.mp
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
  · apply UInt8.toNat_inj.mp
    simp [BitVec.toNat_setWidth, UScalar.bv_toNat]

/-- Extracted `wots_pk_from_sig.default` never panics and computes `SLHDSA.wotsPkFromSig`
at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
private theorem chain_adrs_irrel (pk : prims128s.PkSeed)
    (a1 a2 : Adrs) (x : prims128s.Y) (i s1 s2 : Nat)
    (hs : s1 = s2)
    (h1 : a1.layer = a2.layer) (h2 : a1.tree = a2.tree) (h3 : a1.type = a2.type)
    (h4 : a1.word1 = a2.word1) (h5 : a1.word2 = a2.word2) :
    SLHDSA.chain prims128s pk a1 x i s1 =
    SLHDSA.chain prims128s pk a2 x i s2 := by
  subst hs
  induction s1 generalizing x i with
  | zero => rfl
  | succ s ih =>
    rw [chain_step_front, chain_step_front]
    have ha_eq : a1.setHashAddress i = a2.setHashAddress i := by
      cases a1; cases a2; simp only [Adrs.setHashAddress] at h1 h2 h3 h4 h5 ⊢
      congr
    rw [ha_eq]
    exact ih _ _

theorem wots_pk_from_sig_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.wots.WotsSig)
    (m : Array Std.U8 16#usize)
    (adrs : slh_dsa.address.WotsHash) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 0)
    (hvtype : vAdrs.type = 0)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hha : adrs.hash_adrs.val.val = vAdrs.word3) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.wots.WotsParams.wots_pk_from_sig.default ht sig m adrs = ok out ∧
      arrayToBytes out =
        SLHDSA.wotsPkFromSig prims128s (toVcvioWots sig) (arrayToBytes m)
          (arrayToBytes pk_seed) vAdrs := by
  unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default
    Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.range_into_iter
    Aeneas.Std.Mono.ha_default
  rw [bind_ok]
  rcases base_2b_1_refines_vcvio m.to_slice
    (by simp [Array.to_slice, m.property]) with ⟨msg, hmsg_eq, hmsg_map⟩
  rw [hmsg_eq, bind_ok]
  have h32 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 32#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h3 : slh_dsa.wots.CK_LEN = 3#usize := by unfold slh_dsa.wots.CK_LEN; rfl
  have h35 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 35#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  rw [h32, h3, h35, bind_ok]
  have hmsg_digits : msg.val.map (fun u => u.val) =
      wotsMsgDigitsCore prims128s.core (arrayToBytes m) := by
    rw [hmsg_map]
    unfold wotsMsgDigitsCore
    have hm_bytes : (prims128s.core.yToBytes (arrayToBytes m)).toList =
        m.val.map u8ToByte := by
      rfl
    rw [hm_bytes]
    simp [Array.to_slice, p128s, FipsParameterSet.params, Params.len1]
  have hmsg_lt : ∀ i (hi : i < 32), (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val < 16 := by
    intro i hi
    have hmem : (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val ∈
        wotsMsgDigitsCore prims128s.core (arrayToBytes m) := by
      rw [← hmsg_digits]; exact List.mem_map_of_mem (List.getElem_mem _)
    simpa [p128s, FipsParameterSet.params, Params.w] using
      wotsMsgDigitsCore_mem_lt prims128s.core (arrayToBytes m) _ hmem
  obtain ⟨csum, hcsum_eq, hcsum_val⟩ :=
    wots_loop0_spec msg hmsg_lt 32 0#usize 0#u16 (by simp) (by simp)
  rw [hcsum_eq, bind_ok]
  have hcsum_vcvio : csum.val =
      WotsChecksum.wotsChecksumValue 16 (wotsMsgDigitsCore prims128s.core (arrayToBytes m)) := by
    rw [hcsum_val, show (0#u16 : U16).val = 0 from rfl, Nat.zero_add,
      show (0#usize : Usize).val = 0 from rfl, List.drop_zero, ← wots_checksum_eq_vcvio,
      ← hmsg_digits, List.map_map]
    rfl
  have hcsum_le : csum.val ≤ 480 := by
    rw [hcsum_vcvio]
    have h := WotsChecksum.wotsChecksumValue_le
      (wotsMsgDigitsCore_length prims128s.core (arrayToBytes m))
      (wotsMsgDigitsCore_mem_lt prims128s.core (arrayToBytes m))
    simpa [p128s, FipsParameterSet.params, Params.w, Params.len1] using h
  obtain ⟨csum1, hcsum1_eq, hcsum1_val⟩ :=
    of_wp (e := csum <<< 4#i32) (P := fun u : U16 => u.val = csum.val <<< 4) (by
      step as ⟨u, hu⟩
      rw [hu]
      have hlt65536 : csum.val <<< 4 < 65536 := by rw [Nat.shiftLeft_eq]; omega
      simp [U16.size, U16.numBits, Nat.mod_eq_of_lt hlt65536])
  rw [hcsum1_eq, bind_ok]
  simp only [lift, bind_ok]
  set csum_bytes := core.num.U16.to_be_bytes csum1
  obtain ⟨csum_chunks, hcc_eq, hcc_map⟩ :=
    base_2b_2_refines_vcvio (Array.to_slice csum_bytes)
      (by simp [Array.to_slice, csum_bytes.property])
  rw [hcc_eq, bind_ok]
  have hcc_vcvio : csum_chunks.val.map (fun u => u.val) =
      WotsEncoding.checksumDigits p128s
        (wotsMsgDigitsCore prims128s.core (arrayToBytes m)) := by
    rw [hcc_map]
    unfold WotsEncoding.checksumDigits WotsEncoding.checksumBytes
      WotsEncoding.shiftedChecksumValue WotsEncoding.checksumShift
      WotsEncoding.checksumByteLength WotsEncoding.checksumBitLength
    have hbytes : (Array.to_slice csum_bytes).val.map u8ToByte =
        SLHDSA.toByte csum1.val 2 := by
      simpa [Array.to_slice] using u16_to_be_bytes_eq_toByte csum1
    rw [hbytes, hcsum1_val, hcsum_vcvio]
    rfl
  have hstart0 : (Aeneas.Std.Mono.MonoDefault.default : Result (Array Std.U32 35#usize)) =
      ok (Array.repeat 35#usize 0#u32) := by
    simp [Aeneas.Std.Mono.MonoDefault.default, bind_ok]
  rw [hstart0, bind_ok]
  set start0 : Array Std.U32 35#usize := Array.repeat 35#usize 0#u32
  obtain ⟨start1, hstart1_eq, hstart1_spec⟩ :=
    wots_loop1_spec msg 32 0#usize start0 (by simp) (fun i hi => by simp at hi)
  rw [hstart1_eq, bind_ok]
  obtain ⟨start2, hstart2_eq, hstart2_keep, hstart2_hi⟩ :=
    wots_loop2_spec csum_chunks 3 0#usize start1 (by simp) (fun i hi => by simp at hi)
  rw [hstart2_eq, bind_ok]
  have hstart2_vcvio : ∀ i (hi : i < 35),
      (start2.val[i]'(by rw [start2.property]; simp; exact hi)).val =
        chainStepsCore prims128s.core (arrayToBytes m) i := by
    intro i hi
    unfold chainStepsCore chainLengthsCore WotsEncoding.fullDigits
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt32 : i < 32
    · rw [hstart2_keep i hlt32, hstart1_spec i hlt32]
      have hlen1 : (wotsMsgDigitsCore prims128s.core (arrayToBytes m)).length = 32 := by
        simpa [p128s, FipsParameterSet.params, Params.len1] using
          wotsMsgDigitsCore_length prims128s.core (arrayToBytes m)
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      have := congrArg (fun l => l[i]?) hmsg_digits
      simp [msg.property, hlt32, hlen1] at this
      exact this
    · have hi' : i - 32 < 3 := by omega
      have heq : 32 + (i - 32) = i := by omega
      have h32_i := hstart2_hi (i - 32) hi'
      simp only [heq] at h32_i
      rw [h32_i]
      have hlen1 : (wotsMsgDigitsCore prims128s.core (arrayToBytes m)).length = 32 := by
        simpa [p128s, FipsParameterSet.params, Params.len1] using
          wotsMsgDigitsCore_length prims128s.core (arrayToBytes m)
      have hlen2 : (WotsEncoding.checksumDigits p128s
          (wotsMsgDigitsCore prims128s.core (arrayToBytes m))).length = 3 := by
        simp [WotsEncoding.checksumDigits, base2b_length, p128s, FipsParameterSet.params]
        rfl
      rw [List.getElem?_append_right (by omega), hlen1, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      have := congrArg (fun l => l[i - 32]?) hcc_vcvio
      simp [csum_chunks.property, hi', hlen2] at this
      exact this
  have hstart2_lt : ∀ i (hi : i < 35),
      (start2.val[i]'(by rw [start2.property]; simp; exact hi)).val < 16 := by
    intro i hi
    rw [hstart2_vcvio i hi]
    simpa [p128s, FipsParameterSet.params, Params.w] using
      chainStepsCore_lt prims128s.core (arrayToBytes m) i
  obtain ⟨steps, hsteps_eq, hsteps_spec⟩ :=
    wots_loop3_spec start2 hstart2_lt 35 0#usize start0 (by simp) (fun i hi => by simp at hi)
  rw [hsteps_eq, bind_ok]
  rw [ha_clone_wots_sig, bind_ok]
  unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
  rw [bind_ok_pair]
  obtain ⟨s5, hs5_eq, hs5_len, hs5_spec⟩ :=
    f_chains_refines_vcvio pk_seed ht hinv adrs vAdrs ()
      sig.to_slice start2.to_slice steps.to_slice
      (by simp [Array.to_slice, sig.property, start2.property])
      (by simp [Array.to_slice, sig.property, steps.property])
      (by simp [Array.to_slice, sig.property])
      (fun j hj => by
        have hj35 : j < 35 := by simp [Array.to_slice, sig.property] at hj; exact hj
        have hs := hstart2_lt j hj35
        have hp := hsteps_spec j hj35
        simp only [Array.to_slice, Slice.from_val]
        omega)
      hlayer htree_hi htree_lo (by simpa [hvtype] using htype) hkp hha
  rw [hs5_eq, bind_ok]
  have hs5_len35 : s5.val.length = 35 := by
    rw [hs5_len]; simp [Array.to_slice, sig.property]
  set tmp1 : Array (Array Std.U8 16#usize) 35#usize := Array.from s5.val (by simp [hs5_len35])
  have hwp : slh_dsa.address.WotsHash.pk_adrs adrs =
      ok { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
           tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨1#u32⟩,
           key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } := by
    unfold slh_dsa.address.WotsHash.pk_adrs Aeneas.Std.Mono.into
      slh_dsa.address.WotsPk.Insts.Slh_dsaAddressAddress.TYPE_CONST
    simp [Aeneas.Std.Mono.MonoFrom.fromVal, bind_ok]
  rw [hwp, bind_ok]
  have hback : sig.from_slice s5 = tmp1 := by
    unfold Array.from_slice
    simp [tmp1, hs5_len35]
  rw [hback]
  have hadrs_wp : ∀ s, zerocopy.IntoBytes.as_bytes_2.default
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨1#u32⟩,
        key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } = ok s →
      listU8ToByteArray s.val = shakeAddress (wotsPkAdrs vAdrs) := by
    apply adrs_wots_pk_refines_vcvio
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress] using hlayer
    · exact htree_hi
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress] using htree_lo
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, AddrType.toCode]
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress] using hkp
    · rfl
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  obtain ⟨out, hout_eq, hout_spec⟩ :=
    t_1_refines_vcvio pk_seed ht hinv _ tmp1 (wotsPkAdrs vAdrs) hadrs_wp
  refine ⟨out, hout_eq, ?_⟩
  refine hout_spec.trans ?_
  have hspec := wotsPkFromSig_eq_tl prims128s (toVcvioWots sig) (arrayToBytes m) (arrayToBytes pk_seed) vAdrs
  have htops := wotsPkFromSigTops_eq_ofFn prims128s (toVcvioWots sig) (arrayToBytes m) (arrayToBytes pk_seed) vAdrs
  rw [hspec, htops]
  change shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs) (tmp1.val.map arrayToBytes) =
    shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs) _
  apply congrArg (shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs))
  apply List.ext_getElem
  · exact Eq.trans (by rw [List.length_map, tmp1.property]; rfl) Vector.length_toList.symm
  · intro j hj1 hj2
    have hj35 : j < 35 := by simp [tmp1.property] at hj1; exact hj1
    rw [List.getElem_map]
    refine Eq.trans ?_ (Eq.trans (Vector.getElem_toList ..) (Vector.getElem_ofFn ..)).symm
    dsimp only
    have hsp := hs5_spec j (by simp [Array.to_slice, sig.property]; exact hj35)
    have ht_j : tmp1.val[j]'(by rw [tmp1.property]; simp; exact hj35) = s5.val[j]'(by omega) := by
      simp [tmp1]
    rw [ht_j, hsp]
    have hst_j := hstart2_vcvio j hj35
    have hstep_j := hsteps_spec j hj35
    have hsig_j : (toVcvioWots sig)[j]'(by exact hj35) =
        arrayToBytes (sig.val[j]'(by rw [sig.property]; simp; exact hj35)) :=
      Vector.getElem_ofFn ..
    simp only [Array.to_slice, Slice.from_val]
    rw [hst_j, hstep_j, hst_j, ← hsig_j]
    exact chain_adrs_irrel (arrayToBytes pk_seed) _ _ _ _ _ _
      (by simp [p128s, FipsParameterSet.params, Params.w])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress,
        AddrType.toCode, hvtype])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress,
        Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])

end SlhDsaExtracted.ForsWotsSpec
