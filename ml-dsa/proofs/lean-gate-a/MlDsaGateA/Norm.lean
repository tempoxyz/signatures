import MlDsaGateA.Arithmetic

/-! The public norm check accumulates the sign bit of two wrapping differences.
A set bit means the coefficient is outside the open centered interval. -/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.algebra module_lattice.algebra

def center (x : Elem) : Int :=
  if x.val ≤ 4190208 then x.val else (x.val : Int) - 8380417

def zView (zs : List Polynomial) :=
  (zs.map (fun p => (p.val.map center).toArray)).toArray

def within (bound : Std.U32) (x : Elem) : Bool :=
  decide (- (bound.val : Int) < center x ∧ center x < (bound.val : Int))

def goodPoly (bound : Std.U32) (p : Polynomial) : Bool := p.val.all (within bound)

def canonicalPoly (p : Polynomial) : Prop := ∀ x ∈ p.val, x.val < 8380417

theorem sub_bit (x y : Std.U32) (hx : x.val < 2^31) (hy : y.val < 2^31) :
    (core.num.U32.wrapping_sub x y).val.testBit 31 = decide (x.val < y.val) := by
  have he : (core.num.U32.wrapping_sub x y).val = (2^32 - y.val + x.val) % 2^32 := by
    change (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  rw [he, Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by omega)

theorem sign_bit (x : Elem) (acc low high bound : Std.U32) (hx : x.val < 8380417)
    (hl : low.val + 1 = bound.val) (hh : high.val + bound.val = 8380418)
    (hb : bound.val ≤ 524288) :
    (acc ||| (core.num.U32.wrapping_sub low x &&& core.num.U32.wrapping_sub x high) : Std.U32).val.testBit 31 =
      (acc.val.testBit 31 || !within bound x) := by
  have hor (a b : Std.U32) : (a ||| b : Std.U32).val = a.val ||| b.val := BitVec.toNat_or a.bv b.bv
  have hand (a b : Std.U32) : (a &&& b : Std.U32).val = a.val &&& b.val := BitVec.toNat_and a.bv b.bv
  rw [hor, hand, Nat.testBit_or, Nat.testBit_and,
    sub_bit _ _ (by omega) (by omega), sub_bit _ _ (by omega) (by omega)]
  congr 1
  unfold within center
  split <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem poly_norm_loop (xs : List Elem) (s : Slice Elem) (i : Nat) (hs : s.val.drop i = xs)
    (hc : ∀ x ∈ xs, x.val < 8380417) (acc low high bound : Std.U32)
    (hl : low.val + 1 = bound.val) (hh : high.val + bound.val = 8380418)
    (hb : bound.val ≤ 524288) :
    ∃ r, norm_reaches_public_array_inline_loop ⟨s,i⟩ high low acc = ok r ∧
      r.val.testBit 31 = (acc.val.testBit 31 || !(xs.all (within bound))) := by
  induction xs generalizing i acc with
  | nil =>
    refine ⟨acc, ?_, by simp⟩
    unfold norm_reaches_public_array_inline_loop
    rw [loop]
    simp [norm_reaches_public_array_inline_loop.body,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_2, iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn, hx⟩ := iter_cons s i x xs hs
    let acc' := acc ||| (core.num.U32.wrapping_sub low x &&& core.num.U32.wrapping_sub x high)
    have step : norm_reaches_public_array_inline_loop.body high low ⟨s,i⟩ acc =
        ok (cont (⟨s,i+1⟩,acc')) := by
      simp [norm_reaches_public_array_inline_loop.body,
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_2, hn, lift, acc']
    obtain ⟨r, he, hv⟩ := ih (i+1) hx (fun y hy => hc y (List.mem_cons_of_mem _ hy)) acc'
    refine ⟨r, ?_, ?_⟩
    · unfold norm_reaches_public_array_inline_loop at he ⊢
      rw [loop]; dsimp only; rw [step, bind_ok]; exact he
    · rw [hv, show acc'.val.testBit 31 = _ from sign_bit x acc low high bound (hc x (by simp)) hl hh hb]
      simp [Bool.or_assoc]

private theorem u32_sub_ok (a b : Std.U32) (h : b.val ≤ a.val) :
    ∃ c : Std.U32, (a - b : Result Std.U32) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

theorem u32_shr_i32_ok (x : Std.U32) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 32) :
    ∃ y : Std.U32, (x >>> sh : Result Std.U32) = ok y ∧ y.val = x.val / 2 ^ sh.val.toNat := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarIScalarResult UScalar.shiftRight_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U32.numBits := by change sh.val.toNat < 32; omega
  simp only [h0, ↓reduceIte, UScalar.shiftRight, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl


theorem u32_add_ok (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : Std.U32, (a + b : Result Std.U32) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .U32 (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .U32 (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .U32 (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

theorem poly_norm (p : Polynomial) (b : Std.U32) (hb : 0 < b.val) (hu : b.val ≤ 524288)
    (hc : canonicalPoly p) : norm_reaches_public_array p b = ok (!goodPoly b p) := by
  have hq : ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q = 8380417#u32 := by
    unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q; rfl
  obtain ⟨q, hsub, hqv⟩ := u32_sub_ok 8380417#u32 b (by scalar_tac)
  obtain ⟨hi, hhi, hhiv⟩ := u32_add_ok q 1#u32 (by scalar_tac)
  obtain ⟨lo, hlo, hlov⟩ := u32_sub_ok b 1#u32 (by scalar_tac)
  obtain ⟨r, he, hv⟩ := poly_norm_loop p.val p.to_slice 0 (by simp [Array.to_slice])
    hc 0#u32 lo hi b (by scalar_tac) (by scalar_tac) hu
  obtain ⟨v, hshr, hval⟩ := u32_shr_i32_ok r 31#i32 (by decide) (by decide)
  change v.val = r.val / 2^31 at hval
  have ht : (v != 0#u32) = r.val.testBit 31 := by
    have hr : r.val < 2^32 := by scalar_tac
    rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    simp; omega
  have hz : (0#u32).val.testBit 31 = false := by decide
  rw [hz, Bool.false_or] at hv
  unfold norm_reaches_public_array norm_reaches_public_array_inline
  simp [ml_dsa.ntt.kernel.has_avx512, ml_dsa.ntt.kernel.has_avx2, hq, hsub, hhi, hlo,
    lift, core.slice.Slice.iter, core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1,
    he, hshr, ht, hv, goodPoly]

theorem bound_eq (p : Spec.Fips204.Params) (b : Std.U32) (hb : b.val = p.gamma1 - p.beta)
    (zs : List Polynomial) (hlen : zs.length = p.l) :
    Spec.Fips204.checkZBound p (zView zs) = zs.all (goodPoly b) := by
  unfold Spec.Fips204.checkZBound zView
  change _ = zs.all (fun p => p.val.all (fun x => within b x))
  simp [hlen, within, hb, List.all_map, Function.comp_def, Array.property]


theorem norm_loop (xs : List Polynomial) (s : Slice Polynomial) (i : Nat) (hs : s.val.drop i = xs)
    (hc : ∀ x ∈ xs, canonicalPoly x) (b : Std.U32) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches_public_loop ⟨s,i⟩ b = ok (!(xs.all (goodPoly b))) := by
  induction xs generalizing i with
  | nil =>
    unfold norm_reaches_public_loop
    rw [loop]
    simp [norm_reaches_public_loop.body,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next, iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn, hx⟩ := iter_cons s i x xs hs
    have hp := poly_norm x b hb hu (hc x (by simp))
    have step : norm_reaches_public_loop.body b ⟨s,i⟩ =
        ok (if goodPoly b x then cont ⟨s,i+1⟩ else done true) := by
      cases he : goodPoly b x <;>
        simp [norm_reaches_public_loop.body,
          core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next, hn,
          ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref, hp, he]
    specialize ih (i+1) hx (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    unfold norm_reaches_public_loop at ih ⊢
    rw [loop]; rw [step, bind_ok]
    cases he : goodPoly b x <;> simp [he, ih]

theorem norm44 (v : module_lattice.algebra.Vector) (b : Std.U32)
    (hc : ∀ x ∈ v.val, canonicalPoly x) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches_public v b = ok (!(v.val.all (goodPoly b))) := by
  unfold norm_reaches_public
  simp [Mono.ha_iter, core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.slice.Slice.iter]
  exact norm_loop v.val v.to_slice 0 (by simp [Array.to_slice]) hc b hb hu

theorem norm65 (v : module_lattice.algebra.Vector_2) (b : Std.U32)
    (hc : ∀ x ∈ v.val, canonicalPoly x) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches_public_1 v b = ok (!(v.val.all (goodPoly b))) := by
  unfold norm_reaches_public_1
  simp [Mono.ha_iter, core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.slice.Slice.iter]
  exact norm_loop v.val v.to_slice 0 (by simp [Array.to_slice]) hc b hb hu

theorem norm87 (v : module_lattice.algebra.Vector_4) (b : Std.U32)
    (hc : ∀ x ∈ v.val, canonicalPoly x) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches_public_2 v b = ok (!(v.val.all (goodPoly b))) := by
  unfold norm_reaches_public_2
  simp [Mono.ha_iter, core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.slice.Slice.iter]
  exact norm_loop v.val v.to_slice 0 (by simp [Array.to_slice]) hc b hb hu

end MlDsaGateA.DecodeStrict
