import Release.Rounding
import Release.Norm
import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open MlRelease.DecodeStrict ml_dsa.hint module_lattice.algebra
namespace MlRelease
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem mask (x : U32) :
    (⟨(I32.wrapping_shr ⟨x.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩ : U32) =
      if 2^31 ≤ x.val then 4294967295#u32 else 0#u32 := by
  have hb : x.bv.toNat < 2^32 := x.hBounds
  change (⟨x.bv.sshiftRight 31⟩ : U32) = if 2^31 ≤ x.bv.toNat then _ else _
  split
  · have he : x.bv.sshiftRight 31 = (-1 : BitVec 32) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
      change _ = (-1 : Int)
      split <;> omega
    rw [he]; rfl
  · have he : x.bv.sshiftRight 31 = (0 : BitVec 32) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
      change _ = (0 : Int)
      split <;> omega
    rw [he]; rfl

private theorem sub_val (x y : U32) :
    (core.num.U32.wrapping_sub x y).val = (2^32 - y.val + x.val) % 2^32 := by
  change (x.bv - y.bv).toNat = _
  rw [BitVec.toNat_sub]; rfl

private theorem mul_val (x y : U32) :
    (core.num.U32.wrapping_mul x y).val = (x.val * y.val) % 2^32 := by
  change (x.bv * y.bv).toNat = _
  rw [BitVec.toNat_mul]; rfl

private theorem add_val (x y : U32) :
    (core.num.U32.wrapping_add x y).val = (x.val + y.val) % 2^32 := by
  change (x.bv + y.bv).toNat = _
  rw [BitVec.toNat_add]; rfl

private theorem quotient (x : U32) (hx : x.val < 8380417) :
    let a := U32.wrapping_shr (x.wrapping_add 127#u32) (IScalar.hcast .U32 7#i32)
    let t := U32.wrapping_shr ((core.num.U32.wrapping_mul a 11275#u32).wrapping_add
      (U32.wrapping_shl 1#u32 (IScalar.hcast .U32 23#i32))) (IScalar.hcast .U32 24#i32)
    t.val = (x.val + 95231) / 190464 := by
  intro a t
  have ea : a.val = (x.val + 127) / 128 := by
    change ((x.bv + 127#32) >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    change ((x.val + 127) % 2^32) / 128 = _
    omega
  rw [← high_quotient x.val hx, ← ea]
  change (((a.bv * 11275#32) + 8388608#32) >>> 24).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_mul]
  change (((a.val * 11275) % 2^32 + 8388608) % 2^32) / 16777216 = _
  omega

private theorem high_mask (t : U32) (ht : t.val ≤ 44) :
    let d := core.num.U32.wrapping_sub 43#u32 t
    let m : U32 := ⟨(I32.wrapping_shr ⟨d.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩
    (t &&& ~~~m : U32).val = if t.val = 44 then 0 else t.val := by
  dsimp only
  rw [mask, sub_val, show (43#u32).val = 43 by rfl]
  by_cases e : t.val = 44
  · rw [ite_eq_left (by omega), ite_eq_left e]
    change (t.bv &&& 0#32).toNat = _
    simp
  · rw [ite_eq_right (by omega), ite_eq_right e]
    change (t.bv &&& BitVec.allOnes 32).toNat = t.bv.toNat
    simp

private theorem low_mask (x hi : U32) (hx : x.val < 8380417) (hh : hi.val ≤ 43) :
    let d := core.num.U32.wrapping_sub x (core.num.U32.wrapping_mul hi 190464#u32)
    let m : U32 := ⟨(I32.wrapping_shr ⟨d.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩
    (core.num.U32.wrapping_add d (m &&& 8380417#u32)).val =
      (x.val + 8380417 - hi.val * 190464) % 8380417 := by
  intro d m
  have ed : d.val = (2^32 - hi.val * 190464 + x.val) % 2^32 := by
    unfold d
    rw [sub_val, mul_val, show (190464#u32).val = 190464 by rfl,
      Nat.mod_eq_of_lt (show hi.val * 190464 < 2^32 by omega)]
  have em : m = if 2^31 ≤ d.val then 4294967295#u32 else 0#u32 := mask d
  rw [add_val, em]
  generalize d.val = v at ed ⊢
  by_cases e : x.val < hi.val * 190464
  · rw [Nat.mod_eq_of_lt (by omega)] at ed
    rw [ite_eq_left (by omega), show (4294967295#u32 &&& 8380417#u32 : U32).val = 8380417 by decide,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ed
    rw [ite_eq_right (by omega), show (0#u32 &&& 8380417#u32 : U32).val = 0 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_zero, ed]; omega

private theorem wrap44 (m : U32) (hm : m.val < 88) :
    (m.wrapping_sub (U32.wrapping_mul 44#u32
      (core.convert.num.FromU32Bool.from (decide (m ≥ 44#u32))))).val = m.val % 44 := by
  by_cases e : m ≥ 44#u32
  · simp only [e, decide_true]
    change m.val ≥ 44 at e
    change (core.num.U32.wrapping_sub m 44#u32).val = _
    rw [sub_val, show (44#u32).val = 44 by rfl, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod e, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [e, decide_false]
    change  ¬ m.val ≥ 44 at e
    change (core.num.U32.wrapping_sub m 0#u32).val = _
    rw [sub_val, show (0#u32).val = 0 by rfl, Nat.sub_zero, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem move (hi lo : U32) (h : Bool) (hh : hi.val ≤ 43) (hl : lo.val < 8380417) :
    let up := core.convert.num.FromU32Bool.from (decide (core.num.U32.wrapping_sub lo 1#u32 < 95232#u32))
    let moved := hi.wrapping_add (U32.wrapping_mul (core.convert.num.FromU32Bool.from h)
      (up.wrapping_add ((U32.wrapping_sub 1#u32 up).wrapping_mul 43#u32)))
    (moved.wrapping_sub (U32.wrapping_mul 44#u32
      (core.convert.num.FromU32Bool.from (decide (moved ≥ 44#u32))))).val =
      if h then (hi.val + (if 0 < lo.val ∧ lo.val ≤ 95232 then 1 else 43)) % 44 else hi.val := by
  intro up moved
  have e : (core.num.U32.wrapping_sub lo 1#u32 < 95232#u32) ↔ 0 < lo.val ∧ lo.val ≤ 95232 := by
    change (core.num.U32.wrapping_sub lo 1#u32).val < 95232 ↔ _
    rw [sub_val, show (1#u32).val = 1 by rfl]
    omega
  have em : moved.val = hi.val + (if h then if 0 < lo.val ∧ lo.val ≤ 95232 then 1 else 43 else 0) := by
    unfold moved up
    have be : decide (core.num.U32.wrapping_sub lo 1#u32 < 95232#u32) = decide (0 < lo.val ∧ lo.val ≤ 95232) := decide_eq_decide.mpr e
    rw [be]
    cases h <;> by_cases good : 0 < lo.val ∧ lo.val ≤ 95232 <;>
      simp only [good, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
      rw [U32.wrapping_add_val_eq, UScalar.size_def] <;>
      apply Nat.mod_eq_of_lt
    · change hi.val + 0 < 2^32; omega
    · change hi.val + 0 < 2^32; omega
    · change hi.val + 1 < 2^32; omega
    · change hi.val + 43 < 2^32; omega
  have hm : moved.val < 88 := by rw [em]; split_ifs <;> omega
  rw [wrap44 moved hm, em]
  cases h <;> simp [Nat.mod_eq_of_lt (show hi.val < 44 by omega)]

/-- A successful iteration writes the Algorithm 40 coefficient. -/
theorem hint_step (h : Array Bool 256#usize) (r w : Polynomial) (i : Usize)
    (hi : i.val < 256) (hx : (r.val[i.val]'(by simp; omega)).val < 8380417) :
    ∃ (k : Usize) (v : U32), use_hint_encode_w1_inline_loop.body h true 95232#u32 44#u32
        ⟨i,256#usize⟩ r w = ok (.cont (⟨k,256#usize⟩, r, w.set i v)) ∧
      k.val = i.val + 1 ∧ v.val = Spec.Rounding.useHint (h.val[i.val]'(by simp; omega))
        (r.val[i.val]'(by simp; omega)).val Spec.Fips204.mlDsa44.gamma2 ∧ v.val < 44 := by
  obtain ⟨k, hk, ek⟩ := Wire.range_next_lt i 256#usize hi
  let x : U32 := r.val[i.val]'(by simp; omega)
  let b := h.val[i.val]'(by simp; omega)
  change x.val < 8380417 at hx
  let a := U32.wrapping_shr (x.wrapping_add 127#u32) (IScalar.hcast .U32 7#i32)
  let t := U32.wrapping_shr ((core.num.U32.wrapping_mul a 11275#u32).wrapping_add
    (U32.wrapping_shl 1#u32 (IScalar.hcast .U32 23#i32))) (IScalar.hcast .U32 24#i32)
  let d := core.num.U32.wrapping_sub 43#u32 t
  let top : U32 := t &&& ~~~(⟨(I32.wrapping_shr ⟨d.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩ : U32)
  let raw := core.num.U32.wrapping_sub x (core.num.U32.wrapping_mul top 190464#u32)
  let low := core.num.U32.wrapping_add raw
    ((⟨(I32.wrapping_shr ⟨raw.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩ : U32) &&& 8380417#u32)
  have ht : t.val = (x.val + 95231) / 190464 := quotient x hx
  have et : top.val = if t.val = 44 then 0 else t.val := high_mask t (by omega)
  have ht' : top.val ≤ 43 := by rw [et]; split <;> omega
  have el : low.val = (x.val + 8380417 - top.val * 190464) % 8380417 := low_mask x top hx ht'
  have hl : low.val < 8380417 := by rw [el]; exact Nat.mod_lt _ (by decide)
  have hm := move top low b ht' hl
  dsimp only at hm
  have hs := useHint44 x.val hx b
  dsimp only at hs
  rw [← ht, ← et, ← el] at hs
  rw [← hs] at hm
  refine ⟨k, _, ?_, ek, hm, ?_⟩
  · rw [use_hint_encode_w1_inline_loop.body, hk, Sponge.bind_pair]
    simp only [ha_index_ok r i hi, ha_index_ok h i hi, lift, bind_ok, ↓reduceIte,
      core.num.U32.cast_signed, core.num.I32.cast_unsigned, ElemBaseField.new,
      array_index_mut_ok w i hi, typenum.uint.UInt_52.Insts.TypenumMarker_traitsUnsigned.U32,
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q]
    rfl
  · rw [hm, hs]
    split
    · exact Nat.mod_lt _ (by decide)
    · omega

/-- All coefficients of a canonical row go through the scalar hint loop.
The last operation is the extracted six-bit packer. -/
theorem use_hint_refines (h : Array Bool 256#usize) (r : Polynomial) (dst : Slice U8)
    (hc : canonicalPoly r) :
    ∃ w : Polynomial, use_hint_encode_w1_polynomial h r dst = ml_dsa.encode.encode_w1_6bit_inline w dst ∧
      ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val =
        Spec.Rounding.useHint (h.val[j]'(by simp; omega)) (r.val[j]'(by simp; omega)).val
          Spec.Fips204.mlDsa44.gamma2 ∧ (w.val[j]'(by simp; omega)).val < 44 := by
  let inv (n : Nat) (w : Polynomial) := ∀ j (hj : j < 256), j < n →
    (w.val[j]'(by simp; omega)).val =
      Spec.Rounding.useHint (h.val[j]'(by simp; omega)) (r.val[j]'(by simp; omega)).val
        Spec.Fips204.mlDsa44.gamma2 ∧ (w.val[j]'(by simp; omega)).val < 44
  have go (n : Nat) (i : Usize) (w : Polynomial) (hn : i.val + n = 256) (hw : inv i.val w) :
      ∃ out, use_hint_encode_w1_inline_loop ⟨i,256#usize⟩ h r true 95232#u32 w 44#u32 =
        ok out ∧ inv 256 out := by
    induction n generalizing i w with
    | zero =>
      have ei : i.val = 256 := by omega
      refine ⟨w, ?_, ei ▸ hw⟩
      unfold use_hint_encode_w1_inline_loop
      have done : use_hint_encode_w1_inline_loop.body h true 95232#u32 44#u32
          ⟨i,256#usize⟩ r w = ok (.done w) := by
        rw [use_hint_encode_w1_inline_loop.body, Wire.range_next_ge i 256#usize (by simp [ei]), bind_ok]; rfl
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ n ih =>
      obtain ⟨k,v,step,ek,ev⟩ := hint_step h r w i (by omega) (hc _ (List.getElem_mem _))
      have hv : inv k.val (w.set i v) := by
        intro j hj hj'
        simp only [Std.Array.set_val_eq]
        by_cases he : i.val = j
        · subst j; rw [List.getElem_set_self]; exact ev
        · rw [List.getElem_set_ne he]; exact hw j hj (by omega)
      obtain ⟨out, ho, hs⟩ := ih k _ (by omega) hv
      refine ⟨out, ?_, hs⟩
      unfold use_hint_encode_w1_inline_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [step, bind_ok]; exact ho
  obtain ⟨out, ho, hs⟩ := go 256 0#usize (Array.repeat 256#usize 0#u32) rfl (by simp [inv])
  refine ⟨out, ?_, fun j hj => hs j hj hj⟩
  have hm : (U32.wrapping_sub 8380417#u32 1#u32 / 190464#u32 : Result U32) = ok 44#u32 := by rfl
  have hg : U32.wrapping_shr 190464#u32 (IScalar.hcast .U32 1#i32) = 95232#u32 := rfl
  simp only [use_hint_encode_w1_polynomial, ml_dsa.ntt.kernel.has_avx2,
    ml_dsa.ntt.kernel.has_avx512, bind_ok, Bool.false_eq_true, ↓reduceIte,
    use_hint_encode_w1_inline, typenum.uint.UInt_52.Insts.TypenumMarker_traitsUnsigned.U32,
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q, use_hint_encode_w1_inline.TWO_GAMMA2_44,
    lift, ElemBaseField.new, hm, hg, Mono.range_into_iter, decide_true, ho]

end MlRelease
