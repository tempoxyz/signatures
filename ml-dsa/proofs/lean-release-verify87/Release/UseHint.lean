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
    let t := U32.wrapping_shr ((core.num.U32.wrapping_mul a 1025#u32).wrapping_add
      (U32.wrapping_shl 1#u32 (IScalar.hcast .U32 21#i32))) (IScalar.hcast .U32 22#i32)
    t.val = (x.val + 261887) / 523776 := by
  intro a t
  have ea : a.val = (x.val + 127) / 128 := by
    change ((x.bv + 127#32) >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    change ((x.val + 127) % 2^32) / 128 = _
    omega
  rw [← high_quotient x.val hx, ← ea]
  change (((a.bv * 1025#32) + 2097152#32) >>> 22).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_mul]
  change (((a.val * 1025) % 2^32 + 2097152) % 2^32) / 4194304 = _
  omega

private theorem mask16 (t : U32) :
    (t &&& 15#u32 : U32).val = t.val % 16 := by
  have e : (t &&& 15#u32 : U32).val = t.val &&& (15#u32).val := BitVec.toNat_and _ _
  rw [e,show (15#u32).val = 2^4 - 1 by rfl,Nat.and_two_pow_sub_one_eq_mod]

private theorem high_mask (t : U32) (ht : t.val ≤ 16) :
    (t &&& 15#u32 : U32).val = if t.val = 16 then 0 else t.val := by
  rw [mask16]
  split <;> omega

private theorem low_mask (x hi : U32) (hx : x.val < 8380417) (hh : hi.val ≤ 15) :
    let d := core.num.U32.wrapping_sub x (core.num.U32.wrapping_mul hi 523776#u32)
    let m : U32 := ⟨(I32.wrapping_shr ⟨d.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩
    (core.num.U32.wrapping_add d (m &&& 8380417#u32)).val =
      (x.val + 8380417 - hi.val * 523776) % 8380417 := by
  intro d m
  have ed : d.val = (2^32 - hi.val * 523776 + x.val) % 2^32 := by
    unfold d
    rw [sub_val, mul_val, show (523776#u32).val = 523776 by rfl,
      Nat.mod_eq_of_lt (show hi.val * 523776 < 2^32 by omega)]
  have em : m = if 2^31 ≤ d.val then 4294967295#u32 else 0#u32 := mask d
  rw [add_val, em]
  generalize d.val = v at ed ⊢
  by_cases e : x.val < hi.val * 523776
  · rw [Nat.mod_eq_of_lt (by omega)] at ed
    rw [ite_eq_left (by omega), show (4294967295#u32 &&& 8380417#u32 : U32).val = 8380417 by decide,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ed
    rw [ite_eq_right (by omega), show (0#u32 &&& 8380417#u32 : U32).val = 0 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_zero, ed]; omega

/-- The negative step is represented by 2^32 - 1. The final mask
removes the wrap since 16 divides 2^32. -/
private theorem move (hi lo : U32) (h : Bool) (hh : hi.val ≤ 15) (hl : lo.val < 8380417) :
    let up := core.convert.num.FromU32Bool.from (decide (core.num.U32.wrapping_sub lo 1#u32 < 261888#u32))
    let delta := core.num.U32.wrapping_sub (U32.wrapping_shl up (IScalar.hcast .U32 1#i32)) 1#u32
    let moved := core.num.U32.wrapping_add hi (core.num.U32.wrapping_mul
      (core.convert.num.FromU32Bool.from h) delta)
    (moved &&& 15#u32 : U32).val =
      if h then (hi.val + (if 0 < lo.val ∧ lo.val ≤ 261888 then 1 else 15)) % 16 else hi.val := by
  intro up delta moved
  have e : (core.num.U32.wrapping_sub lo 1#u32 < 261888#u32) ↔ 0 < lo.val ∧ lo.val ≤ 261888 := by
    change (core.num.U32.wrapping_sub lo 1#u32).val < 261888 ↔ _
    rw [sub_val, show (1#u32).val = 1 by rfl]
    omega
  rw [mask16]
  unfold moved delta up
  have be : decide (core.num.U32.wrapping_sub lo 1#u32 < 261888#u32) =
      decide (0 < lo.val ∧ lo.val ≤ 261888) := decide_eq_decide.mpr e
  rw [be, add_val]
  cases h <;> by_cases good : 0 < lo.val ∧ lo.val ≤ 261888 <;>
    simp only [good, decide_false, Bool.false_eq_true, ↓reduceIte]
  · change (hi.val + 0) % 2^32 % 16 = hi.val; omega
  · change (hi.val + 0) % 2^32 % 16 = hi.val; omega
  · change (hi.val + 1) % 2^32 % 16 = (hi.val + 1) % 16; omega
  · change (hi.val + 4294967295) % 2^32 % 16 = (hi.val + 15) % 16; omega

/-- A successful iteration writes the Algorithm 40 coefficient. -/
theorem hint_step (h : Array Bool 256#usize) (r w : Polynomial) (i : Usize)
    (hi : i.val < 256) (hx : (r.val[i.val]'(by simp; omega)).val < 8380417) :
    ∃ (k : Usize) (v : U32), use_hint_encode_w1_inline_loop.body h false 261888#u32 16#u32
        ⟨i,256#usize⟩ r w = ok (.cont (⟨k,256#usize⟩, r, w.set i v)) ∧
      k.val = i.val + 1 ∧ v.val = Spec.Rounding.useHint (h.val[i.val]'(by simp; omega))
        (r.val[i.val]'(by simp; omega)).val params16.gamma2 ∧ v.val < 16 := by
  obtain ⟨k, hk, ek⟩ := Wire.range_next_lt i 256#usize hi
  let x : U32 := r.val[i.val]'(by simp; omega)
  let b := h.val[i.val]'(by simp; omega)
  change x.val < 8380417 at hx
  let a := U32.wrapping_shr (x.wrapping_add 127#u32) (IScalar.hcast .U32 7#i32)
  let t := U32.wrapping_shr ((core.num.U32.wrapping_mul a 1025#u32).wrapping_add
    (U32.wrapping_shl 1#u32 (IScalar.hcast .U32 21#i32))) (IScalar.hcast .U32 22#i32)
  let top : U32 := t &&& 15#u32
  let raw := core.num.U32.wrapping_sub x (core.num.U32.wrapping_mul top 523776#u32)
  let low := core.num.U32.wrapping_add raw
    ((⟨(I32.wrapping_shr ⟨raw.bv⟩ (IScalar.hcast .U32 31#i32)).bv⟩ : U32) &&& 8380417#u32)
  have ht : t.val = (x.val + 261887) / 523776 := quotient x hx
  have et : top.val = if t.val = 16 then 0 else t.val := high_mask t (by omega)
  have ht' : top.val ≤ 15 := by rw [et]; split <;> omega
  have el : low.val = (x.val + 8380417 - top.val * 523776) % 8380417 := low_mask x top hx ht'
  have hl : low.val < 8380417 := by rw [el]; exact Nat.mod_lt _ (by decide)
  have hm := move top low b ht' hl
  dsimp only at hm
  have hs := useHint16 x.val hx b
  dsimp only at hs
  rw [← ht, ← et, ← el] at hs
  rw [← hs] at hm
  refine ⟨k, _, ?_, ek, hm, ?_⟩
  · rw [use_hint_encode_w1_inline_loop.body, hk, Sponge.bind_pair]
    simp only [ha_index_ok r i hi, ha_index_ok h i hi, lift, bind_ok, ↓reduceIte,
      core.num.U32.cast_signed, core.num.I32.cast_unsigned, ElemBaseField.new,
      array_index_mut_ok w i hi, Bool.false_eq_true, two_gamma2,
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q]
    rfl
  · rw [hm, hs]
    split
    · exact Nat.mod_lt _ (by decide)
    · omega

/-- All coefficients of a canonical row go through the scalar hint loop.
The last operation is the extracted four-bit packer. -/
theorem use_hint_refines (h : Array Bool 256#usize) (r : Polynomial) (dst : Slice U8)
    (hc : canonicalPoly r) :
    ∃ w : Polynomial, use_hint_encode_w1_polynomial h r dst = ml_dsa.encode.encode_w1_4bit_inline w dst ∧
      ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val =
        Spec.Rounding.useHint (h.val[j]'(by simp; omega)) (r.val[j]'(by simp; omega)).val
          params16.gamma2 ∧ (w.val[j]'(by simp; omega)).val < 16 := by
  let inv (n : Nat) (w : Polynomial) := ∀ j (hj : j < 256), j < n →
    (w.val[j]'(by simp; omega)).val =
      Spec.Rounding.useHint (h.val[j]'(by simp; omega)) (r.val[j]'(by simp; omega)).val
        params16.gamma2 ∧ (w.val[j]'(by simp; omega)).val < 16
  have go (n : Nat) (i : Usize) (w : Polynomial) (hn : i.val + n = 256) (hw : inv i.val w) :
      ∃ out, use_hint_encode_w1_inline_loop ⟨i,256#usize⟩ h r false 261888#u32 w 16#u32 =
        ok out ∧ inv 256 out := by
    induction n generalizing i w with
    | zero =>
      have ei : i.val = 256 := by omega
      refine ⟨w, ?_, ei ▸ hw⟩
      unfold use_hint_encode_w1_inline_loop
      have done : use_hint_encode_w1_inline_loop.body h false 261888#u32 16#u32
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
  have hm : (U32.wrapping_sub 8380417#u32 1#u32 / 523776#u32 : Result U32) = ok 16#u32 := by rfl
  have hg : U32.wrapping_shr 523776#u32 (IScalar.hcast .U32 1#i32) = 261888#u32 := rfl
  simp only [use_hint_encode_w1_polynomial, ml_dsa.ntt.kernel.has_avx2,
    ml_dsa.ntt.kernel.has_avx512, bind_ok, Bool.false_eq_true, ↓reduceIte,
    use_hint_encode_w1_inline, two_gamma2,
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q, use_hint_encode_w1_inline.TWO_GAMMA2_44,
    lift, ElemBaseField.new, hm, hg, Mono.range_into_iter, show (523776#u32 : U32) ≠ 190464#u32 by decide,
    decide_false, ho]

end MlRelease
