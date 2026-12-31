import MlDsaExtractGateB.Funs
import Spec.Fips204

/-!
Coefficient refinements for the live Charon/Aeneas extraction. The left-hand sides
use the generated functions, not a second implementation. See TRUSTED.md for the
distinction between scalar reference routines and production paths.
-/

namespace MlDsaGateB.RefinesFips

open Aeneas Aeneas.Std Result ml_dsa_extract_gate_b
open ml_dsa.algebra ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField
open module_lattice.algebra module_lattice.algebra.Elem.Insts
open Spec.Fips204

/-- Represent a natural number in an Aeneas unsigned 32-bit lane. -/
def word (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩

private theorem val_word (n : Nat) (h : n < 4294967296) : (word n).val = n :=
  Nat.mod_eq_of_lt h

private theorem word_eq {x : U32} {n : Nat} (h : x.val = n) : x = word n := by
  apply UScalar.val_eq_imp
  exact h.trans (val_word n (h ▸ x.bv.isLt)).symm

private theorem of_wp {α : Type} {e : Result α} {P : α → Prop}
    (h : WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((WP.spec_vis ev k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem add_ok (a b : U32) (h : a.val + b.val < 4294967296) :
    a + b = ok (word (a.val + b.val)) := by
  obtain ⟨c, hc, hv⟩ := of_wp (U32.add_spec (x := a) (y := b) (by scalar_tac))
  exact hc.trans (congrArg ok (word_eq hv))

private theorem sub_ok (a b : U32) (h : b.val ≤ a.val) :
    a - b = ok (word (a.val - b.val)) := by
  obtain ⟨c, hc, hv, _⟩ := of_wp (UScalar.sub_spec (x := a) (y := b) h)
  exact hc.trans (congrArg ok (word_eq hv))

private theorem reduce_ok (x : U32) (hx : x.val < 2 * 8380417) :
    small_reduce x = ok (word (x.val % 8380417)) := by
  unfold small_reduce Q Mono.u32_ct_lt Mono.u32_ct_select
  simp only [bind_ok, decide_eq_true_eq, show (8380417#u32).val = 8380417 from rfl]
  split
  · rw [sub_ok x 0#u32 (by change 0 ≤ _; omega)]
    rw [show (0#u32).val = 0 from rfl, Nat.sub_zero, Nat.mod_eq_of_lt (by assumption)]
  · rw [sub_ok x 8380417#u32 (by change 8380417 ≤ _; omega)]
    rw [show (8380417#u32).val = 8380417 from rfl, show x.val % 8380417 = x.val - 8380417 by omega]

private theorem mono_add (x y : U32) (h : x.val + y.val < 4294967296) :
    Mono.u32_add x y = ok (word (x.val + y.val)) := add_ok x y h

private theorem mono_sub (x y : U32) (h : y.val ≤ x.val) :
    Mono.u32_sub x y = ok (word (x.val - y.val)) := sub_ok x y h

-- Keep monomorphized addition and subtraction at the same types as the generated binds.
private theorem sub_exec (x y a b c : U32) (ha : Mono.u32_add x Q = ok a) (hb : Mono.u32_sub a y = ok b)
    (hc : small_reduce b = ok c) : CoreOpsArithSubElemBaseField.sub x y = ok c := by
  unfold CoreOpsArithSubElemBaseField.sub
  simp only [ha, hb, hc, bind_ok]

private theorem sub_val (x y : U32) (hx : x.val < 8380417) (hy : y.val < 8380417) :
    ∃ v : U32, CoreOpsArithSubElemBaseField.sub x y = ok v ∧
      v.val = (x.val + 8380417 - y.val) % 8380417 := by
  have hQ : Q.val = 8380417 := by unfold Q; rfl
  have h : x.val + Q.val < 4294967296 := by omega
  have ha := mono_add x Q h
  have hv := val_word (x.val + Q.val) h
  have hs := mono_sub (word (x.val + Q.val)) y (by rw [hv]; omega)
  have hu := val_word ((word (x.val + Q.val)).val - y.val) (by rw [hv]; omega)
  have hr := reduce_ok (word ((word (x.val + Q.val)).val - y.val)) (by rw [hu,hv]; omega)
  refine ⟨_, sub_exec _ _ _ _ _ ha hs hr, ?_⟩
  rw [val_word _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8380417)) (by decide)), hu, hv, hQ]

theorem field_sub (x y : U32) (hx : x.val < Spec.Ntt.q) (hy : y.val < Spec.Ntt.q) :
    CoreOpsArithSubElemBaseField.sub x y = ok (word ((x.val + Spec.Ntt.q - y.val) % Spec.Ntt.q)) := by
  obtain ⟨v, hv, h⟩ := sub_val x y hx hy
  exact hv.trans (congrArg ok (word_eq h))

/-- Absolute value of the centered representative of a canonical coefficient. -/
theorem infinity_norm (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_infinity_norm x = ok (word (centeredModQ x.val).natAbs) := by
  unfold Spec.Ntt.q at hx
  unfold ml_dsa_elem_infinity_norm ml_dsa.proof_harness.elem_infinity_norm
    ElemBaseField.new Ml_dsaAlgebraAlgebraExt.infinity_norm Q
    U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt Mono.u32_ct_lt Mono.choice_not Mono.u32_ct_select
  simp only [lift, massert, bind_ok, show IScalar.hcast .U32 1#i32 = 1#u32 from rfl,
    show decide (1#u32 < 32#u32) = true from rfl, ↓reduceIte,
    show Std.U32.wrapping_shr 8380417#u32 1#u32 = 4190208#u32 from rfl,
    show (4190208#u32).val = 4190208 from rfl, sub_ok 8380417#u32 x (by change x.val ≤ 8380417; omega),
    show (8380417#u32).val = 8380417 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  unfold centeredModQ Spec.Ntt.q
  split <;> split <;> first | exact congrArg ok (word_eq (by omega)) | (congr 2; omega)

/-- The power-of-two specialization uses a shift and a mask. -/
theorem div8192 (x : U32) :
    div_rem_2 x = ok (word (x.val / 8192), word (x.val % 8192)) := by
  unfold div_rem_2 typenum.uint.UInt_37.Insts.TypenumMarker_traitsUnsigned.U32
  have ht : core.num.U32.trailing_zeros 8192#u32 = ok 13#u32 := by
    set_option maxRecDepth 10000 in rfl
  have hs : (x >>> 13#u32 : Result U32) = ok (word (x.val / 8192)) := by
    change ok (⟨x.bv >>> 13⟩ : U32) = _
    apply congrArg ok
    apply word_eq
    change (x.bv >>> 13).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hm : x &&& 8191#u32 = word (x.val % 8192) := by
    apply word_eq
    exact Nat.and_two_pow_sub_one_eq_mod x.val 13
  simp only [show core.num.U32.is_power_of_two 8192#u32 = ok true from rfl,
    ht, hs, show (8192#u32 - 1#u32 : Result U32) = ok 8191#u32 from rfl, lift,
    bind_ok, ↓reduceIte, hm]

private theorem mod_8192 (x : U32) (hx : x.val < Spec.Ntt.q) :
    Ml_dsaAlgebraAlgebraExt.mod_plus_minus x =
      ok (word (intToModQ (Spec.Rounding.power2Round x.val).2)) := by
  have ht := val_word (x.val % 8192) (by omega)
  have hs := field_sub (word (x.val % 8192)) 8192#u32
    (by rw [ht]; unfold Spec.Ntt.q; omega) (by decide)
  rw [ht, show (8192#u32).val = 8192 from rfl] at hs
  unfold Ml_dsaAlgebraAlgebraExt.mod_plus_minus
    typenum.uint.UInt_37.Insts.TypenumMarker_traitsUnsigned.U32
    ElemBaseField.new U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    Mono.u32_ct_lt Mono.choice_not Mono.u32_ct_select
  simp only [div8192, lift, massert, bind_ok, show IScalar.hcast .U32 1#i32 = 1#u32 from rfl,
    show decide (1#u32 < 32#u32) = true from rfl, ↓reduceIte,
    show Std.U32.wrapping_shr 8192#u32 1#u32 = 4096#u32 from rfl,
    show (4096#u32).val = 4096 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  change Aeneas.Std.bind (CoreOpsArithSubElemBaseField.sub (word (x.val % 8192)) 8192#u32)
    (fun v => ok (if ¬4096 < (word (x.val % 8192)).val then word (x.val % 8192) else v)) = _
  simp only [hs, ht, bind_ok]
  rw [Nat.add_sub_assoc (by decide : 8192 ≤ Spec.Ntt.q)]
  have he : intToModQ (Spec.Rounding.power2Round x.val).2 =
      if ¬4096 < x.val % 8192 then x.val % 8192
      else (x.val % 8192 + (Spec.Ntt.q - 8192)) % Spec.Ntt.q := by
    unfold Spec.Ntt.q at hx
    by_cases h : x.val % 8192 ≤ 4096
    · rw [ite_eq_left (by omega : ¬4096 < x.val % 8192)]
      simp only [Spec.Rounding.power2Round, intToModQ, Spec.Rounding.q, Spec.Rounding.twoPowD,
        Spec.Rounding.halfTwoPowD, Nat.mod_eq_of_lt hx, h, ↓reduceIte, Spec.Ntt.q]
      omega
    · rw [ite_eq_right (by omega : ¬¬4096 < x.val % 8192)]
      simp only [Spec.Rounding.power2Round, intToModQ, Spec.Rounding.q, Spec.Rounding.twoPowD,
        Spec.Rounding.halfTwoPowD, Nat.mod_eq_of_lt hx, h, ↓reduceIte, Spec.Ntt.q]
      omega
  rw [he]
  split <;> rfl

private theorem shift13 (x : U32) :
    (x >>> 13#usize : Result U32) = ok (word (x.val / 8192)) := by
  change ok (⟨x.bv >>> 13⟩ : U32) = _
  apply congrArg ok
  apply word_eq
  change (x.bv >>> 13).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- Algorithm 35; the second output represents the signed remainder modulo q. -/
theorem power2round (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_power2round x = ok (word (Spec.Rounding.power2Round x.val).1,
      word (intToModQ (Spec.Rounding.power2Round x.val).2)) := by
  let l := intToModQ (Spec.Rounding.power2Round x.val).2
  have hl : l < 8380417 := by simp only [l, intToModQ, Spec.Ntt.q]; omega
  have hs := field_sub x (word l) hx (by rw [val_word l (by omega)]; exact hl)
  rw [val_word l (by omega)] at hs
  unfold ml_dsa_elem_power2round ml_dsa.proof_harness.elem_power2round
    Ml_dsaAlgebraAlgebraExt.power2round ElemBaseField.new
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hc : CoreCloneClone.clone x = ok x := by
    simp only [CoreCloneClone.clone, lift, bind_ok, core.clone.impls.CloneU32.clone]
  have hm : Ml_dsaAlgebraAlgebraExt.mod_plus_minus x = ok (word l) := mod_8192 x hx
  simp only [bind_ok, hc, hm, hs, shift13]
  have he : (x.val + Spec.Ntt.q - l) % Spec.Ntt.q / 8192 =
      (Spec.Rounding.power2Round x.val).1 := by
    unfold l intToModQ Spec.Rounding.power2Round
    simp only [Spec.Rounding.q, Spec.Rounding.twoPowD, Spec.Rounding.halfTwoPowD,
      Spec.Ntt.q, Nat.mod_eq_of_lt (show x.val < 8380417 from hx)]
    unfold Spec.Ntt.q at hx
    split <;> omega
  rw [val_word _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < Spec.Ntt.q)) (by decide)), he]
  rfl

/-- Observe the acceptance flag; the rejected coefficient has no specified value. -/
def accepted (r : Result (U32 × Bool)) : Option (Option Nat) :=
  match r.match with
  | .ok (v, valid) => some (if valid then some v.val else none)
  | _ => none

private theorem mul_ok (x y : U32) (h : x.val * y.val < 4294967296) :
    x * y = ok (word (x.val * y.val)) := by
  obtain ⟨c, hc, hv⟩ := of_wp (U32.mul_spec (x := x) (y := y) (by rw [U32.max_eq]; omega))
  exact hc.trans (congrArg ok (word_eq hv))

/-- Algorithm 15 for every four-bit input and both values of eta. -/
theorem coeff_from_half_byte (b : U8) (hb : b.val < 16) (eta : ml_dsa.param.Eta) :
    accepted (ml_dsa.sampling.coeff_from_half_byte b eta) =
      some ((coeffFromHalfByte b.val (match eta with | .Two => 2 | .Four => 4)).map intToModQ) := by
  let x := core.convert.num.FromU32U8.from b
  have hx : x.val = b.val := core.convert.num.FromU32U8.from_val_eq b
  have fx : x.val < Spec.Ntt.q := by unfold Spec.Ntt.q; omega
  unfold ml_dsa.sampling.coeff_from_half_byte
  cases eta
  · obtain ⟨a, ha, va⟩ := of_wp (U32.mul_spec (x := 205#u32) (y := x)
      (by rw [U32.max_eq]; change 205 * x.val ≤ _; omega))
    change a.val = 205 * x.val at va
    have hs : (a >>> 10#i32 : Result U32) = ok (word (b.val / 5)) := by
      change ok (⟨a.bv >>> 10⟩ : U32) = _
      apply congrArg ok
      apply word_eq
      change (a.bv >>> 10).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change a.val / 1024 = _
      omega
    have hv := val_word (b.val / 5) (by omega)
    have hp := mul_ok (word (b.val / 5)) 5#u32 (by rw [hv]; change b.val / 5 * 5 < _; omega)
    rw [hv, show (5#u32).val = 5 from rfl] at hp
    have hprod := val_word (b.val / 5 * 5) (by omega)
    have hm := sub_ok x (word (b.val / 5 * 5)) (by omega)
    rw [hprod, show x.val - b.val / 5 * 5 = b.val % 5 by omega] at hm
    have hv5 := val_word (b.val % 5) (by omega)
    have hf := field_sub 2#u32 (word (b.val % 5)) (by decide) (by unfold Spec.Ntt.q; omega)
    rw [hv5] at hf
    simp only [lift, bind_ok, ← show x = core.convert.num.FromU32U8.from b from rfl, ha, hs, hp, hm,
      ElemBaseField.new, hf, accepted, Result.match.ok, decide_eq_true_eq]
    change (some (if x.val < 15 then some (word ((2 + Spec.Ntt.q - b.val % 5) % Spec.Ntt.q)).val
      else none)) = _
    simp only [hx, coeffFromHalfByte, intToModQ, Spec.Ntt.q, true_and, Option.map]
    split <;> first | rfl | (rw [val_word _ (by omega)]; congr 2; omega)
  · have hf := field_sub 4#u32 x (by decide) fx
    simp only [lift, bind_ok, ← show x = core.convert.num.FromU32U8.from b from rfl, ElemBaseField.new,
      hf, accepted, Result.match.ok, decide_eq_true_eq]
    change (some (if x.val < 9 then some (word ((4 + Spec.Ntt.q - x.val) % Spec.Ntt.q)).val
      else none)) = _
    simp only [hx, coeffFromHalfByte, intToModQ, Spec.Ntt.q, true_and, show ¬(4:Nat) = 2 by decide,
      false_and, ↓reduceIte, Option.map]
    split <;> first | rfl | (rw [val_word _ (by omega)]; congr 2; omega)

private theorem shift_count : div_rem.SHIFT = ok 23#u32 := by
  unfold div_rem.SHIFT Q
  rw [show core.num.U32.ilog2 8380417#u32 = ok 22#u32 from rfl, bind_ok, add_ok _ _ (by decide)]
  rfl

private theorem signed_val (x : U32) (h : x.val < 2147483648) :
    (⟨x.bv⟩ : I32).val = (x.val : Int) := by
  change x.bv.toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  rw [ite_eq_left (show 2 * x.bv.toNat < 2 ^ 32 by change 2 * x.val < 4294967296; omega)]

private theorem mul_wide (x a : U32) (hx : x.val < 8380417) (ha : a.val ≤ 44) :
    ∃ p : I64, I32.Insts.Module_latticeMontgomeryLane.widening_mul ⟨x.bv⟩ ⟨a.bv⟩ = ok p ∧
      p.bv.toNat = x.val * a.val := by
  have h1 := signed_val x (by omega)
  have h2 := signed_val a (by omega)
  have h3 : x.val * a.val ≤ 8380417 * 44 := Nat.mul_le_mul (by omega) ha
  let u := core.convert.num.FromI64I32.from ⟨x.bv⟩
  let v := core.convert.num.FromI64I32.from ⟨a.bv⟩
  have hu : u.val = (x.val : Int) := (core.convert.num.FromI64I32.from_val_eq _).trans h1
  have hv : v.val = (a.val : Int) := (core.convert.num.FromI64I32.from_val_eq _).trans h2
  have h : u.val * v.val = (↑(x.val * a.val) : Int) := by rw [hu, hv, Int.natCast_mul]
  obtain ⟨p, hp, hpv⟩ := of_wp (I64.mul_spec (x := u) (y := v)
    (by rw [I64.min_eq, h]; omega) (by rw [I64.max_eq, h]; omega))
  refine ⟨p, ?_, ?_⟩
  · unfold I32.Insts.Module_latticeMontgomeryLane.widening_mul module_lattice.montgomery.mul_i32
    simp only [lift, bind_ok]
    exact hp
  · rw [h] at hpv
    change p.bv.toInt = _ at hpv
    rw [BitVec.toInt_eq_toNat_cond] at hpv
    change (IScalar.bv p).toNat = _
    have hb : (IScalar.bv p).toNat < 18446744073709551616 := p.bv.isLt
    rw [show (2:Nat) ^ IScalarTy.I64.numBits = 18446744073709551616 from rfl] at hpv
    split at hpv <;> omega

private theorem truncate_u32 (x : U64) (hx : x.val < 4294967296) :
    U32.Insts.Module_latticeTruncateTruncateU64.truncate x = ok (word x.val) := by
  unfold U32.Insts.Module_latticeTruncateTruncateU64.truncate
  simp only [lift, bind_ok]
  apply congrArg ok
  apply word_eq
  change ((x.bv &&& (core.convert.num.FromU64U32.from core.num.U32.MAX).bv).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  change (x.val &&& (2^32 - 1)) % 2^32 = x.val
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  exact Nat.mod_eq_of_lt hx

private theorem shifted (p : I64) :
    ∃ y : U64, ((⟨p.bv⟩ : U64) >>> 23#u32 : Result U64) = ok y ∧
      y.val = p.bv.toNat / 8388608 := by
  refine ⟨⟨p.bv >>> 23⟩, rfl, ?_⟩
  change (p.bv >>> 23).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mul_wrap (x y : U32) (h : x.val * y.val < 4294967296) :
    module_lattice.montgomery.wrapping_mul_u32 x y = ok (word (x.val * y.val)) := by
  unfold module_lattice.montgomery.wrapping_mul_u32 module_lattice.montgomery.USE_SOFT_MUL
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply congrArg ok
  apply word_eq
  change (x.bv * y.bv).toNat = _
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

private theorem wrap_sub (x y : U32) (h : y.val ≤ x.val) :
    core.num.U32.wrapping_sub x y = word (x.val - y.val) := by
  apply word_eq
  rw [core.num.U32.wrapping_sub_val_eq, UScalar.size_def, UScalarTy.U32_numBits_eq]
  have hx : x.val < 4294967296 := x.bv.isLt
  omega

-- The other specializations use a widening product, then one possible correction.
-- Prove the arithmetic for both concrete monomorphizations, including their bounds.
private theorem div44 (x : U32) (hx : x.val < 8380417) :
    div_rem x = ok (word (x.val / 190464), word (x.val % 190464)) := by
  obtain ⟨p, hp, vp⟩ := mul_wide x 44#u32 hx (by decide)
  obtain ⟨y, hy, vy⟩ := shifted p
  rw [vp, show (44#u32).val = 44 from rfl] at vy
  have hsmall : y.val ≤ 44 := by omega
  have ht := truncate_u32 y (by omega)
  have hv := val_word y.val (by omega)
  have hm := mul_wrap (word y.val) 190464#u32 (by rw [hv]; change y.val * 190464 < _; omega)
  rw [hv, show (190464#u32).val = 190464 from rfl] at hm
  have hm' := val_word (y.val * 190464) (by omega)
  have hs := sub_ok x (word (y.val * 190464)) (by rw [hm']; omega)
  rw [hm'] at hs
  have hr := val_word (x.val - y.val * 190464) (by omega)
  unfold div_rem typenum.uint.UInt_1.Insts.TypenumMarker_traitsUnsigned.U32
  simp only [show core.num.U32.is_power_of_two 190464#u32 = ok false from rfl, bind_ok,
    Bool.false_eq_true, ↓reduceIte, core.num.U32.cast_signed, hp, core.num.I64.cast_unsigned,
    shift_count, hy, ht, hm, hs, lift, Mono.u32_ct_lt, Mono.choice_not, hr,
    show (190464#u32).val = 190464 from rfl]
  by_cases hc : x.val - y.val * 190464 < 190464
  · have ha := add_ok (word y.val) 0#u32 (by rw [hv]; change y.val + 0 < _; omega)
    rw [hv, show (0#u32).val = 0 from rfl] at ha
    simp only [hc, decide_true, Bool.not_true, show ctutils.choice.Choice.to_u8 ⟨false⟩ = ok 0#u8 from rfl,
      bind_ok, show core.convert.num.FromU32U8.from 0#u8 = 0#u32 from rfl, ha,
      ctutils.choice.Choice.select_u32, Mono.u32_ct_select, Bool.false_eq_true, ↓reduceIte]
    have hq : y.val + 0 = x.val / 190464 := by omega
    have hrem : x.val - y.val * 190464 = x.val % 190464 := by omega
    rw [hq, hrem]
  · have ha := add_ok (word y.val) 1#u32 (by rw [hv]; change y.val + 1 < _; omega)
    rw [hv, show (1#u32).val = 1 from rfl] at ha
    have hw := wrap_sub (word (x.val - y.val * 190464)) 190464#u32 (by rw [hr]; change 190464 ≤ _; omega)
    rw [hr, show (190464#u32).val = 190464 from rfl] at hw
    simp only [hc, decide_false, Bool.not_false, show ctutils.choice.Choice.to_u8 ⟨true⟩ = ok 1#u8 from rfl,
      bind_ok, show core.convert.num.FromU32U8.from 1#u8 = 1#u32 from rfl, ha,
      ctutils.choice.Choice.select_u32, Mono.u32_ct_select, ↓reduceIte, hw]
    have hq : y.val + 1 = x.val / 190464 := by omega
    have hrem : x.val - y.val * 190464 - 190464 = x.val % 190464 := by omega
    rw [hq, hrem]

private theorem div65 (x : U32) (hx : x.val < 8380417) :
    div_rem_1 x = ok (word (x.val / 523776), word (x.val % 523776)) := by
  obtain ⟨p, hp, vp⟩ := mul_wide x 16#u32 hx (by decide)
  obtain ⟨y, hy, vy⟩ := shifted p
  rw [vp, show (16#u32).val = 16 from rfl] at vy
  have hsmall : y.val ≤ 16 := by omega
  have ht := truncate_u32 y (by omega)
  have hv := val_word y.val (by omega)
  have hm := mul_wrap (word y.val) 523776#u32 (by rw [hv]; change y.val * 523776 < _; omega)
  rw [hv, show (523776#u32).val = 523776 from rfl] at hm
  have hm' := val_word (y.val * 523776) (by omega)
  have hs := sub_ok x (word (y.val * 523776)) (by rw [hm']; omega)
  rw [hm'] at hs
  have hr := val_word (x.val - y.val * 523776) (by omega)
  unfold div_rem_1 typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32
  simp only [show core.num.U32.is_power_of_two 523776#u32 = ok false from rfl, bind_ok,
    Bool.false_eq_true, ↓reduceIte, core.num.U32.cast_signed, hp, core.num.I64.cast_unsigned,
    shift_count, hy, ht, hm, hs, lift, Mono.u32_ct_lt, Mono.choice_not, hr,
    show (523776#u32).val = 523776 from rfl]
  by_cases hc : x.val - y.val * 523776 < 523776
  · have ha := add_ok (word y.val) 0#u32 (by rw [hv]; change y.val + 0 < _; omega)
    rw [hv, show (0#u32).val = 0 from rfl] at ha
    simp only [hc, decide_true, Bool.not_true, show ctutils.choice.Choice.to_u8 ⟨false⟩ = ok 0#u8 from rfl,
      bind_ok, show core.convert.num.FromU32U8.from 0#u8 = 0#u32 from rfl, ha,
      ctutils.choice.Choice.select_u32, Mono.u32_ct_select, Bool.false_eq_true, ↓reduceIte]
    have hq : y.val + 0 = x.val / 523776 := by omega
    have hrem : x.val - y.val * 523776 = x.val % 523776 := by omega
    rw [hq, hrem]
  · have ha := add_ok (word y.val) 1#u32 (by rw [hv]; change y.val + 1 < _; omega)
    rw [hv, show (1#u32).val = 1 from rfl] at ha
    have hw := wrap_sub (word (x.val - y.val * 523776)) 523776#u32 (by rw [hr]; change 523776 ≤ _; omega)
    rw [hr, show (523776#u32).val = 523776 from rfl] at hw
    simp only [hc, decide_false, Bool.not_false, show ctutils.choice.Choice.to_u8 ⟨true⟩ = ok 1#u8 from rfl,
      bind_ok, show core.convert.num.FromU32U8.from 1#u8 = 1#u32 from rfl, ha,
      ctutils.choice.Choice.select_u32, Mono.u32_ct_select, ↓reduceIte, hw]
    have hq : y.val + 1 = x.val / 523776 := by omega
    have hrem : x.val - y.val * 523776 - 523776 = x.val % 523776 := by omega
    rw [hq, hrem]

private theorem rem44 (x : U32) (hx : x.val < 8380417) :
    ∃ r : U32, Ml_dsaAlgebraAlgebraExt.mod_plus_minus_1 x = ok r ∧ r.val < 8380417 ∧
      ((x.val % 190464 ≤ 95232 ∧ r.val = x.val % 190464) ∨
       (x.val % 190464 > 95232 ∧ r.val = x.val % 190464 + 8189953)) := by
  have ht := val_word (x.val % 190464) (by omega)
  obtain ⟨v, hs, hv⟩ := sub_val (word (x.val % 190464)) 190464#u32 (by omega) (by decide)
  rw [ht, show (190464#u32).val = 190464 from rfl] at hv
  unfold Ml_dsaAlgebraAlgebraExt.mod_plus_minus_1
    typenum.uint.UInt_1.Insts.TypenumMarker_traitsUnsigned.U32
    ElemBaseField.new U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    Mono.u32_ct_lt Mono.choice_not Mono.u32_ct_select
  simp only [div44 x hx, lift, massert, bind_ok, show IScalar.hcast .U32 1#i32 = 1#u32 from rfl,
    show decide (1#u32 < 32#u32) = true from rfl, ↓reduceIte,
    show Std.U32.wrapping_shr 190464#u32 1#u32 = 95232#u32 from rfl,
    show (95232#u32).val = 95232 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases hb : x.val % 190464 ≤ 95232
  · refine ⟨word (x.val % 190464), ?_, by omega, by omega⟩
    change Aeneas.Std.bind (CoreOpsArithSubElemBaseField.sub (word (x.val % 190464)) 190464#u32)
      (fun z => ok (if ¬95232 < (word (x.val % 190464)).val then word (x.val % 190464) else z)) = _
    simp only [hs, ht, bind_ok, show ¬95232 < x.val % 190464 by omega, not_false_eq_true, ↓reduceIte]
  · refine ⟨v, ?_, by omega, by omega⟩
    change Aeneas.Std.bind (CoreOpsArithSubElemBaseField.sub (word (x.val % 190464)) 190464#u32)
      (fun z => ok (if ¬95232 < (word (x.val % 190464)).val then word (x.val % 190464) else z)) = _
    simp only [hs, ht, bind_ok, show 95232 < x.val % 190464 by omega, not_true, ↓reduceIte]

private theorem eq_edge (x : U32) :
    U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq x 8380416#u32 =
      ok ⟨decide (x.val = 8380416)⟩ := by
  have h : x = 8380416#u32 ↔ x.val = 8380416 := UScalar.eq_equiv _ _
  change ok (ctutils.choice.Choice.mk (decide (x = 8380416#u32))) = _
  simp only [h]

set_option maxHeartbeats 800000 in
private theorem decompose_core_44 (x : U32) (hx : x.val < Spec.Ntt.q) :
    Ml_dsaAlgebraDecompose.decompose x = ok (word (Spec.Rounding.highBits x.val 95232),
      word (intToModQ (Spec.Rounding.lowBits x.val 95232))) := by
  unfold Spec.Ntt.q at hx
  obtain ⟨r, hr, hrq, hrval⟩ := rem44 x hx
  obtain ⟨d, hd, vd⟩ := sub_val x r hx hrq
  obtain ⟨e, he, ve⟩ := sub_val r 1#u32 hrq (by decide)
  rw [show (1#u32).val = 1 from rfl] at ve
  have hdq : d.val < 8380417 := by omega
  unfold Ml_dsaAlgebraDecompose.decompose ElemBaseField.new Q
  have hc : CoreCloneClone.clone x = ok x := by
    simp only [CoreCloneClone.clone, lift, bind_ok, core.clone.impls.CloneU32.clone]
  simp only [hc, hr, hd, he, bind_ok, lift, div44 d hdq,
    show (8380417#u32 - 1#u32 : Result U32) = ok 8380416#u32 from rfl,
    show Std.U32.wrapping_sub 8380417#u32 1#u32 = 8380416#u32 from by decide +kernel,
    eq_edge, Mono.u32_ct_select, decide_eq_true_eq]
  change ok ((if d.val = 8380416 then 0#u32 else word (d.val / 190464)),
             (if d.val = 8380416 then e else r)) = _
  simp only [Spec.Rounding.highBits, Spec.Rounding.lowBits, Spec.Rounding.decompose_eq_decomposeNat _ _ hx,
    Spec.Rounding.decomposeNat, intToModQ, Spec.Ntt.q]
  apply congrArg ok
  apply Prod.ext
  · dsimp only
    rw [show 0#u32 = word 0 from rfl]
    split_ifs <;> apply congrArg word <;> omega
  · dsimp only
    split_ifs <;> apply word_eq <;> omega

private theorem rem65 (x : U32) (hx : x.val < 8380417) :
    ∃ r : U32, Ml_dsaAlgebraAlgebraExt.mod_plus_minus_2 x = ok r ∧ r.val < 8380417 ∧
      ((x.val % 523776 ≤ 261888 ∧ r.val = x.val % 523776) ∨
       (x.val % 523776 > 261888 ∧ r.val = x.val % 523776 + 7856641)) := by
  have ht := val_word (x.val % 523776) (by omega)
  obtain ⟨v, hs, hv⟩ := sub_val (word (x.val % 523776)) 523776#u32 (by omega) (by decide)
  rw [ht, show (523776#u32).val = 523776 from rfl] at hv
  unfold Ml_dsaAlgebraAlgebraExt.mod_plus_minus_2
    typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32
    ElemBaseField.new U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    Mono.u32_ct_lt Mono.choice_not Mono.u32_ct_select
  simp only [div65 x hx, lift, massert, bind_ok, show IScalar.hcast .U32 1#i32 = 1#u32 from rfl,
    show decide (1#u32 < 32#u32) = true from rfl, ↓reduceIte,
    show Std.U32.wrapping_shr 523776#u32 1#u32 = 261888#u32 from rfl,
    show (261888#u32).val = 261888 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases hb : x.val % 523776 ≤ 261888
  · refine ⟨word (x.val % 523776), ?_, by omega, by omega⟩
    change Aeneas.Std.bind (CoreOpsArithSubElemBaseField.sub (word (x.val % 523776)) 523776#u32)
      (fun z => ok (if ¬261888 < (word (x.val % 523776)).val then word (x.val % 523776) else z)) = _
    simp only [hs, ht, bind_ok, show ¬261888 < x.val % 523776 by omega, not_false_eq_true, ↓reduceIte]
  · refine ⟨v, ?_, by omega, by omega⟩
    change Aeneas.Std.bind (CoreOpsArithSubElemBaseField.sub (word (x.val % 523776)) 523776#u32)
      (fun z => ok (if ¬261888 < (word (x.val % 523776)).val then word (x.val % 523776) else z)) = _
    simp only [hs, ht, bind_ok, show 261888 < x.val % 523776 by omega, not_true, ↓reduceIte]

set_option maxHeartbeats 800000 in
private theorem decompose_core_65 (x : U32) (hx : x.val < Spec.Ntt.q) :
    Ml_dsaAlgebraDecompose.decompose_1 x = ok (word (Spec.Rounding.highBits x.val 261888),
      word (intToModQ (Spec.Rounding.lowBits x.val 261888))) := by
  unfold Spec.Ntt.q at hx
  obtain ⟨r, hr, hrq, hrval⟩ := rem65 x hx
  obtain ⟨d, hd, vd⟩ := sub_val x r hx hrq
  obtain ⟨e, he, ve⟩ := sub_val r 1#u32 hrq (by decide)
  rw [show (1#u32).val = 1 from rfl] at ve
  have hdq : d.val < 8380417 := by omega
  unfold Ml_dsaAlgebraDecompose.decompose_1 ElemBaseField.new Q
  have hc : CoreCloneClone.clone x = ok x := by
    simp only [CoreCloneClone.clone, lift, bind_ok, core.clone.impls.CloneU32.clone]
  simp only [hc, hr, hd, he, bind_ok, lift, div65 d hdq,
    show (8380417#u32 - 1#u32 : Result U32) = ok 8380416#u32 from rfl,
    show Std.U32.wrapping_sub 8380417#u32 1#u32 = 8380416#u32 from by decide +kernel,
    eq_edge, Mono.u32_ct_select, decide_eq_true_eq]
  change ok ((if d.val = 8380416 then 0#u32 else word (d.val / 523776)),
             (if d.val = 8380416 then e else r)) = _
  simp only [Spec.Rounding.highBits, Spec.Rounding.lowBits, Spec.Rounding.decompose_eq_decomposeNat _ _ hx,
    Spec.Rounding.decomposeNat, intToModQ, Spec.Ntt.q]
  apply congrArg ok
  apply Prod.ext
  · dsimp only
    rw [show 0#u32 = word 0 from rfl]
    split_ifs <;> apply congrArg word <;> omega
  · dsimp only
    split_ifs <;> apply word_eq <;> omega

theorem decompose_44 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_decompose_44 x = ok (word (Spec.Rounding.highBits x.val 95232),
      word (intToModQ (Spec.Rounding.lowBits x.val 95232))) := by
  simp only [ml_dsa_elem_decompose_44, ml_dsa.proof_harness.elem_decompose_44,
    ElemBaseField.new, decompose_core_44 x hx, bind_ok]
  rfl

theorem high_bits_44 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_high_bits_44 x = ok (word (Spec.Rounding.highBits x.val 95232)) := by
  simp only [ml_dsa_elem_high_bits_44, ml_dsa.proof_harness.elem_high_bits_44,
    ElemBaseField.new, Ml_dsaAlgebraAlgebraExt.high_bits, decompose_core_44 x hx, bind_ok]
  rfl

theorem low_bits_44 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_low_bits_44 x = ok (word (intToModQ (Spec.Rounding.lowBits x.val 95232))) := by
  simp only [ml_dsa_elem_low_bits_44, ml_dsa.proof_harness.elem_low_bits_44,
    ElemBaseField.new, Ml_dsaAlgebraAlgebraExt.low_bits, decompose_core_44 x hx, bind_ok]
  rfl

theorem decompose_65_87 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_decompose_65_87 x = ok (word (Spec.Rounding.highBits x.val 261888),
      word (intToModQ (Spec.Rounding.lowBits x.val 261888))) := by
  simp only [ml_dsa_elem_decompose_65_87, ml_dsa.proof_harness.elem_decompose_65_87,
    ElemBaseField.new, decompose_core_65 x hx, bind_ok]
  rfl

theorem high_bits_65_87 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_high_bits_65_87 x = ok (word (Spec.Rounding.highBits x.val 261888)) := by
  simp only [ml_dsa_elem_high_bits_65_87, ml_dsa.proof_harness.elem_high_bits_65_87,
    ElemBaseField.new, Ml_dsaAlgebraAlgebraExt.high_bits_1, decompose_core_65 x hx, bind_ok]
  rfl

theorem low_bits_65_87 (x : U32) (hx : x.val < Spec.Ntt.q) :
    ml_dsa_elem_low_bits_65_87 x = ok (word (intToModQ (Spec.Rounding.lowBits x.val 261888))) := by
  simp only [ml_dsa_elem_low_bits_65_87, ml_dsa.proof_harness.elem_low_bits_65_87,
    ElemBaseField.new, Ml_dsaAlgebraAlgebraExt.low_bits_1, decompose_core_65 x hx, bind_ok]
  rfl

end MlDsaGateB.RefinesFips
