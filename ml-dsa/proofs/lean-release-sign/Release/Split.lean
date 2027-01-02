import Release.WideLane
import Spec.Fips204

namespace MlRelease
open Spec.Rounding

/-- Exact quotient used for rounding a canonical ML-DSA-44 coefficient.
The midpoint belongs to the lower interval. -/
theorem high_quotient (x : Nat) (hx : x < q) :
    (((x + 127) / 128) * 11275 + 8388608) / 16777216 =
      (x + 95231) / 190464 := by
  unfold q at hx
  omega

theorem decompose44 (x : Nat) (hx : x < q) :
    let k := (x + 95231) / 190464
    decompose x Spec.Fips204.mlDsa44.gamma2 =
      if k = 44 then (0, (x : Int) - 8380417) else (k, (x : Int) - k * 190464) := by
  change decompose x 95232 = _
  rw [decompose_eq_decomposeNat _ _ hx]
  unfold q at hx
  simp only [decomposeNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  split <;> split <;> split <;> apply Prod.ext <;> dsimp only <;> omega

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
namespace Split
open Wide
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def quotientWord (x : U32) : U32 :=
  let a := U32.wrapping_shr (x.wrapping_add 127#u32) (IScalar.hcast .U32 7#i32)
  U32.wrapping_shr ((core.num.U32.wrapping_mul a 11275#u32).wrapping_add
    (U32.wrapping_shl 1#u32 (IScalar.hcast .U32 23#i32))) (IScalar.hcast .U32 24#i32)

def wrapMask (t : U32) := signMask (core.num.U32.wrapping_sub 43#u32 t)
def wrap (t : U32) := t ^^^ (wrapMask t &&& t)
def upper (x : U32) := wrap (quotientWord x)
def lowerRaw (x : U32) := core.num.U32.wrapping_sub x (core.num.U32.wrapping_mul (upper x) 190464#u32)
def lower (x : U32) := correct (lowerRaw x)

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

theorem lane (x : U32) (hx : x.val < 8380417) :
    (upper x).val < 44 ∧ (lower x).val < 8380417 ∧
    (upper x).val = highBits x.val mlDsa44.gamma2 ∧
    (lower x).val = intToModQ (lowBits x.val mlDsa44.gamma2) := by
  let t := quotientWord x
  have et : t.val = (x.val + 95231)/190464 := quotient x hx
  have hw : wrap t = t &&& ~~~(wrapMask t) := by
    apply UScalar.eq_of_val_eq
    have e : t.bv ^^^ ((wrapMask t).bv &&& t.bv) = t.bv &&& ~~~(wrapMask t).bv := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
      cases t.bv.getLsbD i <;> cases (wrapMask t).bv.getLsbD i <;> rfl
    exact congrArg BitVec.toNat e
  have eh : (upper x).val = if t.val = 44 then 0 else t.val := by
    change (wrap t).val = _
    rw [hw];exact high_mask t (by omega)
  have l : (upper x).val < 44 := by rw [eh];split <;> omega
  have el : (lower x).val = (x.val+8380417-(upper x).val*190464)%8380417 :=
    low_mask x _ hx (by omega)
  refine ⟨l,by rw [el];omega,?_⟩
  rw [highBits,lowBits,decompose44 _ hx]
  rw [et] at eh
  rw [el,eh]
  simp only [intToModQ,Spec.Ntt.q]
  clear el l eh hw et t
  generalize x.val = n at hx ⊢
  by_cases e : (n+95231)/190464 = 44 <;> simp only [e,↓reduceIte,Nat.cast_ofNat,true_and] <;> omega

end Split
end MlRelease
