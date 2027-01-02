import Release.Wire

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling module_lattice.algebra
namespace MlRelease.Bounded
open Wire
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def candidate (n : Nat) : Elem :=
  ⟨BitVec.ofNat 32 (intToModQ (2 - ((n % 5 : Nat) : Int)))⟩

/-- Algorithm 15 at η = 2, including the value left in a rejected slot. -/
theorem half_byte_refines (b : U8) (h : b.val < 16) :
    coeff_from_half_byte b .Two = ok (candidate b.val, decide (b.val < 15)) ∧
    (coeffFromHalfByte b.val 2).map intToModQ =
      if b.val < 15 then some (candidate b.val).val else none := by
  have table : ∀ i : Fin 16,
      let u : U8 := ⟨BitVec.ofNat 8 i.val⟩
      coeff_from_half_byte u .Two = ok (candidate i.val, decide (i.val < 15)) ∧
      (coeffFromHalfByte i.val 2).map intToModQ =
        if i.val < 15 then some (candidate i.val).val else none := by
    intro i
    let u : U8 := ⟨BitVec.ofNat 8 i.val⟩
    let w := core.convert.num.FromU32U8.from u
    have add : Mono.u32_add 2#u32 8380417#u32 = ok 8380419#u32 := by rfl
    have sub : Mono.u32_sub 8380419#u32
        (w.wrapping_sub (((U32.wrapping_mul 205#u32 w).wrapping_shr (IScalar.hcast .U32 10#i32)).wrapping_mul 5#u32)) =
        ok (⟨BitVec.ofNat 32 (8380419 - i.val % 5)⟩ : U32) := by
      unfold w u
      fin_cases i <;> rfl
    unfold w u at sub
    have lt (x y : U32) : U32.Insts.CtutilsTraitsCt_ltCtLt.ct_lt x y =
        ok ⟨BitVec.usubOverflow x.bv y.bv⟩ := by
      unfold U32.Insts.CtutilsTraitsCt_ltCtLt.ct_lt
      rw [lift,bind_ok]
      change Std.bind (Mono.into (BitVec.usubOverflow x.bv y.bv) : Result ctutils.choice.Choice) _ = _
      simp only [Mono.into,Mono.MonoFrom.fromVal,bind_ok]
    simp only [lt,add,sub,coeff_from_half_byte,lift,bind_ok,ElemBaseField.new,
      Elem.Insts.CoreOpsArithSubElemBaseField.sub,
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.small_reduce,
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q,
      U32.Insts.CtutilsTraitsCt_selectCtSelect.ct_select,
      U32.Insts.CtutilsTraitsCt_assignCtAssignU32.ct_assign,U32.Insts.CmovCmov.cmovnz,
      Mono.into,Mono.MonoFrom.fromVal]
    fin_cases i <;> exact ⟨by rfl, by rfl⟩
  have e : (⟨BitVec.ofNat 8 b.val⟩ : U8) = b := by
    apply UScalar.eq_of_val_eq
    exact Nat.mod_eq_of_lt (by omega)
  have t := table ⟨b.val,h⟩
  dsimp only at t
  rw [e] at t
  exact t

end MlRelease.Bounded
