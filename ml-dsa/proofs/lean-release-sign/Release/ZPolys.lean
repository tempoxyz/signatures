import Release.ZLoops

namespace MlRelease.DecodeStrict
open MlRelease.Wire
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

def PolyAgreement {w : Usize} (p : Spec.Fips204.Params)
    (decode : Array Std.U8 w → Result Polynomial) : Prop :=
  ∀ (enc : Array Std.U8 w) (ys : List UInt8) (off : Nat),
    enc.val.map byte = (ys.drop off).take p.zPolyBytes → off + p.zPolyBytes ≤ ys.length →
    ∃ res, decode enc = ok res ∧ canonicalPoly res ∧
      Spec.Fips204.bitUnpackZPoly p ys.toArray off = some (res.val.map center).toArray

theorem poly_default : ∃ v, Polynomial.Insts.CoreDefaultDefault.default = ok v := by
  simp [Polynomial.Insts.CoreDefaultDefault.default, Mono.ha_default, Mono.MonoDefault.default, Elem]

noncomputable abbrev poly18 := module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_30UInt_31UInt_32UInt_33UInt_34UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_41UInt_42UInt_43UInt_44UInt_45UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_46UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack

theorem poly18_eq (p : Spec.Fips204.Params) (hg : p.gamma1 = 131072) :
    PolyAgreement p poly18 := by
  intro enc ys off he hl
  have h : ZLayout p 18#usize 9#usize 262143#u64 131072#u32 := by
    constructor <;> simp [hg, Spec.Fips204.Params.zBits]
  obtain ⟨out,hd⟩ := poly_default
  obtain ⟨res,hr,hv⟩ := z_poly_eq h enc.to_slice ys off (by simpa using he) hl out
  refine ⟨res,?_,hv⟩
  have hadd : Elem.Insts.CoreOpsArithAddElemBaseField.add 131071#u32 131072#u32 = ok 262143#u32 := by
    unfold Elem.Insts.CoreOpsArithAddElemBaseField.add
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.small_reduce
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    obtain ⟨x,hx,hv⟩ := u32_add_ok 131071#u32 131072#u32 (by decide)
    have heq : x = 262143#u32 := UScalar.eq_of_val_eq hv
    subst x
    unfold Mono.u32_add
    rw [hx, bind_ok]
    have lt : U32.Insts.CtutilsTraitsCt_ltCtLt.ct_lt 262143#u32 8380417#u32 =
        ok ⟨true⟩ := by
      unfold U32.Insts.CtutilsTraitsCt_ltCtLt.ct_lt
      rw [lift, bind_ok]
      change Aeneas.Std.bind (Mono.into true : Result ctutils.choice.Choice) _ = _
      simp only [Mono.into, Mono.MonoFrom.fromVal, bind_ok]
    rw [lt, bind_ok]
    simp only [U32.Insts.CtutilsTraitsCt_selectCtSelect.ct_select,
      U32.Insts.CtutilsTraitsCt_assignCtAssignU32.ct_assign, U32.Insts.CmovCmov.cmovnz,
      Mono.into, Mono.MonoFrom.fromVal, lift, bind_ok]
    rfl
  have hsh : Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 18#usize) = 262144#u32 := by
    have hc : UScalar.cast .U32 18#usize = 18#u32 := by
      apply UScalar.eq_of_val_eq
      change (BitVec.setWidth 32 (18#usize).bv).toNat = 18
      rw [BitVec.toNat_setWidth, show (18#usize).bv.toNat = 18 from rfl]
    rw [hc]
    rfl
  have hsub : Std.U32.wrapping_sub 262144#u32 1#u32 = 262143#u32 := rfl
  unfold poly18 module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_30UInt_31UInt_32UInt_33UInt_34UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_41UInt_42UInt_43UInt_44UInt_45UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_46UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    typenum.uint.UInt_30.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_46.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp [ElemBaseField.new, lift, hadd, hsh, hsub, hd, Mono.ha_as_slice, hr, Mono.identity_mut]

end MlRelease.DecodeStrict
