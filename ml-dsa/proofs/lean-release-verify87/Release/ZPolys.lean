import Release.ZLoops
import Release.Signature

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

noncomputable abbrev poly20 := module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_73UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_80UInt_81UInt_59UInt_60UInt_61UInt_62UInt_63UInt_64UInt_65UInt_29UInt_30UInt_11UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_82UInt_83UInt_84UInt_85UInt_86UInt_87UInt_88UInt_89UInt_90UInt_48UInt_49UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack

theorem poly20_eq (p : Spec.Fips204.Params) (hg : p.gamma1 = 524288) :
    PolyAgreement p poly20 := by
  intro enc ys off he hl
  have h : ZLayout p 20#usize 10#usize 1048575#u64 524288#u32 := by
    constructor <;> simp [hg, Spec.Fips204.Params.zBits]
  obtain ⟨out,hd⟩ := poly_default
  obtain ⟨res,hr,hv⟩ := z_poly_eq h enc.to_slice ys off (by simpa using he) hl out
  refine ⟨res,?_,hv⟩
  have hadd : Elem.Insts.CoreOpsArithAddElemBaseField.add 524287#u32 524288#u32 = ok 1048575#u32 := by
    unfold Elem.Insts.CoreOpsArithAddElemBaseField.add
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.small_reduce
      ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    obtain ⟨x,hx,hv⟩ := u32_add_ok 524287#u32 524288#u32 (by decide)
    have heq : x = 1048575#u32 := UScalar.eq_of_val_eq hv
    subst x
    unfold Mono.u32_add
    rw [hx, bind_ok]
    have lt : U32.Insts.CtutilsTraitsCt_ltCtLt.ct_lt 1048575#u32 8380417#u32 =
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
  have hsh : Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 20#usize) = 1048576#u32 := by
    have hc : UScalar.cast .U32 20#usize = 20#u32 := by
      apply UScalar.eq_of_val_eq
      change (BitVec.setWidth 32 (20#usize).bv).toNat = 20
      rw [BitVec.toNat_setWidth, show (20#usize).bv.toNat = 20 from rfl]
    rw [hc]
    rfl
  have hsub : Std.U32.wrapping_sub 1048576#u32 1#u32 = 1048575#u32 := rfl
  unfold poly20 module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_73UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_80UInt_81UInt_59UInt_60UInt_61UInt_62UInt_63UInt_64UInt_65UInt_29UInt_30UInt_11UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_82UInt_83UInt_84UInt_85UInt_86UInt_87UInt_88UInt_89UInt_90UInt_48UInt_49UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_82.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp [ElemBaseField.new, lift, hadd, hsh, hsub, hd, Mono.ha_as_slice, hr, Mono.identity_mut]

end MlRelease.DecodeStrict
