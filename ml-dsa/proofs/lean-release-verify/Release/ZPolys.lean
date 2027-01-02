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

noncomputable abbrev poly18 := module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_73UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_80UInt_81UInt_82UInt_83UInt_84UInt_85UInt_86UInt_87UInt_38UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_88UInt_89UInt_90UInt_91UInt_92UInt_93UInt_94UInt_95UInt_96UInt_24UInt_25UInt_26UInt_21UInt_22UInt_23UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack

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
  unfold poly18 module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_73UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_80UInt_81UInt_82UInt_83UInt_84UInt_85UInt_86UInt_87UInt_38UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_88UInt_89UInt_90UInt_91UInt_92UInt_93UInt_94UInt_95UInt_96UInt_24UInt_25UInt_26UInt_21UInt_22UInt_23UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_88.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp [ElemBaseField.new, lift, hadd, hsh, hsub, hd, Mono.ha_as_slice, hr, Mono.identity_mut]

end MlRelease.DecodeStrict
