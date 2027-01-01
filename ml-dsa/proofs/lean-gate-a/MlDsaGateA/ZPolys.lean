import MlDsaGateA.ZLoops
import MlDsaGateA.Canonical

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra
set_option linter.concreteInstances false

def PolyAgreement {w : Usize} (p : Spec.Fips204.Params)
    (decode : Array Std.U8 w → Result Polynomial) : Prop :=
  ∀ (enc : Array Std.U8 w) (ys : List UInt8) (off : Nat),
    enc.val.map byte = (ys.drop off).take p.zPolyBytes → off + p.zPolyBytes ≤ ys.length →
    ∃ res, decode enc = ok res ∧ canonicalPoly res ∧
      Spec.Fips204.bitUnpackZPoly p ys.toArray off = some (res.val.map center).toArray

theorem poly_default : ∃ v, Polynomial.Insts.CoreDefaultDefault.default = ok v := by
  simp [Polynomial.Insts.CoreDefaultDefault.default, Mono.ha_default, Mono.MonoDefault.default, Elem]

variable [calls : Calls]

noncomputable abbrev poly18 := module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack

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
    simp only [Mono.u32_ct_lt, Mono.u32_ct_select, bind_ok, show (262143#u32).val < (8380417#u32).val by decide, decide_true, ↓reduceIte]
    rfl
  have hsh : Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 18#usize) = 262144#u32 := by
    have hc : UScalar.cast .U32 18#usize = 18#u32 := by
      apply UScalar.eq_of_val_eq
      change (BitVec.setWidth 32 (18#usize).bv).toNat = 18
      rw [BitVec.toNat_setWidth, show (18#usize).bv.toNat = 18 from rfl]
    rw [hc]
    rfl
  have hsub : Std.U32.wrapping_sub 262144#u32 1#u32 = 262143#u32 := rfl
  unfold poly18 module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    typenum.uint.UInt_106.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_119.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp [ElemBaseField.new, lift, hadd, hsh, hsub, hd, Mono.ha_as_slice, hr,
    ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut]

noncomputable abbrev poly20 := module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack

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
    simp only [Mono.u32_ct_lt, Mono.u32_ct_select, bind_ok, show (1048575#u32).val < (8380417#u32).val by decide, decide_true, ↓reduceIte]
    rfl
  have hsh : Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 20#usize) = 1048576#u32 := by
    have hc : UScalar.cast .U32 20#usize = 20#u32 := by
      apply UScalar.eq_of_val_eq
      change (BitVec.setWidth 32 (20#usize).bv).toNat = 20
      rw [BitVec.toNat_setWidth, show (20#usize).bv.toNat = 20 from rfl]
    rw [hc]
    rfl
  have hsub : Std.U32.wrapping_sub 1048576#u32 1#u32 = 1048575#u32 := rfl
  unfold poly20 module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_134UInt_135UInt_106UInt_107UInt_108UInt_109UInt_110UInt_111UInt_112UInt_113UInt_114UInt_115UInt_116UInt_117UInt_118UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_136UInt_137UInt_119UInt_120UInt_121UInt_122UInt_123UInt_124UInt_125UInt_126UInt_127UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    typenum.uint.UInt_134.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_136.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_6.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp [ElemBaseField.new, lift, hadd, hsh, hsub, hd, Mono.ha_as_slice, hr,
    ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut]

end MlDsaGateA.DecodeStrict
