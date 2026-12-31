import MlDsaGateA.Keys
import MlDsaGateA.Norm

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ml_dsa_gate_a
set_option linter.concreteInstances false

/-- The z fold of FIPS 204 sigDecode. -/
def zFold (p : Spec.Fips204.Params) (bytes : List UInt8) (k : Nat) :=
  (List.range k).foldl (fun acc j =>
    match acc with
    | none => none
    | some zs =>
      match Spec.Fips204.bitUnpackZPoly p bytes.toArray (p.lambdaBytes + j * p.zPolyBytes) with
      | none => none
      | some poly => some (zs.push poly)) (some (#[] : _root_.Array (_root_.Array Int)))

/-- Rust enforces the verification norm bound during decoding. -/
def checked (p : Spec.Fips204.Params) (bytes : List UInt8) :=
  (Spec.Fips204.decodeSig p bytes).filter (fun s => Spec.Fips204.checkZBound p s.z)

theorem decode_fields (p : Spec.Fips204.Params) (bytes : List UInt8) (hlen : bytes.length = p.sigBytes)
    (z : _root_.Array (_root_.Array Int)) (hz : zFold p bytes p.l = some z) :
    checked p bytes =
      ((Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes))).map
        (fun h => (⟨bytes.take p.lambdaBytes, z, h⟩ : Spec.Fips204.Signature))).filter
          (fun s => Spec.Fips204.checkZBound p s.z) := by
  unfold checked Spec.Fips204.decodeSig
  rw [ite_eq_right (not_not.mpr hlen)]
  change Option.filter _ (match zFold p bytes p.l with
      | none => none
      | some zv =>
        match Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes)) with
        | none => none
        | some h => some (⟨bytes.take p.lambdaBytes,zv,h⟩ : Spec.Fips204.Signature)) = _
  rw [hz]
  cases Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes)) <;> rfl

/-- Obligations at the polynomial vector boundary, independent of hint handling
and of the strict norm check. -/
def ZAgreement {n w : Usize} (p : Spec.Fips204.Params)
    (decode : Array Std.U8 w → Result (Vec n)) : Prop :=
  ∀ (enc : Array Std.U8 w) (bytes : List UInt8), bytes.length = p.sigBytes →
    wire enc = (bytes.drop p.lambdaBytes).take (p.l * p.zPolyBytes) →
    ∃ v, decode enc = ok v ∧ (∀ x ∈ v.val, canonicalPoly x) ∧
      zFold p bytes p.l = some (zView v.val)

variable [calls : Calls]

def sigView44 (sig : ml_dsa.Signature) : Spec.Fips204.Signature :=
  ⟨wire sig.c_tilde, zView sig.z.inner.val, rowsView sig.h.inner.val⟩

omit calls in
theorem bound44 : ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 130994#u32 := by
  unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    ml_dsa.param.ParameterSet.BETA.default typenum.uint.UInt_119.Insts.TypenumMarker_traitsUnsigned.U32 typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.U32
    ml_dsa.MlDsa44.Insts.Ml_dsaParamParameterSet.TAU
  simp only [lift, bind_ok]
  have hcast : UScalar.cast .U32 39#usize = 39#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (39#usize).bv).toNat = 39
    rw [BitVec.toNat_setWidth, show (39#usize).bv.toNat = 39 from rfl]
  rw [hcast, show (39#u32 * 2#u32 : Result Std.U32) = ok 78#u32 from rfl,
    bind_ok]
  rfl

theorem sig44_from_z (hz : ZAgreement (n := 4#usize) Spec.Fips204.mlDsa44
    ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.decode_z) (a : Array Std.U8 2420#usize) :
    ∃ o, ml_dsa.SignatureMlDsa44.decode a = ok o ∧ o.map sigView44 = checked Spec.Fips204.mlDsa44 (wire a) := by
  obtain ⟨cz, hints, h1, hcz, hh⟩ := split_eq (m := 2336#usize) (k := 84#usize) a (by decide)
  obtain ⟨ct, z, h2, hct, hze⟩ := split_eq (m := 32#usize) (k := 2304#usize) cz (by decide)
  have hlen : (wire a).length = Spec.Fips204.mlDsa44.sigBytes := by
    simp only [wire, List.length_map, a.property]; rfl
  have hct' : wire ct = (wire a).take Spec.Fips204.mlDsa44.lambdaBytes := by
    rw [wire, hct, hcz, List.take_take, List.map_take]
    rfl
  have hh' : wire hints = (wire a).drop (Spec.Fips204.mlDsa44.lambdaBytes +
      Spec.Fips204.mlDsa44.l * Spec.Fips204.mlDsa44.zPolyBytes) := by
    rw [wire, hh, List.map_drop]; rfl
  have hz' : wire z = ((wire a).drop Spec.Fips204.mlDsa44.lambdaBytes).take
      (Spec.Fips204.mlDsa44.l * Spec.Fips204.mlDsa44.zPolyBytes) := by
    rw [wire, hze, hcz, List.drop_take, List.map_take, List.map_drop]; rfl
  obtain ⟨v, hdec, hcan, hfold⟩ := hz z (wire a) hlen hz'
  obtain ⟨o, he, hv⟩ := hint44_refines hints
  have hnorm := norm44 v 130994#u32 hcan (by decide) (by decide)
  have hb := bound_eq Spec.Fips204.mlDsa44 130994#u32 rfl v.val (by rw [v.property]; rfl)
  rw [decode_fields _ _ hlen _ hfold, ← hh', ← hv, ← hct']
  unfold ml_dsa.SignatureMlDsa44.decode ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.split_sig
    hybrid_array.Array_1U8UInt_11UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B1B1B1B0B1B0B0.split_ref
    hybrid_array.Array_24U8UInt_100UInt_101UInt_102UInt_103UInt_104UInt_105UInt_55UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B0B1B0B0B0B0B0.split_ref
    module_lattice.maybe_box.MaybeBoxVectorBaseFieldUInt_20UInt_9UInt_10UTermB1B0B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new
    module_lattice.maybe_box.MaybeBox.Insts.CoreOpsDerefDeref.deref
  cases o <;> cases hn : v.val.all (goodPoly 130994#u32) <;> simp [h1, h2, ha_clone_u8_ok, hdec, he, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, optionBranch,
    optionResidual, bound44, hnorm, hb, hn, sigView44, Option.filter]

def sigView65 (sig : ml_dsa.Signature_1) : Spec.Fips204.Signature :=
  ⟨wire sig.c_tilde, zView sig.z.inner.val, rowsView sig.h.inner.val⟩

omit calls in
theorem bound65 : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524092#u32 := by
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    ml_dsa.param.ParameterSet.BETA_1.default typenum.uint.UInt_136.Insts.TypenumMarker_traitsUnsigned.U32 typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.U32
    ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU
  simp only [lift, bind_ok]
  have hcast : UScalar.cast .U32 49#usize = 49#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (49#usize).bv).toNat = 49
    rw [BitVec.toNat_setWidth, show (49#usize).bv.toNat = 49 from rfl]
  rw [hcast, show (49#u32 * 4#u32 : Result Std.U32) = ok 196#u32 from rfl,
    bind_ok]
  rfl

theorem sig65_from_z (hz : ZAgreement (n := 5#usize) Spec.Fips204.mlDsa65
    ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z) (a : Array Std.U8 3309#usize) :
    ∃ o, ml_dsa.Signature_1MlDsa65.decode a = ok o ∧ o.map sigView65 = checked Spec.Fips204.mlDsa65 (wire a) := by
  obtain ⟨cz, hints, h1, hcz, hh⟩ := split_eq (m := 3248#usize) (k := 61#usize) a (by decide)
  obtain ⟨ct, z, h2, hct, hze⟩ := split_eq (m := 48#usize) (k := 3200#usize) cz (by decide)
  have hlen : (wire a).length = Spec.Fips204.mlDsa65.sigBytes := by
    simp only [wire, List.length_map, a.property]; rfl
  have hct' : wire ct = (wire a).take Spec.Fips204.mlDsa65.lambdaBytes := by
    rw [wire, hct, hcz, List.take_take, List.map_take]
    rfl
  have hh' : wire hints = (wire a).drop (Spec.Fips204.mlDsa65.lambdaBytes +
      Spec.Fips204.mlDsa65.l * Spec.Fips204.mlDsa65.zPolyBytes) := by
    rw [wire, hh, List.map_drop]; rfl
  have hz' : wire z = ((wire a).drop Spec.Fips204.mlDsa65.lambdaBytes).take
      (Spec.Fips204.mlDsa65.l * Spec.Fips204.mlDsa65.zPolyBytes) := by
    rw [wire, hze, hcz, List.drop_take, List.map_take, List.map_drop]; rfl
  obtain ⟨v, hdec, hcan, hfold⟩ := hz z (wire a) hlen hz'
  obtain ⟨o, he, hv⟩ := hint65_refines hints
  have hnorm := norm65 v 524092#u32 hcan (by decide) (by decide)
  have hb := bound_eq Spec.Fips204.mlDsa65 524092#u32 rfl v.val (by rw [v.property]; rfl)
  rw [decode_fields _ _ hlen _ hfold, ← hh', ← hv, ← hct']
  unfold ml_dsa.Signature_1MlDsa65.decode ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig
    hybrid_array.Array_3U8UInt_31UInt_32UInt_33UInt_34UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_30UInt_10UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
    hybrid_array.Array_32U8UInt_128UInt_129UInt_130UInt_131UInt_132UInt_133UInt_88UInt_38UInt_39UInt_40UInt_30UInt_10UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    module_lattice.maybe_box.MaybeBox_6Vector_2BaseFieldUInt_8UInt_9UInt_10UTermB1B0B1UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new
    module_lattice.maybe_box.MaybeBox_6.Insts.CoreOpsDerefDeref.deref
  cases o <;> cases hn : v.val.all (goodPoly 524092#u32) <;> simp [h1, h2, ha_clone_u8_ok, hdec, he, core.option.Option.Insts.CoreOpsTry_traitTry.branch_1, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_1, optionBranch,
    optionResidual, bound65, hnorm, hb, hn, sigView65, Option.filter]

def sigView87 (sig : ml_dsa.Signature_2) : Spec.Fips204.Signature :=
  ⟨wire sig.c_tilde, zView sig.z.inner.val, rowsView sig.h.inner.val⟩

omit calls in
theorem bound87 : ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524168#u32 := by
  unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    ml_dsa.param.ParameterSet.BETA_2.default typenum.uint.UInt_136.Insts.TypenumMarker_traitsUnsigned.U32 typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.U32
    ml_dsa.MlDsa87.Insts.Ml_dsaParamParameterSet.TAU
  simp only [lift, bind_ok]
  have hcast : UScalar.cast .U32 60#usize = 60#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (60#usize).bv).toNat = 60
    rw [BitVec.toNat_setWidth, show (60#usize).bv.toNat = 60 from rfl]
  rw [hcast, show (60#u32 * 2#u32 : Result Std.U32) = ok 120#u32 from rfl,
    bind_ok]
  rfl

theorem sig87_from_z (hz : ZAgreement (n := 7#usize) Spec.Fips204.mlDsa87
    ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.decode_z) (a : Array Std.U8 4627#usize) :
    ∃ o, ml_dsa.Signature_2MlDsa87.decode a = ok o ∧ o.map sigView87 = checked Spec.Fips204.mlDsa87 (wire a) := by
  obtain ⟨cz, hints, h1, hcz, hh⟩ := split_eq (m := 4544#usize) (k := 83#usize) a (by decide)
  obtain ⟨ct, z, h2, hct, hze⟩ := split_eq (m := 64#usize) (k := 4480#usize) cz (by decide)
  have hlen : (wire a).length = Spec.Fips204.mlDsa87.sigBytes := by
    simp only [wire, List.length_map, a.property]; rfl
  have hct' : wire ct = (wire a).take Spec.Fips204.mlDsa87.lambdaBytes := by
    rw [wire, hct, hcz, List.take_take, List.map_take]
    rfl
  have hh' : wire hints = (wire a).drop (Spec.Fips204.mlDsa87.lambdaBytes +
      Spec.Fips204.mlDsa87.l * Spec.Fips204.mlDsa87.zPolyBytes) := by
    rw [wire, hh, List.map_drop]; rfl
  have hz' : wire z = ((wire a).drop Spec.Fips204.mlDsa87.lambdaBytes).take
      (Spec.Fips204.mlDsa87.l * Spec.Fips204.mlDsa87.zPolyBytes) := by
    rw [wire, hze, hcz, List.drop_take, List.map_take, List.map_drop]; rfl
  obtain ⟨v, hdec, hcan, hfold⟩ := hz z (wire a) hlen hz'
  obtain ⟨o, he, hv⟩ := hint87_refines hints
  have hnorm := norm87 v 524168#u32 hcan (by decide) (by decide)
  have hb := bound_eq Spec.Fips204.mlDsa87 524168#u32 rfl v.val (by rw [v.property]; rfl)
  rw [decode_fields _ _ hlen _ hfold, ← hh', ← hv, ← hct']
  unfold ml_dsa.Signature_2MlDsa87.decode ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.split_sig
    hybrid_array.Array_5U8UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_55UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B0B0B0B1B0B0B1B1.split_ref
    hybrid_array.Array_40U8UInt_141UInt_142UInt_143UInt_144UInt_145UInt_146UInt_147UInt_97UInt_98UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B1B1B1B0B0B0B0B0B0.split_ref
    module_lattice.maybe_box.MaybeBox_10Vector_4BaseFieldUInt_29UInt_30UInt_10UTermB1B1B1UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new
    module_lattice.maybe_box.MaybeBox_10.Insts.CoreOpsDerefDeref.deref
  cases o <;> cases hn : v.val.all (goodPoly 524168#u32) <;> simp [h1, h2, ha_clone_u8_ok, hdec, he, core.option.Option.Insts.CoreOpsTry_traitTry.branch_2, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_2, optionBranch,
    optionResidual, bound87, hnorm, hb, hn, sigView87, Option.filter]

end MlDsaGateA.DecodeStrict
