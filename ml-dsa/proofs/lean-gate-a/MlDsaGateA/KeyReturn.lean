import MlDsaGateA.Keys

/-! No failure originates in the wire path: if the two non-wire operations
return values, then the whole extracted constructor returns the FIPS key.
Neither operation needs to meet a functional contract on its output. -/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ml_dsa_gate_a
set_option linter.concreteInstances false
variable [calls : Calls]

theorem key44_returns (a : Array Std.U8 1312#usize) :
    ∃ rho enc t, ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.split_vk a = ok (rho,enc) ∧
      ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t ∧
      Spec.Fips204.decodePk Spec.Fips204.mlDsa44 (wire a) =
        some ⟨wire rho, (t.val.map coeffs).toArray⟩ ∧
      ∀ m tr c, calls.expand44 rho.to_slice a.to_slice = ok (m,tr) →
        calls.cache44 t tr m = ok c →
        ∃ pk, ml_dsa.verifying.VerifyingKeyMlDsa44.decode a = ok pk ∧
          Spec.Fips204.decodePk Spec.Fips204.mlDsa44 (wire a) = some (keyView44 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 1280#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 1312 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_44 enc (wire a) henc hlen
  refine ⟨rho, enc, v, ?_, hv, vec_spec a Spec.Fips204.mlDsa44 rfl (n := 4#usize) rfl rho hr v hcoeff, ?_⟩
  · unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
      hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B0B0B0B0B0.split_ref
    exact hs
  intro m tr c hex hc
  suffices h : ∃ pk, ml_dsa.verifying.VerifyingKeyMlDsa44.decode a = ok pk by
    obtain ⟨pk,hpk⟩ := h
    exact ⟨pk, hpk, key44_refines a pk hpk⟩
  unfold ml_dsa.verifying.VerifyingKeyMlDsa44.decode ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B0B0B0B0B0.split_ref
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok,
    ml_dsa.sampling.expand_a_and_hash_tr, hex,
    ml_dsa.verifying.VerifyingKeyMlDsa44.new,
    ml_dsa.verifying.PrecomputedValuesMlDsa44.precompute, hc,
    module_lattice.maybe_box.MaybeBoxVectorBaseFieldUInt_20UInt_9UInt_10UTermB1B0B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_1PrecomputedValuesMlDsa44.new]

theorem key65_returns (a : Array Std.U8 1952#usize) :
    ∃ rho enc t, ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk a = ok (rho,enc) ∧
      ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t ∧
      Spec.Fips204.decodePk Spec.Fips204.mlDsa65 (wire a) =
        some ⟨wire rho, (t.val.map coeffs).toArray⟩ ∧
      ∀ m tr c, calls.expand65 rho.to_slice a.to_slice = ok (m,tr) →
        calls.cache65 t tr m = ok c →
        ∃ pk, ml_dsa.verifying.VerifyingKey_1MlDsa65.decode a = ok pk ∧
          Spec.Fips204.decodePk Spec.Fips204.mlDsa65 (wire a) = some (keyView65 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 1920#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 1952 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_65 enc (wire a) henc hlen
  refine ⟨rho, enc, v, ?_, hv, vec_spec a Spec.Fips204.mlDsa65 rfl (n := 6#usize) rfl rho hr v hcoeff, ?_⟩
  · unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
      hybrid_array.Array_2U8UInt_21UInt_22UInt_23UInt_24UInt_25UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
    exact hs
  intro m tr c hex hc
  suffices h : ∃ pk, ml_dsa.verifying.VerifyingKey_1MlDsa65.decode a = ok pk by
    obtain ⟨pk,hpk⟩ := h
    exact ⟨pk, hpk, key65_refines a pk hpk⟩
  unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.decode ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.Array_2U8UInt_21UInt_22UInt_23UInt_24UInt_25UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok,
    ml_dsa.sampling.expand_a_and_hash_tr_1, hex,
    ml_dsa.verifying.VerifyingKey_1MlDsa65.new,
    ml_dsa.verifying.PrecomputedValues_1MlDsa65.precompute, hc,
    module_lattice.maybe_box.MaybeBox_3Vector_1BaseFieldUInt_40UInt_30UInt_10UTermB1B1B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_4PrecomputedValues_1MlDsa65.new]

theorem key87_returns (a : Array Std.U8 2592#usize) :
    ∃ rho enc t, ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.split_vk a = ok (rho,enc) ∧
      ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t ∧
      Spec.Fips204.decodePk Spec.Fips204.mlDsa87 (wire a) =
        some ⟨wire rho, (t.val.map coeffs).toArray⟩ ∧
      ∀ m tr c, calls.expand87 rho.to_slice a.to_slice = ok (m,tr) →
        calls.cache87 t tr m = ok c →
        ∃ pk, ml_dsa.verifying.VerifyingKey_2MlDsa87.decode a = ok pk ∧
          Spec.Fips204.decodePk Spec.Fips204.mlDsa87 (wire a) = some (keyView87 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 2560#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 2592 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_87 enc (wire a) henc hlen
  refine ⟨rho, enc, v, ?_, hv, vec_spec a Spec.Fips204.mlDsa87 rfl (n := 8#usize) rfl rho hr v hcoeff, ?_⟩
  · unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
      hybrid_array.Array_4U8UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref
    exact hs
  intro m tr c hex hc
  suffices h : ∃ pk, ml_dsa.verifying.VerifyingKey_2MlDsa87.decode a = ok pk by
    obtain ⟨pk,hpk⟩ := h
    exact ⟨pk, hpk, key87_refines a pk hpk⟩
  unfold ml_dsa.verifying.VerifyingKey_2MlDsa87.decode ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.Array_4U8UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok,
    ml_dsa.sampling.expand_a_and_hash_tr_2, hex,
    ml_dsa.verifying.VerifyingKey_2MlDsa87.new,
    ml_dsa.verifying.PrecomputedValues_2MlDsa87.precompute, hc,
    module_lattice.maybe_box.MaybeBox_7Vector_3BaseFieldUInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_8PrecomputedValues_2MlDsa87.new]

end MlDsaGateA.DecodeStrict
