import MlDsaGateA.T1

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a module_lattice.algebra
set_option linter.concreteInstances false


theorem vec_default {n : Usize} : ∃ v : Vec n, Mono.ha_default = ok v := by
  simp [Mono.ha_default, Mono.MonoDefault.default, Polynomial, Elem]

theorem vec_spec {n w : Usize} (a : Array Std.U8 w) (p : Spec.Fips204.Params)
    (hw : w.val = p.pkBytes) (hn : n.val = p.k)
    (rho : Array Std.U8 32#usize) (hr : rho.val = a.val.take 32) (v : Vec n)
    (hv : ∀ j, (hj : j < n.val) →
        coeffs (v.val[j]'(by rw [v.property]; exact hj)) =
          Spec.Fips204.simpleBitUnpack10 (wire a).toArray (32 + 320*j)) :
    Spec.Fips204.decodePk p (wire a) = some ⟨wire rho, (v.val.map coeffs).toArray⟩ := by
  have hlen : (wire a).length = p.pkBytes := by simp [wire, a.property, hw]
  have h1 : (wire a).take 32 = wire rho := by simp [wire, hr]
  unfold Spec.Fips204.decodePk
  rw [ite_eq_right (by exact not_not.mpr hlen), h1]
  simp only [Option.some.injEq, Spec.Fips204.PublicKey.mk.injEq, true_and]
  apply _root_.Array.ext
  · simp [v.property, hn]
  · intro i hi hj
    simp only [_root_.Array.getElem_ofFn, List.getElem_toArray, List.getElem_map]
    exact (hv i (by simpa [v.property] using hj)).symm


variable [calls : Calls]

theorem t1_44 (enc : Array Std.U8 1280#usize) (ys : List UInt8)
    (he : enc.val.map byte = ys.drop 32) (hlen : ys.length = 1312) :
    ∃ v, ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok v ∧
      ∀ j, (hj : j < (4#usize).val) →
        coeffs (v.val[j]'(by rw [v.property]; exact hj)) =
          Spec.Fips204.simpleBitUnpack10 ys.toArray (32 + 320*j) := by
  obtain ⟨out, hd⟩ := vec_default (n := 4#usize)
  obtain ⟨v, hv, hspec⟩ := vector_loop (n := 4#usize) enc ys (by decide) (by decide) he hlen
    (ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body enc)
    (fun i out h => by
      simp [ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body, range_next_ge i 4#usize h])
    (fun i i' out hil a b s poly hn ha hb hs hpoly => by
      unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body
      have hm := ha_index_mut_ok out i hil
      simp [hn, ha, hb, lift, hs, hm,
        ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut, hpoly])
    4 0#usize rfl out (by simp)
  refine ⟨v, ?_, hspec⟩
  have hk : typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by unfold typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  unfold ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1
    module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default
    ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop
  simp [hk, hd, Mono.range_into_iter]
  exact hv

def keyView44 (pk : ml_dsa.verifying.VerifyingKey) : Spec.Fips204.PublicKey :=
  ⟨wire pk.rho, (pk.t1.inner.val.map coeffs).toArray⟩

/-- The projection does not depend on the cached matrix, transform or digest.
It is specified on every normal return, for arbitrary cache operations. -/
theorem key44_refines (a : Array Std.U8 1312#usize) (pk : ml_dsa.verifying.VerifyingKey)
    (h : ml_dsa.verifying.VerifyingKeyMlDsa44.decode a = ok pk) :
    Spec.Fips204.decodePk Spec.Fips204.mlDsa44 (wire a) = some (keyView44 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 1280#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 1312 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_44 enc (wire a) henc hlen
  have hv' := vec_spec a Spec.Fips204.mlDsa44 rfl (n := 4#usize) rfl rho hr v hcoeff
  unfold ml_dsa.verifying.VerifyingKeyMlDsa44.decode ml_dsa.MlDsa44.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B0B0B0B0B0.split_ref at h
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok] at h
  obtain ⟨⟨mat,tr⟩, _, hnew⟩ := bind_eq_ok h
  unfold ml_dsa.verifying.VerifyingKeyMlDsa44.new at hnew
  obtain ⟨cache, _, hpk⟩ := bind_eq_ok hnew
  simp only [module_lattice.maybe_box.MaybeBoxVectorBaseFieldUInt_20UInt_9UInt_10UTermB1B0B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_1PrecomputedValuesMlDsa44.new, bind_ok, Result.ok.injEq] at hpk
  subst pk
  exact hv'


theorem t1_65 (enc : Array Std.U8 1920#usize) (ys : List UInt8)
    (he : enc.val.map byte = ys.drop 32) (hlen : ys.length = 1952) :
    ∃ v, ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok v ∧
      ∀ j, (hj : j < (6#usize).val) →
        coeffs (v.val[j]'(by rw [v.property]; exact hj)) =
          Spec.Fips204.simpleBitUnpack10 ys.toArray (32 + 320*j) := by
  obtain ⟨out, hd⟩ := vec_default (n := 6#usize)
  obtain ⟨v, hv, hspec⟩ := vector_loop (n := 6#usize) enc ys (by decide) (by decide) he hlen
    (ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body enc)
    (fun i out h => by
      simp [ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body, range_next_ge i 6#usize h])
    (fun i i' out hil a b s poly hn ha hb hs hpoly => by
      unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body
      have hm := ha_index_mut_ok out i hil
      simp [hn, ha, hb, lift, hs, hm,
        ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut, hpoly])
    6 0#usize rfl out (by simp)
  refine ⟨v, ?_, hspec⟩
  have hk : typenum.uint.UInt_40.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by unfold typenum.uint.UInt_40.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1
    module_lattice.algebra.Vector_1.Insts.CoreDefaultDefault.default
    ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop
  simp [hk, hd, Mono.range_into_iter]
  exact hv

def keyView65 (pk : ml_dsa.verifying.VerifyingKey_1) : Spec.Fips204.PublicKey :=
  ⟨wire pk.rho, (pk.t1.inner.val.map coeffs).toArray⟩

/-- The projection does not depend on the cached matrix, transform or digest.
It is specified on every normal return, for arbitrary cache operations. -/
theorem key65_refines (a : Array Std.U8 1952#usize) (pk : ml_dsa.verifying.VerifyingKey_1)
    (h : ml_dsa.verifying.VerifyingKey_1MlDsa65.decode a = ok pk) :
    Spec.Fips204.decodePk Spec.Fips204.mlDsa65 (wire a) = some (keyView65 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 1920#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 1952 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_65 enc (wire a) henc hlen
  have hv' := vec_spec a Spec.Fips204.mlDsa65 rfl (n := 6#usize) rfl rho hr v hcoeff
  unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.decode ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.Array_2U8UInt_21UInt_22UInt_23UInt_24UInt_25UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref at h
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok] at h
  obtain ⟨⟨mat,tr⟩, _, hnew⟩ := bind_eq_ok h
  unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.new at hnew
  obtain ⟨cache, _, hpk⟩ := bind_eq_ok hnew
  simp only [module_lattice.maybe_box.MaybeBox_3Vector_1BaseFieldUInt_40UInt_30UInt_10UTermB1B1B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_4PrecomputedValues_1MlDsa65.new, bind_ok, Result.ok.injEq] at hpk
  subst pk
  exact hv'


theorem t1_87 (enc : Array Std.U8 2560#usize) (ys : List UInt8)
    (he : enc.val.map byte = ys.drop 32) (hlen : ys.length = 2592) :
    ∃ v, ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok v ∧
      ∀ j, (hj : j < (8#usize).val) →
        coeffs (v.val[j]'(by rw [v.property]; exact hj)) =
          Spec.Fips204.simpleBitUnpack10 ys.toArray (32 + 320*j) := by
  obtain ⟨out, hd⟩ := vec_default (n := 8#usize)
  obtain ⟨v, hv, hspec⟩ := vector_loop (n := 8#usize) enc ys (by decide) (by decide) he hlen
    (ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body enc)
    (fun i out h => by
      simp [ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body, range_next_ge i 8#usize h])
    (fun i i' out hil a b s poly hn ha hb hs hpoly => by
      unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop.body
      have hm := ha_index_mut_ok out i hil
      simp [hn, ha, hb, lift, hs, hm,
        ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut, hpoly])
    8 0#usize rfl out (by simp)
  refine ⟨v, ?_, hspec⟩
  have hk : typenum.uint.UInt_58.Insts.TypenumMarker_traitsUnsigned.USIZE = 8#usize := by unfold typenum.uint.UInt_58.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1
    module_lattice.algebra.Vector_3.Insts.CoreDefaultDefault.default
    ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1_loop
  simp [hk, hd, Mono.range_into_iter]
  exact hv

def keyView87 (pk : ml_dsa.verifying.VerifyingKey_2) : Spec.Fips204.PublicKey :=
  ⟨wire pk.rho, (pk.t1.inner.val.map coeffs).toArray⟩

/-- The projection does not depend on the cached matrix, transform or digest.
It is specified on every normal return, for arbitrary cache operations. -/
theorem key87_refines (a : Array Std.U8 2592#usize) (pk : ml_dsa.verifying.VerifyingKey_2)
    (h : ml_dsa.verifying.VerifyingKey_2MlDsa87.decode a = ok pk) :
    Spec.Fips204.decodePk Spec.Fips204.mlDsa87 (wire a) = some (keyView87 pk) := by
  obtain ⟨rho,enc,hs,hr,he⟩ := split_eq (m := 32#usize) (k := 2560#usize) a (by decide)
  have henc : enc.val.map byte = (wire a).drop 32 := by simp [wire, he]
  have hlen : (wire a).length = 2592 := by simp [wire, a.property]
  obtain ⟨v,hv,hcoeff⟩ := t1_87 enc (wire a) henc hlen
  have hv' := vec_spec a Spec.Fips204.mlDsa87 rfl (n := 8#usize) rfl rho hr v hcoeff
  unfold ml_dsa.verifying.VerifyingKey_2MlDsa87.decode ml_dsa.MlDsa87.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.Array_4U8UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref at h
  simp [hs, hv, Mono.ha_as_slice, ha_clone_u8_ok] at h
  obtain ⟨⟨mat,tr⟩, _, hnew⟩ := bind_eq_ok h
  unfold ml_dsa.verifying.VerifyingKey_2MlDsa87.new at hnew
  obtain ⟨cache, _, hpk⟩ := bind_eq_ok hnew
  simp only [module_lattice.maybe_box.MaybeBox_7Vector_3BaseFieldUInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0UInt_59UInt_60UInt_61UInt_56UInt_57UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0.new, module_lattice.maybe_box.MaybeBox_8PrecomputedValues_2MlDsa87.new, bind_ok, Result.ok.injEq] at hpk
  subst pk
  exact hv'

end MlDsaGateA.DecodeStrict
