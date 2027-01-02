import Release.Wire
import Release.Portable

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open Spec.Fips204
open ml_dsa.MlDsa65.Insts

namespace MlRelease

def wire {n : Usize} (a : Array U8 n) : Bytes := a.val.map Wire.byte

theorem verify_overlong (key : Array U8 1952#usize) (msg ctx : Slice U8)
    (sig : Array U8 3309#usize) (hc : 255 < ctx.val.length) :
    verify65 key msg ctx sig =
      ok (verify mlDsa65 (wire key) (Wire.bytes msg) (Wire.bytes ctx) (wire sig)) := by
  have h : ctx.len > 255#usize := by change ctx.len.val > 255; simpa [Slice.len] using hc
  rw [verify65, ml_dsa.verifying.VerifyingKeyMlDsa65.verify_encoded_with_context,
    ite_eq_left h, verify, ite_eq_left (by simpa [Wire.bytes] using hc)]

theorem verify_decode_none (key : Array U8 1952#usize) (msg ctx : Slice U8)
    (sig : Array U8 3309#usize) (h : ml_dsa.SignatureMlDsa65.decode sig = ok none) :
    verify65 key msg ctx sig = ok false := by
  unfold verify65 ml_dsa.verifying.VerifyingKeyMlDsa65.verify_encoded_with_context
  dsimp only
  split
  · rfl
  · rw [h, bind_ok]

theorem split_sig65 (a : Array U8 3309#usize) :
    ∃ c z h, Ml_dsaParamSignatureParams.split_sig a = ok (c, z, h) ∧
      wire c = (wire a).take mlDsa65.lambdaBytes ∧
      wire z = ((wire a).drop mlDsa65.lambdaBytes).take (mlDsa65.l * mlDsa65.zPolyBytes) ∧
      wire h = (wire a).drop (mlDsa65.lambdaBytes + mlDsa65.l * mlDsa65.zPolyBytes) := by
  unfold Ml_dsaParamSignatureParams.split_sig
  simp only [hybrid_array.Array_1U8UInt_11UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref,
    hybrid_array.Array_18U8UInt_64UInt_65UInt_66UInt_67UInt_68UInt_69UInt_44UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref,
    ReleaseAdapters.splitRef, bind_ok]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;>
    simp only [wire, Array.from_val, List.take_take, List.drop_take, List.map_take, List.map_drop] <;> rfl

theorem split_vk65 (a : Array U8 1952#usize) :
    ∃ rho t, Ml_dsaParamVerifyingKeyParams.split_vk a = ok (rho, t) ∧
      wire rho = (wire a).take 32 ∧ wire t = (wire a).drop 32 := by
  unfold Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
    ReleaseAdapters.splitRef
  refine ⟨_, _, rfl, ?_, ?_⟩ <;>
    simp only [wire, Array.from_val, List.map_take, List.map_drop] <;> rfl

theorem bound65 : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524092#u32 := by
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    ml_dsa.param.ParameterSet.BETA.default typenum.uint.UInt_79.Insts.TypenumMarker_traitsUnsigned.U32 typenum.uint.UInt_24.Insts.TypenumMarker_traitsUnsigned.U32
    ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU
  simp only [lift, bind_ok]
  have hcast : UScalar.cast .U32 49#usize = 49#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (49#usize).bv).toNat = 49
    rw [BitVec.toNat_setWidth, show (49#usize).bv.toNat = 49 from rfl]
  rw [hcast, show (49#u32 * 4#u32 : Result Std.U32) = ok 196#u32 from rfl,
    bind_ok]
  rfl

theorem bound_refines :
    ∃ b, Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok b ∧
      b.val = mlDsa65.gamma1 - mlDsa65.beta := ⟨_, bound65, rfl⟩

end MlRelease
