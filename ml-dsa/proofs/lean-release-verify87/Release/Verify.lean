import Release.Wire
import Release.Portable

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open Spec.Fips204
open ml_dsa.MlDsa87.Insts

namespace MlRelease

def wire {n : Usize} (a : Array U8 n) : Bytes := a.val.map Wire.byte

theorem verify_overlong (key : Array U8 2592#usize) (msg ctx : Slice U8)
    (sig : Array U8 4627#usize) (hc : 255 < ctx.val.length) :
    verify87 key msg ctx sig =
      ok (verify mlDsa87 (wire key) (Wire.bytes msg) (Wire.bytes ctx) (wire sig)) := by
  have h : ctx.len > 255#usize := by change ctx.len.val > 255; simpa [Slice.len] using hc
  rw [verify87, ml_dsa.verifying.VerifyingKeyMlDsa87.verify_encoded_with_context,
    ite_eq_left h, verify, ite_eq_left (by simpa [Wire.bytes] using hc)]

theorem verify_decode_none (key : Array U8 2592#usize) (msg ctx : Slice U8)
    (sig : Array U8 4627#usize) (h : ml_dsa.SignatureMlDsa87.decode sig = ok none) :
    verify87 key msg ctx sig = ok false := by
  unfold verify87 ml_dsa.verifying.VerifyingKeyMlDsa87.verify_encoded_with_context
  dsimp only
  split
  · rfl
  · rw [h, bind_ok]

theorem split_sig87 (a : Array U8 4627#usize) :
    ∃ c z h, Ml_dsaParamSignatureParams.split_sig a = ok (c, z, h) ∧
      wire c = (wire a).take mlDsa87.lambdaBytes ∧
      wire z = ((wire a).drop mlDsa87.lambdaBytes).take (mlDsa87.l * mlDsa87.zPolyBytes) ∧
      wire h = (wire a).drop (mlDsa87.lambdaBytes + mlDsa87.l * mlDsa87.zPolyBytes) := by
  unfold Ml_dsaParamSignatureParams.split_sig
  simp only [hybrid_array.Array_1U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_21UInt_22UInt_10UInt_11UTermB1B0B0B1B0B0B0B0B1B0B0B1B1.split_ref,
    hybrid_array.Array_17U8UInt_66UInt_67UInt_68UInt_69UInt_70UInt_71UInt_72UInt_44UInt_45UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B1B1B1B0B0B0B0B0B0.split_ref,
    ReleaseAdapters.splitRef, bind_ok]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;>
    simp only [wire, Array.from_val, List.take_take, List.drop_take, List.map_take, List.map_drop] <;> rfl

theorem split_vk87 (a : Array U8 2592#usize) :
    ∃ rho t, Ml_dsaParamVerifyingKeyParams.split_vk a = ok (rho, t) ∧
      wire rho = (wire a).take 32 ∧ wire t = (wire a).drop 32 := by
  unfold Ml_dsaParamVerifyingKeyParams.split_vk
    hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UInt_11UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref
    ReleaseAdapters.splitRef
  refine ⟨_, _, rfl, ?_, ?_⟩ <;>
    simp only [wire, Array.from_val, List.map_take, List.map_drop] <;> rfl

theorem bound87 : ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524168#u32 := by
  unfold ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    ml_dsa.param.ParameterSet.BETA.default typenum.uint.UInt_82.Insts.TypenumMarker_traitsUnsigned.U32 typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.U32
    ml_dsa.MlDsa87.Insts.Ml_dsaParamParameterSet.TAU
  simp only [lift, bind_ok]
  have hcast : UScalar.cast .U32 60#usize = 60#u32 := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 32 (60#usize).bv).toNat = 60
    rw [BitVec.toNat_setWidth, show (60#usize).bv.toNat = 60 from rfl]
  rw [hcast, show (60#u32 * 2#u32 : Result Std.U32) = ok 120#u32 from rfl,
    bind_ok]
  rfl

theorem bound_refines :
    ∃ b, Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok b ∧
      b.val = mlDsa87.gamma1 - mlDsa87.beta := ⟨_, bound87, rfl⟩

end MlRelease
