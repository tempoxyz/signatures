import Release.Funs
import Spec.Fips205

open Aeneas Aeneas.Std Result slh_dsa_gate_a
open Spec.Fips205
open slh_dsa_gate_a.slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0

namespace SlhRelease

def bytes (s : Slice U8) : Bytes := s.val.map fun x => UInt8.ofBitVec x.bv

def framed (msg ctx : Slice U8) : Slice (Slice (Slice U8)) :=
  let len := UScalar.cast .U8 ctx.len
  Array.to_slice (Array.make 2#usize [
    Array.to_slice (Array.make 3#usize [
      Array.to_slice (Array.make 1#usize [0#u8]),
      Array.to_slice (core.num.U8.to_be_bytes len), ctx]),
    Array.to_slice (Array.make 1#usize [msg])])

/-- Reduction of the release harness through both public and raw context wrappers. -/
theorem verify_context (vk : slh_dsa.verifying_key.VerifyingKey) (msg ctx : Slice U8)
    (sig : slh_dsa.signature_encoding.Signature) :
    slh_dsa_gate_a.verify vk msg ctx sig =
      if ctx.val.length > 255 then ok (.Err ())
      else raw_slh_verify_internal vk (framed msg ctx) sig := by
  unfold slh_dsa_gate_a.verify try_verify_with_context raw_try_verify_with_context
  have hlen : ctx.len.val = ctx.val.length := by simp [Slice.len]
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar,
    hlen, hmax, signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]
  split <;> split <;> try omega
  · simp only [bind_ok]
    rfl
  · simp only [bind_ok]

/-- The two nested slices supply exactly Algorithm 24's message bytes. -/
theorem framed_bytes (msg ctx : Slice U8) :
    (framed msg ctx).val.flatMap (fun group => group.val.flatMap bytes) =
      [0, UInt8.ofNat (bytes ctx).length] ++ bytes ctx ++ bytes msg := by
  have be (x : U8) : (core.num.U8.to_be_bytes x).val = [x] := by
    simp [core.num.U8.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]
  simp only [framed, Array.to_slice, Slice.from_val, Array.make, Array.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, bytes, be, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.length_map]
  have he : U8.bv (UScalar.cast .U8 ctx.len) = BitVec.ofNat 8 ctx.val.length := by
    apply BitVec.eq_of_toNat_eq
    simp [U8.bv, UScalar.cast, BitVec.toNat_setWidth, Slice.len]
  rw [he]
  rfl

theorem verify_rejects_long_context (vk : slh_dsa.verifying_key.VerifyingKey)
    (msg ctx : Slice U8) (sig : slh_dsa.signature_encoding.Signature)
    (pk wireSig : Bytes) (h : 255 < ctx.val.length) :
    slh_dsa_gate_a.verify vk msg ctx sig = ok (.Err ()) ∧
    Spec.Fips205.verify shake_128s pk (bytes msg) (bytes ctx) wireSig = false := by
  have hc : 255 < (bytes ctx).length := by simpa [bytes] using h
  rw [verify_context, ite_eq_left h, Spec.Fips205.verify, ite_eq_left hc]
  exact ⟨rfl, rfl⟩


private def zeroNode : Array U8 16#usize := Array.repeat 16#usize 0#u8

private def zeroSignature : slh_dsa.signature_encoding.Signature where
  randomizer := zeroNode
  fors_sig := Array.repeat 14#usize ⟨zeroNode, Array.repeat 12#usize zeroNode⟩
  ht_sig := Array.repeat 7#usize ⟨Array.repeat 35#usize zeroNode, Array.repeat 9#usize zeroNode⟩

private def longContext : Slice U8 := Slice.from (List.replicate 256 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem reject_256_byte_context :
    slh_dsa_gate_a.verify ⟨zeroNode, zeroNode⟩ (Slice.new U8) longContext zeroSignature =
      ok (.Err ()) := by
  rw [verify_context, ite_eq_left]
  rw [longContext, Slice.from_val, List.length_replicate]
  decide

end SlhRelease
