import Release.Funs
import Spec.Fips205

open Aeneas Aeneas.Std Result slh_dsa_gate_b
open Spec.Fips205


namespace SlhSignRelease

def bytes (s : Slice U8) : Bytes := s.val.map fun x => UInt8.ofBitVec x.bv

def framed (msg ctx : Slice U8) : Slice (Slice (Slice U8)) :=
  let len := UScalar.cast .U8 ctx.len
  Array.to_slice (Array.make 2#usize [
    Array.to_slice (Array.make 3#usize [
      Array.to_slice (Array.make 1#usize [0#u8]),
      Array.to_slice (core.num.U8.to_be_bytes len), ctx]),
    Array.to_slice (Array.make 1#usize [msg])])

/-- The two nested slices supply exactly Algorithm 22's message bytes. -/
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

end SlhSignRelease
