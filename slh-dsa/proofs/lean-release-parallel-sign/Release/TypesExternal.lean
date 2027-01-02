module
public import Aeneas
@[expose] public section

namespace slh_dsa_gate_b

/-- The monomorphic cell in the CPUID cache stores a single byte. -/
structure core.cell.UnsafeCell where
  val : Aeneas.Std.U8

/-- Keep the numeric value; serialize in big-endian order at the byte view. -/
structure zerocopy.byteorder.U32 where
  val : Aeneas.Std.U32

structure zerocopy.byteorder.U64 where
  val : Aeneas.Std.U64

/-- Preserve the explicit Global parameter used by this extraction.
    The logical vector records elements, not allocation capacity. -/
abbrev alloc.vec.Vec (α : Type) (_allocator : Type) := Aeneas.Std.alloc.vec.Vec α

end slh_dsa_gate_b
