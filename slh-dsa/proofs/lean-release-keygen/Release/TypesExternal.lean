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

end slh_dsa_gate_b
