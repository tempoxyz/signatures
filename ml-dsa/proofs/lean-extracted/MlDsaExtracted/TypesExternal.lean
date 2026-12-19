-- Pure transparent Lean 4 definitions for external types used by MlDsaExtracted.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

namespace ml_dsa_extract_harness

/-- `sponge_cursor::SpongeCursor<136>`: byte position in the 136-byte SHAKE256 rate. -/
structure sponge_cursor.SpongeCursor where
  pos : Nat
  deriving DecidableEq

/-- `sponge_cursor::SpongeCursor<168>`: byte position in the 168-byte SHAKE128 rate. -/
structure sponge_cursor.SpongeCursor_1 where
  pos : Nat
  deriving DecidableEq

/-- `core::cell::UnsafeCell<Align1<u8>>` (used by cpufeatures Once-init cache). -/
structure core.cell.UnsafeCell where
  val : Std.U8
  deriving DecidableEq

/-- `core::array::iter::IntoIter<__m256i, 8>` -/
structure core.array.iter.IntoIter where
  rem : List CoreArch.core.core_arch.x86.__m256i

/-- `core::array::iter::IntoIter<&[u8; 640], 5>` -/
structure core.array.iter.IntoIter_1 where
  rem : List (Array Std.U8 640#usize)

/-- `core::array::iter::IntoIter<u32, 256>` -/
structure core.array.iter.IntoIter_2 where
  rem : List Std.U32

end ml_dsa_extract_harness
