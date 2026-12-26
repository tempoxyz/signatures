-- Pure transparent Lean 4 definitions for external types used by SlhDsaExtracted.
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

namespace slh_dsa_extract_harness

/-- `core::array::iter::IntoIter<&[u8], 1>` as a remaining list of byte slices. -/
structure core.array.iter.IntoIter where
  rem : List (Slice Std.U8)

/-- `core::array::iter::IntoIter<&[u8], 2>` as a remaining list of byte slices. -/
structure core.array.iter.IntoIter_1 where
  rem : List (Slice Std.U8)

/-- `zerocopy::byteorder::U32<BigEndian>`: 4-byte big-endian unsigned integer. -/
structure zerocopy.byteorder.U32 where
  val : Std.U32
  deriving DecidableEq

/-- `zerocopy::byteorder::U64<BigEndian>`: 8-byte big-endian unsigned integer. -/
structure zerocopy.byteorder.U64 where
  val : Std.U64
  deriving DecidableEq

instance : Aeneas.Std.Mono.MonoFrom Std.U32 zerocopy.byteorder.U32 := ⟨fun x => ok { val := x }⟩
instance : Aeneas.Std.Mono.MonoFrom Std.U64 zerocopy.byteorder.U64 := ⟨fun x => ok { val := x }⟩

/-- `sponge_cursor::SpongeCursor<136>`: byte position in the 136-byte SHAKE256 rate. -/
structure sponge_cursor.SpongeCursor where
  pos : Nat
  deriving DecidableEq

end slh_dsa_extract_harness
