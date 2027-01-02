-- Pure transparent Lean 4 definitions for external types used by SlhDsaGateB.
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

namespace slh_dsa_gate_b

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

end slh_dsa_gate_b
