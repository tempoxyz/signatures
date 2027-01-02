import Release.Funs
import Spec.Fips204

open Aeneas Aeneas.Std ml_dsa_gate_a
namespace MlRelease

/-- The two large parameter sets share the same four-bit rounding path. -/
abbrev params16 := Spec.Fips204.mlDsa65

theorem two_gamma2 : typenum.uint.UInt_49.Insts.TypenumMarker_traitsUnsigned.U32 = 523776#u32 := by
  unfold typenum.uint.UInt_49.Insts.TypenumMarker_traitsUnsigned.U32
  rfl

end MlRelease
