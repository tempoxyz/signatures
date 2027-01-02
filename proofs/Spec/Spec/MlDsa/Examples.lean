import Spec.MlDsa.WitnessFastScheme

/-!
# Successful first attempts for all three FIPS 204 parameter sets

The numeric check is reduced by the kernel. Its agreement with the byte-level
specification is proved by `check_sound`; no precomputed keys or signatures are assumed.
-/

namespace Spec.MlDsa.WitnessFast

open Spec.Fips204

-- Run the three reductions in sequence to bound peak memory usage.
set_option Elab.async false

theorem check44 : checkF mlDsa44 5 = true := by decide +kernel
theorem check65 : checkF mlDsa65 5 = true := by decide +kernel
theorem check87 : checkF mlDsa87 1 = true := by decide +kernel

end Spec.MlDsa.WitnessFast
