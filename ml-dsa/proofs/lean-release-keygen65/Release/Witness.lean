import MlDsaGateB.WitnessFastScheme

namespace MlRelease65.Witness
open Spec.Fips204 MlDsaGateB.WitnessFast
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def zeros : Bytes := List.replicate 32 0

theorem computed : (keyGenF mlDsa65 0).isSome = true := by decide +kernel

private theorem good : Good mlDsa65 := ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem generated : ∃ pk sk, keyGenInternal mlDsa65 zeros = some (pk, sk) := by
  have hk := keyGen_eq mlDsa65 good 0 (Nat.pow_pos (by decide))
  obtain ⟨k, he⟩ := Option.isSome_iff_exists.mp computed
  rw [he, show natToBytesLE 0 32 = zeros by decide] at hk
  exact ⟨_, _, hk⟩

end MlRelease65.Witness
