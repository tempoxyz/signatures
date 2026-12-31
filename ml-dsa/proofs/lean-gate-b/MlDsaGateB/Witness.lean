import MlDsaGateB.WitnessFastScheme
import MlDsaGateB.SignCorrect

/-!
# Non-vacuity witnesses for ML-DSA key generation, signing and verification

For each parameter set, key generation from the all-zero seed succeeds, the first signing
attempt (fuel 1, all-zero `rnd`) on a one-byte message succeeds, and the resulting signature
verifies.

* Key generation and signing: `checkF` is a list/number version of both algorithms, proved
  equal to `Spec.Fips204.keyGenInternal` and `Spec.Fips204.signInternal` in
  `MlDsaGateB.WitnessFastScheme` and evaluated here by the Lean kernel.
* Verification: follows from `MlDsaGateB.SignCorrect.sign_correct`, which holds for every key
  pair and signature produced by the specification.
-/

namespace MlDsaGateB.Witness

open MlDsaGateB.WitnessFast MlDsaGateB.SignCorrect

/-- All-zero key generation seed. -/
def xi0 : Spec.Fips204.Bytes := List.replicate 32 (0 : UInt8)

/-- All-zero signing randomness. -/
def rnd0 : Spec.Fips204.Bytes := List.replicate 32 (0 : UInt8)

theorem good44 : Good Spec.Fips204.mlDsa44 := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem good65 : Good Spec.Fips204.mlDsa65 := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem good87 : Good Spec.Fips204.mlDsa87 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem check44 : checkF Spec.Fips204.mlDsa44 0 = true := by decide +kernel
theorem check65 : checkF Spec.Fips204.mlDsa65 0 = true := by decide +kernel
theorem check87 : checkF Spec.Fips204.mlDsa87 1 = true := by decide +kernel

theorem nonvacuous_mlDsa44 : ∃ pk sk sig : Spec.Fips204.Bytes,
    Spec.Fips204.keyGenInternal Spec.Fips204.mlDsa44 xi0 = some (pk, sk) ∧
    Spec.Fips204.signInternal Spec.Fips204.mlDsa44 sk [0] rnd0 1 = some sig ∧
    Spec.Fips204.verifyInternal Spec.Fips204.mlDsa44 pk [0] sig = true := by
  obtain ⟨pk, sk, sig, hk, hs⟩ := check_sound _ good44 0 (by decide) check44
  exact ⟨pk, sk, sig, hk, hs, sign_correct_mlDsa44 _ _ _ _ pk sk sig hk hs⟩

theorem nonvacuous_mlDsa65 : ∃ pk sk sig : Spec.Fips204.Bytes,
    Spec.Fips204.keyGenInternal Spec.Fips204.mlDsa65 xi0 = some (pk, sk) ∧
    Spec.Fips204.signInternal Spec.Fips204.mlDsa65 sk [0] rnd0 1 = some sig ∧
    Spec.Fips204.verifyInternal Spec.Fips204.mlDsa65 pk [0] sig = true := by
  obtain ⟨pk, sk, sig, hk, hs⟩ := check_sound _ good65 0 (by decide) check65
  exact ⟨pk, sk, sig, hk, hs, sign_correct_mlDsa65 _ _ _ _ pk sk sig hk hs⟩

theorem nonvacuous_mlDsa87 : ∃ pk sk sig : Spec.Fips204.Bytes,
    Spec.Fips204.keyGenInternal Spec.Fips204.mlDsa87 xi0 = some (pk, sk) ∧
    Spec.Fips204.signInternal Spec.Fips204.mlDsa87 sk [1] rnd0 1 = some sig ∧
    Spec.Fips204.verifyInternal Spec.Fips204.mlDsa87 pk [1] sig = true := by
  obtain ⟨pk, sk, sig, hk, hs⟩ := check_sound _ good87 1 (by decide) check87
  exact ⟨pk, sk, sig, hk, hs, sign_correct_mlDsa87 _ _ _ _ pk sk sig hk hs⟩

end MlDsaGateB.Witness
