import Release.Keygen
import Release.Kat
import Release.Witness

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204 MlDsaGateB.WitnessFast
namespace MlRelease65
open MlRelease Wire DecodeStrict Seeds
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def seedOfNat (n : Nat) : Seed :=
  Array.from ((natToBytesLE n 32).map fun b => (⟨b.toBitVec⟩ : U8)) (by simp [nb_length])

theorem seed_bytes (n : Nat) : wire (seedOfNat n) = natToBytesLE n 32 := by
  simp only [wire,seedOfNat,Array.from_val,List.map_map]
  exact List.map_id _

theorem zero_example :
    ∃ pk sk, keygen65 (seedOfNat 0) = ok (pk,sk) ∧
      keyGenInternal mlDsa65 Witness.zeros = some (wire pk,wire sk) := by
  have ez : wire (seedOfNat 0) = Witness.zeros := (seed_bytes 0).trans (by decide)
  obtain ⟨pk,sk,h⟩ := Witness.generated
  obtain ⟨p,s,he,eq⟩ := keygen65_of_samples (seedOfNat 0)
    ((samples_iff _).mpr (by rw [ez,h];rfl))
  exact ⟨p,s,he,by rw [← ez];exact eq⟩

/-- All 1952 public and 4032 expanded secret bytes of vector 26, with the
same reference and extracted equations on the concrete input. -/
theorem kat_example :
    ∃ pk sk, keygen65 (seedOfNat Kat.seed) = ok (pk,sk) ∧
      keyGenInternal mlDsa65 (wire (seedOfNat Kat.seed)) = some (wire pk,wire sk) ∧
      wire pk = natToBytesLE Kat.publicKey 1952 ∧ wire sk = natToBytesLE Kat.secretKey 4032 := by
  have h := Kat.reference
  rw [← seed_bytes Kat.seed] at h
  obtain ⟨p,s,he,ep,es⟩ := keygen65_refines_fips204 _ _ _ h
  exact ⟨p,s,he,by rw [ep,es];exact h,ep,es⟩

end MlRelease65
