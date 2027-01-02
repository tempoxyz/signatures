import MlDsaGateB.WitnessFastScheme
namespace MlRelease87.TestVector
open Spec.Fips204 MlDsaGateB.WitnessFast
set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

noncomputable def checkFirst (p : Params) : Bool :=
  Option.rec false (fun ks => Prod.rec (fun _ sk =>
    force sk fun key => signOkF p key 65536 3 0) ks) (keyGenF p 0)

theorem computed : checkFirst mlDsa87 = true := by decide +kernel

/-- A fixed one-byte message, empty context, and all-zero 32-byte seed
and signing randomness. The framed message is 00 00 01. -/
def zeros : Bytes := List.replicate 32 0

private theorem good : Good mlDsa87 := ⟨by decide,by decide,by decide,by decide,by decide⟩

private theorem generated (p : Params) (hp : Good p) (hc : checkFirst p = true) :
    ∃ pk sk sig, keyGenInternal p zeros = some (pk,sk) ∧
      signInternal p sk [0,0,1] zeros 1 = some sig := by
  have hz : zeros = natToBytesLE 0 32 := by decide
  have hk := keyGen_eq p hp 0 (Nat.pow_pos (by decide))
  have h := hc
  unfold checkFirst at h
  rw [← hz] at hk
  cases e : keyGenF p 0 with
  | none => rw [e] at h;cases h
  | some r =>
    rw [e] at h hk
    have hs := signOk_eq p hp r.2 65536 3 0 (Nat.pow_pos (by decide))
    have h' : force r.2 (fun sk => signOkF p sk 65536 3 0) = true := h
    rw [force_eq] at h'
    rw [h',show natToBytesLE 65536 3 = [0,0,1] by decide,← hz] at hs
    obtain ⟨sig,he⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨_,_,sig,hk,he⟩

/-- Non-vacuity on the reference side of Algorithms 7 and 2. -/
theorem reference_example :
    ∃ pk sk sig, keyGenInternal mlDsa87 zeros = some (pk,sk) ∧
      signInternal mlDsa87 sk [0,0,1] zeros 1 = some sig ∧
      sign mlDsa87 sk [1] [] zeros 1 = some sig := by
  obtain ⟨pk, sk, sig, hk, hs⟩ := generated mlDsa87 good computed
  exact ⟨pk, sk, sig, hk, hs, hs⟩

end MlRelease87.TestVector
