import Release.FirstAttempt
namespace MlRelease87.TestVector
open Spec.Fips204 MlDsaGateB.WitnessFast
set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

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

private def selectVector (keys : Option (Bytes × Bytes)) (respond : Bytes → Option Bytes) : Bytes × Bytes :=
  let (pk,sk) := keys.getD ([],[])
  (pk,(respond sk).getD [])

private theorem select_accepts (keys : Option (Bytes × Bytes)) (respond : Bytes → Option Bytes)
    (h : ∃ pk sk sig, keys = some (pk,sk) ∧ respond sk = some sig)
    (valid : ∀ pk sk sig, keys = some (pk,sk) → respond sk = some sig →
      verifyInternal mlDsa87 pk [0,0,1] sig = true) :
    verify mlDsa87 (selectVector keys respond).1 [1] [] (selectVector keys respond).2 = true := by
  obtain ⟨pk,sk,sig,hk,hs⟩ := h
  have e : selectVector keys respond = (pk,sig) := by rw [selectVector,hk]; simp [hs]
  rw [e]
  exact valid pk sk sig hk hs

def vector : Bytes × Bytes := selectVector (keyGenInternal mlDsa87 zeros)
  (fun sk => signInternal mlDsa87 sk [0,0,1] zeros 1)

theorem accepts : verify mlDsa87 vector.1 [1] [] vector.2 = true :=
  select_accepts (keyGenInternal mlDsa87 zeros) (fun sk => signInternal mlDsa87 sk [0,0,1] zeros 1)
    (generated mlDsa87 good computed)
    (MlDsaGateB.SignCorrect.sign_correct_mlDsa87 zeros [0,0,1] zeros 1)

private theorem sizes (pk sig : Bytes) (h : verify mlDsa87 pk [1] [] sig = true) :
    pk.length = 2592 ∧ sig.length = 4627 := by
  change verifyInternal mlDsa87 pk [0,0,1] sig = true at h
  constructor
  · apply Classical.byContradiction
    intro e
    have ne : pk.length ≠ mlDsa87.pkBytes := e
    rw [verifyInternal,decodePk,ite_eq_left ne] at h
    cases h
  · apply Classical.byContradiction
    intro e
    have ne : sig.length ≠ mlDsa87.sigBytes := e
    rw [verifyInternal,decodeSig,ite_eq_left ne] at h
    cases d : decodePk mlDsa87 pk <;> rw [d] at h <;> cases h

theorem lengths : vector.1.length = 2592 ∧ vector.2.length = 4627 :=
  sizes vector.1 vector.2 accepts

end MlRelease87.TestVector
