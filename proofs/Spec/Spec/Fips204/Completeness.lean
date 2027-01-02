import Spec.MlDsa.SignCorrect
import Spec.MlDsa.Examples

/-!
# FIPS 204 signing completeness

The `Spec.MlDsa` modules adapt the specification-only arguments from
`ml-dsa/proofs/lean-gate-b/MlDsaGateB` to this standalone package. They use
the executable algorithms in `Spec.Fips204` directly and need no extraction
or implementation assumptions.

Both implications quantify over the rejection loop's fuel. They do not claim
that every run succeeds. The witnesses below show successful runs of both
interfaces, including the context and domain bytes used by Algorithm 2.
-/

namespace Spec.Fips204

/-- Algorithms 6–8: a successful internal signature verifies with the generated
public key. The algebraic argument works even without the two input length
restrictions, which are included here to state the FIPS input domain. -/
theorem signInternal_then_verifyInternal (p : Params)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (xi msg rnd : Bytes) (fuel : Nat) (pk sk sig : Bytes)
    (_hxi : xi.length = 32) (_hrnd : rnd.length = 32)
    (hkg : keyGenInternal p xi = some (pk, sk))
    (hs : signInternal p sk msg rnd fuel = some sig) :
    verifyInternal p pk msg sig = true :=
  MlDsa.SignCorrect.sign_correct p hp xi msg rnd fuel pk sk sig hkg hs

/-- Algorithms 2–3: signing and verification frame the same message and context. -/
theorem sign_then_verify (p : Params)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (xi msg ctx rnd : Bytes) (fuel : Nat) (pk sk sig : Bytes)
    (hxi : xi.length = 32) (hrnd : rnd.length = 32) (hctx : ctx.length ≤ 255)
    (hkg : keyGenInternal p xi = some (pk, sk))
    (hs : sign p sk msg ctx rnd fuel = some sig) :
    verify p pk msg ctx sig = true := by
  rw [sign, ite_eq_right (Nat.not_lt.mpr hctx)] at hs
  rw [verify, ite_eq_right (Nat.not_lt.mpr hctx)]
  exact signInternal_then_verifyInternal p hp xi _ rnd fuel pk sk sig hxi hrnd hkg hs

open MlDsa.WitnessFast

/-- A single key and signature witness both APIs, with zero seed and randomness,
one attempt, a one-byte message and the empty context. -/
def FirstAttempt (p : Params) (m : UInt8) : Prop :=
  ∃ pk sk sig : Bytes,
    keyGenInternal p (List.replicate 32 0) = some (pk, sk) ∧
    signInternal p sk [0, 0, m] (List.replicate 32 0) 1 = some sig ∧
    verifyInternal p pk [0, 0, m] sig = true ∧
    sign p sk [m] [] (List.replicate 32 0) 1 = some sig ∧
    verify p pk [m] [] sig = true

private theorem firstAttempt_of_check (p : Params)
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (m : Nat) (hm : m < 256) (hc : checkF p m = true) :
    FirstAttempt p (UInt8.ofNat m) := by
  have hg : Good p := by
    rcases hp with rfl | rfl | rfl <;> constructor <;> decide
  obtain ⟨pk, sk, sig, hk, hs⟩ := check_sound p hg m hm hc
  have hz : (List.replicate 32 (0 : UInt8)).length = 32 := List.length_replicate
  refine ⟨pk, sk, sig, hk, hs, ?_, hs, ?_⟩
  · exact signInternal_then_verifyInternal p hp _ _ _ 1 pk sk sig hz hz hk hs
  · exact sign_then_verify p hp _ [UInt8.ofNat m] [] _ 1 pk sk sig hz hz (by decide) hk hs

theorem firstAttempt_mlDsa44 : FirstAttempt mlDsa44 5 :=
  firstAttempt_of_check _ (.inl rfl) 5 (by decide) check44

theorem firstAttempt_mlDsa65 : FirstAttempt mlDsa65 5 :=
  firstAttempt_of_check _ (.inr (.inl rfl)) 5 (by decide) check65

theorem firstAttempt_mlDsa87 : FirstAttempt mlDsa87 1 :=
  firstAttempt_of_check _ (.inr (.inr rfl)) 1 (by decide) check87

end Spec.Fips204
