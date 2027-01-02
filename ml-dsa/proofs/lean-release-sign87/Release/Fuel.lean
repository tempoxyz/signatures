import Spec.Fips204

namespace MlRelease87
open Spec.Fips204 Spec.Ntt

/-- Exact first-success semantics. The spec folds sampler exhaustion into
rejection, so a prior `none` does not certify completion of that sampler. -/
theorem signLoop_iff (a : Array (Array Poly)) (x y t : Array Poly)
    (mu seed sig : Bytes) (fuel k : Nat) :
    signLoop mlDsa87 a x y t mu seed fuel k = some sig ↔
      ∃ i < fuel, signAttempt mlDsa87 a x y t mu seed (k + 7 * i) = some sig ∧
        ∀ j < i, signAttempt mlDsa87 a x y t mu seed (k + 7 * j) = none := by
  induction fuel generalizing k with
  | zero => simp [signLoop]
  | succ f ih =>
    rw [signLoop]
    cases e : signAttempt mlDsa87 a x y t mu seed k with
    | some s =>
      constructor
      · intro h
        exact ⟨0, Nat.zero_lt_succ _, e.trans h, by simp⟩
      · rintro ⟨i, _, hi, prior⟩
        cases i with
        | zero => exact e.symm.trans hi
        | succ n => exact absurd (e.symm.trans (prior 0 (by omega))) (by simp)
    | none =>
      change signLoop mlDsa87 a x y t mu seed f (k + 7) = some sig ↔ _
      rw [ih]
      constructor
      · rintro ⟨i, il, hi, prior⟩
        refine ⟨i+1, by omega, ?_, ?_⟩
        · rw [show k+7*(i+1) = k+7+7*i by omega]; exact hi
        · intro j hj
          cases j with
          | zero => exact e
          | succ j =>
            rw [show k+7*(j+1) = k+7+7*j by omega]
            exact prior j (by omega)
      · rintro ⟨i, il, hi, prior⟩
        cases i with
        | zero => exact absurd (e.symm.trans hi) (by simp)
        | succ n =>
          refine ⟨n, by omega, ?_, ?_⟩
          · rw [show k+7+7*n = k+7*(n+1) by omega]; exact hi
          · intro j hj
            rw [show k+7+7*j = k+7*(j+1) by omega]
            exact prior (j+1) (by omega)

end MlRelease87
