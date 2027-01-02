import Release.Funs
import Spec.Fips204

namespace MlRelease
open Spec.Rounding

/-- Exact quotient used for rounding a canonical ML-DSA-44 coefficient.
The midpoint belongs to the lower interval. -/
theorem high_quotient (x : Nat) (hx : x < q) :
    (((x + 127) / 128) * 11275 + 8388608) / 16777216 =
      (x + 95231) / 190464 := by
  unfold q at hx
  omega

theorem decompose44 (x : Nat) (hx : x < q) :
    let k := (x + 95231) / 190464
    decompose x Spec.Fips204.mlDsa44.gamma2 =
      if k = 44 then (0, (x : Int) - 8380417) else (k, (x : Int) - k * 190464) := by
  change decompose x 95232 = _
  rw [decompose_eq_decomposeNat _ _ hx]
  unfold q at hx
  simp only [decomposeNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  split <;> split <;> split <;> apply Prod.ext <;> dsimp only <;> omega

/-- The low part is positive precisely when its canonical residue is in
the interval 1 through gamma2, including the wrap to high part zero. -/
theorem useHint44 (x : Nat) (hx : x < q) (h : Bool) :
    let k := (x + 95231) / 190464
    let hi := if k = 44 then 0 else k
    let lo := (x + 8380417 - hi * 190464) % 8380417
    useHint h x Spec.Fips204.mlDsa44.gamma2 =
      if h then (hi + (if 0 < lo ∧ lo ≤ 95232 then 1 else 43)) % 44 else hi := by
  have hd := decompose44 x hx
  rw [decompose_eq_decomposeNat _ _ hx] at hd
  dsimp only
  rw [useHint_eq_useHintNat _ _ _ hx]
  unfold useHintNat
  rw [hd]
  unfold q at hx
  simp only [show (8380417 - 1) / (2 * Spec.Fips204.mlDsa44.gamma2) = 44 by decide]
  by_cases he : (x + 95231) / 190464 = 44 <;> cases h <;> simp only [he, Bool.false_eq_true, ↓reduceIte] <;>
    (split <;> split <;> omega)

end MlRelease
