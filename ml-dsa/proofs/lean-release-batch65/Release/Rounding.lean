import Release.Profile

namespace MlRelease
open Spec.Rounding

/-- Exact quotient used for rounding a canonical ML-DSA coefficient.
The midpoint belongs to the lower interval. -/
theorem high_quotient (x : Nat) (hx : x < q) :
    (((x + 127) / 128) * 1025 + 2097152) / 4194304 =
      (x + 261887) / 523776 := by
  unfold q at hx
  omega

theorem decompose16 (x : Nat) (hx : x < q) :
    let k := (x + 261887) / 523776
    decompose x params16.gamma2 =
      if k = 16 then (0, (x : Int) - 8380417) else (k, (x : Int) - k * 523776) := by
  change decompose x 261888 = _
  rw [decompose_eq_decomposeNat _ _ hx]
  unfold q at hx
  simp only [decomposeNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
  split <;> split <;> split <;> apply Prod.ext <;> dsimp only <;> omega

/-- The low part is positive precisely when its canonical residue is in
the interval 1 through gamma2, including the wrap to high part zero. -/
theorem useHint16 (x : Nat) (hx : x < q) (h : Bool) :
    let k := (x + 261887) / 523776
    let hi := if k = 16 then 0 else k
    let lo := (x + 8380417 - hi * 523776) % 8380417
    useHint h x params16.gamma2 =
      if h then (hi + (if 0 < lo ∧ lo ≤ 261888 then 1 else 15)) % 16 else hi := by
  have hd := decompose16 x hx
  rw [decompose_eq_decomposeNat _ _ hx] at hd
  dsimp only
  rw [useHint_eq_useHintNat _ _ _ hx]
  unfold useHintNat
  rw [hd]
  unfold q at hx
  simp only [show (8380417 - 1) / (2 * params16.gamma2) = 16 by decide]
  by_cases he : (x + 261887) / 523776 = 16 <;> cases h <;> simp only [he, Bool.false_eq_true, ↓reduceIte] <;>
    (split <;> split <;> omega)

end MlRelease
