import Spec.Rounding

/-!
# Rounding lemmas for ML-DSA signing and verification

Coefficient-level facts about `Decompose`, `MakeHint` and `UseHint` over the executable
specification `Spec.Rounding`, for the two approved values of `gamma2`.
-/

namespace Spec.MlDsa.RoundingLemmas

open Spec.Rounding

/-- centered representative of x mod q in [-(q-1)/2, (q-1)/2] -/
def centered (x : Nat) : Int :=
  if x % q ≤ (q - 1) / 2 then ((x % q : Nat) : Int) else ((x % q : Nat) : Int) - (q : Int)

def ValidGamma2 (g : Nat) : Prop := g = 95232 ∨ g = 261888

/-! ## Residues and centered representatives -/

theorem q_eq : q = 8380417 := rfl

/-- For canonical `x`, `centered x` is `x` or `x - q`. -/
theorem centered_cases (x : Nat) (hx : x < q) :
    (centered x = (x : Int) ∧ x ≤ 4190208) ∨
      (centered x = (x : Int) - 8380417 ∧ 4190208 < x) := by
  unfold centered
  split <;> simp only [q_eq] at * <;> omega

/-! ## Characterization of `Decompose` -/

/-- `(h, l)` is the decomposition of `x`: either the regular case `x = 2 g h + l` with
`-g < l ≤ g`, or the wrapped case `x = q + l` with `-g ≤ l < 0` and `h = 0`. -/
def IsDecomp (g x h : Nat) (l : Int) : Prop :=
  ((x : Int) = 2 * (g : Int) * (h : Int) + l ∧ -(g : Int) < l ∧ l ≤ (g : Int) ∧
      h < (q - 1) / (2 * g)) ∨
    ((x : Int) = (q : Int) + l ∧ -(g : Int) ≤ l ∧ l < 0 ∧ h = 0)

theorem isDecomp_mod (g : Nat) (hg : ValidGamma2 g) (x : Nat) :
    IsDecomp g (x % q) (highBits x g) (lowBits x g) := by
  have hx : x % q < q := Nat.mod_lt x (by decide)
  unfold IsDecomp highBits lowBits decompose
  generalize x % q = y at *
  unfold decomposeNat
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;> split <;> split <;> dsimp only <;> omega

theorem isDecomp (g : Nat) (hg : ValidGamma2 g) (x : Nat) (hx : x < q) :
    IsDecomp g x (highBits x g) (lowBits x g) := by
  have h := isDecomp_mod g hg x
  rwa [Nat.mod_eq_of_lt hx] at h

theorem useHint_eq (g : Nat) (h : Bool) (r : Nat) :
    useHint h r g =
      if h then
        if lowBits r g > 0 then (highBits r g + 1) % ((q - 1) / (2 * g))
        else (highBits r g + (q - 1) / (2 * g) - 1) % ((q - 1) / (2 * g))
      else highBits r g := rfl

/-! ## Main lemmas -/

theorem add_mod_cases (a b : Nat) (ha : a < q) (hb : b < q) :
    ((a + b) % q = a + b ∧ a + b < q) ∨ ((a + b) % q + q = a + b ∧ q ≤ a + b) := by
  simp only [q_eq] at *
  omega

/-- Case split that makes the gap between two high parts explicit for `omega`. -/
theorem gap_cases (h h' : Nat) :
    h' = h ∨ h' = h + 1 ∨ h = h' + 1 ∨ h + 2 ≤ h' ∨ h' + 2 ≤ h := by
  omega

/-- `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for `|z| ≤ gamma2`. -/
theorem useHint_makeHint (g : Nat) (hg : ValidGamma2 g) (z r : Nat) (hz : z < q) (hr : r < q)
    (hzg : (centered z).natAbs ≤ g) :
    useHint (makeHint z r g) r g = highBits ((r + z) % q) g := by
  have hc := centered_cases z hz
  have h1 := isDecomp g hg r hr
  have h2 := isDecomp g hg ((r + z) % q) (Nat.mod_lt _ (by decide))
  rw [useHint_eq]
  unfold makeHint
  have hm := add_mod_cases r z hr hz
  have hgap := gap_cases (highBits r g) (highBits ((r + z) % q) g)
  generalize highBits ((r + z) % q) g = h' at *
  generalize lowBits ((r + z) % q) g = l' at *
  generalize (r + z) % q = y at *
  generalize highBits r g = h at *
  generalize lowBits r g = l at *
  generalize centered z = c at *
  unfold IsDecomp at h1 h2
  simp only [q_eq, bne_iff_ne, ne_eq] at *
  rcases hg with rfl | rfl <;> split <;> (try split) <;>
    rcases hgap with hgap | hgap | hgap | hgap | hgap <;>
    rcases hm with hm | hm <;> rcases hc with hc | hc <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- Adding a small `s` does not change the high bits when the low bits have margin `beta`. -/
theorem highBits_add_small (g : Nat) (hg : ValidGamma2 g) (beta : Nat) (hb : beta < g)
    (r s : Nat) (hr : r < q) (hs : s < q) (hsb : (centered s).natAbs ≤ beta)
    (hl : (lowBits r g).natAbs < g - beta) :
    highBits ((r + s) % q) g = highBits r g := by
  have hc := centered_cases s hs
  have h1 := isDecomp g hg r hr
  have h2 := isDecomp g hg ((r + s) % q) (Nat.mod_lt _ (by decide))
  have hm := add_mod_cases r s hr hs
  have hgap := gap_cases (highBits r g) (highBits ((r + s) % q) g)
  generalize highBits ((r + s) % q) g = h' at *
  generalize lowBits ((r + s) % q) g = l' at *
  generalize (r + s) % q = y at *
  generalize highBits r g = h at *
  generalize lowBits r g = l at *
  generalize centered s = c at *
  unfold IsDecomp at h1 h2
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;>
    rcases hgap with hgap | hgap | hgap | hgap | hgap <;>
    rcases hm with hm | hm <;> rcases hc with hc | hc <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

end Spec.MlDsa.RoundingLemmas
