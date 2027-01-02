import Spec.Rounding

/-!
# Rounding lemmas for ML-DSA signing and verification

Coefficient-level facts about `Decompose`, `MakeHint` and `UseHint` over the executable
specification `Spec.Rounding`, for the two approved values of `gamma2`.

`lowBits_check`, `lowBits_eq` and `lowBitsCarry_eq_makeHint` relate the signer's checks on
`w0 - cs2` and `w0 - cs2 + ct0` to the FIPS 204 formulation on `w - cs2` and `w - cs2 + ct0`.
-/

namespace MlDsaGateB.RoundingLemmas

open Spec.Rounding

/-- centered representative of x mod q in [-(q-1)/2, (q-1)/2] -/
def centered (x : Nat) : Int :=
  if x % q ≤ (q - 1) / 2 then ((x % q : Nat) : Int) else ((x % q : Nat) : Int) - (q : Int)

def ValidGamma2 (g : Nat) : Prop := g = 95232 ∨ g = 261888

/-- Mathematical carry condition on a low part modulo q, with high part w1.
This is an arithmetic characterization of MakeHint, not a claim about a Rust routine. -/
def lowBitsCarry (g x w1 : Nat) : Bool :=
  decide (g < x ∧ x < q - g) || (decide (x = q - g) && w1 != 0)

/-- canonical residue of an integer -/
def toModQ (x : Int) : Nat := (x % (q : Int)).toNat

/-! ## Residues and centered representatives -/

theorem q_eq : q = 8380417 := rfl

theorem toModQ_lt (x : Int) : toModQ x < q := by
  unfold toModQ
  simp only [q_eq]
  omega

theorem toModQ_cast (x : Int) : ((toModQ x : Nat) : Int) = x % (q : Int) := by
  unfold toModQ
  simp only [q_eq]
  omega

theorem toModQ_natCast (x : Nat) : toModQ (x : Int) = x % q := by
  unfold toModQ
  simp only [q_eq]
  omega

theorem centered_bounds (x : Nat) :
    -(((q - 1) / 2 : Nat) : Int) ≤ centered x ∧ centered x ≤ (((q - 1) / 2 : Nat) : Int) := by
  unfold centered
  split <;> simp only [q_eq] at * <;> omega

/-- For canonical `x`, `centered x` is `x` or `x - q`. -/
theorem centered_cases (x : Nat) (hx : x < q) :
    (centered x = (x : Int) ∧ x ≤ 4190208) ∨
      (centered x = (x : Int) - 8380417 ∧ 4190208 < x) := by
  unfold centered
  split <;> simp only [q_eq] at * <;> omega

theorem centered_mod_cases (x : Nat) :
    (centered x = ((x % q : Nat) : Int) ∧ x % q ≤ 4190208) ∨
      (centered x = ((x % q : Nat) : Int) - 8380417 ∧ 4190208 < x % q) := by
  unfold centered
  split
  · exact Or.inl ⟨rfl, by simp only [q_eq] at *; omega⟩
  · exact Or.inr ⟨rfl, by simp only [q_eq] at *; omega⟩

theorem centered_emod (x : Nat) : centered x % (q : Int) = ((x % q : Nat) : Int) := by
  unfold centered
  split <;> simp only [q_eq] at * <;> omega

theorem centered_toModQ (x : Int) (h1 : -(((q - 1) / 2 : Nat) : Int) ≤ x)
    (h2 : x ≤ (((q - 1) / 2 : Nat) : Int)) : centered (toModQ x) = x := by
  unfold centered toModQ
  split <;> simp only [q_eq] at * <;> omega

theorem toModQ_centered (x : Nat) (hx : x < q) : toModQ (centered x) = x := by
  unfold centered toModQ
  split <;> simp only [q_eq] at * <;> omega

/-- `toModQ` depends only on the residue class. -/
theorem toModQ_congr {x y : Int} (h : x % (q : Int) = y % (q : Int)) : toModQ x = toModQ y := by
  unfold toModQ
  rw [h]

theorem toModQ_add (x y : Int) : toModQ (x + y) = (toModQ x + toModQ y) % q := by
  unfold toModQ
  simp only [q_eq]
  omega

theorem toModQ_sub (x y : Int) : toModQ (x - y) = (toModQ x + q - toModQ y) % q := by
  unfold toModQ
  simp only [q_eq]
  omega

theorem toModQ_neg (x : Int) : toModQ (-x) = (q - toModQ x) % q := by
  unfold toModQ
  simp only [q_eq]
  omega

/-- `centered` is additive when the sum of representatives stays in the centered range. -/
theorem centered_add (a b : Nat)
    (h1 : -(((q - 1) / 2 : Nat) : Int) ≤ centered a + centered b)
    (h2 : centered a + centered b ≤ (((q - 1) / 2 : Nat) : Int)) :
    centered ((a + b) % q) = centered a + centered b := by
  have ha := centered_mod_cases a
  have hb := centered_mod_cases b
  have hc := centered_mod_cases ((a + b) % q)
  generalize centered ((a + b) % q) = z at *
  generalize centered a = x at *
  generalize centered b = y at *
  simp only [q_eq] at *
  omega

/-- `centered` is subtractive when the difference stays in the centered range. -/
theorem centered_sub (a b : Nat) (hb : b < q)
    (h1 : -(((q - 1) / 2 : Nat) : Int) ≤ centered a - centered b)
    (h2 : centered a - centered b ≤ (((q - 1) / 2 : Nat) : Int)) :
    centered ((a + q - b) % q) = centered a - centered b := by
  have ha := centered_mod_cases a
  have hb' := centered_mod_cases b
  have hc := centered_mod_cases ((a + q - b) % q)
  generalize centered ((a + q - b) % q) = z at *
  generalize centered a = x at *
  generalize centered b = y at *
  simp only [q_eq] at *
  omega

theorem centered_neg (a : Nat) (ha : a < q) : centered ((q - a) % q) = -centered a := by
  unfold centered
  split <;> split <;> simp only [q_eq] at * <;> omega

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

theorem isDecomp_unique (g : Nat) (hg : ValidGamma2 g) (x h h' : Nat) (l l' : Int)
    (H : IsDecomp g x h l) (H' : IsDecomp g x h' l') : h = h' ∧ l = l' := by
  unfold IsDecomp at *
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;> omega

theorem lowBits_bound (g : Nat) (hg : ValidGamma2 g) (r : Nat) (_hr : r < q) :
    (lowBits r g).natAbs ≤ g := by
  have h := isDecomp_mod g hg r
  unfold IsDecomp at h
  omega

theorem highBits_lt (g : Nat) (hg : ValidGamma2 g) (r : Nat) (_hr : r < q) :
    highBits r g < (q - 1) / (2 * g) := by
  have h := isDecomp_mod g hg r
  unfold IsDecomp at h
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;> omega

theorem useHint_eq (g : Nat) (h : Bool) (r : Nat) :
    useHint h r g =
      if h then
        if lowBits r g > 0 then (highBits r g + 1) % ((q - 1) / (2 * g))
        else (highBits r g + (q - 1) / (2 * g) - 1) % ((q - 1) / (2 * g))
      else highBits r g := rfl

theorem useHint_lt (g : Nat) (hg : ValidGamma2 g) (h : Bool) (r : Nat) :
    useHint h r g < (q - 1) / (2 * g) := by
  have hd := isDecomp_mod g hg r
  rw [useHint_eq]
  unfold IsDecomp at hd
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;> split <;> (try split) <;> omega

/-! ## Main lemmas -/

theorem add_mod_cases (a b : Nat) (ha : a < q) (hb : b < q) :
    ((a + b) % q = a + b ∧ a + b < q) ∨ ((a + b) % q + q = a + b ∧ q ≤ a + b) := by
  simp only [q_eq] at *
  omega

theorem sub_mod_cases (a b : Nat) (ha : a < q) (hb : b < q) :
    ((a + q - b) % q = a - b ∧ b ≤ a) ∨ ((a + q - b) % q + b = a + q ∧ a < b) := by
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

/-- When `w0 - s` passes the bound, it is the low part of `w - s` and the high part is kept. -/
theorem lowBits_eq (g : Nat) (hg : ValidGamma2 g) (beta : Nat) (hb : beta < g)
    (w s : Nat) (hw : w < q) (hs : s < q) (_hsb : (centered s).natAbs ≤ beta)
    (hl : (lowBits w g - centered s).natAbs < g - beta) :
    lowBits ((w + q - s) % q) g = lowBits w g - centered s ∧
      highBits ((w + q - s) % q) g = highBits w g := by
  have hc := centered_cases s hs
  have h1 := isDecomp g hg w hw
  have h2 := isDecomp g hg ((w + q - s) % q) (Nat.mod_lt _ (by decide))
  have hm := sub_mod_cases w s hw hs
  have hgap := gap_cases (highBits w g) (highBits ((w + q - s) % q) g)
  generalize highBits ((w + q - s) % q) g = h' at *
  generalize lowBits ((w + q - s) % q) g = l' at *
  generalize (w + q - s) % q = y at *
  generalize highBits w g = h at *
  generalize lowBits w g = l at *
  generalize centered s = c at *
  unfold IsDecomp at h1 h2
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;>
    rcases hgap with hgap | hgap | hgap | hgap | hgap <;>
    rcases hm with hm | hm <;> rcases hc with hc | hc <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- The signer's bound check on `w0 - s` agrees with the check on `LowBits(w - s)`. -/
theorem lowBits_check (g : Nat) (hg : ValidGamma2 g) (beta : Nat) (hb : beta < g)
    (w s : Nat) (hw : w < q) (hs : s < q) (hsb : (centered s).natAbs ≤ beta) :
    ((lowBits w g - centered s).natAbs < g - beta) ↔
      ((lowBits ((w + q - s) % q) g).natAbs < g - beta) := by
  have hc := centered_cases s hs
  have h1 := isDecomp g hg w hw
  have h2 := isDecomp g hg ((w + q - s) % q) (Nat.mod_lt _ (by decide))
  have hm := sub_mod_cases w s hw hs
  have hgap := gap_cases (highBits w g) (highBits ((w + q - s) % q) g)
  generalize highBits ((w + q - s) % q) g = h' at *
  generalize lowBits ((w + q - s) % q) g = l' at *
  generalize (w + q - s) % q = y at *
  generalize highBits w g = h at *
  generalize lowBits w g = l at *
  generalize centered s = c at *
  unfold IsDecomp at h1 h2
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;>
    rcases hgap with hgap | hgap | hgap | hgap | hgap <;>
    rcases hm with hm | hm <;> rcases hc with hc | hc <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

theorem add_neg_mod (r ct : Nat) (hr : r < q) (hct : ct < q) :
    ((r + ct) % q + (q - ct) % q) % q = r := by
  simp only [q_eq] at *
  omega

/-- The signer's hint rule on `w0 - cs2 + ct0` equals `MakeHint(-ct0, w - cs2 + ct0)`. -/
theorem lowBitsCarry_eq_makeHint (g : Nat) (hg : ValidGamma2 g) (beta : Nat) (hb : beta < g)
    (r ct : Nat) (hr : r < q) (hct : ct < q) (hl : (lowBits r g).natAbs < g - beta)
    (hcg : (centered ct).natAbs < g) :
    lowBitsCarry g (toModQ (lowBits r g + centered ct)) (highBits r g) =
      makeHint ((q - ct) % q) ((r + ct) % q) g := by
  have hc := centered_cases ct hct
  have h1 := isDecomp g hg r hr
  have h2 := isDecomp g hg ((r + ct) % q) (Nat.mod_lt _ (by decide))
  have hx := toModQ_cast (lowBits r g + centered ct)
  have hs : (lowBits r g + centered ct) % (q : Int) = lowBits r g + centered ct ∧
        0 ≤ lowBits r g + centered ct ∨
      (lowBits r g + centered ct) % (q : Int) = lowBits r g + centered ct + 8380417 ∧
        lowBits r g + centered ct < 0 := by
    simp only [q_eq]
    rcases hg with rfl | rfl <;> omega
  unfold makeHint lowBitsCarry
  rw [add_neg_mod r ct hr hct]
  have hlt := toModQ_lt (lowBits r g + centered ct)
  have hm := add_mod_cases r ct hr hct
  have hgap := gap_cases (highBits r g) (highBits ((r + ct) % q) g)
  generalize toModQ (lowBits r g + centered ct) = x at *
  generalize highBits ((r + ct) % q) g = h' at *
  generalize lowBits ((r + ct) % q) g = l' at *
  generalize (r + ct) % q = y at *
  generalize highBits r g = h at *
  generalize lowBits r g = l at *
  generalize centered ct = c at *
  unfold IsDecomp at h1 h2
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  simp only [q_eq] at *
  rcases hg with rfl | rfl <;>
    rcases hgap with hgap | hgap | hgap | hgap | hgap <;>
    rcases hm with hm | hm <;> rcases hc with hc | hc <;> rcases hs with hs | hs <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

end MlDsaGateB.RoundingLemmas
