import Spec.Fips204

namespace MlDsaGateA.DecodeStrict

/-! Recover wire groups by peeling the shared specification's push operations.
No assumptions on the order of the chunks or the contents of the polynomial. -/

private theorem split256 (a b x y : Nat) (ha : a < 256) (hb : b < 256)
    (he : a + 256 * x = b + 256 * y) : a = b ∧ x = y := by omega

def word9 (a : Array UInt8) (off : Nat) : Nat :=
  a[off]!.toNat + a[off + 1]!.toNat * (2 ^ 8) + a[off + 2]!.toNat * (2 ^ 16) + a[off + 3]!.toNat * (2 ^ 24) + a[off + 4]!.toNat * (2 ^ 32) + a[off + 5]!.toNat * (2 ^ 40) + a[off + 6]!.toNat * (2 ^ 48) + a[off + 7]!.toNat * (2 ^ 56) + a[off + 8]!.toNat * (2 ^ 64)

theorem word9_lt (a : Array UInt8) (off : Nat) : word9 a off < 2^72 := by
  unfold word9
  have h0 := UInt8.toNat_lt (a[off]!)
  have h1 := UInt8.toNat_lt (a[off + 1]!)
  have h2 := UInt8.toNat_lt (a[off + 2]!)
  have h3 := UInt8.toNat_lt (a[off + 3]!)
  have h4 := UInt8.toNat_lt (a[off + 4]!)
  have h5 := UInt8.toNat_lt (a[off + 5]!)
  have h6 := UInt8.toNat_lt (a[off + 6]!)
  have h7 := UInt8.toNat_lt (a[off + 7]!)
  have h8 := UInt8.toNat_lt (a[off + 8]!)
  omega

theorem word9_inj (a b : Array UInt8) (off : Nat) (he : word9 a off = word9 b off) :
    ∀ i, i < 9 → a[off + i]! = b[off + i]! := by
  unfold word9 at he
  obtain ⟨e0,h1⟩ := split256 _ _ (a[off + 1]!.toNat + a[off + 2]!.toNat * (2 ^ 8) + a[off + 3]!.toNat * (2 ^ 16) + a[off + 4]!.toNat * (2 ^ 24) + a[off + 5]!.toNat * (2 ^ 32) + a[off + 6]!.toNat * (2 ^ 40) + a[off + 7]!.toNat * (2 ^ 48) + a[off + 8]!.toNat * (2 ^ 56))
    (b[off + 1]!.toNat + b[off + 2]!.toNat * (2 ^ 8) + b[off + 3]!.toNat * (2 ^ 16) + b[off + 4]!.toNat * (2 ^ 24) + b[off + 5]!.toNat * (2 ^ 32) + b[off + 6]!.toNat * (2 ^ 40) + b[off + 7]!.toNat * (2 ^ 48) + b[off + 8]!.toNat * (2 ^ 56)) (UInt8.toNat_lt (a[off]!)) (UInt8.toNat_lt (b[off]!)) (by omega)
  obtain ⟨e1,h2⟩ := split256 _ _ (a[off + 2]!.toNat + a[off + 3]!.toNat * (2 ^ 8) + a[off + 4]!.toNat * (2 ^ 16) + a[off + 5]!.toNat * (2 ^ 24) + a[off + 6]!.toNat * (2 ^ 32) + a[off + 7]!.toNat * (2 ^ 40) + a[off + 8]!.toNat * (2 ^ 48))
    (b[off + 2]!.toNat + b[off + 3]!.toNat * (2 ^ 8) + b[off + 4]!.toNat * (2 ^ 16) + b[off + 5]!.toNat * (2 ^ 24) + b[off + 6]!.toNat * (2 ^ 32) + b[off + 7]!.toNat * (2 ^ 40) + b[off + 8]!.toNat * (2 ^ 48)) (UInt8.toNat_lt (a[off + 1]!)) (UInt8.toNat_lt (b[off + 1]!)) (by omega)
  obtain ⟨e2,h3⟩ := split256 _ _ (a[off + 3]!.toNat + a[off + 4]!.toNat * (2 ^ 8) + a[off + 5]!.toNat * (2 ^ 16) + a[off + 6]!.toNat * (2 ^ 24) + a[off + 7]!.toNat * (2 ^ 32) + a[off + 8]!.toNat * (2 ^ 40))
    (b[off + 3]!.toNat + b[off + 4]!.toNat * (2 ^ 8) + b[off + 5]!.toNat * (2 ^ 16) + b[off + 6]!.toNat * (2 ^ 24) + b[off + 7]!.toNat * (2 ^ 32) + b[off + 8]!.toNat * (2 ^ 40)) (UInt8.toNat_lt (a[off + 2]!)) (UInt8.toNat_lt (b[off + 2]!)) (by omega)
  obtain ⟨e3,h4⟩ := split256 _ _ (a[off + 4]!.toNat + a[off + 5]!.toNat * (2 ^ 8) + a[off + 6]!.toNat * (2 ^ 16) + a[off + 7]!.toNat * (2 ^ 24) + a[off + 8]!.toNat * (2 ^ 32))
    (b[off + 4]!.toNat + b[off + 5]!.toNat * (2 ^ 8) + b[off + 6]!.toNat * (2 ^ 16) + b[off + 7]!.toNat * (2 ^ 24) + b[off + 8]!.toNat * (2 ^ 32)) (UInt8.toNat_lt (a[off + 3]!)) (UInt8.toNat_lt (b[off + 3]!)) (by omega)
  obtain ⟨e4,h5⟩ := split256 _ _ (a[off + 5]!.toNat + a[off + 6]!.toNat * (2 ^ 8) + a[off + 7]!.toNat * (2 ^ 16) + a[off + 8]!.toNat * (2 ^ 24))
    (b[off + 5]!.toNat + b[off + 6]!.toNat * (2 ^ 8) + b[off + 7]!.toNat * (2 ^ 16) + b[off + 8]!.toNat * (2 ^ 24)) (UInt8.toNat_lt (a[off + 4]!)) (UInt8.toNat_lt (b[off + 4]!)) (by omega)
  obtain ⟨e5,h6⟩ := split256 _ _ (a[off + 6]!.toNat + a[off + 7]!.toNat * (2 ^ 8) + a[off + 8]!.toNat * (2 ^ 16))
    (b[off + 6]!.toNat + b[off + 7]!.toNat * (2 ^ 8) + b[off + 8]!.toNat * (2 ^ 16)) (UInt8.toNat_lt (a[off + 5]!)) (UInt8.toNat_lt (b[off + 5]!)) (by omega)
  obtain ⟨e6,h7⟩ := split256 _ _ (a[off + 7]!.toNat + a[off + 8]!.toNat * (2 ^ 8))
    (b[off + 7]!.toNat + b[off + 8]!.toNat * (2 ^ 8)) (UInt8.toNat_lt (a[off + 6]!)) (UInt8.toNat_lt (b[off + 6]!)) (by omega)
  obtain ⟨e7,h8⟩ := split256 _ _ (a[off + 8]!.toNat)
    (b[off + 8]!.toNat) (UInt8.toNat_lt (a[off + 7]!)) (UInt8.toNat_lt (b[off + 7]!)) (by omega)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply UInt8.toNat_inj.mp <;> assumption

def zStep18 (g1 : Int) (a : Array UInt8) (off : Nat) (acc : Array Int) (g : Nat) :=
  let v := word9 a (off + 9 * g)
  acc.push (g1 - (v % 2^18 : Nat))
    |>.push (g1 - ((v / 2^18) % 2^18 : Nat))
    |>.push (g1 - ((v / 2^36) % 2^18 : Nat))
    |>.push (g1 - ((v / 2^54) % 2^18 : Nat))

theorem zStep18_inj (a b : Array UInt8) (off : Nat) (g1 : Int) (x y : Array Int)
    (g : Nat) (he : zStep18 g1 a off x g = zStep18 g1 b off y g) :
    x = y ∧ ∀ i, i < 9 → a[off + 9*g + i]! = b[off + 9*g + i]! := by
  simp only [zStep18, Array.push_eq_push] at he
  refine ⟨he.2.2.2.2, word9_inj _ _ _ ?_⟩
  have := word9_lt a (off + 9 * g)
  have hb := word9_lt b (off + 9 * g)
  omega

def word5 (a : Array UInt8) (off : Nat) : Nat :=
  a[off]!.toNat + a[off + 1]!.toNat * (2 ^ 8) + a[off + 2]!.toNat * (2 ^ 16) + a[off + 3]!.toNat * (2 ^ 24) + a[off + 4]!.toNat * (2 ^ 32)

theorem word5_lt (a : Array UInt8) (off : Nat) : word5 a off < 2^40 := by
  unfold word5
  have h0 := UInt8.toNat_lt (a[off]!)
  have h1 := UInt8.toNat_lt (a[off + 1]!)
  have h2 := UInt8.toNat_lt (a[off + 2]!)
  have h3 := UInt8.toNat_lt (a[off + 3]!)
  have h4 := UInt8.toNat_lt (a[off + 4]!)
  omega

theorem word5_inj (a b : Array UInt8) (off : Nat) (he : word5 a off = word5 b off) :
    ∀ i, i < 5 → a[off + i]! = b[off + i]! := by
  unfold word5 at he
  obtain ⟨e0,h1⟩ := split256 _ _ (a[off + 1]!.toNat + a[off + 2]!.toNat * (2 ^ 8) + a[off + 3]!.toNat * (2 ^ 16) + a[off + 4]!.toNat * (2 ^ 24))
    (b[off + 1]!.toNat + b[off + 2]!.toNat * (2 ^ 8) + b[off + 3]!.toNat * (2 ^ 16) + b[off + 4]!.toNat * (2 ^ 24)) (UInt8.toNat_lt (a[off]!)) (UInt8.toNat_lt (b[off]!)) (by omega)
  obtain ⟨e1,h2⟩ := split256 _ _ (a[off + 2]!.toNat + a[off + 3]!.toNat * (2 ^ 8) + a[off + 4]!.toNat * (2 ^ 16))
    (b[off + 2]!.toNat + b[off + 3]!.toNat * (2 ^ 8) + b[off + 4]!.toNat * (2 ^ 16)) (UInt8.toNat_lt (a[off + 1]!)) (UInt8.toNat_lt (b[off + 1]!)) (by omega)
  obtain ⟨e2,h3⟩ := split256 _ _ (a[off + 3]!.toNat + a[off + 4]!.toNat * (2 ^ 8))
    (b[off + 3]!.toNat + b[off + 4]!.toNat * (2 ^ 8)) (UInt8.toNat_lt (a[off + 2]!)) (UInt8.toNat_lt (b[off + 2]!)) (by omega)
  obtain ⟨e3,h4⟩ := split256 _ _ (a[off + 4]!.toNat)
    (b[off + 4]!.toNat) (UInt8.toNat_lt (a[off + 3]!)) (UInt8.toNat_lt (b[off + 3]!)) (by omega)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> apply UInt8.toNat_inj.mp <;> assumption

def zStep20 (g1 : Int) (a : Array UInt8) (off : Nat) (acc : Array Int) (g : Nat) :=
  let v := word5 a (off + 5 * g)
  acc.push (g1 - (v % 2^20 : Nat))
    |>.push (g1 - ((v / 2^20) % 2^20 : Nat))

theorem zStep20_inj (a b : Array UInt8) (off : Nat) (g1 : Int) (x y : Array Int)
    (g : Nat) (he : zStep20 g1 a off x g = zStep20 g1 b off y g) :
    x = y ∧ ∀ i, i < 5 → a[off + 5*g + i]! = b[off + 5*g + i]! := by
  simp only [zStep20, Array.push_eq_push] at he
  refine ⟨he.2.2, word5_inj _ _ _ ?_⟩
  have := word5_lt a (off + 5 * g)
  have hb := word5_lt b (off + 5 * g)
  omega


theorem prefix_unique (a b : Array UInt8) (off w : Nat)
    (f g : Array Int → Nat → Array Int)
    (step : ∀ x y j, f x j = g y j →
      x = y ∧ ∀ i, i < w → a[off + w*j + i]! = b[off + w*j + i]!)
    (k : Nat) (he : (List.range k).foldl f #[] = (List.range k).foldl g #[]) :
    ∀ i, i < w*k → a[off + i]! = b[off + i]! := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at he
    obtain ⟨hp, hv⟩ := step _ _ _ he
    intro i hi
    rw [Nat.mul_succ] at hi
    by_cases h : i < w*k
    · exact ih hp i h
    · have hh := hv (i - w*k) (by omega)
      rw [show off + w * k + (i - w*k) = off + i by omega] at hh
      exact hh

theorem zpoly_unique (p : Spec.Fips204.Params) (a b : Array UInt8) (off : Nat) (poly : Array Int)
    (ha : Spec.Fips204.bitUnpackZPoly p a off = some poly)
    (hb : Spec.Fips204.bitUnpackZPoly p b off = some poly) :
    ∀ i, i < p.zPolyBytes → a[off + i]! = b[off + i]! := by
  unfold Spec.Fips204.bitUnpackZPoly at ha hb
  by_cases h : p.gamma1 = 2^17
  · have h18 : p.zBits = 18 := by simp [Spec.Fips204.Params.zBits, h]
    simp only [h18, ↓reduceIte] at ha hb
    split at ha
    case isFalse => cases ha
    split at hb
    case isFalse => cases hb
    have eq := (Option.some.inj ha).trans (Option.some.inj hb).symm
    rw [Spec.Fips204.Params.zPolyBytes, h18]
    exact prefix_unique a b off 9 _ _ (zStep18_inj a b off p.gamma1) 64 eq
  · have h20 : p.zBits = 20 := by simp [Spec.Fips204.Params.zBits, h]
    simp only [h20, show ¬(20:Nat) = 18 by decide, ↓reduceIte] at ha hb
    split at ha
    case isFalse => cases ha
    split at hb
    case isFalse => cases hb
    have eq := (Option.some.inj ha).trans (Option.some.inj hb).symm
    rw [Spec.Fips204.Params.zPolyBytes, h20]
    exact prefix_unique a b off 5 _ _ (zStep20_inj a b off p.gamma1) 128 eq

end MlDsaGateA.DecodeStrict
