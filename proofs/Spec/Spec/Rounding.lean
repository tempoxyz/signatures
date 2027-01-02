/-!
# FIPS 204 ML-DSA Rounding Algorithms (Algorithms 35–40)

Zero-dependency executable specification of `Power2Round`, `Decompose`, `HighBits`,
`LowBits`, `MakeHint`, and `UseHint`, reconciled definitionally with
`ml-dsa/proofs/lean/Spec/RoundingCoeff.lean` (`decomposeNat`, `useHintNat`).
-/

namespace Spec.Rounding

/-- FIPS 204 prime modulus `q = 8380417`. -/
def q : Nat := 8380417

/-- FIPS 204 dropped bits `d = 13`. -/
def d : Nat := 13

/-- `2^d = 8192`. -/
def twoPowD : Nat := 8192

/-- `2^(d-1) = 4096`. -/
def halfTwoPowD : Nat := 4096

/-- FIPS 204 Algorithm 35 `Power2Round(r)`: decomposes `r mod q = r₁ · 2^d + r₀`
    with `r₀ ∈ (-2^(d-1), 2^(d-1)] = (-4096, 4096]` and `r₁ ∈ [0, 1023]`. -/
def power2Round (r : Nat) : Nat × Int :=
  let rPlus := r % q
  let t := rPlus % twoPowD
  if t ≤ halfTwoPowD then
    (rPlus / twoPowD, (t : Int))
  else
    (rPlus / twoPowD + 1, (t : Int) - (twoPowD : Int))

/-- FIPS 204 Algorithm 36 on a canonical residue `x < q`.
    Matches `MlDsaSpec.decomposeNat` in `ml-dsa/proofs/lean/Spec/RoundingCoeff.lean`
    definition-for-definition. -/
def decomposeNat (x gamma2 : Nat) : Nat × Int :=
  let alpha := 2 * gamma2
  let t := x % alpha
  if _h : t ≤ alpha / 2 then
    let r1 := x / alpha
    let r0 : Int := t
    if alpha * r1 = 8380417 - 1 then (0, r0 - 1) else (r1, r0)
  else
    let r1 := x / alpha + 1
    let r0 : Int := (t : Int) - alpha
    if alpha * r1 = 8380417 - 1 then (0, r0 - 1) else (r1, r0)

/-- FIPS 204 Algorithm 40 on a canonical residue `x < q`.
    Matches `MlDsaSpec.useHintNat` in `ml-dsa/proofs/lean/Spec/RoundingCoeff.lean`
    definition-for-definition. -/
def useHintNat (h : Bool) (x gamma2 : Nat) : Nat :=
  let m := (8380417 - 1) / (2 * gamma2)
  let (r1, r0) := decomposeNat x gamma2
  if h then
    if r0 > 0 then (r1 + 1) % m else (r1 + m - 1) % m
  else r1

/-- FIPS 204 Algorithm 36 `Decompose(r)` for arbitrary `r : Nat`. -/
def decompose (r gamma2 : Nat) : Nat × Int :=
  decomposeNat (r % q) gamma2

/-- FIPS 204 Algorithm 37 `HighBits(r)`. -/
def highBits (r gamma2 : Nat) : Nat :=
  (decompose r gamma2).1

/-- FIPS 204 Algorithm 38 `LowBits(r)`. -/
def lowBits (r gamma2 : Nat) : Int :=
  (decompose r gamma2).2

/-- FIPS 204 Algorithm 39 `MakeHint(z, r)`: returns `true` iff adding `z` to `r`
    mod `q` alters `HighBits`. -/
def makeHint (z r gamma2 : Nat) : Bool :=
  highBits r gamma2 != highBits ((r + z) % q) gamma2

/-- FIPS 204 Algorithm 40 `UseHint(h, r)` for arbitrary `r : Nat`. -/
def useHint (h : Bool) (r gamma2 : Nat) : Nat :=
  useHintNat h (r % q) gamma2

/-- Reconciliation with `decomposeNat` on canonical residues `x < q`. -/
theorem decompose_eq_decomposeNat (x gamma2 : Nat) (hx : x < q) :
    decompose x gamma2 = decomposeNat x gamma2 := by
  unfold decompose
  rw [Nat.mod_eq_of_lt hx]

/-- Reconciliation with `useHintNat` on canonical residues `x < q`. -/
theorem useHint_eq_useHintNat (h : Bool) (x gamma2 : Nat) (hx : x < q) :
    useHint h x gamma2 = useHintNat h x gamma2 := by
  unfold useHint
  rw [Nat.mod_eq_of_lt hx]

/-- Reconstruction law for `Power2Round`: `r₁ · 2^13 + r₀ = r mod q`. -/
theorem power2Round_reconstruct (r : Nat) :
    ((power2Round r).1 : Int) * (twoPowD : Int) + (power2Round r).2 = ((r % q : Nat) : Int) := by
  unfold power2Round twoPowD halfTwoPowD q
  dsimp only
  split <;> omega

/-- Centered remainder bound for `Power2Round`: `-4096 < r₀ ≤ 4096`. -/
theorem power2Round_r0_bounds (r : Nat) :
    -(halfTwoPowD : Int) < (power2Round r).2 ∧ (power2Round r).2 ≤ (halfTwoPowD : Int) := by
  unfold power2Round twoPowD halfTwoPowD q
  dsimp only
  split <;> omega

/-- High-part range bound for `Power2Round`: `r₁ < 1024 = 2^10`. -/
theorem power2Round_r1_lt (r : Nat) :
    (power2Round r).1 < 1024 := by
  unfold power2Round twoPowD halfTwoPowD q
  dsimp only
  have hlt : r % 8380417 < 8380417 := Nat.mod_lt r (by decide)
  split <;> omega

end Spec.Rounding
