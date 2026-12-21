import Mathlib

/-!
# Pebble Mathematical Specification (Independent of Extracted Rust)

Pure mathematical definitions for the Pebble arithmetic core, RSS sharing,
canonical 23-bit wire format, separate-(k, l, n) Weak AD-Binding bound,
DKG phase ranks, and monotonic epoch invariants.
-/

namespace PebbleExtracted.Spec

open Real

abbrev q : ℕ := 8380417
abbrev LN2 : ℕ := 12786308645202655659
abbrev LOG2E : ℕ := 6196328018
abbrev PI96 : ℕ := 248902613312231085230521944622
abbrev XCAP : ℕ := 2361183241434822606848
abbrev XCAP_EXT : ℕ := 4722366482869645213696
abbrev MAX_Q_SIGN : ℕ := 1073741824
abbrev MAX_CONSECUTIVE_COMBINE_FAILS : ℕ := 16

/-! ## Combine checks -/

def center (r : ℕ) : ℤ := if r > (q - 1) / 2 then (r : ℤ) - q else r

def reduceSigned (x : ℤ) : ℕ := (x % (q : ℤ)).toNat

def infNormLt (v : List ℤ) (bound : ℤ) : Bool := v.all (fun x => decide (|x| < bound))

def hintWeight (h : List ℕ) : ℕ := (h.filter (fun x => x ≠ 0)).length

def combineOk (z e : List ℤ) (h : List ℕ) (γ1 β γ2 : ℤ) (ω : ℕ) : Bool :=
  infNormLt z (γ1 - β) && infNormLt e (γ2 + 1) && decide (hintWeight h ≤ ω)

/-! ## Fixed-point exp(-x) -/

def reduce (x : ℕ) : ℕ × ℕ := (x / LN2, x % LN2)

def invFact (i : ℕ) : ℕ := 2 ^ 64 / i.factorial

def hornerStep (r i p : ℕ) : ℕ := invFact i - min (r * p / 2 ^ 64) (invFact i)

def hornerAux (r : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | i + 1, p => hornerAux r i (hornerStep r i p)

def expNegSmall (r : ℕ) : ℕ := hornerAux r 24 (invFact 24)

def expNegQ64 (x : ℕ) : ℕ :=
  min (expNegSmall (reduce (min x (XCAP - 1))).2 / 2 ^ (min (reduce (min x (XCAP - 1))).1 127))
    (2 ^ 64 - 1)

def u256Val (l0 l1 l2 l3 : ℕ) : ℕ :=
  l0 * 2 ^ 192 + l1 * 2 ^ 128 + l2 * 2 ^ 64 + l3

def expNegExtended (x : ℕ) : ℕ × ℕ :=
  (min (expNegSmall (reduce (min x (XCAP_EXT - 1))).2) (2 ^ 64 - 1),
    (reduce (min x (XCAP_EXT - 1))).1)

def expNegU256Threshold (x : ℕ) : ℕ :=
  (expNegExtended x).1 * 2 ^ 192 / 2 ^ (expNegExtended x).2

/-! ## Discrete Gaussian trial -/

def coefQ96 (σ : ℕ) : ℕ := PI96 / (σ * σ)

def bitsFor (σ : ℕ) : ℕ :=
  Nat.find (p := fun b => b = 40 ∨ σ * 5585 ≤ 2 ^ b * 1000) ⟨40, Or.inl rfl⟩

def trialMag (bits cand : ℕ) : ℕ := cand % 2 ^ bits
def trialSign (bits cand : ℕ) : ℕ := cand / 2 ^ bits % 2
def trialX (bits cand : ℕ) : ℤ :=
  if trialSign bits cand = 1 then -(trialMag bits cand : ℤ) else trialMag bits cand

def trial (coef bits cand u : ℕ) : Bool × ℤ :=
  (decide (u < expNegQ64 (trialMag bits cand * trialMag bits cand * coef / 2 ^ 32)) &&
      !(decide (trialMag bits cand = 0) && decide (trialSign bits cand = 1)),
    trialX bits cand)

def trialExtended (coef bits cand u0 u1 u2 u3 : ℕ) : Bool × ℤ :=
  (decide (u256Val u0 u1 u2 u3 <
        expNegU256Threshold (trialMag bits cand * trialMag bits cand * coef / 2 ^ 32)) &&
      !(decide (trialMag bits cand = 0) && decide (trialSign bits cand = 1)),
    trialX bits cand)

/-! ## Sign2 rejection test -/

def stat (z v : List ℤ) : ℤ := ((z.zip v).map (fun p => (2 * p.1 - p.2) * p.2)).sum

def exponent (coef0 : ℕ) (x0 : ℤ) (coef1 : ℕ) (x1 : ℤ) (lnM : ℕ) : ℤ :=
  ((coef0 : ℤ) * x0 + (coef1 : ℤ) * x1) / 2 ^ 32 + lnM

def accept (a : ℤ) (u : ℕ) : Bool := decide (a ≤ 0) || decide (u < expNegQ64 a.toNat)

def acceptExtended (a : ℤ) (u0 u1 u2 u3 : ℕ) : Bool :=
  decide (a ≤ 0) || decide (u256Val u0 u1 u2 u3 < expNegU256Threshold a.toNat)

/-! ## RSS -/

def popcount (x : ℕ) : ℕ := ∑ i ∈ Finset.range 32, x / 2 ^ i % 2

def maskSet (x : ℕ) : Finset ℕ := (Finset.range 32).filter (fun i => x.testBit i)

def ownerUpTo (both : ℕ) : ℕ → ℕ
  | 0 => 32
  | k + 1 => if both.testBit k then k else ownerUpTo both k

def owner (mask act : ℕ) : ℕ := ownerUpTo (mask &&& act) 32

def subsets (n size : ℕ) : List ℕ := (List.range (2 ^ n)).filter (fun m => popcount m = size)

def shareSubsets (n t : ℕ) : List ℕ := subsets n (n - t + 1)

def recover (n t act i : ℕ) : List ℕ := (shareSubsets n t).filter (fun I => owner I act = i)

def validAct (n t act : ℕ) : Bool :=
  decide (n ≤ 16) && decide (1 ≤ t) && decide (t ≤ n) && decide (act / 2 ^ n = 0) &&
    decide (popcount act = t)

/-! ## 23-bit canonical wire codec -/

def packedLen (count : ℕ) : ℕ := count / 8 * 23

def packNum : List ℕ → ℕ
  | [] => 0
  | x :: v => x % 2 ^ 23 + 2 ^ 23 * packNum v

def byteNum : List ℕ → ℕ
  | [] => 0
  | x :: b => x + 2 ^ 8 * byteNum b

def pack23 (v : List ℕ) : List ℕ :=
  (List.range (23 * v.length / 8)).map (fun k => packNum v / 2 ^ (8 * k) % 2 ^ 8)

def fields (count : ℕ) (b : List ℕ) : List ℕ :=
  (List.range count).map (fun j => byteNum b / 2 ^ (23 * j) % 2 ^ 23)

def unpack23 (b : List ℕ) (count : ℕ) : Option (List ℕ) :=
  if count % 8 ≠ 0 ∨ b.length ≠ packedLen count then none
  else if (fields count b).all (fun x => decide (x < q)) then some (fields count b) else none

/-! ## Separate-(k, l, n) Weak AD-Binding (never conflating k and l) -/

/-- Effective ball-radius scale factor `R₁(σ_pre, T) = √(2πe) · (1 + 2 · 0.53 · σ_pre · √T)`. -/
noncomputable def adaR1 (σpre T : ℝ) : ℝ :=
  Real.sqrt (2 * π * Real.exp 1) * (1 + 2 * 0.53 * σpre * Real.sqrt T)

/-- Volume-to-Gaussian-mass ratio with **separate** `k` (range `R_q^k`) and `l` (domain `R_q^l`)
exponents: `R₁^(k·n) / σ_ad^(l·n)`. Never conflates `k` and `l`. -/
noncomputable def adaRatioKL (k l n : ℕ) (σpre T σad : ℝ) : ℝ :=
  adaR1 σpre T ^ (k * n) / σad ^ (l * n)

/-- Full-exponent Weak AD-Binding constraint: `√(2e) · (R₁^(k·n) / σ_ad^(l·n)) ≤ 2^(−2λ)`. -/
def adaBindingKL (k l n lam : ℕ) (σpre T σad : ℝ) : Prop :=
  Real.sqrt (2 * Real.exp 1) * adaRatioKL k l n σpre T σad ≤ (1 / 2) ^ (2 * lam)

/-- Half-exponent (Cauchy-Schwarz / Rényi-2) Weak AD-Binding constraint:
`√(2e) · √(R₁^(k·n) / σ_ad^(l·n)) ≤ 2^(−2λ)`. -/
def adaBindingKLHalf (k l n lam : ℕ) (σpre T σad : ℝ) : Prop :=
  Real.sqrt (2 * Real.exp 1) * Real.sqrt (adaRatioKL k l n σpre T σad) ≤ (1 / 2) ^ (2 * lam)

end PebbleExtracted.Spec
