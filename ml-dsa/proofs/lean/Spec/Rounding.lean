import Spec.RoundingCoeff
import Spec.Arithmetic
import LatticeCrypto.MLDSA.Concrete.Rounding

/-!
# ML-DSA Rounding Specification Bridge

Bridges FIPS 204 Algorithms 35–40 (`Power2Round`, `Decompose`, `HighBits`, `LowBits`,
`MakeHint`, `UseHint`) with VCVio's `MLDSA.Concrete.Rounding`.
-/

namespace MlDsaSpec

open MLDSA MLDSA.Concrete

/-- The shared Algorithm 40 is definitionally VCVio's coefficient function,
which `MLDSA.Concrete.useHint` maps over all polynomial coefficients. -/
theorem useHintNat_eq_useHintCoeff (h : Bool) (r : Coeff) (gamma2 : Nat) :
    useHintNat h r.val gamma2 = useHintCoeff h r gamma2 := rfl

/-- Re-export VCVio's `Power2Round` decomposition law: `r₁ · 2^d + r₀ = r`. -/
theorem fips_power2Round_decomp (r : Rq) :
    power2RoundShift (power2RoundHigh r) + power2RoundLow r = r :=
  concretePower2Round_high_low_decomp r

/-- Re-export VCVio's `Power2Round` low-part bound: `‖r₀‖∞ ≤ 2^(d-1)`. -/
theorem fips_power2Round_bound (r : Rq) :
    LatticeCrypto.cInfNorm (power2RoundLow r) ≤ 2 ^ (D - 1) := by
  rw [← concretePower2Round_remainder_eq_low]
  exact concretePower2Round_bound r

/-- Re-export VCVio's `Decompose` identity: `HighBits(r) · 2γ₂ + LowBits(r) = r`. -/
theorem fips_decompose_identity (p : Params) (r : Rq) :
    highBitsShift p (highBits p r) + lowBits p r = r :=
  concreteRounding_high_low_decomp p r

/-- Re-export VCVio's `LowBits` bound for approved parameter sets: `‖LowBits(r)‖∞ ≤ γ₂`. -/
theorem fips_lowBits_bound (p : Params) (hp : p.isApproved) (r : Rq) :
    LatticeCrypto.cInfNorm (lowBits p r) ≤ p.gamma2 := by
  have hγ : 0 < p.gamma2 := by rcases hp with rfl | rfl | rfl <;> decide
  have hq : 2 * p.gamma2 < Q := by rcases hp with rfl | rfl | rfl <;> decide
  exact concreteRounding_lowBits_bound p hγ hq r

/-- Re-export VCVio's `UseHint` correctness for approved parameter sets. -/
theorem fips_useHint_correct (p : Params) (hp : p.isApproved) (z r : Rq)
    (hz : LatticeCrypto.cInfNorm z ≤ p.gamma2) :
    useHint p (makeHint p z r) r = highBits p (r + z) := by
  have hlaws := concreteRoundingLaws_of_isApproved p hp
  exact hlaws.useHint_correct z r (by simpa using hz)

/-- Every `HighBits` coefficient for an approved parameter set is strictly below `m = (q-1)/(2γ₂)`. -/
theorem fips_highBits_lt_m (p : Params) (hp : p.isApproved) (r : Rq) (i : Fin N) :
    ((highBits p r).get i).val < (Q - 1) / (2 * p.gamma2) :=
  highBits_coeff_val_lt_m p hp r i

/-- Power2Round high coefficient `r₁` is strictly less than `2^10 = 1024`. -/
theorem power2RoundCoeff_high_lt (r : Coeff) :
    (power2RoundCoeff r).1 < 1024 := by
  unfold power2RoundCoeff power2Scale
  have hlt : r.val < 8380417 := ZMod.val_lt r
  have hd : 2 ^ droppedBits = 8192 := by decide
  rw [hd]
  dsimp only
  split_ifs <;> omega

/-- `t₁ · 2^d < Q` for every `Power2Round` high coefficient `t₁`, justifying Rust's
    unreduced `x.0 << 13` shift in `verifying.rs`. -/
theorem t1_shift_lt_q (r : Coeff) :
    (power2RoundCoeff r).1 * 2 ^ D < Q := by
  have h := power2RoundCoeff_high_lt r
  have hd : 2 ^ D = 8192 := by decide
  have hq : Q = 8380417 := rfl
  rw [hd, hq]
  omega

end MlDsaSpec
