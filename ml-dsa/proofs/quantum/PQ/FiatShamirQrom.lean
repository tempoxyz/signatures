/-
Quantum Random Oracle Model (QROM) reprogramming bound for ML-DSA Fiat-Shamir-with-Abort
transcript simulation, built on `VCVio.Quantum.Oracle.ParallelReprogramming`.
-/

module

public import VCVio.Quantum.Oracle.ParallelReprogramming
public import PQ.QromOracle

public section

namespace MldsaQuantum.PQ

open MeasureTheory Matrix Quantum MLDSA MLDSA.Concrete
open scoped ENNReal ComplexOrder Kronecker

/-- **One-step quantum reprogramming bound for ML-DSA Fiat-Shamir-with-Abort.**
When reprogramming the commitment hash oracle `H` to `H'` on a subset `S` of transcript
inputs (e.g., the commitments `(m, w₁)` simulated during signing), the root acceptance
probability of any width-`k` parallel quantum query followed by any CPTNI continuation `Φ`
shifts by at most `√(4 · Tr(Π_S ρ))`, where `Π_S` projects onto queries hitting `S`. -/
theorem mldsa_fiat_shamir_reprogramming_le (p : Params) {X E C : Type}
    [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype C]
    (H H' : X → CommitHashBytes p) (k : ℕ) (S : Set X) (h : ∀ x ∉ S, H x = H' x)
    (Φ : MatrixMap ((Fin k → X × CommitHashBytes p) × E) C)
    (hΦ : Φ.IsCP) (hT : Φ.IsTNI)
    {ρ : Matrix ((Fin k → X × CommitHashBytes p) × E) ((Fin k → X × CommitHashBytes p) × E) ℂ}
    (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (Φ (MatrixMap.conj (parallelOracleUnitary H k ⊗ₖ
      (1 : Matrix E E ℂ)) ρ)).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (Φ (MatrixMap.conj (parallelOracleUnitary H' k ⊗ₖ
        (1 : Matrix E E ℂ)) ρ)).trace.re ^ (2⁻¹ : ℝ) +
      (4 * ENNReal.ofReal (MatrixMap.conj
        (parallelInputProjector (Y := CommitHashBytes p) k S ⊗ₖ (1 : Matrix E E ℂ)) ρ).trace.re) ^
          (2⁻¹ : ℝ) :=
  rpow_inv_two_parallel_reprogramming_le H H' k S h Φ hΦ hT hρ

end MldsaQuantum.PQ
