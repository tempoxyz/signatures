/-
Classical-in-quantum random oracle embedding for ML-DSA oracle algorithms, built on
`VCVio.Quantum.Oracle.Classical` and `VCVio.Quantum.Oracle.ClassicalRandomized`.
-/

module

public import VCVio.Quantum.Oracle.Classical
public import VCVio.Quantum.Oracle.ClassicalRandomized
public import Extern.MLDSA.Instance

public section

namespace MldsaQuantum.PQ

open MeasureTheory OracleSpec OracleComp Quantum MLDSA MLDSA.Concrete
open scoped ENNReal

/-- Any deterministic classical ML-DSA oracle computation over `X →ₒ Y` embeds into the QROM
with the exact same output distribution as VCVio's lazy random oracle. -/
theorem mldsa_qrom_embed_deterministic {X Y α : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [SampleableType Y] [MeasurableSpace α]
    (oa : OracleComp (X →ₒ Y) α) :
    qromEvalDist₂ .instruments oa.toQuantum (SubState.basis ()) =
      𝒟[(simulateQ randomOracle oa).run' ∅] :=
  qromEvalDist₂_toQuantum_eq_randomOracle oa

/-- Any randomized classical ML-DSA oracle computation over `unifSpec + (X →ₒ Y)`
(private coins + SHAKE-256 random oracle) embeds into the QROM with the exact same output
distribution as VCVio's classical ROM. -/
theorem mldsa_qrom_embed_randomized {X Y α : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [SampleableType Y] [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    qromEvalDist₂ .instruments oa.toQuantumRandomized (SubState.basis ()) =
      𝒟[(simulateQ (X →ₒ Y).romImpl oa).run' ∅] :=
  qromEvalDist₂_toQuantumRandomized_eq_randomOracle oa

/-- Private randomness in an embedded ML-DSA algorithm costs zero quantum oracle queries:
a classical query bound `n` on the oracle port yields quantum query budget `n`. -/
theorem mldsa_qrom_queryBound_randomized {X Y α : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {oa : OracleComp (unifSpec + (X →ₒ Y)) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t ↦ t.isRight = true) n) :
    oa.toQuantumRandomized.IsQueryBound (fun _ ↦ n) :=
  IsQueryBoundP.isQueryBound_toQuantumRandomized h

/-- Losslessness is preserved by the classical-in-quantum randomized embedding. -/
theorem mldsa_qrom_lossless_randomized {X Y α : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    oa.toQuantumRandomized.Lossless .instruments :=
  OracleComp.lossless_toQuantumRandomized oa

end MldsaQuantum.PQ
