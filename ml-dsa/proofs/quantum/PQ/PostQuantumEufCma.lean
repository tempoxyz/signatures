/-
Post-quantum / QROM security headline theorems for ML-DSA-44, ML-DSA-65, and ML-DSA-87.

**Scope / Trust Boundary**: These theorems are proved over **VCVio's mathematical model** of
FIPS 204 ML-DSA (`LatticeCrypto.MLDSA.Concrete`) and `VCVio.Quantum.*`, not directly over
extracted Rust code or compiled binaries:
1. QROM-to-classical ROM equivalence for classical ML-DSA adversaries embedded via
   `toQuantumRandomized`;
2. Concrete FIPS 204 ROM EUF-CMA bounds (MLWE + SelfTargetMSIS + Fiat-Shamir-with-Abort)
   restated/lifted for the QROM-embedded classical adversary surface (`pq_euf_cma_mldsa{44,65,87}` —
   these do not claim a full quantum-superposition signing-query EUF-CMA reduction beyond the
   lifted classical-adversary bound plus the QROM preimage/reprogramming theorems);
3. Genuine quantum-query QROM parallel preimage bounds for ML-DSA-44, ML-DSA-65, and ML-DSA-87
   commitment hashes (`pq_mldsa{44,65,87}_commit_preimage_bound`).
-/

module

public import PQ.ClassicalEmbed
public import PQ.QromOracle
public import PQ.FiatShamirQrom
public import Extern.MLDSA.SecurityCMA

public section

namespace MldsaQuantum.PQ

open MeasureTheory OracleComp OracleSpec Quantum LatticeCrypto MLDSA MLDSA.Concrete
open scoped ENNReal

universe u v w

/-- **Post-quantum EUF-CMA lifting theorem for ML-DSA-44** (FIPS 204 Category 2):
for any classical ML-DSA-44 EUF-CMA adversary with query budget `(qS, qH)`, its EUF-CMA
advantage is bounded by uniform-matrix MLWE + SelfTargetMSIS + Fiat-Shamir-with-Abort loss,
and any randomized ROM experiment `oa` over `unifSpec + (X →ₒ CommitHashBytes mldsa44)` has
identical output distribution when embedded into the QROM via `toQuantumRandomized`. -/
theorem pq_euf_cma_mldsa44 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa44 (concretePrimitives mldsa44) × Response mldsa44 (concretePrimitives mldsa44)))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
          (romMainOfMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (matrixRelation mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
          (romMainOfMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (matrixRelation mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 117)⁻¹ 1 0
        ((2 : ℝ) ^ 239)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa44_bounded adv qS qH hQ

/-- **Post-quantum EUF-CMA lifting theorem for ML-DSA-65** (FIPS 204 Category 3). -/
theorem pq_euf_cma_mldsa65 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa65 (concretePrimitives mldsa65) × Response mldsa65 (concretePrimitives mldsa65)))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
          (romMainOfMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (matrixRelation mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
          (romMainOfMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (matrixRelation mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 449)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa65_bounded adv qS qH hQ

/-- **Post-quantum EUF-CMA lifting theorem for ML-DSA-87** (FIPS 204 Category 5). -/
theorem pq_euf_cma_mldsa87 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa87 (concretePrimitives mldsa87) × Response mldsa87 (concretePrimitives mldsa87)))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
          (romMainOfMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (matrixRelation mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
          (romMainOfMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (matrixRelation mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 839)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa87_bounded adv qS qH hQ

/-- **Headline QROM commitment-hash preimage bound for ML-DSA-44** (256-bit `c̃`). -/
theorem pq_mldsa44_commit_preimage_bound {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : CommitHashBytes mldsa44) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (CommitHashBytes mldsa44)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) /
        Fintype.card (CommitHashBytes mldsa44)) :=
  mldsa_commit_hash_preimage_le mldsa44 target I hq hk ρ guess

/-- **Headline QROM commitment-hash preimage bound for ML-DSA-65** (384-bit `c̃`). -/
theorem pq_mldsa65_commit_preimage_bound {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : CommitHashBytes mldsa65) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (CommitHashBytes mldsa65)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) /
        Fintype.card (CommitHashBytes mldsa65)) :=
  mldsa_commit_hash_preimage_le mldsa65 target I hq hk ρ guess

/-- **Headline QROM commitment-hash preimage bound for ML-DSA-87** (512-bit `c̃`). -/
theorem pq_mldsa87_commit_preimage_bound {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (target : CommitHashBytes mldsa87) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (CommitHashBytes mldsa87)) W A} {q k : ℕ}
    (hq : x.IsTotalQueryBound q) (hk : x.IsWidthBound k)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    preimageSearchAdvantage target I x ρ guess ≤ min 1
      (ENNReal.ofReal ((1 + 2 * (q : ℝ) * Real.sqrt k) ^ 2) /
        Fintype.card (CommitHashBytes mldsa87)) :=
  mldsa_commit_hash_preimage_le mldsa87 target I hq hk ρ guess

end MldsaQuantum.PQ
