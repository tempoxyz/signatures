/-
EUF-CMA reductions for ML-DSA-44, ML-DSA-65, and ML-DSA-87 from MLWE + SelfTargetMSIS +
Fiat-Shamir-with-Abort over VCVio's concrete FIPS 204 primitives.
-/

module

public import Link.Bridge
public import Extern.MLDSA.SecurityCMA

public section

namespace MldsaSecurity.Reduction

open OracleComp OracleSpec ENNReal LatticeCrypto MLDSA MLDSA.Concrete MldsaSecurity.Link

/-- **ML-DSA-44 EUF-CMA (bounded signing loop)** at concrete FIPS 204 primitives.
Reduces EUF-CMA advantage to uniform-matrix MLWE + SelfTargetMSIS + Fiat-Shamir-with-Abort loss. -/
theorem mldsa44_euf_cma_bounded {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa44 prims44 concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa44 prims44 × Response mldsa44 prims44))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 prims44 concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims44 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims44 concreteNTTRingOps)
              (matrixRelation mldsa44 prims44 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims44 concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 prims44 concreteNTTRingOps
          (romMainOfMatrix mldsa44 prims44 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 prims44 concreteNTTRingOps)
              (matrixRelation mldsa44 prims44 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 prims44 concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 117)⁻¹ 1 0
        ((2 : ℝ) ^ 239)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa44_bounded adv qS qH hQ

/-- **ML-DSA-65 EUF-CMA (bounded signing loop)** at concrete FIPS 204 primitives. -/
theorem mldsa65_euf_cma_bounded {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa65 prims65 concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa65 prims65 × Response mldsa65 prims65))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims65 concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims65 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims65 concreteNTTRingOps)
              (matrixRelation mldsa65 prims65 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims65 concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims65 concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims65 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims65 concreteNTTRingOps)
              (matrixRelation mldsa65 prims65 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims65 concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 449)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa65_bounded adv qS qH hQ

/-- **ML-DSA-87 EUF-CMA (bounded signing loop)** at concrete FIPS 204 primitives. -/
theorem mldsa87_euf_cma_bounded {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary
      (matrixSignature mldsa87 prims87 concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa87 prims87 × Response mldsa87 prims87))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 prims87 concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims87 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims87 concreteNTTRingOps)
              (matrixRelation mldsa87 prims87 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims87 concreteNTTRingOps) adv))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 prims87 concreteNTTRingOps
          (romMainOfMatrix mldsa87 prims87 concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 prims87 concreteNTTRingOps)
              (matrixRelation mldsa87 prims87 concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 prims87 concreteNTTRingOps) adv))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 839)⁻¹ maxAttempts) :=
  MLDSA.Concrete.euf_cma_mldsa87_bounded adv qS qH hQ

end MldsaSecurity.Reduction
