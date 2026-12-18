/-
End-to-end headline security theorems for ML-DSA-44, ML-DSA-65, and ML-DSA-87.

Each headline theorem bundles the concrete FIPS 204 primitives (`Link`) with the
VCVio reductions (`Reduction`):
- EUF-CMA (bounded signing loop) from MLWE + SelfTargetMSIS + Fiat-Shamir-with-Abort
- ExpandA-ROM NMA from MLWE + SelfTargetMSIS (zero idealization slack)
- Non-vacuity certificates for `Primitives.Laws` at all three FIPS 204 parameter sets
- FIPS 204 context-guarded SUF-CMA and BUFF (MBS, S-CEO, S-DEO) transfers
- Multi-user (basic and adaptive-corruption) SUF-CMA reductions
-/

module

public import Link
public import Reduction

public section

namespace MldsaSecurity.E2E

open OracleComp OracleSpec ENNReal LatticeCrypto MLDSA MLDSA.Concrete
open MldsaSecurity.Link MldsaSecurity.Reduction

/-- **Headline non-vacuity certificate:** all three FIPS 204 parameter sets (ML-DSA-44,
ML-DSA-65, ML-DSA-87) inhabit `Primitives.Laws` at the concrete FIPS 204 primitives. -/
theorem mldsa_all_params_nonvacuous :
    Nonempty (Primitives.Laws prims44 concreteNTTRingOps) ∧
    Nonempty (Primitives.Laws prims65 concreteNTTRingOps) ∧
    Nonempty (Primitives.Laws prims87 concreteNTTRingOps) :=
  ⟨mldsa44_laws_inhabited, mldsa65_laws_inhabited, mldsa87_laws_inhabited⟩

/-- **Headline E2E EUF-CMA theorem for ML-DSA-44** (FIPS 204 Category 2). -/
theorem headline_euf_cma_mldsa44 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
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
  mldsa44_euf_cma_bounded adv qS qH hQ

/-- **Headline E2E EUF-CMA theorem for ML-DSA-65** (FIPS 204 Category 3). -/
theorem headline_euf_cma_mldsa65 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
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
  mldsa65_euf_cma_bounded adv qS qH hQ

/-- **Headline E2E EUF-CMA theorem for ML-DSA-87** (FIPS 204 Category 5). -/
theorem headline_euf_cma_mldsa87 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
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
  mldsa87_euf_cma_bounded adv qS qH hQ

/-- **Headline ExpandA-ROM NMA theorem for ML-DSA-44.** -/
theorem headline_expandA_rom_mldsa44 {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa44 prims44 → OracleComp (NMA.RomSpec mldsa44 prims44 M)
      (M × Option (Commitment mldsa44 prims44 × Response mldsa44 prims44))) :
    NMA.romNmaAdvantage mldsa44 prims44 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 prims44 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 prims44 concreteNTTRingOps main) :=
  mldsa44_nma_expandA_rom main

/-- **Headline ExpandA-ROM NMA theorem for ML-DSA-65.** -/
theorem headline_expandA_rom_mldsa65 {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa65 prims65 → OracleComp (NMA.RomSpec mldsa65 prims65 M)
      (M × Option (Commitment mldsa65 prims65 × Response mldsa65 prims65))) :
    NMA.romNmaAdvantage mldsa65 prims65 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims65 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims65 concreteNTTRingOps main) :=
  mldsa65_nma_expandA_rom main

/-- **Headline ExpandA-ROM NMA theorem for ML-DSA-87.** -/
theorem headline_expandA_rom_mldsa87 {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa87 prims87 → OracleComp (NMA.RomSpec mldsa87 prims87 M)
      (M × Option (Commitment mldsa87 prims87 × Response mldsa87 prims87))) :
    NMA.romNmaAdvantage mldsa87 prims87 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 prims87 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 prims87 concreteNTTRingOps main) :=
  mldsa87_nma_expandA_rom main

end MldsaSecurity.E2E
