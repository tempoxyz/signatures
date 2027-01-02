/-
ExpandA Random Oracle Model (ROM) NMA security reductions for ML-DSA-44, ML-DSA-65, and
ML-DSA-87, reducing ExpandA-ROM no-message-attack forgery to uniform-matrix MLWE and
SelfTargetMSIS with zero idealization slack.
-/

module

public import Link.Bridge
public import LatticeCrypto.MLDSA.SecurityExpandARO

public section

namespace MldsaSecurity.Reduction

open OracleComp OracleSpec ENNReal LatticeCrypto MLDSA MLDSA.Concrete MLDSA.NMA MldsaSecurity.Link

theorem mldsa44_nma_expandA_rom {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa44 prims44 → OracleComp (RomSpec mldsa44 prims44 M)
      (M × Option (Commitment mldsa44 prims44 × Response mldsa44 prims44))) :
    romNmaAdvantage mldsa44 prims44 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (distinguisherBRom mldsa44 prims44 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (extractorCRom mldsa44 prims44 concreteNTTRingOps main) :=
  nma_security_rom mldsa44 prims44 concreteNTTRingOps main

theorem mldsa65_nma_expandA_rom {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa65 prims65 → OracleComp (RomSpec mldsa65 prims65 M)
      (M × Option (Commitment mldsa65 prims65 × Response mldsa65 prims65))) :
    romNmaAdvantage mldsa65 prims65 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (distinguisherBRom mldsa65 prims65 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (extractorCRom mldsa65 prims65 concreteNTTRingOps main) :=
  nma_security_rom mldsa65 prims65 concreteNTTRingOps main

theorem mldsa87_nma_expandA_rom {M : Type} [DecidableEq M]
    (main : FullPublicKey mldsa87 prims87 → OracleComp (RomSpec mldsa87 prims87 M)
      (M × Option (Commitment mldsa87 prims87 × Response mldsa87 prims87))) :
    romNmaAdvantage mldsa87 prims87 concreteNTTRingOps main ≤
      LearningWithErrors.advantage (mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (distinguisherBRom mldsa87 prims87 concreteNTTRingOps main) +
      SelfTargetMSIS.advantage (extractorCRom mldsa87 prims87 concreteNTTRingOps main) :=
  nma_security_rom mldsa87 prims87 concreteNTTRingOps main

end MldsaSecurity.Reduction
