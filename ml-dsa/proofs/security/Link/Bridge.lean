/-
Concrete-to-abstract bridge for ML-DSA-44, ML-DSA-65, and ML-DSA-87 over VCVio's
`LatticeCrypto.MLDSA` and `Extern.MLDSA`.

Discharges `Primitives.Laws`, proves non-vacuity of the abstract hypotheses at every
FIPS 204 parameter set, and exports completeness and perfect HVZK.
-/

module

public import Link.Params
public import Extern.MLDSA.Laws
public import Extern.MLDSA.NonVacuity
public import Extern.MLDSA.SecurityCMA
public import LatticeCrypto.MLDSA.Security
public import LatticeCrypto.MLDSA.SecurityMatrix
public import LatticeCrypto.MLDSA.Signature

public section

namespace MldsaSecurity.Link

open MLDSA MLDSA.Concrete

/-! ## Discharged `Primitives.Laws` for all three FIPS 204 parameter sets -/

theorem mldsa44_laws : Primitives.Laws prims44 concreteNTTRingOps :=
  concretePrimitives_laws mldsa44 (Or.inl rfl)

theorem mldsa65_laws : Primitives.Laws prims65 concreteNTTRingOps :=
  concretePrimitives_laws mldsa65 (Or.inr (Or.inl rfl))

theorem mldsa87_laws : Primitives.Laws prims87 concreteNTTRingOps :=
  concretePrimitives_laws mldsa87 (Or.inr (Or.inr rfl))

/-! ## Non-vacuity certificates for all three FIPS 204 parameter sets -/

theorem mldsa44_laws_inhabited :
    Nonempty (Primitives.Laws prims44 concreteNTTRingOps) := ⟨mldsa44_laws⟩

theorem mldsa65_laws_inhabited :
    Nonempty (Primitives.Laws prims65 concreteNTTRingOps) := ⟨mldsa65_laws⟩

theorem mldsa87_laws_inhabited :
    Nonempty (Primitives.Laws prims87 concreteNTTRingOps) := ⟨mldsa87_laws⟩

/-! ## Completeness of the identification scheme and FIPS 204 sign/verify -/

theorem mldsa44_ids_complete :
    (identificationScheme mldsa44 prims44 concreteNTTRingOps).Complete :=
  idsWithAbort_complete mldsa44 prims44 concreteNTTRingOps mldsa44_laws

theorem mldsa65_ids_complete :
    (identificationScheme mldsa65 prims65 concreteNTTRingOps).Complete :=
  idsWithAbort_complete mldsa65 prims65 concreteNTTRingOps mldsa65_laws

theorem mldsa87_ids_complete :
    (identificationScheme mldsa87 prims87 concreteNTTRingOps).Complete :=
  idsWithAbort_complete mldsa87 prims87 concreteNTTRingOps mldsa87_laws

theorem mldsa44_fipsSign_correct
    (pk : PublicKey mldsa44 prims44) (sk : SecretKey mldsa44)
    (msg : List Byte) (sig : FIPSSignature mldsa44 prims44)
    (rhoDoublePrime : Bytes 64) (maxAttempts : ℕ)
    (h_valid : validKeyPair mldsa44 prims44 concreteNTTRingOps pk sk = true)
    (h_sign : fipsSignLoop mldsa44 prims44 concreteNTTRingOps sk
      (prims44.expandA pk.rho) (prims44.hashMessage sk.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    fipsVerify mldsa44 prims44 concreteNTTRingOps pk msg sig = true :=
  fipsSign_fipsVerify_correct mldsa44 prims44 concreteNTTRingOps pk sk msg sig
    rhoDoublePrime maxAttempts h_valid mldsa44_laws h_sign

theorem mldsa65_fipsSign_correct
    (pk : PublicKey mldsa65 prims65) (sk : SecretKey mldsa65)
    (msg : List Byte) (sig : FIPSSignature mldsa65 prims65)
    (rhoDoublePrime : Bytes 64) (maxAttempts : ℕ)
    (h_valid : validKeyPair mldsa65 prims65 concreteNTTRingOps pk sk = true)
    (h_sign : fipsSignLoop mldsa65 prims65 concreteNTTRingOps sk
      (prims65.expandA pk.rho) (prims65.hashMessage sk.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    fipsVerify mldsa65 prims65 concreteNTTRingOps pk msg sig = true :=
  fipsSign_fipsVerify_correct mldsa65 prims65 concreteNTTRingOps pk sk msg sig
    rhoDoublePrime maxAttempts h_valid mldsa65_laws h_sign

theorem mldsa87_fipsSign_correct
    (pk : PublicKey mldsa87 prims87) (sk : SecretKey mldsa87)
    (msg : List Byte) (sig : FIPSSignature mldsa87 prims87)
    (rhoDoublePrime : Bytes 64) (maxAttempts : ℕ)
    (h_valid : validKeyPair mldsa87 prims87 concreteNTTRingOps pk sk = true)
    (h_sign : fipsSignLoop mldsa87 prims87 concreteNTTRingOps sk
      (prims87.expandA pk.rho) (prims87.hashMessage sk.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    fipsVerify mldsa87 prims87 concreteNTTRingOps pk msg sig = true :=
  fipsSign_fipsVerify_correct mldsa87 prims87 concreteNTTRingOps pk sk msg sig
    rhoDoublePrime maxAttempts h_valid mldsa87_laws h_sign

/-! ## Perfect HVZK of the explicit-matrix identification scheme -/

theorem mldsa44_perfectHVZK :
    (identificationSchemeMatrix mldsa44 prims44 concreteNTTRingOps).PerfectHVZK
      (simMatrix mldsa44 prims44 concreteNTTRingOps) :=
  identificationSchemeMatrix_perfectHVZK mldsa44 prims44 concreteNTTRingOps mldsa44_laws (by decide)

theorem mldsa65_perfectHVZK :
    (identificationSchemeMatrix mldsa65 prims65 concreteNTTRingOps).PerfectHVZK
      (simMatrix mldsa65 prims65 concreteNTTRingOps) :=
  identificationSchemeMatrix_perfectHVZK mldsa65 prims65 concreteNTTRingOps mldsa65_laws (by decide)

theorem mldsa87_perfectHVZK :
    (identificationSchemeMatrix mldsa87 prims87 concreteNTTRingOps).PerfectHVZK
      (simMatrix mldsa87 prims87 concreteNTTRingOps) :=
  identificationSchemeMatrix_perfectHVZK mldsa87 prims87 concreteNTTRingOps mldsa87_laws (by decide)

end MldsaSecurity.Link
