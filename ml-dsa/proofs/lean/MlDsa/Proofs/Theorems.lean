import Spec.Correctness

/-!
# Headline FIPS 204 Specification Correctness Theorems

Pure FIPS 204 / VCVio specification correctness theorems for ML-DSA-44, ML-DSA-65,
and ML-DSA-87.

The earlier hand-transcribed Lean models of Rust `ml-dsa` (`Algebra.lean`, `Ntt.lean`,
`NttAvx2.lean`, `Hint.lean`, `Encode.lean`, `Sampling.lean`) have been retired.
All proofs about the live Rust `ml-dsa` implementation live in
`ml-dsa/proofs/lean-extracted/` and are proved directly over Aeneas/Charon-extracted
Rust MIR.
-/

namespace MlDsa.Proofs

open MLDSA MLDSA.Concrete MlDsaSpec

/-- End-to-end FIPS 204 spec correctness for ML-DSA-44. -/
theorem mldsa44_correctness (prims : Primitives MLDSA.mldsa44)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa44 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa44 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa44 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa44 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

/-- End-to-end FIPS 204 spec correctness for ML-DSA-65. -/
theorem mldsa65_correctness (prims : Primitives MLDSA.mldsa65)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa65 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa65 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa65 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa65 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

/-- End-to-end FIPS 204 spec correctness for ML-DSA-87. -/
theorem mldsa87_correctness (prims : Primitives MLDSA.mldsa87)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa87 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa87 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa87 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa87 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

end MlDsa.Proofs
