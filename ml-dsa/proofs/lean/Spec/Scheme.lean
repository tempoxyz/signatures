import Spec.NTT
import Spec.Rounding
import Spec.Encoding
import Spec.Sampling
import LatticeCrypto.MLDSA.Signature

/-!
# ML-DSA Scheme Specification Bridge

Connects FIPS 204 Algorithms 6, 7, 8 (`KeyGen_internal`, `Sign_internal`, `Verify_internal`)
to VCVio's `MLDSA.keyGenFromSeed`, `MLDSA.fipsSignAttempt`, `MLDSA.fipsSignLoop`, and
`MLDSA.fipsVerify`.
-/

namespace MlDsaSpec

open MLDSA MLDSA.Concrete

/-- Concrete FIPS 204 KeyGen from a 32-byte seed using VCVio's concrete NTT. -/
abbrev fipsKeyGenFromSeed (p : Params) (prims : Primitives p) (seed : Bytes 32) :
    PublicKey p prims × SecretKey p :=
  MLDSA.keyGenFromSeed p prims concreteNTTRingOps seed

/-- Concrete FIPS 204 single signing attempt using VCVio's concrete NTT. -/
abbrev fipsSignAttemptConcrete (p : Params) (prims : Primitives p)
    (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu : Bytes 64) (rhoDoublePrime : Bytes 64) (kappa : Nat) :
    Option (FIPSSignature p prims) :=
  MLDSA.fipsSignAttempt p prims concreteNTTRingOps sk aHat mu rhoDoublePrime kappa

/-- Concrete FIPS 204 verification using VCVio's concrete NTT. -/
abbrev fipsVerifyConcrete (p : Params) (prims : Primitives p)
    (pk : PublicKey p prims) (msg : List Byte) (sig : FIPSSignature p prims) : Bool :=
  MLDSA.fipsVerify p prims concreteNTTRingOps pk msg sig

end MlDsaSpec
