/-!
# ML-DSA Parameter Sets (FIPS 204 & ml-dsa/src/lib.rs, param.rs)

Exact byte sizes and algebraic bounds for ML-DSA-44, ML-DSA-65, and ML-DSA-87.
-/

namespace MlDsaGateA

/-- Prime modulus q = 2^23 - 2^13 + 1 = 8380417 (BaseField::Q). -/
def Q : Nat := 8380417

/-- Polynomial degree N = 256. -/
def N : Nat := 256

/-- Dropped bits d = 13 (SpecD). -/
def D : Nat := 13

/-- Number of 4-coefficient groups per 256-coefficient polynomial (256 / 4 = 64). -/
def GROUPS : Nat := 64

/-- Bit width of t1 coefficients: bitlen(q - 1) - d = 23 - 13 = 10. -/
def T1_BITS : Nat := 10

/-- Encoded byte length of one t1 polynomial: 256 * 10 / 8 = 320. -/
def T1_POLY_BYTES : Nat := 320

/-- Byte length of public seed rho. -/
def RHO_BYTES : Nat := 32

/-- FIPS 204 / Rust ParameterSet specification for ML-DSA. -/
structure ParamSet where
  k : Nat
  l : Nat
  eta : Nat
  gamma1Bits : Nat
  gamma2 : Nat
  lambdaBytes : Nat
  omega : Nat
  tau : Nat
  deriving DecidableEq, Repr

namespace ParamSet

def gamma1 (p : ParamSet) : Nat := 2 ^ p.gamma1Bits

/-- Bit width per z coefficient: gamma1Bits + 1 (18 for ML-DSA-44, 20 for ML-DSA-65/87). -/
def zBits (p : ParamSet) : Nat := p.gamma1Bits + 1

/-- Bytes per 4-coefficient z chunk: zBits / 2 (9 for 18-bit, 10 for 20-bit). -/
def zChunkBytes (p : ParamSet) : Nat := p.zBits / 2

/-- Encoded bytes per z polynomial: 64 * zChunkBytes = 32 * zBits. -/
def zPolyBytes (p : ParamSet) : Nat := GROUPS * p.zChunkBytes

/-- Encoded bytes for z vector: l * zPolyBytes. -/
def zBytes (p : ParamSet) : Nat := p.l * p.zPolyBytes

/-- Encoded bytes for hint: omega + k. -/
def hintBytes (p : ParamSet) : Nat := p.omega + p.k

/-- Encoded bytes for full signature: lambdaBytes + zBytes + hintBytes. -/
def sigBytes (p : ParamSet) : Nat := p.lambdaBytes + p.zBytes + p.hintBytes

/-- Encoded bytes for t1 vector: k * 320. -/
def t1Bytes (p : ParamSet) : Nat := p.k * T1_POLY_BYTES

/-- Encoded bytes for full public key: 32 + k * 320. -/
def pkBytes (p : ParamSet) : Nat := RHO_BYTES + p.t1Bytes

/-- beta = tau * eta. -/
def beta (p : ParamSet) : Nat := p.tau * p.eta

/-- Strict infinity-norm upper bound for z in Signature::decode: gamma1 - beta. -/
def gamma1MinusBeta (p : ParamSet) : Nat := p.gamma1 - p.beta

/-- Structural well-formedness satisfied by ML-DSA-44, ML-DSA-65, and ML-DSA-87. -/
structure Valid (p : ParamSet) : Prop where
  kPos : 0 < p.k
  lPos : 0 < p.l
  omegaLt256 : p.omega < 256
  zBitsValid : p.zBits = 18 ∨ p.zBits = 20
  twoGamma1LtQ : 2 * p.gamma1 < Q
  betaLtGamma1 : p.beta < p.gamma1

end ParamSet

/-- ML-DSA-44 (FIPS 204 Table 1, ml-dsa/src/lib.rs:221). -/
def mlDsa44 : ParamSet :=
  { k := 4, l := 4, eta := 2, gamma1Bits := 17, gamma2 := 95232,
    lambdaBytes := 32, omega := 80, tau := 39 }

/-- ML-DSA-65 (FIPS 204 Table 1, ml-dsa/src/lib.rs:241). -/
def mlDsa65 : ParamSet :=
  { k := 6, l := 5, eta := 4, gamma1Bits := 19, gamma2 := 261888,
    lambdaBytes := 48, omega := 55, tau := 49 }

/-- ML-DSA-87 (FIPS 204 Table 1, ml-dsa/src/lib.rs:259). -/
def mlDsa87 : ParamSet :=
  { k := 8, l := 7, eta := 2, gamma1Bits := 19, gamma2 := 261888,
    lambdaBytes := 64, omega := 75, tau := 60 }

theorem mlDsa44_valid : mlDsa44.Valid := by
  refine ⟨by decide, by decide, by decide, Or.inl rfl, by decide, by decide⟩

theorem mlDsa65_valid : mlDsa65.Valid := by
  refine ⟨by decide, by decide, by decide, Or.inr rfl, by decide, by decide⟩

theorem mlDsa87_valid : mlDsa87.Valid := by
  refine ⟨by decide, by decide, by decide, Or.inr rfl, by decide, by decide⟩

theorem mlDsa44_sizes :
    mlDsa44.pkBytes = 1312 ∧ mlDsa44.sigBytes = 2420 ∧
    mlDsa44.zPolyBytes = 576 ∧ mlDsa44.hintBytes = 84 := by
  decide

theorem mlDsa65_sizes :
    mlDsa65.pkBytes = 1952 ∧ mlDsa65.sigBytes = 3309 ∧
    mlDsa65.zPolyBytes = 640 ∧ mlDsa65.hintBytes = 61 := by
  decide

theorem mlDsa87_sizes :
    mlDsa87.pkBytes = 2592 ∧ mlDsa87.sigBytes = 4627 ∧
    mlDsa87.zPolyBytes = 640 ∧ mlDsa87.hintBytes = 83 := by
  decide

end MlDsaGateA
