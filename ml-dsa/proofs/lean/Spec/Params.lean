import LatticeCrypto.MLDSA.Params

/-!
# FIPS 204 ML-DSA Parameter Sets and Rust Crate Correspondence

Bridges the Rust `ml-dsa` crate parameter constants (`ml-dsa/src/lib.rs`, `ml-dsa/src/param.rs`,
`ml-dsa/src/algebra.rs`) to VCVio's `MLDSA.Params` (`mldsa44`, `mldsa65`, `mldsa87`).
-/

namespace MlDsaSpec

open MLDSA

/-- Fixed FIPS 204 prime modulus `q = 2^23 - 2^13 + 1 = 8380417`. -/
abbrev Q : Nat := MLDSA.modulus

/-- Fixed FIPS 204 ring degree `n = 256`. -/
abbrev N : Nat := MLDSA.ringDegree

/-- Fixed FIPS 204 dropped bits `d = 13`. -/
abbrev D : Nat := MLDSA.droppedBits

/-- Primitive 512th root of unity `ζ = 1753`. -/
abbrev ZETA_NAT : Nat := 1753

/-- `2 * γ₂` for ML-DSA-44 (`TWO_GAMMA2_44` in `algebra.rs`). -/
def TWO_GAMMA2_44 : Nat := 190464

/-- `2 * γ₂` for ML-DSA-65 and ML-DSA-87 (`TWO_GAMMA2_65_87` in `algebra.rs`). -/
def TWO_GAMMA2_65_87 : Nat := 523776

theorem Q_eq : Q = 8380417 := rfl
theorem N_eq : N = 256 := rfl
theorem D_eq : D = 13 := rfl
theorem Q_prime : Nat.Prime Q := MLDSA.modulus_prime

theorem two_gamma2_44_eq : 2 * MLDSA.mldsa44.gamma2 = TWO_GAMMA2_44 := by decide
theorem two_gamma2_65_eq : 2 * MLDSA.mldsa65.gamma2 = TWO_GAMMA2_65_87 := by decide
theorem two_gamma2_87_eq : 2 * MLDSA.mldsa87.gamma2 = TWO_GAMMA2_65_87 := by decide

theorem two_gamma2_44_mul_44 : TWO_GAMMA2_44 * 44 = Q - 1 := by decide
theorem two_gamma2_65_87_mul_16 : TWO_GAMMA2_65_87 * 16 = Q - 1 := by decide

theorem mldsa44_approved : MLDSA.mldsa44.isApproved := Or.inl rfl
theorem mldsa65_approved : MLDSA.mldsa65.isApproved := Or.inr (Or.inl rfl)
theorem mldsa87_approved : MLDSA.mldsa87.isApproved := Or.inr (Or.inr rfl)

/-- Rust crate parameter record mirroring `ParameterSet` in `ml-dsa/src/lib.rs`. -/
structure RustParams where
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  lambdaBytes : Nat
  gamma1 : Nat
  gamma2 : Nat
  twoGamma2 : Nat
  omega : Nat
  beta : Nat
  gamma1MinusBeta : Nat
  gamma2MinusBeta : Nat
  deriving Repr, DecidableEq

def rustMlDsa44 : RustParams := {
  k := 4, l := 4, eta := 2, tau := 39, lambdaBytes := 32,
  gamma1 := 2^17, gamma2 := 95232, twoGamma2 := 190464, omega := 80,
  beta := 78, gamma1MinusBeta := 2^17 - 78, gamma2MinusBeta := 95232 - 78
}

def rustMlDsa65 : RustParams := {
  k := 6, l := 5, eta := 4, tau := 49, lambdaBytes := 48,
  gamma1 := 2^19, gamma2 := 261888, twoGamma2 := 523776, omega := 55,
  beta := 196, gamma1MinusBeta := 2^19 - 196, gamma2MinusBeta := 261888 - 196
}

def rustMlDsa87 : RustParams := {
  k := 8, l := 7, eta := 2, tau := 60, lambdaBytes := 64,
  gamma1 := 2^19, gamma2 := 261888, twoGamma2 := 523776, omega := 75,
  beta := 120, gamma1MinusBeta := 2^19 - 120, gamma2MinusBeta := 261888 - 120
}

/-- Convert a VCVio `MLDSA.Params` record to the corresponding `RustParams`. -/
def ofVCVioParams (p : MLDSA.Params) : RustParams := {
  k := p.k,
  l := p.l,
  eta := p.eta,
  tau := p.tau,
  lambdaBytes := p.lambda / 4,
  gamma1 := p.gamma1,
  gamma2 := p.gamma2,
  twoGamma2 := 2 * p.gamma2,
  omega := p.omega,
  beta := p.beta,
  gamma1MinusBeta := p.gamma1 - p.beta,
  gamma2MinusBeta := p.gamma2 - p.beta
}

theorem rustMlDsa44_eq_vcvio : rustMlDsa44 = ofVCVioParams MLDSA.mldsa44 := by decide
theorem rustMlDsa65_eq_vcvio : rustMlDsa65 = ofVCVioParams MLDSA.mldsa65 := by decide
theorem rustMlDsa87_eq_vcvio : rustMlDsa87 = ofVCVioParams MLDSA.mldsa87 := by decide

/-- FIPS 204 byte sizes match `ml-dsa/src/lib.rs` `output_sizes` test. -/
theorem mldsa44_sizes :
    MLDSA.mldsa44.secretKeyBytes = 2560 ∧
    MLDSA.mldsa44.publicKeyBytes = 1312 ∧
    MLDSA.mldsa44.signatureBytes = 2420 := by
  decide

theorem mldsa65_sizes :
    MLDSA.mldsa65.secretKeyBytes = 4032 ∧
    MLDSA.mldsa65.publicKeyBytes = 1952 ∧
    MLDSA.mldsa65.signatureBytes = 3309 := by
  decide

theorem mldsa87_sizes :
    MLDSA.mldsa87.secretKeyBytes = 4896 ∧
    MLDSA.mldsa87.publicKeyBytes = 2592 ∧
    MLDSA.mldsa87.signatureBytes = 4627 := by
  decide

end MlDsaSpec
