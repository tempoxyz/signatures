import Spec.Arithmetic
import LatticeCrypto.MLDSA.Concrete.NTT

/-!
# ML-DSA NTT Specification and Montgomery Constants

Bridges FIPS 204 Algorithms 41, 42, and 45 with VCVio's `MLDSA.Concrete.NTT` and establishes
the Montgomery arithmetic constants used by both portable and AVX2 Rust kernels in `ml-dsa/src/ntt.rs`
and `ml-dsa/src/ntt/avx2.rs`.
-/

namespace MlDsaSpec

open MLDSA MLDSA.Concrete

/-- Montgomery radix `R = 2^32`. -/
def MONT_R : Nat := 2 ^ 32

/-- `Q⁻¹ mod 2^32 = 58728449`, matching `BaseField::MONTGOMERY.qinv_multiple(1)`. -/
def MONT_QINV : Nat := 58728449

/-- `R mod Q = 4193792`. -/
def MONT_R_MOD_Q : Nat := MONT_R % Q

/-- `R² mod Q = 2365951`. -/
def MONT_R2_MOD_Q : Nat := (MONT_R_MOD_Q * MONT_R_MOD_Q) % Q

theorem mont_q_mul_qinv : (Q * MONT_QINV) % MONT_R = 1 := by decide
theorem mont_r_mod_q_val : MONT_R_MOD_Q = 4193792 := by decide
theorem mont_r2_mod_q_val : MONT_R2_MOD_Q = 2365951 := by decide

/-- `R` is nonzero in `ZMod Q`. -/
theorem mont_r_ne_zero : (MONT_R : Coeff) ≠ 0 := by
  intro h
  have hdvd : Q ∣ MONT_R := (ZMod.natCast_eq_zero_iff MONT_R Q).mp h
  revert hdvd
  decide

/-- `R` is a unit in `ZMod Q`. -/
theorem mont_r_isUnit : IsUnit (MONT_R : Coeff) := by
  have : Fact (Nat.Prime Q) := ⟨Q_prime⟩
  exact IsUnit.mk0 _ mont_r_ne_zero

/-- `(MONT_R2_MOD_Q : Coeff) = (MONT_R : Coeff) * (MONT_R : Coeff)`. -/
theorem mont_r2_cast : (MONT_R2_MOD_Q : Coeff) = (MONT_R : Coeff) * (MONT_R : Coeff) := by
  change ((MONT_R2_MOD_Q : Nat) : ZMod 8380417) = ((MONT_R : Nat) : ZMod 8380417) * ((MONT_R : Nat) : ZMod 8380417)
  decide

/-- `256 * nInv = 1` in `ZMod Q`. -/
theorem nInv_mul_256 : (256 : Coeff) * nInv = 1 := by
  change (256 : ZMod 8380417) * ((8380417 - (8380417 - 1) / 256 : Nat) : ZMod 8380417) = 1
  decide

/-- Pointwise row dot-product minus optional term in `T_q`:
    `∑_j a[j] * b[j] - (c * d)`. -/
def dotMinusTq (a b : List Tq) (minus : Option (Tq × Tq)) : Tq :=
  let sumProd := (a.zip b).foldl (fun acc (x, y) => acc + multiplyNTTs x y) (0 : Tq)
  match minus with
  | none => sumProd
  | some (c, d) => sumProd - multiplyNTTs c d

/-- Coordinate `i` of `dotMinusTq` is the scalar sum of products minus optional product. -/
theorem coeff_dotMinusTq (a b : List Tq) (minus : Option (Tq × Tq)) (i : Fin N) :
    (dotMinusTq a b minus).coeffs.get i =
      ((a.zip b).foldl (fun acc (x, y) => acc + x.coeffs.get i * y.coeffs.get i) (0 : Coeff)) -
        match minus with
        | none => 0
        | some (c, d) => c.coeffs.get i * d.coeffs.get i := by
  have hfold : ∀ (l : List (Tq × Tq)) (init : Tq),
      (l.foldl (fun acc (x, y) => acc + multiplyNTTs x y) init).coeffs.get i =
        l.foldl (fun acc (x, y) => acc + x.coeffs.get i * y.coeffs.get i) (init.coeffs.get i) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons hd tl ih =>
      intro init
      rcases hd with ⟨x, y⟩
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      have hadd : (init + multiplyNTTs x y).coeffs.get i =
          init.coeffs.get i + (multiplyNTTs x y).coeffs.get i :=
        coeffRing.coeff_add init.coeffs (multiplyNTTs x y).coeffs i
      rw [hadd]
      have hmul : (multiplyNTTs x y).coeffs.get i = x.coeffs.get i * y.coeffs.get i := by
        simpa [Vector.get_eq_getElem] using coeff_multiplyNTTs x y i
      rw [hmul]
  unfold dotMinusTq
  cases minus with
  | none =>
    simp only [sub_zero]
    rw [hfold]
    have hz : ((0 : Tq).coeffs).get i = 0 := coeffRing.coeff_zero i
    rw [hz]
  | some cd =>
    rcases cd with ⟨c, d⟩
    have hsub :
        ((a.zip b).foldl (fun acc (x, y) => acc + multiplyNTTs x y) (0 : Tq) -
          multiplyNTTs c d).coeffs.get i =
        ((a.zip b).foldl (fun acc (x, y) => acc + multiplyNTTs x y) (0 : Tq)).coeffs.get i -
          (multiplyNTTs c d).coeffs.get i :=
      coeffRing.coeff_sub _ _ i
    rw [hsub, hfold]
    have hz : ((0 : Tq).coeffs).get i = 0 := coeffRing.coeff_zero i
    have hmul : (multiplyNTTs c d).coeffs.get i = c.coeffs.get i * d.coeffs.get i := by
      simpa [Vector.get_eq_getElem] using coeff_multiplyNTTs c d i
    rw [hz, hmul]

/-- Re-export VCVio's NTT ring laws for FIPS 204. -/
theorem fips_ntt_ring_laws : NTTRingLaws concreteNTTRingOps :=
  concreteNTTRingLaws

theorem fips_ntt_invNTT (f : Rq) : invNTT (ntt f) = f := invNTT_ntt f
theorem fips_invNTT_ntt (fHat : Tq) : ntt (invNTT fHat) = fHat := ntt_invNTT fHat
theorem fips_ntt_mul (f g : Rq) : ntt (negacyclicMul f g) = multiplyNTTs (ntt f) (ntt g) :=
  ntt_negacyclicMul f g

end MlDsaSpec
