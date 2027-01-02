import Spec.Params
import LatticeCrypto.MLDSA.Arithmetic

/-!
# ML-DSA Arithmetic Bridge

Connects canonical field elements `Elem = { val : Nat // val < Q }` (mirroring Rust's
`module_lattice::Elem<BaseField>`) with VCVio's `MLDSA.Coeff = ZMod 8380417`, centered
representatives `LatticeCrypto.centeredRepr`, and infinity norms `MLDSA.polyNorm`.
-/

namespace MlDsaSpec

open MLDSA LatticeCrypto

/-- Canonical field element in `[0, Q)`, mirroring Rust `Elem<BaseField>`. -/
abbrev Elem := { v : Nat // v < Q }

/-- Embed a canonical `Elem` into `MLDSA.Coeff = ZMod Q`. -/
def Elem.toCoeff (e : Elem) : Coeff := (e.val : Coeff)

/-- Project `MLDSA.Coeff` to its canonical representative in `[0, Q)`. -/
def Elem.ofCoeff (c : Coeff) : Elem := ⟨c.val, ZMod.val_lt c⟩

@[simp] theorem Elem.toCoeff_ofCoeff (c : Coeff) : (Elem.ofCoeff c).toCoeff = c := by
  simp [Elem.toCoeff, Elem.ofCoeff]

@[simp] theorem Elem.ofCoeff_toCoeff (e : Elem) : Elem.ofCoeff e.toCoeff = e := by
  apply Subtype.ext
  simp [Elem.toCoeff, Elem.ofCoeff, ZMod.val_natCast_of_lt e.property]

@[simp] theorem Elem.val_toCoeff (e : Elem) : e.toCoeff.val = e.val :=
  ZMod.val_natCast_of_lt e.property

/-- Centered representative of `c : ZMod Q` in `(-(Q-1)/2, (Q-1)/2]`. -/
def centeredInt (c : Coeff) : ℤ :=
  if c.val ≤ Q / 2 then (c.val : ℤ) else (c.val : ℤ) - (Q : ℤ)

/-- Scalar infinity norm `|c mod± Q|` as computed by Rust `Elem::infinity_norm`. -/
def elemInfNorm (c : Coeff) : Nat :=
  if c.val ≤ Q / 2 then c.val else Q - c.val

theorem elemInfNorm_eq_natAbs_centeredInt (c : Coeff) :
    elemInfNorm c = (centeredInt c).natAbs := by
  unfold elemInfNorm centeredInt
  have hlt : c.val < Q := ZMod.val_lt c
  split_ifs <;> omega

theorem centeredInt_eq_valMinAbs (c : Coeff) :
    centeredInt c = c.valMinAbs := by
  unfold centeredInt
  rw [ZMod.valMinAbs_def_pos]

theorem centeredInt_eq_centeredRepr (c : Coeff) :
    centeredInt c = LatticeCrypto.centeredRepr c := by
  rw [centeredInt_eq_valMinAbs, LatticeCrypto.centeredRepr_eq_valMinAbs]

theorem elemInfNorm_eq_natAbs_centeredRepr (c : Coeff) :
    elemInfNorm c = (LatticeCrypto.centeredRepr c).natAbs := by
  rw [elemInfNorm_eq_natAbs_centeredInt, centeredInt_eq_centeredRepr]

theorem elemInfNorm_le_half_q (c : Coeff) : elemInfNorm c ≤ Q / 2 := by
  unfold elemInfNorm
  have hlt : c.val < Q := ZMod.val_lt c
  have hq : Q = 8380417 := rfl
  split_ifs <;> omega

/-- Centered `mod±` reduction of a canonical element modulo an even modulus `m`. -/
def modPlusMinusNat (x m : Nat) : ℤ :=
  let r := x % m
  if r ≤ m / 2 then (r : ℤ) else (r : ℤ) - (m : ℤ)

theorem modPlusMinusNat_bounds (x m : Nat) (hm : 0 < m) (heven : m % 2 = 0) :
    -(m / 2 : ℤ) < modPlusMinusNat x m ∧ modPlusMinusNat x m ≤ (m / 2 : ℤ) := by
  unfold modPlusMinusNat
  dsimp only
  have hlt : x % m < m := Nat.mod_lt x hm
  split_ifs <;> omega

theorem modPlusMinusNat_congruent (x m : Nat) :
    ((x : ℤ) - modPlusMinusNat x m) % (m : ℤ) = 0 := by
  unfold modPlusMinusNat
  dsimp only
  have hdm : (m : ℤ) * ((x / m : Nat) : ℤ) + ((x % m : Nat) : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.div_add_mod x m
  split_ifs with h
  · have : (x : ℤ) - ((x % m : Nat) : ℤ) = (m : ℤ) * ((x / m : Nat) : ℤ) := by linarith
    rw [this]
    simp
  · have : (x : ℤ) - (((x % m : Nat) : ℤ) - (m : ℤ)) = (m : ℤ) * (((x / m : Nat) : ℤ) + 1) := by linarith
    rw [this]
    simp

/-- Coefficient-wise infinity norm of a polynomial `f : Rq` equals `MLDSA.polyNorm f`. -/
theorem polyNorm_le_iff_elemInfNorm (f : Rq) (b : Nat) :
    polyNorm f ≤ b ↔ ∀ i : Fin N, elemInfNorm (f.get i) ≤ b := by
  rw [MLDSA.polyNorm_eq_cInfNorm, LatticeCrypto.cInfNorm_le_iff]
  constructor
  · intro h i
    rw [elemInfNorm_eq_natAbs_centeredRepr]
    exact h i
  · intro h i
    rw [← elemInfNorm_eq_natAbs_centeredRepr]
    exact h i

end MlDsaSpec
