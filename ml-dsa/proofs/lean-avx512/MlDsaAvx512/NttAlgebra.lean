/-
Concrete ML-DSA algebraic correctness and canonical range bounds for the live Aeneas-extracted
AVX-512F NTT kernels (`ml-dsa/src/ntt/avx512.rs`):
  1. Concrete FIPS 204 ML-DSA constants: `q = 8380417`, primitive 512th root `ζ = 1753`,
     `inv256 = 8347681`, centered twiddles `ZETAS_STD`, Shoup multipliers
     `ZETAS_BAR = round(z * 2^32 / q)`, folded inverse `SCALING`, and short-layer SIMD tables.
  2. Lane-level range bounds and mod-`q` algebraic correctness for `shoupMulLane`,
     `ml_dsa_avx512_butterfly_splat`, `ml_dsa_avx512_inv_butterfly_splat`,
     `ml_dsa_avx512_reduce`, `ml_dsa_avx512_canonical_centered`, and `ml_dsa_avx512_canonical`.
  3. Full 8-layer forward and inverse NTT concrete instantiations on live extracted
     `ml_dsa_avx512_ntt_256` and `ml_dsa_avx512_ntt_inverse_256`, proving:
     - Every output coefficient lies in the canonical range `[0, q)` for any input in `(-q, q)`.
     - Exact mod-`q` algebraic equality against the pure mathematical 8-layer ML-DSA NTT.
     - Full round-trip invertibility: `inv_ntt(ntt(f)) ≡ f (mod q)` (and exact equality on
       canonical `[0, q)` inputs), as well as `ntt(inv_ntt(f̂)) ≡ f̂ (mod q)`.
-/
module
public import MlDsaAvx512.NttEquiv

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-! ## 1. Concrete ML-DSA field and twiddle constants (`q = 8380417`, `ζ = 1753`, `256⁻¹ = 8347681`) -/

/-- ML-DSA field modulus `q = 2^23 - 2^13 + 1 = 8380417` as `Nat`. -/
def QNat : Nat := 8380417

/-- ML-DSA field modulus `q = 8380417` as `Int`. -/
def QInt : Int := 8380417

/-- ML-DSA primitive 512th root of unity `ζ = 1753 mod q`. -/
def mlDsaZeta : Nat := 1753

/-- ML-DSA inverse NTT scale `256⁻¹ mod q = 8347681`. -/
def mlDsaInv256 : Nat := 8347681

/-- 8-bit bit-reversal matching FIPS 204 `BitRev8`. -/
def mlDsaBitRev8 (i : Nat) : Nat :=
  ((i % 2) * 128) + ((i / 2 % 2) * 64) + ((i / 4 % 2) * 32) + ((i / 8 % 2) * 16) +
  ((i / 16 % 2) * 8) + ((i / 32 % 2) * 4) + ((i / 64 % 2) * 2) + (i / 128 % 2)

/-- Modular exponentiation `base^exp mod q`. -/
def mlDsaPowMod (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (mlDsaPowMod base e * base) % QNat

/-- Centered representative modulo `q` in `[-(q-1)/2, (q-1)/2] = [-4190208, 4190208]`. -/
def mlDsaCenterModQ (x : Nat) : Int :=
  let r : Int := (x % QNat : Nat)
  if r > 4190208 then r - QInt else r

/-- Shoup quotient multiplier `round(z * 2^32 / q)` matching `shoup_bar` in `ml-dsa/src/ntt/avx512.rs`. -/
def mlDsaShoupBarInt (z : Int) : Int :=
  if z ≥ 0 then ((z * (2 ^ 32 : Int)) + 4190208) / QInt
  else -((((-z) * (2 ^ 32 : Int)) + 4190208) / QInt)

/-- Centered standard ML-DSA twiddle `ZETAS_STD[i] = center(1753^(BitRev8 i) mod q)` as `Int`. -/
def mlDsaZetaStdInt (i : Nat) : Int :=
  mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 i))

/-- Centered standard ML-DSA twiddle `ZETAS_STD[i]` as `BitVec 32`. -/
def mlDsaZetaStd (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaZetaStdInt i)

/-- Shoup quotient multiplier `ZETAS_BAR[i] = round(ZETAS_STD[i] * 2^32 / q)` as `BitVec 32`. -/
def mlDsaZetaBar (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt (mlDsaZetaStdInt i))

/-- Negated standard centered twiddle `-ZETAS_STD[i]` for inverse NTT. -/
def mlDsaNegZetaStd (i : Nat) : BitVec 32 := BitVec.ofInt 32 (-(mlDsaZetaStdInt i))

/-- Shoup quotient multiplier `shoup_bar(-ZETAS_STD[i])` for inverse NTT. -/
def mlDsaNegZetaBar (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt (-(mlDsaZetaStdInt i)))

/-- Folded last-layer inverse NTT twiddle `(-ζ^(BitRev8 1) * 256⁻¹) mod q` (centered = `46690`). -/
def mlDsaScalingLastInt : Int :=
  mlDsaCenterModQ (((QNat - mlDsaPowMod mlDsaZeta (mlDsaBitRev8 1)) * mlDsaInv256) % QNat)

/-- Folded inverse NTT scale `256⁻¹ mod q` (centered = `-32736`). -/
def mlDsaScalingScaleInt : Int := mlDsaCenterModQ mlDsaInv256

def mlDsaScalingLast : BitVec 32 := BitVec.ofInt 32 mlDsaScalingLastInt
def mlDsaScalingLastBar : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingLastInt)
def mlDsaScalingScale : BitVec 32 := BitVec.ofInt 32 mlDsaScalingScaleInt
def mlDsaScalingScaleBar : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingScaleInt)

/-! ### Basic properties of `mlDsaCenterModQ`, `mlDsaShoupBarInt`, and `mlDsaPowMod` -/

theorem mlDsaCenterModQ_bounds (x : Nat) :
    -4190208 ≤ mlDsaCenterModQ x ∧ mlDsaCenterModQ x ≤ 4190208 := by
  unfold mlDsaCenterModQ QNat QInt
  dsimp only
  have hlt : x % 8380417 < 8380417 := Nat.mod_lt x (by decide)
  split <;> omega

theorem mlDsaCenterModQ_mod (x : Nat) :
    mlDsaCenterModQ x % QInt = (x : Int) % QInt := by
  unfold mlDsaCenterModQ QNat QInt
  dsimp only
  have hcast : ((x % 8380417 : Nat) : Int) = (x : Int) % 8380417 := by omega
  split
  · rw [show ((x % 8380417 : Nat) : Int) - 8380417 = ((x % 8380417 : Nat) : Int) + 8380417 * (-1) by omega,
        Int.add_mul_emod_self_left, hcast, Int.emod_emod]
  · rw [hcast, Int.emod_emod]

theorem mlDsaZetaStdInt_bounds (i : Nat) :
    -4190208 ≤ mlDsaZetaStdInt i ∧ mlDsaZetaStdInt i ≤ 4190208 :=
  mlDsaCenterModQ_bounds _

theorem mlDsaShoupBarInt_neg (z : Int) :
    mlDsaShoupBarInt (-z) = -(mlDsaShoupBarInt z) := by
  unfold mlDsaShoupBarInt QInt
  by_cases h0 : z = 0
  · subst h0; decide
  · by_cases hpos : z ≥ 0
    · have hneg : ¬(-z ≥ 0) := by omega
      simp only [hpos, hneg, ↓reduceIte, neg_neg]
    · have hneg : -z ≥ 0 := by omega
      simp only [hpos, hneg, ↓reduceIte, neg_neg]

theorem mlDsaShoupBarInt_bounds (z : Int) (hlo : -4190208 ≤ z) (hhi : z ≤ 4190208) :
    -2147483392 ≤ mlDsaShoupBarInt z ∧ mlDsaShoupBarInt z ≤ 2147483392 := by
  unfold mlDsaShoupBarInt QInt
  have haux : ∀ u : Int, 0 ≤ u → u ≤ 4190208 →
      0 ≤ (u * (2 ^ 32 : Int) + 4190208) / 8380417 ∧
      (u * (2 ^ 32 : Int) + 4190208) / 8380417 ≤ 2147483392 := by
    intro u hu0 hu1
    have hpow : (2 ^ 32 : Int) = 4294967296 := by decide
    have h1 : 0 ≤ u * (2 ^ 32 : Int) + 4190208 := by rw [hpow]; omega
    have h2 : u * (2 ^ 32 : Int) + 4190208 < 2147483393 * 8380417 := by
      rw [hpow, show (2147483393 : Int) * 8380417 = 17996806333914881 by decide]; omega
    have hdiv := Int.mul_ediv_add_emod (u * (2 ^ 32 : Int) + 4190208) 8380417
    have hrem0 : 0 ≤ (u * (2 ^ 32 : Int) + 4190208) % 8380417 := Int.emod_nonneg _ (by decide)
    have hrem1 : (u * (2 ^ 32 : Int) + 4190208) % 8380417 < 8380417 := Int.emod_lt_of_pos _ (by decide)
    constructor <;> omega
  split
  · rename_i hp; have h := haux z (by omega) hhi; omega
  · rename_i hn; have h := haux (-z) (by omega) (by omega); omega

theorem mlDsaShoupBarInt_err (z : Int) (hlo : -4190208 ≤ z) (hhi : z ≤ 4190208) :
    -4190208 ≤ z * (2 ^ 32 : Int) - mlDsaShoupBarInt z * QInt ∧
    z * (2 ^ 32 : Int) - mlDsaShoupBarInt z * QInt ≤ 4190208 := by
  unfold mlDsaShoupBarInt QInt
  split <;> omega

theorem mlDsaPowMod_add (base e1 e2 : Nat) :
    mlDsaPowMod base (e1 + e2) = (mlDsaPowMod base e1 * mlDsaPowMod base e2) % QNat := by
  induction e2 with
  | zero =>
    cases e1 with
    | zero => simp [mlDsaPowMod, QNat]
    | succ k =>
      simp only [Nat.add_zero, mlDsaPowMod, Nat.mul_one]
      exact (Nat.mod_mod _ _).symm
  | succ k ih =>
    rw [← Nat.add_assoc]
    change (mlDsaPowMod base (e1 + k) * base) % QNat =
      (mlDsaPowMod base e1 * ((mlDsaPowMod base k * base) % QNat)) % QNat
    rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mlDsaPowMod_zeta_128 : mlDsaPowMod mlDsaZeta 128 = 4808194 := by
  have h1 : mlDsaPowMod mlDsaZeta 1 = 1753 := by decide
  have h2 : mlDsaPowMod mlDsaZeta 2 = 3073009 := by
    rw [show (2 : Nat) = 1 + 1 by decide, mlDsaPowMod_add, h1]; decide
  have h4 : mlDsaPowMod mlDsaZeta 4 = 3602218 := by
    rw [show (4 : Nat) = 2 + 2 by decide, mlDsaPowMod_add, h2]; decide
  have h8 : mlDsaPowMod mlDsaZeta 8 = 5010068 := by
    rw [show (8 : Nat) = 4 + 4 by decide, mlDsaPowMod_add, h4]; decide
  have h16 : mlDsaPowMod mlDsaZeta 16 = 7778734 := by
    rw [show (16 : Nat) = 8 + 8 by decide, mlDsaPowMod_add, h8]; decide
  have h32 : mlDsaPowMod mlDsaZeta 32 = 5178923 := by
    rw [show (32 : Nat) = 16 + 16 by decide, mlDsaPowMod_add, h16]; decide
  have h64 : mlDsaPowMod mlDsaZeta 64 = 3765607 := by
    rw [show (64 : Nat) = 32 + 32 by decide, mlDsaPowMod_add, h32]; decide
  rw [show (128 : Nat) = 64 + 64 by decide, mlDsaPowMod_add, h64]; decide

theorem mlDsaPowMod_zeta_256 : mlDsaPowMod mlDsaZeta 256 = QNat - 1 := by
  rw [show (256 : Nat) = 128 + 128 by decide, mlDsaPowMod_add, mlDsaPowMod_zeta_128]; decide

theorem mlDsaBitRev8_pair_sum (s : Nat) (hs : s < 8) (b : Nat) (hb : b < 2 ^ s) :
    mlDsaBitRev8 (2 ^ s + b) + mlDsaBitRev8 (2 ^ (s + 1) - 1 - b) = 256 := by
  have h : ∀ (s' : Fin 8) (b' : Fin 128), b'.val < 2 ^ s'.val →
      mlDsaBitRev8 (2 ^ s'.val + b'.val) + mlDsaBitRev8 (2 ^ (s'.val + 1) - 1 - b'.val) = 256 := by
    decide
  have hb128 : b < 128 := by
    have hpow : 2 ^ s ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact h ⟨s, hs⟩ ⟨b, hb128⟩ hb

/-- Key ML-DSA twiddle inverse identity: for every NTT layer `s < 8` and block `b < 2^s`,
    `ZETAS_STD[2^s + b] * (-ZETAS_STD[2^(s+1) - 1 - b]) ≡ 1 (mod q)`. -/
theorem mlDsa_twiddle_inv (s : Nat) (hs : s < 8) (b : Nat) (hb : b < 2 ^ s) :
    (mlDsaZetaStdInt (2 ^ s + b) * (-(mlDsaZetaStdInt (2 ^ (s + 1) - 1 - b)))) % QInt = 1 := by
  unfold mlDsaZetaStdInt
  have hsum := mlDsaBitRev8_pair_sum s hs b hb
  have h1 : (mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ s + b))) *
      -(mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ (s + 1) - 1 - b))))) % QInt =
      (-(mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ s + b))) *
        mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ (s + 1) - 1 - b))))) % QInt := by
    rw [Int.mul_neg]
  rw [h1]
  have hprod :
      (mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ s + b))) *
        mlDsaCenterModQ (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ (s + 1) - 1 - b)))) % QInt =
      (((mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ s + b)) *
        mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ (s + 1) - 1 - b))) % QNat : Nat) : Int) % QInt := by
    rw [Int.mul_emod, mlDsaCenterModQ_mod, mlDsaCenterModQ_mod, ← Int.mul_emod]
    unfold QNat QInt; omega
  have hpow : (mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ s + b)) *
      mlDsaPowMod mlDsaZeta (mlDsaBitRev8 (2 ^ (s + 1) - 1 - b))) % QNat = QNat - 1 := by
    rw [← mlDsaPowMod_add, hsum, mlDsaPowMod_zeta_256]
  rw [hpow] at hprod
  have hneg : ∀ x : Int, x % QInt = ((QNat - 1 : Nat) : Int) % QInt → (-x) % QInt = 1 := by
    intro x hx; unfold QNat QInt at *; omega
  exact hneg _ hprod

theorem mlDsaScalingLast_mod :
    mlDsaScalingLastInt % QInt = ((-(mlDsaZetaStdInt 1)) * (mlDsaInv256 : Int)) % QInt := by
  unfold mlDsaScalingLastInt mlDsaZetaStdInt
  rw [show mlDsaBitRev8 1 = 128 by decide, mlDsaPowMod_zeta_128]
  decide

theorem mlDsaScalingScale_mod :
    mlDsaScalingScaleInt % QInt = (mlDsaInv256 : Int) % QInt := by
  decide

theorem mlDsaScalingLast_bounds :
    -4190208 ≤ mlDsaScalingLastInt ∧ mlDsaScalingLastInt ≤ 4190208 :=
  mlDsaCenterModQ_bounds _

theorem mlDsaScalingScale_bounds :
    -4190208 ≤ mlDsaScalingScaleInt ∧ mlDsaScalingScaleInt ≤ 4190208 :=
  mlDsaCenterModQ_bounds _

theorem mlDsa_256_mul_inv256 : ((256 : Int) * (mlDsaInv256 : Int)) % QInt = 1 := by
  decide

/-! ## 2. Signed `BitVec 32` arithmetic and Shoup / Barrett / Canonical lane specs -/

private theorem bv32_ofInt_toInt {n : Int} (hlo : -(2 ^ 31 : Int) ≤ n) (hhi : n < 2 ^ 31) :
    (BitVec.ofInt 32 n).toInt = n := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_add_toInt {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_sub_toInt {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_toNat_mod_eq_toInt_mod (x : BitVec 32) :
    (x.toNat : Int) % (2 ^ 32 : Int) = x.toInt % (2 ^ 32 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem bv32_mul_sub_mul_toInt (x z q c : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ x.toInt * z.toInt - q.toInt * c.toInt)
    (hhi : x.toInt * z.toInt - q.toInt * c.toInt < 2 ^ 31) :
    (x * z - q * c).toInt = x.toInt * z.toInt - q.toInt * c.toInt := by
  have hmod : ((x * z - q * c).toNat : Int) % (2 ^ 32 : Int) =
      (x.toInt * z.toInt - q.toInt * c.toInt) % (2 ^ 32 : Int) := by
    have hsub : ((x * z - q * c).toNat : Int) % (2 ^ 32 : Int) =
        (((x * z).toNat : Int) - ((q * c).toNat : Int)) % (2 ^ 32 : Int) := by
      rw [BitVec.toNat_sub]; omega
    rw [hsub, Int.sub_emod]
    have hmul : ∀ u v : BitVec 32,
        ((u * v).toNat : Int) % (2 ^ 32 : Int) = (u.toInt * v.toInt) % (2 ^ 32 : Int) := by
      intro u v
      rw [BitVec.toNat_mul]
      have h1 : (((u.toNat * v.toNat) % 2 ^ 32 : Nat) : Int) % (2 ^ 32 : Int) =
          ((u.toNat : Int) * (v.toNat : Int)) % (2 ^ 32 : Int) := by
        rw [← Int.natCast_mul]; omega
      rw [h1, Int.mul_emod, bv32_toNat_mod_eq_toInt_mod u, bv32_toNat_mod_eq_toInt_mod v, ← Int.mul_emod]
    rw [hmul x z, hmul q c, ← Int.sub_emod]
  rw [bv32_toNat_mod_eq_toInt_mod] at hmod
  have h1 := (x * z - q * c).le_toInt
  have h2 := (x * z - q * c).toInt_lt
  omega

private theorem shoup_qhat_toInt (x zb : BitVec 32)
    (hzb_lo : -(2 ^ 31 : Int) < zb.toInt) (hzb_hi : zb.toInt < 2 ^ 31) :
    (((x.signExtend 64 * zb.signExtend 64) >>> 32).truncate 32).toInt =
      (x.toInt * zb.toInt) / (2 ^ 32 : Int) := by
  have hx_lo : -(2 ^ 31 : Int) ≤ x.toInt := x.le_toInt
  have hx_hi : x.toInt < 2 ^ 31 := x.toInt_lt
  have hprod_lo : -(2 ^ 62 : Int) ≤ x.toInt * zb.toInt := by nlinarith
  have hprod_hi : x.toInt * zb.toInt < 2 ^ 62 := by nlinarith
  have hsext_x : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hsext_zb : (zb.signExtend 64).toInt = zb.toInt := BitVec.toInt_signExtend_of_le (by omega)
  set prod := x.signExtend 64 * zb.signExtend 64
  have hprod_toInt : prod.toInt = x.toInt * zb.toInt := by
    change (x.signExtend 64 * zb.signExtend 64).toInt = x.toInt * zb.toInt
    rw [BitVec.toInt_mul, hsext_x, hsext_zb]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hprod_toNat : (prod.toNat : Int) = if prod.toInt < 0 then prod.toInt + 2 ^ 64 else prod.toInt := by
    have hlt := prod.isLt
    have hc := BitVec.toInt_eq_toNat_cond prod
    split at hc <;> split <;> omega
  set qhat : BitVec 32 := (prod >>> 32).truncate 32
  have hq_toNat : (qhat.toNat : Int) = (prod.toNat : Int) / (2 ^ 32 : Int) := by
    have hlt := prod.isLt
    have h1 : qhat.toNat = prod.toNat / 2 ^ 32 % 2 ^ 32 := by
      simp [qhat, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hqc := BitVec.toInt_eq_toNat_cond qhat
  have hqlt := qhat.isLt
  rw [hprod_toInt] at hprod_toNat
  by_cases hneg : x.toInt * zb.toInt < 0
  · simp only [hneg, ↓reduceIte] at hprod_toNat
    rw [hprod_toNat] at hq_toNat
    split at hqc <;> omega
  · simp only [hneg, ↓reduceIte] at hprod_toNat
    rw [hprod_toNat] at hq_toNat
    split at hqc <;> omega

/-- **Shoup multiplication range bound and mod-`q` algebraic correctness:**
    for ANY 32-bit signed `x` and any centered twiddle `zInt ∈ [-4190208, 4190208]` with
    `zb = round(zInt * 2^32 / q)`, `shoupMulLane x z zb` produces an exact signed 32-bit value
    in `[-2095104, 10475520] ⊂ (-q, 2q)` that is congruent to `x * zInt (mod q)`. -/
theorem shoupMulLane_bounds_and_mod (x : BitVec 32) (zInt : Int)
    (hlo : -4190208 ≤ zInt) (hhi : zInt ≤ 4190208) :
    (-2095104 : Int) ≤ (shoupMulLane x (BitVec.ofInt 32 zInt) (BitVec.ofInt 32 (mlDsaShoupBarInt zInt))).toInt ∧
    (shoupMulLane x (BitVec.ofInt 32 zInt) (BitVec.ofInt 32 (mlDsaShoupBarInt zInt))).toInt ≤ 10475520 ∧
    (shoupMulLane x (BitVec.ofInt 32 zInt) (BitVec.ofInt 32 (mlDsaShoupBarInt zInt))).toInt % QInt = (x.toInt * zInt) % QInt := by
  set z : BitVec 32 := BitVec.ofInt 32 zInt
  set zb : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt zInt)
  have hzb_bd := mlDsaShoupBarInt_bounds zInt hlo hhi
  have herr := mlDsaShoupBarInt_err zInt hlo hhi
  have hz_toInt : z.toInt = zInt := bv32_ofInt_toInt (by omega) (by omega)
  have hzb_toInt : zb.toInt = mlDsaShoupBarInt zInt := bv32_ofInt_toInt (by omega) (by omega)
  have hQ32 : Q32.toInt = QInt := by decide
  set qhat : BitVec 32 := ((x.signExtend 64 * zb.signExtend 64) >>> 32).truncate 32
  have hqhat : qhat.toInt = (x.toInt * mlDsaShoupBarInt zInt) / (2 ^ 32 : Int) := by
    rw [← hzb_toInt]
    exact shoup_qhat_toInt x zb (by omega) (by omega)
  set rem : Int := (x.toInt * mlDsaShoupBarInt zInt) % (2 ^ 32 : Int)
  have hdiv : (2 ^ 32 : Int) * qhat.toInt + rem = x.toInt * mlDsaShoupBarInt zInt := by
    rw [hqhat]; exact Int.mul_ediv_add_emod _ _
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg _ (by decide)
  have hrem_hi : rem < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  set tInt : Int := x.toInt * zInt - qhat.toInt * QInt
  have hkey : (2 ^ 32 : Int) * tInt =
      x.toInt * (zInt * (2 ^ 32 : Int) - mlDsaShoupBarInt zInt * QInt) + rem * QInt := by
    have hq : (2 ^ 32 : Int) * qhat.toInt = x.toInt * mlDsaShoupBarInt zInt - rem := by omega
    calc (2 ^ 32 : Int) * tInt
        = x.toInt * (zInt * (2 ^ 32 : Int)) - ((2 ^ 32 : Int) * qhat.toInt) * QInt := by ring
      _ = x.toInt * (zInt * (2 ^ 32 : Int)) - (x.toInt * mlDsaShoupBarInt zInt - rem) * QInt := by rw [hq]
      _ = x.toInt * (zInt * (2 ^ 32 : Int) - mlDsaShoupBarInt zInt * QInt) + rem * QInt := by ring
  have hx_lo : -(2 ^ 31 : Int) ≤ x.toInt := x.le_toInt
  have hx_hi : x.toInt < 2 ^ 31 := x.toInt_lt
  set err := zInt * (2 ^ 32 : Int) - mlDsaShoupBarInt zInt * QInt
  have hprod_abs : (x.toInt * err).natAbs ≤ 2 ^ 31 * 4190208 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hprod_lo : -(2 ^ 31 : Int) * 4190208 ≤ x.toInt * err := by omega
  have hprod_hi : x.toInt * err ≤ (2 ^ 31 : Int) * 4190208 := by omega
  have hremQ_lo : 0 ≤ rem * QInt := Int.mul_nonneg hrem_lo (by decide)
  have hremQ_hi : rem * QInt ≤ ((2 ^ 32 : Int) - 1) * QInt := Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have ht_lo : (-2095104 : Int) ≤ tInt := by unfold QInt at *; omega
  have ht_hi : tInt ≤ 10475520 := by unfold QInt at *; omega
  have htoInt : (shoupMulLane x z zb).toInt = tInt := by
    unfold shoupMulLane
    change (x * z - qhat * Q32).toInt = tInt
    have h := bv32_mul_sub_mul_toInt x z qhat Q32
      (by rw [hz_toInt, hQ32]; change -(2 ^ 31 : Int) ≤ tInt; omega)
      (by rw [hz_toInt, hQ32]; change tInt < 2 ^ 31; omega)
    rw [h, hz_toInt, hQ32]
  rw [htoInt]
  refine ⟨ht_lo, ht_hi, ?_⟩
  change (x.toInt * zInt - qhat.toInt * QInt) % QInt = (x.toInt * zInt) % QInt
  rw [show x.toInt * zInt - qhat.toInt * QInt = x.toInt * zInt + (-qhat.toInt) * QInt by ring]
  exact Int.add_mul_emod_self_right _ _ _

/-- **Barrett-like reduction range bound and mod-`q` correctness:**
    for `|a.toInt| ≤ 16 * q`, `reduceLane a` lies strictly in `(-q, q)` and preserves `a mod q`. -/
theorem reduceLane_bounds_and_mod (a : BitVec 32)
    (hlo : -(16 * QInt) ≤ a.toInt) (hhi : a.toInt ≤ 16 * QInt) :
    -QInt < (reduceLane a).toInt ∧ (reduceLane a).toInt < QInt ∧
    (reduceLane a).toInt % QInt = a.toInt % QInt := by
  unfold reduceLane
  have hhalf : (4194304#32 : BitVec 32).toInt = 4194304 := by decide
  have hQ32 : Q32.toInt = QInt := by decide
  have hadd : (a + 4194304#32).toInt = a.toInt + 4194304 := by
    rw [bv32_add_toInt (by rw [hhalf]; unfold QInt at *; omega) (by rw [hhalf]; unfold QInt at *; omega), hhalf]
  set q : BitVec 32 := BitVec.sshiftRight (a + 4194304#32) 23
  have hq : q.toInt = (a.toInt + 4194304) / (2 ^ 23 : Int) := by
    change (BitVec.sshiftRight (a + 4194304#32) 23).toInt = _
    rw [BitVec.toInt_sshiftRight, hadd, Int.shiftRight_eq_div_pow, show ((2 ^ 23 : Nat) : Int) = (2 ^ 23 : Int) by decide]
  set r : Int := (a.toInt + 4194304) % (2 ^ 23 : Int)
  have hdiv : (2 ^ 23 : Int) * q.toInt + r = a.toInt + 4194304 := by
    rw [hq]; exact Int.mul_ediv_add_emod _ _
  have hr_lo : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr_hi : r < 2 ^ 23 := Int.emod_lt_of_pos _ (by decide)
  have hq_bd : -17 ≤ q.toInt ∧ q.toInt ≤ 17 := by unfold QInt at *; omega
  have hval_lo : -QInt < a.toInt - q.toInt * QInt := by unfold QInt at *; omega
  have hval_hi : a.toInt - q.toInt * QInt < QInt := by unfold QInt at *; omega
  have hsub : (a - q * Q32).toInt = a.toInt - q.toInt * QInt := by
    have hmul : (q * Q32).toInt = q.toInt * QInt := by
      rw [BitVec.toInt_mul, hQ32]
      exact Int.bmod_eq_of_le (by unfold QInt at *; omega) (by unfold QInt at *; omega)
    rw [bv32_sub_toInt (by rw [hmul]; unfold QInt at *; omega) (by rw [hmul]; unfold QInt at *; omega), hmul]
  rw [hsub]
  refine ⟨hval_lo, hval_hi, ?_⟩
  rw [show a.toInt - q.toInt * QInt = a.toInt + (-q.toInt) * QInt by ring]
  exact Int.add_mul_emod_self_right _ _ _

/-- **Centered canonicalization range bound and mod-`q` correctness:**
    maps `(-q, q)` into `[0, q)` preserving residue modulo `q`. -/
theorem canonicalCenteredLane_bounds_and_mod (a : BitVec 32)
    (hlo : -QInt < a.toInt) (hhi : a.toInt < QInt) :
    let r := if BitVec.slt a 0#32 then a + Q32 else a
    (0 ≤ r.toInt ∧ r.toInt < QInt ∧ r.toNat < QNat ∧ r.toInt = a.toInt % QInt) := by
  dsimp only
  have hQ32 : Q32.toInt = QInt := by decide
  have hslt : BitVec.slt a 0#32 = decide (a.toInt < 0) := by
    simp [BitVec.slt]
  rw [hslt]
  by_cases hneg : a.toInt < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have hadd : (a + Q32).toInt = a.toInt + QInt := by
      rw [bv32_add_toInt (by rw [hQ32]; unfold QInt at *; omega) (by rw [hQ32]; unfold QInt at *; omega), hQ32]
    have hnat : (a + Q32).toNat < QNat := by
      have hc := BitVec.toInt_eq_toNat_cond (a + Q32)
      have hlt := (a + Q32).isLt
      rw [hadd] at hc; unfold QInt QNat at *; split at hc <;> omega
    refine ⟨by omega, by omega, hnat, ?_⟩
    rw [hadd]; unfold QInt at *; omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnat : a.toNat < QNat := by
      have hc := BitVec.toInt_eq_toNat_cond a
      have hlt := a.isLt
      unfold QInt QNat at *; split at hc <;> omega
    refine ⟨by omega, hhi, hnat, ?_⟩
    unfold QInt at *; omega

/-- **Canonical reduction range bound and mod-`q` correctness:**
    maps `(-q, 2q)` into `[0, q)` preserving residue modulo `q`. -/
theorem canonicalLane_bounds_and_mod (a : BitVec 32)
    (hlo : -QInt < a.toInt) (hhi : a.toInt < 2 * QInt) :
    0 ≤ (canonicalLane a).toInt ∧
    (canonicalLane a).toInt < QInt ∧
    (canonicalLane a).toNat < QNat ∧
    (canonicalLane a).toInt = a.toInt % QInt := by
  unfold canonicalLane
  have hQ32 : Q32.toInt = QInt := by decide
  have h838 : (8380416#32 : BitVec 32).toNat = 8380416 := by decide
  have hslt : BitVec.slt a 0#32 = decide (a.toInt < 0) := by simp [BitVec.slt]
  rw [hslt]
  by_cases hneg : a.toInt < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have hadd : (a + Q32).toInt = a.toInt + QInt := by
      rw [bv32_add_toInt (by rw [hQ32]; unfold QInt at *; omega) (by rw [hQ32]; unfold QInt at *; omega), hQ32]
    have hnat : (a + Q32).toNat < QNat := by
      have hc := BitVec.toInt_eq_toNat_cond (a + Q32)
      have hlt := (a + Q32).isLt
      rw [hadd] at hc; unfold QInt QNat at *; split at hc <;> omega
    have hult : BitVec.ult 8380416#32 (a + Q32) = false := by
      simp only [BitVec.ult, h838, decide_eq_false_iff_not]; unfold QNat at *; omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, hnat, ?_⟩
    rw [hadd]; unfold QInt at *; omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have ha_nat : (a.toNat : Int) = a.toInt := by
      have hc := BitVec.toInt_eq_toNat_cond a
      have hlt := a.isLt
      unfold QInt at *; split at hc <;> omega
    by_cases hge : QInt ≤ a.toInt
    · have hult : BitVec.ult 8380416#32 a = true := by
        simp only [BitVec.ult, h838, decide_eq_true_eq]; unfold QInt at *; omega
      simp only [hult, ↓reduceIte]
      have hsub : (a - Q32).toInt = a.toInt - QInt := by
        rw [bv32_sub_toInt (by rw [hQ32]; unfold QInt at *; omega) (by rw [hQ32]; unfold QInt at *; omega), hQ32]
      have hnat : (a - Q32).toNat < QNat := by
        have hc := BitVec.toInt_eq_toNat_cond (a - Q32)
        have hlt := (a - Q32).isLt
        rw [hsub] at hc; unfold QInt QNat at *; split at hc <;> omega
      refine ⟨by omega, by omega, hnat, ?_⟩
      rw [hsub]; unfold QInt at *; omega
    · have hult : BitVec.ult 8380416#32 a = false := by
        simp only [BitVec.ult, h838, decide_eq_false_iff_not]; unfold QInt at *; omega
      simp only [hult, Bool.false_eq_true, ↓reduceIte]
      have hnat : a.toNat < QNat := by unfold QInt QNat at *; omega
      refine ⟨by omega, by omega, hnat, ?_⟩
      unfold QInt at *; omega

/-! ### Live-MIR algebraic correctness for primitive AVX-512F kernels -/

private theorem int_add_shoup_bounds {a t B : Int}
    (ha_lo : -B ≤ a) (ha_hi : a ≤ B)
    (ht_lo : -2095104 ≤ t) (ht_hi : t ≤ 10475520)
    (hB : B + 10475520 < 2 ^ 31) :
    -(2 ^ 31 : Int) ≤ a + t ∧ a + t < 2 ^ 31 ∧ -(B + 10475520) ≤ a + t ∧ a + t ≤ B + 10475520 := by
  omega

private theorem int_sub_shoup_bounds {a t B : Int}
    (ha_lo : -B ≤ a) (ha_hi : a ≤ B)
    (ht_lo : -2095104 ≤ t) (ht_hi : t ≤ 10475520)
    (hB : B + 10475520 < 2 ^ 31) :
    -(2 ^ 31 : Int) ≤ a - t ∧ a - t < 2 ^ 31 ∧ -(B + 10475520) ≤ a - t ∧ a - t ≤ B + 10475520 := by
  omega

private theorem int_pair_add_bounds {a b B : Int}
    (ha_lo : -B ≤ a) (ha_hi : a ≤ B) (hb_lo : -B ≤ b) (hb_hi : b ≤ B) (hB : 2 * B < 2 ^ 31) :
    -(2 ^ 31 : Int) ≤ a + b ∧ a + b < 2 ^ 31 ∧ -(2 * B) ≤ a + b ∧ a + b ≤ 2 * B := by
  omega

private theorem int_pair_sub_bounds {a b B : Int}
    (ha_lo : -B ≤ a) (ha_hi : a ≤ B) (hb_lo : -B ≤ b) (hb_hi : b ≤ B) (hB : 2 * B < 2 ^ 31) :
    -(2 ^ 31 : Int) ≤ a - b ∧ a - b < 2 ^ 31 ∧ -(2 * B) ≤ a - b ∧ a - b ≤ 2 * B := by
  omega

private theorem int_shoup_in_2B {t B : Int}
    (ht_lo : -2095104 ≤ t) (ht_hi : t ≤ 10475520) (hB : 5237760 ≤ B) :
    -(2 * B) ≤ t ∧ t ≤ 2 * B := by
  omega

/-- Live-MIR algebraic mod-`q` and range spec for `ml_dsa_avx512_butterfly_splat`. -/
theorem avx512_butterfly_splat_algebraic_spec
    (a b : __m512i) (z z_bar : I32) (zInt B : Int)
    (hz : z.bv = BitVec.ofInt 32 zInt)
    (hzb : z_bar.bv = BitVec.ofInt 32 (mlDsaShoupBarInt zInt))
    (hz_lo : -4190208 ≤ zInt) (hz_hi : zInt ≤ 4190208)
    (hB : B + 10475520 < 2 ^ 31)
    (ha : ∀ i < 16, -B ≤ (getLane a.bits 32 i).toInt ∧ (getLane a.bits 32 i).toInt ≤ B)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_butterfly_splat a b z z_bar ⦃ res =>
      ∀ i < 16,
        -(B + 10475520) ≤ (getLane res.1.bits 32 i).toInt ∧
        (getLane res.1.bits 32 i).toInt ≤ B + 10475520 ∧
        -(B + 10475520) ≤ (getLane res.2.bits 32 i).toInt ∧
        (getLane res.2.bits 32 i).toInt ≤ B + 10475520 ∧
        (getLane res.1.bits 32 i).toInt % QInt = ((getLane a.bits 32 i).toInt + (getLane b.bits 32 i).toInt * zInt) % QInt ∧
        (getLane res.2.bits 32 i).toInt % QInt = ((getLane a.bits 32 i).toInt - (getLane b.bits 32 i).toInt * zInt) % QInt ⦄ := by
  step with butterfly_splat_lane_spec a b z z_bar hfeat as ⟨res, hres⟩
  rename_i i hi
  obtain ⟨h1, h2⟩ := hres i hi
  rw [hz, hzb] at h1 h2
  obtain ⟨ht_lo, ht_hi, ht_mod⟩ := shoupMulLane_bounds_and_mod (getLane b.bits 32 i) zInt hz_lo hz_hi
  obtain ⟨ha_lo, ha_hi⟩ := ha i hi
  have hb1 := int_add_shoup_bounds ha_lo ha_hi ht_lo ht_hi hB
  have hb2 := int_sub_shoup_bounds ha_lo ha_hi ht_lo ht_hi hB
  have hadd := bv32_add_toInt hb1.1 hb1.2.1
  have hsub := bv32_sub_toInt hb2.1 hb2.2.1
  rw [h1, h2, hadd, hsub]
  refine ⟨hb1.2.2.1, hb1.2.2.2, hb2.2.2.1, hb2.2.2.2, ?_, ?_⟩
  · rw [Int.add_emod, ht_mod, ← Int.add_emod]
  · rw [Int.sub_emod, ht_mod, ← Int.sub_emod]

/-- Live-MIR algebraic mod-`q` and range spec for `ml_dsa_avx512_inv_butterfly_splat`. -/
theorem avx512_inv_butterfly_splat_algebraic_spec
    (a b : __m512i) (z z_bar : I32) (zInt B : Int)
    (hz : z.bv = BitVec.ofInt 32 zInt)
    (hzb : z_bar.bv = BitVec.ofInt 32 (mlDsaShoupBarInt zInt))
    (hz_lo : -4190208 ≤ zInt) (hz_hi : zInt ≤ 4190208)
    (hB : 2 * B < 2 ^ 31)
    (ha : ∀ i < 16, -B ≤ (getLane a.bits 32 i).toInt ∧ (getLane a.bits 32 i).toInt ≤ B)
    (hb : ∀ i < 16, -B ≤ (getLane b.bits 32 i).toInt ∧ (getLane b.bits 32 i).toInt ≤ B)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_inv_butterfly_splat a b z z_bar ⦃ res =>
      ∀ i < 16,
        -(2 * B) ≤ (getLane res.1.bits 32 i).toInt ∧
        (getLane res.1.bits 32 i).toInt ≤ 2 * B ∧
        (-2095104 : Int) ≤ (getLane res.2.bits 32 i).toInt ∧
        (getLane res.2.bits 32 i).toInt ≤ 10475520 ∧
        (getLane res.1.bits 32 i).toInt % QInt = ((getLane a.bits 32 i).toInt + (getLane b.bits 32 i).toInt) % QInt ∧
        (getLane res.2.bits 32 i).toInt % QInt = (((getLane a.bits 32 i).toInt - (getLane b.bits 32 i).toInt) * zInt) % QInt ⦄ := by
  step with inv_butterfly_splat_lane_spec a b z z_bar hfeat as ⟨res, hres⟩
  rename_i i hi
  obtain ⟨h1, h2⟩ := hres i hi
  rw [hz, hzb] at h2
  obtain ⟨ha_lo, ha_hi⟩ := ha i hi
  obtain ⟨hb_lo, hb_hi⟩ := hb i hi
  have hadd : (getLane a.bits 32 i + getLane b.bits 32 i).toInt =
      (getLane a.bits 32 i).toInt + (getLane b.bits 32 i).toInt :=
    bv32_add_toInt (by omega) (by omega)
  have hsub : (getLane a.bits 32 i - getLane b.bits 32 i).toInt =
      (getLane a.bits 32 i).toInt - (getLane b.bits 32 i).toInt :=
    bv32_sub_toInt (by omega) (by omega)
  obtain ⟨ht_lo, ht_hi, ht_mod⟩ :=
    shoupMulLane_bounds_and_mod (getLane a.bits 32 i - getLane b.bits 32 i) zInt hz_lo hz_hi
  rw [hsub] at ht_mod
  rw [h1, h2, hadd]
  exact ⟨by omega, by omega, ht_lo, ht_hi, rfl, ht_mod⟩

/-- Live-MIR algebraic mod-`q` and range spec for `ml_dsa_avx512_reduce`. -/
theorem avx512_reduce_algebraic_spec (a : __m512i)
    (ha : ∀ i < 16, -(16 * QInt) ≤ (getLane a.bits 32 i).toInt ∧ (getLane a.bits 32 i).toInt ≤ 16 * QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_reduce a ⦃ r =>
      ∀ i < 16,
        -QInt < (getLane r.bits 32 i).toInt ∧
        (getLane r.bits 32 i).toInt < QInt ∧
        (getLane r.bits 32 i).toInt % QInt = (getLane a.bits 32 i).toInt % QInt ⦄ := by
  step with reduce_lane_spec a hfeat as ⟨r, hr⟩
  rename_i i hi
  have h := reduceLane_bounds_and_mod (getLane a.bits 32 i) (ha i hi).1 (ha i hi).2
  simpa [hr i hi, reduceLane] using h

/-- Live-MIR algebraic mod-`q` and range spec for `ml_dsa_avx512_canonical_centered`. -/
theorem avx512_canonical_centered_algebraic_spec (a : __m512i)
    (ha : ∀ i < 16, -QInt < (getLane a.bits 32 i).toInt ∧ (getLane a.bits 32 i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_canonical_centered a ⦃ r =>
      ∀ i < 16,
        0 ≤ (getLane r.bits 32 i).toInt ∧
        (getLane r.bits 32 i).toInt < QInt ∧
        (getLane r.bits 32 i).toNat < QNat ∧
        (getLane r.bits 32 i).toInt = (getLane a.bits 32 i).toInt % QInt ⦄ := by
  step with canonical_centered_lane_spec a hfeat as ⟨r, hr⟩
  rename_i i hi
  have h := canonicalCenteredLane_bounds_and_mod (getLane a.bits 32 i) (ha i hi).1 (ha i hi).2
  simpa [hr i hi] using h

/-- Live-MIR algebraic mod-`q` and range spec for `ml_dsa_avx512_canonical`. -/
theorem avx512_canonical_algebraic_spec (a : __m512i)
    (ha : ∀ i < 16, -QInt < (getLane a.bits 32 i).toInt ∧ (getLane a.bits 32 i).toInt < 2 * QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_canonical a ⦃ r =>
      ∀ i < 16,
        0 ≤ (getLane r.bits 32 i).toInt ∧
        (getLane r.bits 32 i).toInt < QInt ∧
        (getLane r.bits 32 i).toNat < QNat ∧
        (getLane r.bits 32 i).toInt = (getLane a.bits 32 i).toInt % QInt ⦄ := by
  step with canonical_lane_spec a hfeat as ⟨r, hr⟩
  rename_i i hi
  have h := canonicalLane_bounds_and_mod (getLane a.bits 32 i) (ha i hi).1 (ha i hi).2
  simpa [hr i hi, canonicalLane] using h

/-! ## 3. Pure mathematical 8-layer ML-DSA NTT (mod `q`) and exact invertibility -/

/-- One mathematical forward Cooley-Tukey layer (mod `q`) of half-stride `len`. -/
def mathFwdLayer (len : Nat) (z : Nat → Int) (f : Nat → Int) (i : Nat) : Int :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then (f i + f (i + len) * z blk) % QInt
  else (f (i - len) - f i * z blk) % QInt

/-- One mathematical inverse Gentleman-Sande layer (mod `q`) of half-stride `len`. -/
def mathInvLayer (len : Nat) (z : Nat → Int) (f : Nat → Int) (i : Nat) : Int :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then (f i + f (i + len)) % QInt
  else ((f (i - len) - f i) * z blk) % QInt

/-- Full 8-layer mathematical forward ML-DSA NTT (FIPS 204 Algorithm 41, canonical residue in `[0, q)`). -/
def mathFwdNtt256 (f0 : Nat → Int) (i : Nat) : Int :=
  let f1 := mathFwdLayer 128 (fun b => mlDsaZetaStdInt (1 + b)) f0
  let f2 := mathFwdLayer 64  (fun b => mlDsaZetaStdInt (2 + b)) f1
  let f3 := mathFwdLayer 32  (fun b => mlDsaZetaStdInt (4 + b)) f2
  let f4 := mathFwdLayer 16  (fun b => mlDsaZetaStdInt (8 + b)) f3
  let f5 := mathFwdLayer 8   (fun b => mlDsaZetaStdInt (16 + b)) f4
  let f6 := mathFwdLayer 4   (fun b => mlDsaZetaStdInt (32 + b)) f5
  let f7 := mathFwdLayer 2   (fun b => mlDsaZetaStdInt (64 + b)) f6
  let f8 := mathFwdLayer 1   (fun b => mlDsaZetaStdInt (128 + b)) f7
  f8 i % QInt

/-- Full 8-layer mathematical inverse ML-DSA NTT (FIPS 204 Algorithm 42, scaled by `256⁻¹ mod q`,
    canonical residue in `[0, q)`). -/
def mathInvNtt256 (f0 : Nat → Int) (i : Nat) : Int :=
  let g1 := mathInvLayer 1   (fun b => -(mlDsaZetaStdInt (255 - b))) f0
  let g2 := mathInvLayer 2   (fun b => -(mlDsaZetaStdInt (127 - b))) g1
  let g3 := mathInvLayer 4   (fun b => -(mlDsaZetaStdInt (63 - b)))  g2
  let g4 := mathInvLayer 8   (fun b => -(mlDsaZetaStdInt (31 - b)))  g3
  let g5 := mathInvLayer 16  (fun b => -(mlDsaZetaStdInt (15 - b)))  g4
  let g6 := mathInvLayer 32  (fun b => -(mlDsaZetaStdInt (7 - b)))   g5
  let g7 := mathInvLayer 64  (fun b => -(mlDsaZetaStdInt (3 - b)))   g6
  let g8 := mathInvLayer 128 (fun b => -(mlDsaZetaStdInt (1 - b)))   g7
  (g8 i * (mlDsaInv256 : Int)) % QInt

private theorem pair_indices_in_range {len i : Nat} (hi : i < 256) (hdvd : 2 * len ∣ 256) (hlen : 0 < len) :
    (i % (2 * len) < len → i + len < 256 ∧ (i + len) / (2 * len) = i / (2 * len) ∧ ¬((i + len) % (2 * len) < len) ∧ i + len - len = i) ∧
    (¬(i % (2 * len) < len) → i - len < 256 ∧ (i - len) / (2 * len) = i / (2 * len) ∧ (i - len) % (2 * len) < len ∧ i - len + len = i) := by
  rcases hdvd with ⟨q, hq⟩
  have hdiv_mod := Nat.div_add_mod i (2 * len)
  have hmod_lt : i % (2 * len) < 2 * len := Nat.mod_lt i (by omega)
  have hq_lt : i / (2 * len) < q := by
    by_contra hge
    have hle : q ≤ i / (2 * len) := by omega
    have hmul := Nat.mul_le_mul_left (2 * len) hle
    omega
  have hle1 : (i / (2 * len) + 1) * (2 * len) ≤ 256 := by
    have h1 : i / (2 * len) + 1 ≤ q := by omega
    calc (i / (2 * len) + 1) * (2 * len) ≤ q * (2 * len) := Nat.mul_le_mul_right _ h1
      _ = 2 * len * q := Nat.mul_comm _ _
      _ = 256 := hq.symm
  rw [Nat.add_mul, one_mul] at hle1
  have hcomm : 2 * len * (i / (2 * len)) = i / (2 * len) * (2 * len) := Nat.mul_comm _ _
  constructor
  · intro hpos
    have hlt : i + len < 256 := by omega
    have hr_lt : i % (2 * len) + len < 2 * len := by omega
    have heq : i + len = (2 * len) * (i / (2 * len)) + (i % (2 * len) + len) := by omega
    have hdiv : (i + len) / (2 * len) = i / (2 * len) := by
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
    have hmod : (i + len) % (2 * len) = i % (2 * len) + len := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    exact ⟨hlt, hdiv, by omega, by omega⟩
  · intro hpos
    have hge_len : len ≤ i := by omega
    have hlt : i - len < 256 := by omega
    have hr_lt : i % (2 * len) - len < 2 * len := by omega
    have heq : i - len = (2 * len) * (i / (2 * len)) + (i % (2 * len) - len) := by omega
    have hdiv : (i - len) / (2 * len) = i / (2 * len) := by
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
    have hmod : (i - len) % (2 * len) = i % (2 * len) - len := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    exact ⟨hlt, hdiv, by omega, by omega⟩

private theorem mathFwdLayer_congr_mod {len : Nat} {z : Nat → Int} {f g : Nat → Int}
    (h : ∀ j < 256, f j % QInt = g j % QInt) (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    {i : Nat} (hi : i < 256) :
    mathFwdLayer len z f i = mathFwdLayer len z g i := by
  have hp := pair_indices_in_range hi hdvd hlen
  unfold mathFwdLayer
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.1 hpos).1
    rw [Int.add_emod, Int.mul_emod, h i hi, h (i + len) h1, ← Int.mul_emod, ← Int.add_emod]
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.2 hpos).1
    rw [Int.sub_emod, Int.mul_emod, h (i - len) h1, h i hi, ← Int.mul_emod, ← Int.sub_emod]

private theorem mathInvLayer_congr_mod {len : Nat} {z : Nat → Int} {f g : Nat → Int}
    (h : ∀ j < 256, f j % QInt = g j % QInt) (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    {i : Nat} (hi : i < 256) :
    mathInvLayer len z f i = mathInvLayer len z g i := by
  have hp := pair_indices_in_range hi hdvd hlen
  unfold mathInvLayer
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.1 hpos).1
    rw [Int.add_emod, h i hi, h (i + len) h1, ← Int.add_emod]
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.2 hpos).1
    rw [Int.mul_emod, Int.sub_emod, h (i - len) h1, h i hi, ← Int.sub_emod, ← Int.mul_emod]

private theorem mathInvLayer_scale {len : Nat} {z : Nat → Int} (c : Int) (f : Nat → Int) (i : Nat) :
    mathInvLayer len z (fun j => c * f j) i % QInt = (c * mathInvLayer len z f i) % QInt := by
  unfold mathInvLayer; dsimp only
  split
  · rw [Int.emod_emod, Int.mul_emod c, Int.emod_emod, ← Int.mul_emod, mul_add]
  · rw [Int.emod_emod, Int.mul_emod c, Int.emod_emod, ← Int.mul_emod]
    congr 1; ring

private theorem mathFwdLayer_scale {len : Nat} {z : Nat → Int} (c : Int) (f : Nat → Int) (i : Nat) :
    mathFwdLayer len z (fun j => c * f j) i % QInt = (c * mathFwdLayer len z f i) % QInt := by
  unfold mathFwdLayer; dsimp only
  split
  · rw [Int.emod_emod, Int.mul_emod c, Int.emod_emod, ← Int.mul_emod]
    congr 1; ring
  · rw [Int.emod_emod, Int.mul_emod c, Int.emod_emod, ← Int.mul_emod]
    congr 1; ring

private theorem mathInvLayer_mathFwdLayer {len : Nat} {zF zI : Nat → Int}
    (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (hinv : ∀ blk < 256 / (2 * len), (zF blk * zI blk) % QInt = 1)
    (f : Nat → Int) {i : Nat} (hi : i < 256) :
    mathInvLayer len zI (mathFwdLayer len zF f) i % QInt = (2 * f i) % QInt := by
  have hp := pair_indices_in_range hi hdvd hlen
  have hblk : i / (2 * len) < 256 / (2 * len) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_eq : 256 / (2 * len) = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hq_eq]
    by_contra hge
    have hle : q ≤ i / (2 * len) := by omega
    have hmul := Nat.mul_le_mul_left (2 * len) hle
    have := Nat.div_add_mod i (2 * len)
    omega
  have hz := hinv (i / (2 * len)) hblk
  unfold mathInvLayer mathFwdLayer
  by_cases hpos : i % (2 * len) < len
  · obtain ⟨_, hdiv, hpos', hsub⟩ := hp.1 hpos
    simp only [hpos, hpos', hdiv, hsub, ↓reduceIte]
    rw [Int.emod_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  · obtain ⟨_, hdiv, hpos', hadd⟩ := hp.2 hpos
    simp only [hpos, hpos', hdiv, hadd, ↓reduceIte]
    rw [Int.emod_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod]
    have hring : ((f (i - len) + f i * zF (i / (2 * len))) - (f (i - len) - f i * zF (i / (2 * len)))) * zI (i / (2 * len)) =
        (2 * f i) * (zF (i / (2 * len)) * zI (i / (2 * len))) := by ring
    rw [hring, Int.mul_emod, hz, Int.mul_one, Int.emod_emod]

private theorem mathFwdLayer_mathInvLayer {len : Nat} {zF zI : Nat → Int}
    (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (hinv : ∀ blk < 256 / (2 * len), (zF blk * zI blk) % QInt = 1)
    (f : Nat → Int) {i : Nat} (hi : i < 256) :
    mathFwdLayer len zF (mathInvLayer len zI f) i % QInt = (2 * f i) % QInt := by
  have hp := pair_indices_in_range hi hdvd hlen
  have hblk : i / (2 * len) < 256 / (2 * len) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_eq : 256 / (2 * len) = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hq_eq]
    by_contra hge
    have hle : q ≤ i / (2 * len) := by omega
    have hmul := Nat.mul_le_mul_left (2 * len) hle
    have := Nat.div_add_mod i (2 * len)
    omega
  have hz := hinv (i / (2 * len)) hblk
  unfold mathFwdLayer mathInvLayer
  by_cases hpos : i % (2 * len) < len
  · obtain ⟨_, hdiv, hpos', hsub⟩ := hp.1 hpos
    simp only [hpos, hpos', hdiv, hsub, ↓reduceIte]
    rw [Int.emod_emod, Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hring : ((f i - f (i + len)) * zI (i / (2 * len))) * zF (i / (2 * len)) =
        (f i - f (i + len)) * (zF (i / (2 * len)) * zI (i / (2 * len))) := by ring
    rw [hring, Int.mul_emod _ (zF _ * zI _), hz, Int.mul_one, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  · obtain ⟨_, hdiv, hpos', hadd⟩ := hp.2 hpos
    simp only [hpos, hpos', hdiv, hadd, ↓reduceIte]
    rw [Int.emod_emod, Int.sub_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hring : ((f (i - len) - f i) * zI (i / (2 * len))) * zF (i / (2 * len)) =
        (f (i - len) - f i) * (zF (i / (2 * len)) * zI (i / (2 * len))) := by ring
    rw [hring, Int.mul_emod _ (zF _ * zI _), hz, Int.mul_one, Int.emod_emod, ← Int.sub_emod]
    congr 1; ring

private theorem cancel_inv_fwd_step {len baseF baseI : Nat}
    (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (hinv : ∀ b < 256 / (2 * len), (mlDsaZetaStdInt (baseF + b) * -(mlDsaZetaStdInt (baseI - b))) % QInt = 1)
    {c : Int} {gPrev fPrev : Nat → Int}
    (hprev : ∀ j < 256, gPrev j % QInt = (c * mathFwdLayer len (fun b => mlDsaZetaStdInt (baseF + b)) fPrev j) % QInt) :
    ∀ j < 256, mathInvLayer len (fun b => -(mlDsaZetaStdInt (baseI - b))) gPrev j % QInt =
      ((2 * c) * fPrev j) % QInt := by
  intro j hj
  have hcongr := mathInvLayer_congr_mod (z := fun b => -(mlDsaZetaStdInt (baseI - b))) hprev hdvd hlen hj
  have hcancel := mathInvLayer_mathFwdLayer (len := len)
    (zF := fun b => mlDsaZetaStdInt (baseF + b))
    (zI := fun b => -(mlDsaZetaStdInt (baseI - b)))
    hdvd hlen hinv fPrev hj
  rw [hcongr, mathInvLayer_scale, Int.mul_emod, hcancel, ← Int.mul_emod]
  congr 1; ring

private theorem cancel_fwd_inv_step {len baseF baseI : Nat}
    (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (hinv : ∀ b < 256 / (2 * len), (mlDsaZetaStdInt (baseF + b) * -(mlDsaZetaStdInt (baseI - b))) % QInt = 1)
    {c : Int} {fPrev gPrev : Nat → Int}
    (hprev : ∀ j < 256, fPrev j % QInt = (c * mathInvLayer len (fun b => -(mlDsaZetaStdInt (baseI - b))) gPrev j) % QInt) :
    ∀ j < 256, mathFwdLayer len (fun b => mlDsaZetaStdInt (baseF + b)) fPrev j % QInt =
      ((2 * c) * gPrev j) % QInt := by
  intro j hj
  have hcongr := mathFwdLayer_congr_mod (z := fun b => mlDsaZetaStdInt (baseF + b)) hprev hdvd hlen hj
  have hcancel := mathFwdLayer_mathInvLayer (len := len)
    (zF := fun b => mlDsaZetaStdInt (baseF + b))
    (zI := fun b => -(mlDsaZetaStdInt (baseI - b)))
    hdvd hlen hinv gPrev hj
  rw [hcongr, mathFwdLayer_scale, Int.mul_emod, hcancel, ← Int.mul_emod]
  congr 1; ring

/-- **Pure mathematical round-trip invertibility:** `inv_ntt(ntt(f)) = f mod q` for every
    256-coefficient polynomial `f`. -/
theorem mathInvNtt256_mathFwdNtt256 (f0 : Nat → Int) {i : Nat} (hi : i < 256) :
    mathInvNtt256 (mathFwdNtt256 f0) i = f0 i % QInt := by
  unfold mathInvNtt256 mathFwdNtt256
  set f1 := mathFwdLayer 128 (fun b => mlDsaZetaStdInt (1 + b)) f0
  set f2 := mathFwdLayer 64  (fun b => mlDsaZetaStdInt (2 + b)) f1
  set f3 := mathFwdLayer 32  (fun b => mlDsaZetaStdInt (4 + b)) f2
  set f4 := mathFwdLayer 16  (fun b => mlDsaZetaStdInt (8 + b)) f3
  set f5 := mathFwdLayer 8   (fun b => mlDsaZetaStdInt (16 + b)) f4
  set f6 := mathFwdLayer 4   (fun b => mlDsaZetaStdInt (32 + b)) f5
  set f7 := mathFwdLayer 2   (fun b => mlDsaZetaStdInt (64 + b)) f6
  set f8 := mathFwdLayer 1   (fun b => mlDsaZetaStdInt (128 + b)) f7
  have h1 := cancel_inv_fwd_step (len := 1) (baseF := 128) (baseI := 255) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 7 (by decide) b hb) (c := 1) (fPrev := f7)
    (gPrev := fun j => f8 j % QInt) (fun j _ => by simp [f8, Int.emod_emod])
  have h2 := cancel_inv_fwd_step (len := 2) (baseF := 64) (baseI := 127) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 6 (by decide) b hb) (fPrev := f6) h1
  have h3 := cancel_inv_fwd_step (len := 4) (baseF := 32) (baseI := 63) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 5 (by decide) b hb) (fPrev := f5) h2
  have h4 := cancel_inv_fwd_step (len := 8) (baseF := 16) (baseI := 31) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 4 (by decide) b hb) (fPrev := f4) h3
  have h5 := cancel_inv_fwd_step (len := 16) (baseF := 8) (baseI := 15) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 3 (by decide) b hb) (fPrev := f3) h4
  have h6 := cancel_inv_fwd_step (len := 32) (baseF := 4) (baseI := 7) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 2 (by decide) b hb) (fPrev := f2) h5
  have h7 := cancel_inv_fwd_step (len := 64) (baseF := 2) (baseI := 3) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 1 (by decide) b hb) (fPrev := f1) h6
  have h8 := cancel_inv_fwd_step (len := 128) (baseF := 1) (baseI := 1) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 0 (by decide) b hb) (fPrev := f0) h7
  rw [Int.mul_emod, h8 i hi, ← Int.mul_emod]
  have hring : (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 1))))))) * f0 i) * (mlDsaInv256 : Int) =
      f0 i * ((256 : Int) * (mlDsaInv256 : Int)) := by ring
  rw [hring, Int.mul_emod, mlDsa_256_mul_inv256, Int.mul_one, Int.emod_emod]

/-- **Pure mathematical reverse round-trip invertibility:** `ntt(inv_ntt(f̂)) = f̂ mod q` for every
    256-coefficient polynomial `f̂`. -/
theorem mathFwdNtt256_mathInvNtt256 (f0 : Nat → Int) {i : Nat} (hi : i < 256) :
    mathFwdNtt256 (mathInvNtt256 f0) i = f0 i % QInt := by
  unfold mathFwdNtt256 mathInvNtt256
  set g1 := mathInvLayer 1   (fun b => -(mlDsaZetaStdInt (255 - b))) f0
  set g2 := mathInvLayer 2   (fun b => -(mlDsaZetaStdInt (127 - b))) g1
  set g3 := mathInvLayer 4   (fun b => -(mlDsaZetaStdInt (63 - b)))  g2
  set g4 := mathInvLayer 8   (fun b => -(mlDsaZetaStdInt (31 - b)))  g3
  set g5 := mathInvLayer 16  (fun b => -(mlDsaZetaStdInt (15 - b)))  g4
  set g6 := mathInvLayer 32  (fun b => -(mlDsaZetaStdInt (7 - b)))   g5
  set g7 := mathInvLayer 64  (fun b => -(mlDsaZetaStdInt (3 - b)))   g6
  set g8 := mathInvLayer 128 (fun b => -(mlDsaZetaStdInt (1 - b)))   g7
  have h1 := cancel_fwd_inv_step (len := 128) (baseF := 1) (baseI := 1) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 0 (by decide) b hb) (c := (mlDsaInv256 : Int)) (gPrev := g7)
    (fPrev := fun j => (g8 j * (mlDsaInv256 : Int)) % QInt) (fun j _ => by simp [g8, Int.emod_emod, mul_comm])
  have h2 := cancel_fwd_inv_step (len := 64) (baseF := 2) (baseI := 3) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 1 (by decide) b hb) (gPrev := g6) h1
  have h3 := cancel_fwd_inv_step (len := 32) (baseF := 4) (baseI := 7) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 2 (by decide) b hb) (gPrev := g5) h2
  have h4 := cancel_fwd_inv_step (len := 16) (baseF := 8) (baseI := 15) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 3 (by decide) b hb) (gPrev := g4) h3
  have h5 := cancel_fwd_inv_step (len := 8) (baseF := 16) (baseI := 31) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 4 (by decide) b hb) (gPrev := g3) h4
  have h6 := cancel_fwd_inv_step (len := 4) (baseF := 32) (baseI := 63) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 5 (by decide) b hb) (gPrev := g2) h5
  have h7 := cancel_fwd_inv_step (len := 2) (baseF := 64) (baseI := 127) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 6 (by decide) b hb) (gPrev := g1) h6
  have h8 := cancel_fwd_inv_step (len := 1) (baseF := 128) (baseI := 255) (by decide) (by decide)
    (fun b hb => mlDsa_twiddle_inv 7 (by decide) b hb) (gPrev := f0) h7
  rw [h8 i hi]
  have hring : (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (mlDsaInv256 : Int))))))))) * f0 i =
      f0 i * ((256 : Int) * (mlDsaInv256 : Int)) := by ring
  rw [hring, Int.mul_emod, mlDsa_256_mul_inv256, Int.mul_one, Int.emod_emod]

/-! ## 4. Full 8-layer scalar Shoup NTT range bounds and mod-`q` algebraic correctness -/

private theorem scalarFwdLayer_bounds_and_mod
    {len : Nat} (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (z zb : Nat → BitVec 32) (zInt : Nat → Int)
    (hz : ∀ b, z b = BitVec.ofInt 32 (zInt b))
    (hzb : ∀ b, zb b = BitVec.ofInt 32 (mlDsaShoupBarInt (zInt b)))
    (hz_bd : ∀ b, -4190208 ≤ zInt b ∧ zInt b ≤ 4190208)
    (f : Nat → BitVec 32) (B : Int) (hB : B + 10475520 < 2 ^ 31)
    (hf_bd : ∀ j < 256, -B ≤ (f j).toInt ∧ (f j).toInt ≤ B)
    (fMath : Nat → Int) (hf_mod : ∀ j < 256, (f j).toInt % QInt = fMath j % QInt) :
    ∀ i < 256,
      -(B + 10475520) ≤ (scalarFwdLayer len z zb f i).toInt ∧
      (scalarFwdLayer len z zb f i).toInt ≤ B + 10475520 ∧
      (scalarFwdLayer len z zb f i).toInt % QInt = mathFwdLayer len zInt fMath i % QInt := by
  intro i hi
  have hp := pair_indices_in_range hi hdvd hlen
  unfold scalarFwdLayer mathFwdLayer
  dsimp only
  rw [hz (i / (2 * len)), hzb (i / (2 * len))]
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.1 hpos).1
    obtain ⟨ha_lo, ha_hi⟩ := hf_bd i hi
    obtain ⟨ht_lo, ht_hi, ht_mod⟩ :=
      shoupMulLane_bounds_and_mod (f (i + len)) (zInt (i / (2 * len)))
        (hz_bd (i / (2 * len))).1 (hz_bd (i / (2 * len))).2
    have hb := int_add_shoup_bounds ha_lo ha_hi ht_lo ht_hi hB
    rw [bv32_add_toInt hb.1 hb.2.1]
    refine ⟨hb.2.2.1, hb.2.2.2, ?_⟩
    rw [Int.emod_emod, Int.add_emod, ht_mod, hf_mod i hi, Int.mul_emod, hf_mod (i + len) h1,
        ← Int.mul_emod, ← Int.add_emod]
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.2 hpos).1
    obtain ⟨ha_lo, ha_hi⟩ := hf_bd (i - len) h1
    obtain ⟨ht_lo, ht_hi, ht_mod⟩ :=
      shoupMulLane_bounds_and_mod (f i) (zInt (i / (2 * len)))
        (hz_bd (i / (2 * len))).1 (hz_bd (i / (2 * len))).2
    have hb := int_sub_shoup_bounds ha_lo ha_hi ht_lo ht_hi hB
    rw [bv32_sub_toInt hb.1 hb.2.1]
    refine ⟨hb.2.2.1, hb.2.2.2, ?_⟩
    rw [Int.emod_emod, Int.sub_emod, ht_mod, hf_mod (i - len) h1, Int.mul_emod, hf_mod i hi,
        ← Int.mul_emod, ← Int.sub_emod]

private theorem scalarInvLayer_bounds_and_mod
    {len : Nat} (hdvd : 2 * len ∣ 256) (hlen : 0 < len)
    (z zb : Nat → BitVec 32) (zInt : Nat → Int)
    (hz : ∀ b, z b = BitVec.ofInt 32 (zInt b))
    (hzb : ∀ b, zb b = BitVec.ofInt 32 (mlDsaShoupBarInt (zInt b)))
    (hz_bd : ∀ b, -4190208 ≤ zInt b ∧ zInt b ≤ 4190208)
    (f : Nat → BitVec 32) (B : Int) (hB_lo : 5237760 ≤ B) (hB_hi : 2 * B < 2 ^ 31)
    (hf_bd : ∀ j < 256, -B ≤ (f j).toInt ∧ (f j).toInt ≤ B)
    (fMath : Nat → Int) (hf_mod : ∀ j < 256, (f j).toInt % QInt = fMath j % QInt) :
    ∀ i < 256,
      -(2 * B) ≤ (scalarInvLayer len z zb f i).toInt ∧
      (scalarInvLayer len z zb f i).toInt ≤ 2 * B ∧
      (scalarInvLayer len z zb f i).toInt % QInt = mathInvLayer len zInt fMath i % QInt := by
  intro i hi
  have hp := pair_indices_in_range hi hdvd hlen
  unfold scalarInvLayer mathInvLayer
  dsimp only
  rw [hz (i / (2 * len)), hzb (i / (2 * len))]
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.1 hpos).1
    obtain ⟨ha_lo, ha_hi⟩ := hf_bd i hi
    obtain ⟨hb_lo, hb_hi⟩ := hf_bd (i + len) h1
    have hb := int_pair_add_bounds ha_lo ha_hi hb_lo hb_hi hB_hi
    rw [bv32_add_toInt hb.1 hb.2.1]
    refine ⟨hb.2.2.1, hb.2.2.2, ?_⟩
    rw [Int.emod_emod, Int.add_emod, hf_mod i hi, hf_mod (i + len) h1, ← Int.add_emod]
  · simp only [hpos, ↓reduceIte]
    have h1 := (hp.2 hpos).1
    obtain ⟨ha_lo, ha_hi⟩ := hf_bd (i - len) h1
    obtain ⟨hb_lo, hb_hi⟩ := hf_bd i hi
    have hb := int_pair_sub_bounds ha_lo ha_hi hb_lo hb_hi hB_hi
    have hsub := bv32_sub_toInt hb.1 hb.2.1
    obtain ⟨ht_lo, ht_hi, ht_mod⟩ :=
      shoupMulLane_bounds_and_mod (f (i - len) - f i) (zInt (i / (2 * len)))
        (hz_bd (i / (2 * len))).1 (hz_bd (i / (2 * len))).2
    have htb := int_shoup_in_2B ht_lo ht_hi hB_lo
    rw [hsub] at ht_mod
    refine ⟨htb.1, htb.2, ?_⟩
    rw [Int.emod_emod, ht_mod, Int.mul_emod, Int.sub_emod, hf_mod (i - len) h1, hf_mod i hi,
        ← Int.sub_emod, ← Int.mul_emod]

/-- **Concrete 8-layer forward scalar NTT canonical range bound and mod-`q` algebraic spec.** -/
theorem scalarFwdNtt256_concrete_bounds_and_mod
    (f0 : Nat → BitVec 32)
    (hf0 : ∀ i < 256, -QInt < (f0 i).toInt ∧ (f0 i).toInt < QInt) :
    ∀ i < 256,
      let out := scalarFwdNtt256 mlDsaZetaStd mlDsaZetaBar f0 i
      (0 ≤ out.toInt ∧ out.toInt < QInt ∧ out.toNat < QNat ∧
      out.toInt = mathFwdNtt256 (fun j => (f0 j).toInt) i) := by
  have hbd0 : ∀ j < 256, -(8380416 : Int) ≤ (f0 j).toInt ∧ (f0 j).toInt ≤ 8380416 := fun j hj => by
    have := hf0 j hj; unfold QInt at *; omega
  have hL0 := scalarFwdLayer_bounds_and_mod (len := 128) (by decide) (by decide)
    (fun b => mlDsaZetaStd (1 + b)) (fun b => mlDsaZetaBar (1 + b)) (fun b => mlDsaZetaStdInt (1 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) f0 8380416 (by decide) hbd0
    (fun j => (f0 j).toInt) (fun _ _ => rfl)
  have hL1 := scalarFwdLayer_bounds_and_mod (len := 64) (by decide) (by decide)
    (fun b => mlDsaZetaStd (2 + b)) (fun b => mlDsaZetaBar (2 + b)) (fun b => mlDsaZetaStdInt (2 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL0 j hj).1, (hL0 j hj).2.1⟩) _ (fun j hj => (hL0 j hj).2.2)
  have hL2 := scalarFwdLayer_bounds_and_mod (len := 32) (by decide) (by decide)
    (fun b => mlDsaZetaStd (4 + b)) (fun b => mlDsaZetaBar (4 + b)) (fun b => mlDsaZetaStdInt (4 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL1 j hj).1, (hL1 j hj).2.1⟩) _ (fun j hj => (hL1 j hj).2.2)
  have hL3 := scalarFwdLayer_bounds_and_mod (len := 16) (by decide) (by decide)
    (fun b => mlDsaZetaStd (8 + b)) (fun b => mlDsaZetaBar (8 + b)) (fun b => mlDsaZetaStdInt (8 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL2 j hj).1, (hL2 j hj).2.1⟩) _ (fun j hj => (hL2 j hj).2.2)
  have hL4 := scalarFwdLayer_bounds_and_mod (len := 8) (by decide) (by decide)
    (fun b => mlDsaZetaStd (16 + b)) (fun b => mlDsaZetaBar (16 + b)) (fun b => mlDsaZetaStdInt (16 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL3 j hj).1, (hL3 j hj).2.1⟩) _ (fun j hj => (hL3 j hj).2.2)
  have hL5 := scalarFwdLayer_bounds_and_mod (len := 4) (by decide) (by decide)
    (fun b => mlDsaZetaStd (32 + b)) (fun b => mlDsaZetaBar (32 + b)) (fun b => mlDsaZetaStdInt (32 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL4 j hj).1, (hL4 j hj).2.1⟩) _ (fun j hj => (hL4 j hj).2.2)
  have hL6 := scalarFwdLayer_bounds_and_mod (len := 2) (by decide) (by decide)
    (fun b => mlDsaZetaStd (64 + b)) (fun b => mlDsaZetaBar (64 + b)) (fun b => mlDsaZetaStdInt (64 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL5 j hj).1, (hL5 j hj).2.1⟩) _ (fun j hj => (hL5 j hj).2.2)
  have hL7 := scalarFwdLayer_bounds_and_mod (len := 1) (by decide) (by decide)
    (fun b => mlDsaZetaStd (128 + b)) (fun b => mlDsaZetaBar (128 + b)) (fun b => mlDsaZetaStdInt (128 + b))
    (fun _ => rfl) (fun _ => rfl) (fun b => mlDsaZetaStdInt_bounds _) _ _ (by decide)
    (fun j hj => ⟨(hL6 j hj).1, (hL6 j hj).2.1⟩) _ (fun j hj => (hL6 j hj).2.2)
  intro i hi
  obtain ⟨hf8_lo, hf8_hi, hf8_mod⟩ := hL7 i hi
  have hred := reduceLane_bounds_and_mod _
    (le_trans (by unfold QInt; decide) hf8_lo)
    (le_trans hf8_hi (by unfold QInt; decide))
  have hcan := canonicalLane_bounds_and_mod _ hred.1 (lt_trans hred.2.1 (by unfold QInt; decide))
  exact ⟨hcan.1, hcan.2.1, hcan.2.2.1, by unfold scalarFwdNtt256 mathFwdNtt256; dsimp only; rw [hcan.2.2.2, hred.2.2, hf8_mod]⟩

private theorem final_inv_layer_bounds_and_mod
    (g7 : Nat → BitVec 32) (m7 : Nat → Int)
    (hlo : ∀ j < 256, -(1072693248 : Int) ≤ (g7 j).toInt)
    (hhi : ∀ j < 256, (g7 j).toInt ≤ 1072693248)
    (hmod : ∀ j < 256, (g7 j).toInt % QInt = m7 j % QInt)
    (i : Nat) (hi : i < 256) :
    let out :=
      if i < 128 then
        canonicalLane (shoupMulLane (g7 i + g7 (i + 128)) mlDsaScalingScale mlDsaScalingScaleBar)
      else
        canonicalLane (shoupMulLane (g7 (i - 128) - g7 i) mlDsaScalingLast mlDsaScalingLastBar)
    (0 ≤ out.toInt ∧ out.toInt < QInt ∧ out.toNat < QNat ∧
    out.toInt = (mathInvLayer 128 (fun b => -(mlDsaZetaStdInt (1 - b))) m7 i * (mlDsaInv256 : Int)) % QInt) := by
  dsimp only
  by_cases h128 : i < 128
  · simp only [h128, ↓reduceIte]
    have ha_lo := hlo i hi
    have ha_hi := hhi i hi
    have ha_mod := hmod i hi
    have hb_lo := hlo (i + 128) (by omega)
    have hb_hi := hhi (i + 128) (by omega)
    have hb_mod := hmod (i + 128) (by omega)
    have hadd := bv32_add_toInt (le_trans (by decide) (add_le_add ha_lo hb_lo))
      (lt_of_le_of_lt (add_le_add ha_hi hb_hi) (by decide))
    have hsh := shoupMulLane_bounds_and_mod (g7 i + g7 (i + 128))
      mlDsaScalingScaleInt mlDsaScalingScale_bounds.1 mlDsaScalingScale_bounds.2
    have hcan := canonicalLane_bounds_and_mod _
      (lt_of_lt_of_le (by unfold QInt; decide) hsh.1)
      (lt_of_le_of_lt hsh.2.1 (by unfold QInt; decide))
    refine ⟨hcan.1, hcan.2.1, hcan.2.2.1, ?_⟩
    rw [show mlDsaScalingScale = BitVec.ofInt 32 mlDsaScalingScaleInt from rfl,
        show mlDsaScalingScaleBar = BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingScaleInt) from rfl]
    rw [hcan.2.2.2, hsh.2.2, hadd]
    unfold mathInvLayer
    simp only [show i % 256 < 128 by omega, ↓reduceIte]
    rw [Int.mul_emod, Int.add_emod, ha_mod, hb_mod, mlDsaScalingScale_mod]
    simp only [Int.mul_emod, Int.add_emod, Int.emod_emod]
  · simp only [h128, ↓reduceIte]
    have ha_lo := hlo (i - 128) (by omega)
    have ha_hi := hhi (i - 128) (by omega)
    have ha_mod := hmod (i - 128) (by omega)
    have hb_lo := hlo i hi
    have hb_hi := hhi i hi
    have hb_mod := hmod i hi
    have hsub := bv32_sub_toInt (le_trans (by decide) (sub_le_sub ha_lo hb_hi))
      (lt_of_le_of_lt (sub_le_sub ha_hi hb_lo) (by decide))
    have hsh := shoupMulLane_bounds_and_mod (g7 (i - 128) - g7 i)
      mlDsaScalingLastInt mlDsaScalingLast_bounds.1 mlDsaScalingLast_bounds.2
    have hcan := canonicalLane_bounds_and_mod _
      (lt_of_lt_of_le (by unfold QInt; decide) hsh.1)
      (lt_of_le_of_lt hsh.2.1 (by unfold QInt; decide))
    refine ⟨hcan.1, hcan.2.1, hcan.2.2.1, ?_⟩
    rw [show mlDsaScalingLast = BitVec.ofInt 32 mlDsaScalingLastInt from rfl,
        show mlDsaScalingLastBar = BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingLastInt) from rfl]
    rw [hcan.2.2.2, hsh.2.2, hsub]
    unfold mathInvLayer
    simp only [show ¬(i % 256 < 128) by omega, show i / 256 = 0 by omega, Nat.sub_zero, ↓reduceIte]
    rw [Int.mul_emod, Int.sub_emod, ha_mod, hb_mod, mlDsaScalingLast_mod, ← Int.sub_emod, ← Int.mul_emod]
    rw [Int.mul_emod _ (mlDsaInv256 : Int), Int.emod_emod, ← Int.mul_emod, mul_assoc]

/-- **Concrete 8-layer inverse scalar NTT canonical range bound and mod-`q` algebraic spec.** -/
theorem scalarInvNtt256_concrete_bounds_and_mod
    (f0 : Nat → BitVec 32)
    (hf0 : ∀ i < 256, -QInt < (f0 i).toInt ∧ (f0 i).toInt < QInt) :
    ∀ i < 256,
      let out := scalarInvNtt256 mlDsaNegZetaStd mlDsaNegZetaBar
        mlDsaScalingLast mlDsaScalingLastBar mlDsaScalingScale mlDsaScalingScaleBar f0 i
      (0 ≤ out.toInt ∧ out.toInt < QInt ∧ out.toNat < QNat ∧
      out.toInt = mathInvNtt256 (fun j => (f0 j).toInt) i) := by
  have hneg_bd : ∀ k, -4190208 ≤ -(mlDsaZetaStdInt k) ∧ -(mlDsaZetaStdInt k) ≤ 4190208 := fun k => by
    have := mlDsaZetaStdInt_bounds k; omega
  have hbd0 : ∀ j < 256, -(8380416 : Int) ≤ (f0 j).toInt ∧ (f0 j).toInt ≤ 8380416 := fun j hj => by
    have := hf0 j hj; unfold QInt at *; omega
  have hL7 := scalarInvLayer_bounds_and_mod (len := 1) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (255 - b)) (fun b => mlDsaNegZetaBar (255 - b)) (fun b => -(mlDsaZetaStdInt (255 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) f0 8380416 (by decide) (by decide) hbd0
    (fun j => (f0 j).toInt) (fun _ _ => rfl)
  have hL6 := scalarInvLayer_bounds_and_mod (len := 2) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (127 - b)) (fun b => mlDsaNegZetaBar (127 - b)) (fun b => -(mlDsaZetaStdInt (127 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL7 j hj).1, (hL7 j hj).2.1⟩) _ (fun j hj => (hL7 j hj).2.2)
  have hL5 := scalarInvLayer_bounds_and_mod (len := 4) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (63 - b)) (fun b => mlDsaNegZetaBar (63 - b)) (fun b => -(mlDsaZetaStdInt (63 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL6 j hj).1, (hL6 j hj).2.1⟩) _ (fun j hj => (hL6 j hj).2.2)
  have hL4 := scalarInvLayer_bounds_and_mod (len := 8) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (31 - b)) (fun b => mlDsaNegZetaBar (31 - b)) (fun b => -(mlDsaZetaStdInt (31 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL5 j hj).1, (hL5 j hj).2.1⟩) _ (fun j hj => (hL5 j hj).2.2)
  have hL3 := scalarInvLayer_bounds_and_mod (len := 16) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (15 - b)) (fun b => mlDsaNegZetaBar (15 - b)) (fun b => -(mlDsaZetaStdInt (15 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL4 j hj).1, (hL4 j hj).2.1⟩) _ (fun j hj => (hL4 j hj).2.2)
  have hL2 := scalarInvLayer_bounds_and_mod (len := 32) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (7 - b)) (fun b => mlDsaNegZetaBar (7 - b)) (fun b => -(mlDsaZetaStdInt (7 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL3 j hj).1, (hL3 j hj).2.1⟩) _ (fun j hj => (hL3 j hj).2.2)
  have hL1 := scalarInvLayer_bounds_and_mod (len := 64) (by decide) (by decide)
    (fun b => mlDsaNegZetaStd (3 - b)) (fun b => mlDsaNegZetaBar (3 - b)) (fun b => -(mlDsaZetaStdInt (3 - b)))
    (fun _ => rfl) (fun _ => rfl) (fun b => hneg_bd _) _ _ (by decide) (by decide)
    (fun j hj => ⟨(hL2 j hj).1, (hL2 j hj).2.1⟩) _ (fun j hj => (hL2 j hj).2.2)
  intro i hi
  unfold scalarInvNtt256 mathInvNtt256
  exact final_inv_layer_bounds_and_mod _ _
    (fun j hj => le_trans (by decide) (hL1 j hj).1)
    (fun j hj => le_trans (hL1 j hj).2.1 (by decide))
    (fun j hj => (hL1 j hj).2.2) i hi

/-! ## 5. Concrete ML-DSA twiddle tables for live extracted AVX-512F MIR kernels -/

/-- Build an `I32` from a centered integer in `(-2^31, 2^31)`. -/
def mkI32 (n : Int) : I32 := ⟨BitVec.ofInt 32 n⟩

private theorem mkI32_gt_min {n : Int} (hlo : -(2 ^ 31 : Int) < n) (hhi : n < 2 ^ 31) :
    (mkI32 n).val > I32.min := by
  have hv : (mkI32 n).val = n := bv32_ofInt_toInt (by omega) hhi
  scalar_tac

private theorem mkI32_neg_bv {n : Int} (hlo : -(2 ^ 31 : Int) < n) (hhi : n < 2 ^ 31) :
    -((mkI32 n).bv) = BitVec.ofInt 32 (-n) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg]
  have h1 : (mkI32 n).bv.toInt = n := bv32_ofInt_toInt (by omega) hhi
  have h2 : (BitVec.ofInt 32 (-n)).toInt = -n := bv32_ofInt_toInt (by omega) (by omega)
  rw [h1, h2]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Concrete long-layer twiddles `ZETAS_STD[0..15]` as `Aeneas.Std.Array I32 16#usize`. -/
def mlDsaZLong : Aeneas.Std.Array I32 16#usize :=
  Array.make 16#usize ((List.range 16).map fun j => mkI32 (mlDsaZetaStdInt j)) (by simp)

/-- Concrete long-layer Shoup multipliers `ZETAS_BAR[0..15]` as `Aeneas.Std.Array I32 16#usize`. -/
def mlDsaZbLong : Aeneas.Std.Array I32 16#usize :=
  Array.make 16#usize ((List.range 16).map fun j => mkI32 (mlDsaShoupBarInt (mlDsaZetaStdInt j))) (by simp)

theorem mlDsaZLong_inv_spec (j : Nat) (hj : j < 16) :
    (mlDsaZLong.val[j]'(by rw [mlDsaZLong.property]; scalar_tac)).val > I32.min ∧
    -(mlDsaZLong.val[j]'(by rw [mlDsaZLong.property]; scalar_tac)).bv = mlDsaNegZetaStd j := by
  have hbd := mlDsaZetaStdInt_bounds j
  simp only [mlDsaZLong, Array.make_val, List.getElem_map, List.getElem_range]
  exact ⟨mkI32_gt_min (by omega) (by omega), mkI32_neg_bv (by omega) (by omega)⟩

theorem mlDsaZbLong_inv_spec (j : Nat) (hj : j < 16) :
    (mlDsaZbLong.val[j]'(by rw [mlDsaZbLong.property]; scalar_tac)).val > I32.min ∧
    -(mlDsaZbLong.val[j]'(by rw [mlDsaZbLong.property]; scalar_tac)).bv = mlDsaNegZetaBar j := by
  have hbd := mlDsaShoupBarInt_bounds _ (mlDsaZetaStdInt_bounds j).1 (mlDsaZetaStdInt_bounds j).2
  simp only [mlDsaZbLong, Array.make_val, List.getElem_map, List.getElem_range,
    mlDsaNegZetaBar, mlDsaShoupBarInt_neg]
  exact ⟨mkI32_gt_min (by omega) (by omega), mkI32_neg_bv (by omega) (by omega)⟩

/-- Helper to pack 8 AVX-512 `__m512i` short-layer twiddle registers from a lane function. -/
def mkShortTable8 (f : Nat → Nat → BitVec 32) : Aeneas.Std.Array __m512i 8#usize :=
  Array.make 8#usize ((List.range 8).map fun k => (⟨packLanes 512 32 16 (f k)⟩ : __m512i)) (by simp)

/-- Concrete forward short-layer tables matching `FWD_SHORT = build_short_tables(false)` in `avx512.rs`. -/
def mlDsaFwdZ4  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaStd (16  + 2 * k + fwdZ4Blk l)
def mlDsaFwdZ4q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaBar (16  + 2 * k + fwdZ4Blk l)
def mlDsaFwdZ5  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaStd (32  + 4 * k + fwdZ5Blk l)
def mlDsaFwdZ5q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaBar (32  + 4 * k + fwdZ5Blk l)
def mlDsaFwdZ6  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaStd (64  + 8 * k + fwdZ6Blk l)
def mlDsaFwdZ6q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaBar (64  + 8 * k + fwdZ6Blk l)
def mlDsaFwdZ7  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaStd (128 + 16 * k + fwdZ7Blk l)
def mlDsaFwdZ7q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaZetaBar (128 + 16 * k + fwdZ7Blk l)

/-- Concrete inverse short-layer tables matching `INV_SHORT = build_short_tables(true)` in `avx512.rs`. -/
def mlDsaInvZ4  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaStd (31  - (2 * k + invZ4Blk l))
def mlDsaInvZ4q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaBar (31  - (2 * k + invZ4Blk l))
def mlDsaInvZ5  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaStd (63  - (4 * k + invZ5Blk l))
def mlDsaInvZ5q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaBar (63  - (4 * k + invZ5Blk l))
def mlDsaInvZ6  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaStd (127 - (8 * k + invZ6Blk l))
def mlDsaInvZ6q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaBar (127 - (8 * k + invZ6Blk l))
def mlDsaInvZ7  : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaStd (255 - (16 * k + invZ7Blk l))
def mlDsaInvZ7q : Aeneas.Std.Array __m512i 8#usize := mkShortTable8 fun k l => mlDsaNegZetaBar (255 - (16 * k + invZ7Blk l))

/-- Concrete folded inverse scaling constants matching `SCALING` in `avx512.rs`. -/
def mlDsaLastI32     : I32 := mkI32 mlDsaScalingLastInt
def mlDsaLastBarI32  : I32 := mkI32 (mlDsaShoupBarInt mlDsaScalingLastInt)
def mlDsaScaleI32    : I32 := mkI32 mlDsaScalingScaleInt
def mlDsaScaleBarI32 : I32 := mkI32 (mlDsaShoupBarInt mlDsaScalingScaleInt)

theorem mkShortTable8_getLane (f : Nat → Nat → BitVec 32) (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 16) :
    getLane ((mkShortTable8 f).val[k]'(by rw [(mkShortTable8 f).property]; scalar_tac)).bits 32 l = f k l := by
  simp only [mkShortTable8, Array.make_val, List.getElem_map, List.getElem_range]
  exact getLane_packLanes (f k) l hl (by omega)

/-! ## 6. Headline concrete theorems on live extracted `ml_dsa_avx512_ntt_256` and `ml_dsa_avx512_ntt_inverse_256` -/

/-- **Concrete live-MIR forward AVX-512F NTT correctness and canonical range bounds:**
    for any 256-coefficient polynomial `v` with entries in `(-q, q)`, running live extracted
    `ml_dsa_avx512_ntt_256` with the concrete ML-DSA tables (`q = 8380417`, `ζ = 1753`)
    produces canonical coefficients in `[0, q)` equal to `mathFwdNtt256`. -/
theorem avx512_ntt_256_concrete_spec
    (v : Aeneas.Std.Array __m512i 16#usize)
    (hv : ∀ i < 256, -QInt < (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_ntt_256 v mlDsaZLong mlDsaZbLong
      mlDsaFwdZ4 mlDsaFwdZ4q mlDsaFwdZ5 mlDsaFwdZ5q mlDsaFwdZ6 mlDsaFwdZ6q mlDsaFwdZ7 mlDsaFwdZ7q ⦃ out =>
      ∀ i < 256,
        0 ≤ (polyOfRegs out i).toInt ∧
        (polyOfRegs out i).toInt < QInt ∧
        (polyOfRegs out i).toNat < QNat ∧
        (polyOfRegs out i).toInt = mathFwdNtt256 (fun j => (polyOfRegs v j).toInt) i ⦄ := by
  have heq := avx512_ntt_256_equiv_scalar v mlDsaZLong mlDsaZbLong
    mlDsaFwdZ4 mlDsaFwdZ4q mlDsaFwdZ5 mlDsaFwdZ5q mlDsaFwdZ6 mlDsaFwdZ6q mlDsaFwdZ7 mlDsaFwdZ7q
    mlDsaZetaStd mlDsaZetaBar
    (fun j hj => by simp only [mlDsaZLong, Array.make_val, List.getElem_map, List.getElem_range]; rfl)
    (fun j hj => by simp only [mlDsaZbLong, Array.make_val, List.getElem_map, List.getElem_range]; rfl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    hfeat
  step with heq as ⟨out, hout⟩
  rename_i i hi
  rw [hout i hi]
  exact scalarFwdNtt256_concrete_bounds_and_mod (polyOfRegs v) hv i hi

/-- **Concrete live-MIR inverse AVX-512F NTT correctness and canonical range bounds:**
    for any 256-coefficient polynomial `v` with entries in `(-q, q)`, running live extracted
    `ml_dsa_avx512_ntt_inverse_256` with the concrete ML-DSA tables (`q = 8380417`, `ζ = 1753`,
    `inv256 = 8347681`) produces canonical coefficients in `[0, q)` equal to `mathInvNtt256`. -/
theorem avx512_ntt_inverse_256_concrete_spec
    (v : Aeneas.Std.Array __m512i 16#usize)
    (hv : ∀ i < 256, -QInt < (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_ntt_inverse_256 v mlDsaZLong mlDsaZbLong
      mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
      mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32 ⦃ out =>
      ∀ i < 256,
        0 ≤ (polyOfRegs out i).toInt ∧
        (polyOfRegs out i).toInt < QInt ∧
        (polyOfRegs out i).toNat < QNat ∧
        (polyOfRegs out i).toInt = mathInvNtt256 (fun j => (polyOfRegs v j).toInt) i ⦄ := by
  have heq := avx512_ntt_inverse_256_equiv_scalar v mlDsaZLong mlDsaZbLong
    mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
    mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32
    mlDsaNegZetaStd mlDsaNegZetaBar
    mlDsaZLong_inv_spec mlDsaZbLong_inv_spec
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    hfeat
  step with heq as ⟨out, hout⟩
  rename_i i hi
  rw [hout i hi]
  exact scalarInvNtt256_concrete_bounds_and_mod (polyOfRegs v) hv i hi

private theorem mathInvNtt256_congr {f g : Nat → Int} (h : ∀ j < 256, f j % QInt = g j % QInt)
    {i : Nat} (hi : i < 256) : mathInvNtt256 f i = mathInvNtt256 g i := by
  unfold mathInvNtt256
  have h1 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 1) (z := fun b => -(mlDsaZetaStdInt (255 - b))) h (by decide) (by decide) hj
  have h2 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 2) (z := fun b => -(mlDsaZetaStdInt (127 - b))) (fun k hk => congrArg (· % QInt) (h1 k hk)) (by decide) (by decide) hj
  have h3 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 4) (z := fun b => -(mlDsaZetaStdInt (63 - b))) (fun k hk => congrArg (· % QInt) (h2 k hk)) (by decide) (by decide) hj
  have h4 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 8) (z := fun b => -(mlDsaZetaStdInt (31 - b))) (fun k hk => congrArg (· % QInt) (h3 k hk)) (by decide) (by decide) hj
  have h5 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 16) (z := fun b => -(mlDsaZetaStdInt (15 - b))) (fun k hk => congrArg (· % QInt) (h4 k hk)) (by decide) (by decide) hj
  have h6 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 32) (z := fun b => -(mlDsaZetaStdInt (7 - b))) (fun k hk => congrArg (· % QInt) (h5 k hk)) (by decide) (by decide) hj
  have h7 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 64) (z := fun b => -(mlDsaZetaStdInt (3 - b))) (fun k hk => congrArg (· % QInt) (h6 k hk)) (by decide) (by decide) hj
  have h8 := fun (j : Nat) (hj : j < 256) => mathInvLayer_congr_mod (len := 128) (z := fun b => -(mlDsaZetaStdInt (1 - b))) (fun k hk => congrArg (· % QInt) (h7 k hk)) (by decide) (by decide) hj
  dsimp only; rw [h8 i hi]

private theorem mathFwdNtt256_congr {f g : Nat → Int} (h : ∀ j < 256, f j % QInt = g j % QInt)
    {i : Nat} (hi : i < 256) : mathFwdNtt256 f i = mathFwdNtt256 g i := by
  unfold mathFwdNtt256
  have h1 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 128) (z := fun b => mlDsaZetaStdInt (1 + b)) h (by decide) (by decide) hj
  have h2 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 64) (z := fun b => mlDsaZetaStdInt (2 + b)) (fun k hk => congrArg (· % QInt) (h1 k hk)) (by decide) (by decide) hj
  have h3 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 32) (z := fun b => mlDsaZetaStdInt (4 + b)) (fun k hk => congrArg (· % QInt) (h2 k hk)) (by decide) (by decide) hj
  have h4 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 16) (z := fun b => mlDsaZetaStdInt (8 + b)) (fun k hk => congrArg (· % QInt) (h3 k hk)) (by decide) (by decide) hj
  have h5 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 8) (z := fun b => mlDsaZetaStdInt (16 + b)) (fun k hk => congrArg (· % QInt) (h4 k hk)) (by decide) (by decide) hj
  have h6 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 4) (z := fun b => mlDsaZetaStdInt (32 + b)) (fun k hk => congrArg (· % QInt) (h5 k hk)) (by decide) (by decide) hj
  have h7 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 2) (z := fun b => mlDsaZetaStdInt (64 + b)) (fun k hk => congrArg (· % QInt) (h6 k hk)) (by decide) (by decide) hj
  have h8 := fun (j : Nat) (hj : j < 256) => mathFwdLayer_congr_mod (len := 1) (z := fun b => mlDsaZetaStdInt (128 + b)) (fun k hk => congrArg (· % QInt) (h7 k hk)) (by decide) (by decide) hj
  dsimp only; rw [h8 i hi]

/-- **Full live-MIR round-trip invertibility (`inv_ntt(ntt(f)) ≡ f (mod q)`):**
    for every 256-coefficient polynomial `v` bounded in `(-q, q)`, composing live extracted
    `ml_dsa_avx512_ntt_256` followed by `ml_dsa_avx512_ntt_inverse_256` with the concrete
    ML-DSA tables yields canonical outputs in `[0, q)` congruent to `v` modulo `q`. -/
theorem avx512_ntt_roundtrip_concrete
    (v : Aeneas.Std.Array __m512i 16#usize)
    (hv : ∀ i < 256, -QInt < (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    (do
      let fhat ← ml_dsa_avx512_ntt_256 v mlDsaZLong mlDsaZbLong
        mlDsaFwdZ4 mlDsaFwdZ4q mlDsaFwdZ5 mlDsaFwdZ5q mlDsaFwdZ6 mlDsaFwdZ6q mlDsaFwdZ7 mlDsaFwdZ7q
      ml_dsa_avx512_ntt_inverse_256 fhat mlDsaZLong mlDsaZbLong
        mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
        mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32)
    ⦃ out =>
      ∀ i < 256,
        0 ≤ (polyOfRegs out i).toInt ∧
        (polyOfRegs out i).toInt < QInt ∧
        (polyOfRegs out i).toInt = (polyOfRegs v i).toInt % QInt ∧
        (polyOfRegs out i).toInt % QInt = (polyOfRegs v i).toInt % QInt ⦄ := by
  step with avx512_ntt_256_concrete_spec v hv hfeat as ⟨fhat, hfhat⟩
  have hfhat_bd : ∀ i < 256, -QInt < (polyOfRegs fhat i).toInt ∧ (polyOfRegs fhat i).toInt < QInt :=
    fun i hi => ⟨by have := (hfhat i hi).1; unfold QInt at *; omega, (hfhat i hi).2.1⟩
  step with avx512_ntt_inverse_256_concrete_spec fhat hfhat_bd hfeat as ⟨out, hout⟩
  rename_i i hi
  obtain ⟨hlo, hhi, _, heq⟩ := hout i hi
  have hcongr := mathInvNtt256_congr (fun k hk => congrArg (· % QInt) (hfhat k hk).2.2.2) hi
  rw [hcongr, mathInvNtt256_mathFwdNtt256 _ hi] at heq
  exact ⟨hlo, hhi, heq, by rw [heq, Int.emod_emod]⟩

/-- **Exact `BitVec 32` round-trip identity on canonical `[0, q)` inputs:**
    `inv_ntt(ntt(v)) = v` lane-for-lane for every canonical 256-coefficient polynomial `v`. -/
theorem avx512_ntt_roundtrip_canonical_eq
    (v : Aeneas.Std.Array __m512i 16#usize)
    (hv : ∀ i < 256, 0 ≤ (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    (do
      let fhat ← ml_dsa_avx512_ntt_256 v mlDsaZLong mlDsaZbLong
        mlDsaFwdZ4 mlDsaFwdZ4q mlDsaFwdZ5 mlDsaFwdZ5q mlDsaFwdZ6 mlDsaFwdZ6q mlDsaFwdZ7 mlDsaFwdZ7q
      ml_dsa_avx512_ntt_inverse_256 fhat mlDsaZLong mlDsaZbLong
        mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
        mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32)
    ⦃ out => ∀ i < 256, polyOfRegs out i = polyOfRegs v i ⦄ := by
  have hv' : ∀ i < 256, -QInt < (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt :=
    fun i hi => ⟨by have := (hv i hi).1; unfold QInt at *; omega, (hv i hi).2⟩
  apply WP.spec_mono (avx512_ntt_roundtrip_concrete v hv' hfeat)
  intro out hout i hi
  apply BitVec.eq_of_toInt_eq
  rw [(hout i hi).2.2.1]
  have ⟨h0, hq⟩ := hv i hi
  unfold QInt at *; omega

/-- **Reverse live-MIR round-trip invertibility (`ntt(inv_ntt(f̂)) ≡ f̂ (mod q)`):**
    for every 256-coefficient polynomial `v` bounded in `(-q, q)`, composing live extracted
    `ml_dsa_avx512_ntt_inverse_256` followed by `ml_dsa_avx512_ntt_256` with the concrete
    ML-DSA tables yields canonical outputs in `[0, q)` congruent to `v` modulo `q`. -/
theorem avx512_inv_fwd_ntt_roundtrip_concrete
    (v : Aeneas.Std.Array __m512i 16#usize)
    (hv : ∀ i < 256, -QInt < (polyOfRegs v i).toInt ∧ (polyOfRegs v i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    (do
      let f ← ml_dsa_avx512_ntt_inverse_256 v mlDsaZLong mlDsaZbLong
        mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
        mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32
      ml_dsa_avx512_ntt_256 f mlDsaZLong mlDsaZbLong
        mlDsaFwdZ4 mlDsaFwdZ4q mlDsaFwdZ5 mlDsaFwdZ5q mlDsaFwdZ6 mlDsaFwdZ6q mlDsaFwdZ7 mlDsaFwdZ7q)
    ⦃ out =>
      ∀ i < 256,
        0 ≤ (polyOfRegs out i).toInt ∧
        (polyOfRegs out i).toInt < QInt ∧
        (polyOfRegs out i).toInt = (polyOfRegs v i).toInt % QInt ∧
        (polyOfRegs out i).toInt % QInt = (polyOfRegs v i).toInt % QInt ⦄ := by
  step with avx512_ntt_inverse_256_concrete_spec v hv hfeat as ⟨f, hf⟩
  have hf_bd : ∀ i < 256, -QInt < (polyOfRegs f i).toInt ∧ (polyOfRegs f i).toInt < QInt :=
    fun i hi => ⟨by have := (hf i hi).1; unfold QInt at *; omega, (hf i hi).2.1⟩
  step with avx512_ntt_256_concrete_spec f hf_bd hfeat as ⟨out, hout⟩
  rename_i i hi
  obtain ⟨hlo, hhi, _, heq⟩ := hout i hi
  have hcongr := mathFwdNtt256_congr (fun k hk => congrArg (· % QInt) (hf k hk).2.2.2) hi
  rw [hcongr, mathFwdNtt256_mathInvNtt256 _ hi] at heq
  exact ⟨hlo, hhi, heq, by rw [heq, Int.emod_emod]⟩

end MlDsaAvx512
