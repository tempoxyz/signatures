/-
Lane-level mathematical specifications of the 4 live-linked RustCrypto ML-DSA AVX-512 kernels:
  - `shoupMul` / `shoupButterfly` (`avx512_butterfly_splat`)
  - `invShoupButterfly` (`avx512_inv_butterfly_splat`)
  - `reduceLane` (`avx512_reduce`)
  - `canonicalCenteredLane` (`avx512_canonical_centered`)
Pure Lean 4 core (zero Mathlib dependency).
-/
namespace MldsaAvx512X86

/-- ML-DSA field modulus Q = 2^23 - 2^13 + 1 = 8380417. -/
def Q : Nat := 8380417

/-- +Q as a 32-bit two's-complement word (`0x007fe001 = +8380417i32`). -/
def posQ32 : BitVec 32 := BitVec.ofNat 32 0x007fe001

/-- -Q as a 32-bit two's-complement word (`0xff801fff = -8380417i32`). -/
def negQ32 : BitVec 32 := BitVec.ofNat 32 0xff801fff

/-- `1 << 22 = 4194304` as a 32-bit word (`0x00400000`). -/
def half23 : BitVec 32 := BitVec.ofNat 32 0x00400000

/-- Single-lane 32-bit signed Shoup multiplication:
    `q = hi32(sext64(b) * sext64(zbar))`, `t = b * z - q * Q (mod 2^32)`. -/
def shoupMul (b z zbar : BitVec 32) : BitVec 32 :=
  let prod64 : BitVec 64 := BitVec.signExtend 64 b * BitVec.signExtend 64 zbar
  let q : BitVec 32 := (prod64 >>> 32).truncate 32
  b * z + q * negQ32

/-- Single-lane Cooley-Tukey Shoup butterfly: `(a + t, a - t)` mod `2^32`. -/
def shoupButterfly (a b z zbar : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := shoupMul b z zbar
  (a + t, a - t)

/-- Single-lane Gentleman-Sande inverse Shoup butterfly: `(a + b, shoupMul (a - b) z zbar)` mod `2^32`. -/
def invShoupButterfly (a b z zbar : BitVec 32) : BitVec 32 × BitVec 32 :=
  (a + b, shoupMul (a - b) z zbar)

/-- Single-lane signed Barrett-like reduction matching `ml-dsa::ntt::avx512::reduce`:
    `t = (a + 2^22) >>_s 23`, `out = a - t * Q (mod 2^32)`. -/
def reduceLane (a : BitVec 32) : BitVec 32 :=
  let t : BitVec 32 := BitVec.sshiftRight (a + half23) 23
  a + t * negQ32

/-- Single-lane centered canonicalization `(-q, q) -> [0, q)` matching
    `ml-dsa::ntt::avx512::canonical_centered`. -/
def canonicalCenteredLane (a : BitVec 32) : BitVec 32 :=
  if a.toInt < 0 then a + posQ32 else a

private theorem bv32_toNat_mod_eq_toInt_mod (x : BitVec 32) :
    (x.toNat : Int) % (2 ^ 32 : Int) = x.toInt % (2 ^ 32 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem shoup_q_mod32 (b zbar : BitVec 32) :
    ((((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar) >>> 32).truncate 32).toNat : Int) % (2 ^ 32 : Int) =
      ((b.toInt * zbar.toInt) / (2 ^ 32 : Int)) % (2 ^ 32 : Int) := by
  have hprod_lo : -(2 ^ 63 : Int) ≤ b.toInt * zbar.toInt := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hprod_hi : b.toInt * zbar.toInt < 2 ^ 63 := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hsext_b : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hsext_z : (BitVec.signExtend 64 zbar).toInt = zbar.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hmul_toInt : (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toInt = b.toInt * zbar.toInt := by
    rw [BitVec.toInt_mul, hsext_b, hsext_z]
    unfold Int.bmod; dsimp only; split <;> omega
  have hmul_toNat : ((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat : Int) =
      (b.toInt * zbar.toInt) % (2 ^ 64 : Int) := by
    have hlt := (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).isLt
    have h1 := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar)
    rw [hmul_toInt] at h1
    split at h1 <;> omega
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcast : (((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat / 2 ^ 32 % 2 ^ 32 : Nat) : Int) =
      (((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat : Int) / (2 ^ 32 : Int)) % (2 ^ 32 : Int) := by
    omega
  rw [hcast, hmul_toNat, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  omega

private theorem negQ32_toInt_mod : (negQ32.toNat : Int) % (2 ^ 32 : Int) = (-(Q : Int)) % (2 ^ 32 : Int) := by
  have h : negQ32.toNat = 4286586879 := by
    unfold negQ32; rw [BitVec.toNat_ofNat]
  rw [h]
  unfold Q
  have hadd : ((4286586879 : Nat) : Int) = -((8380417 : Nat) : Int) + (2 ^ 32 : Int) := by omega
  rw [hadd, Int.add_emod_right]

/-- Algebraic congruence: `shoupMul b z zbar` equals `(b * z - floor((b * zbar) / 2^32) * Q) mod 2^32`. -/
theorem shoupMul_int_eq (b z zbar : BitVec 32) :
    let q : Int := (b.toInt * zbar.toInt) / (2 ^ 32 : Int)
    ((shoupMul b z zbar).toNat : Int) % (2 ^ 32 : Int) =
      (b.toInt * z.toInt - q * (Q : Int)) % (2 ^ 32 : Int) := by
  intro q
  unfold shoupMul
  dsimp only
  have hadd_mul : ∀ x y u v : BitVec 32,
      ((x * y + u * v).toNat : Int) % (2 ^ 32 : Int) =
        ((x.toNat : Int) * (y.toNat : Int) + (u.toNat : Int) * (v.toNat : Int)) % (2 ^ 32 : Int) := by
    intro x y u v
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
    have hmod : ∀ a c : Nat, (((a % 2 ^ 32 + c % 2 ^ 32) % 2 ^ 32 : Nat) : Int) % (2 ^ 32 : Int) =
        ((a : Int) + (c : Int)) % (2 ^ 32 : Int) := by intro a c; omega
    rw [hmod, Int.natCast_mul, Int.natCast_mul]
  rw [hadd_mul, Int.add_emod, Int.mul_emod (b.toNat : Int), Int.mul_emod _ (negQ32.toNat : Int),
      bv32_toNat_mod_eq_toInt_mod b, bv32_toNat_mod_eq_toInt_mod z, shoup_q_mod32 b zbar, negQ32_toInt_mod]
  rw [← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod, Int.mul_neg, ← Int.sub_eq_add_neg]

/-- Range and congruence of `canonicalCenteredLane`: maps `(-Q, Q)` into `[0, Q)` preserving
    residue modulo `Q`. -/
theorem canonicalCenteredLane_spec (a : BitVec 32) (hlo : -(Q : Int) < a.toInt) (hhi : a.toInt < (Q : Int)) :
    0 ≤ (canonicalCenteredLane a).toInt ∧
    (canonicalCenteredLane a).toInt < (Q : Int) ∧
    (canonicalCenteredLane a).toInt % (Q : Int) = a.toInt % (Q : Int) := by
  unfold canonicalCenteredLane
  split
  · rename_i hneg
    have hposQ : posQ32.toInt = (Q : Int) := by decide
    have hadd : (a + posQ32).toInt = a.toInt + (Q : Int) := by
      rw [BitVec.toInt_add, hposQ]
      unfold Int.bmod Q at *
      dsimp only
      split <;> omega
    rw [hadd]
    refine ⟨by omega, by omega, ?_⟩
    exact Int.add_emod_right a.toInt (Q : Int)
  · rename_i hnn
    refine ⟨by omega, hhi, rfl⟩

/-- Single-lane canonical reduction `(-Q, 2Q) -> [0, Q)` matching `ml-dsa::ntt::avx512::canonical`. -/
def canonicalLane (a : BitVec 32) : BitVec 32 :=
  let nonneg := canonicalCenteredLane a
  if BitVec.ult (BitVec.ofNat 32 (Q - 1)) nonneg then nonneg - posQ32 else nonneg

/-- Exact algebraic equivalence between `canonicalLane` and LLVM's branchless lowering
    `minu(nonneg, nonneg + negQ32)` (`vpaddd -Q; vpminud`) — holds for ALL `2^32` values! -/
theorem canonicalLane_eq_minu (a : BitVec 32) :
    let nonneg := canonicalCenteredLane a
    BitVec.ofNat 32 (min nonneg.toNat (nonneg + negQ32).toNat) = canonicalLane a := by
  intro nonneg
  unfold canonicalLane
  change BitVec.ofNat 32 (min nonneg.toNat (nonneg + negQ32).toNat) =
    if BitVec.ult (BitVec.ofNat 32 (Q - 1)) nonneg then nonneg - posQ32 else nonneg
  apply BitVec.eq_of_toNat_eq
  have hQ : posQ32.toNat = Q := by decide
  have hnegQ : negQ32.toNat = 2 ^ 32 - Q := by decide
  have hQ1 : (BitVec.ofNat 32 (Q - 1)).toNat = 8380416 := by decide
  have hlt := nonneg.isLt
  have hadd : (nonneg + negQ32).toNat = (nonneg.toNat + (2 ^ 32 - Q)) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hnegQ]
  have hsub : (nonneg - posQ32).toNat = (2 ^ 32 - Q + nonneg.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hQ]
  simp only [BitVec.ult, hQ1, BitVec.toNat_ofNat]
  unfold Q at *
  by_cases h : 8380416 < nonneg.toNat
  · have hadd_eq : (nonneg + negQ32).toNat = nonneg.toNat - 8380417 := by omega
    have hsub_eq : (nonneg - posQ32).toNat = nonneg.toNat - 8380417 := by omega
    have hdec : decide (8380416 < nonneg.toNat) = true := decide_eq_true h
    simp only [hdec, ↓reduceIte, hadd_eq, hsub_eq]
    have hmin : min nonneg.toNat (nonneg.toNat - 8380417) = nonneg.toNat - 8380417 := by omega
    rw [hmin, Nat.mod_eq_of_lt (by omega)]
  · have hadd_eq : (nonneg + negQ32).toNat = nonneg.toNat + (2 ^ 32 - 8380417) := by omega
    have hdec : decide (8380416 < nonneg.toNat) = false := decide_eq_false h
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, hadd_eq]
    have hmin : min nonneg.toNat (nonneg.toNat + (2 ^ 32 - 8380417)) = nonneg.toNat := by omega
    rw [hmin, Nat.mod_eq_of_lt hlt]

/-- Range and congruence of `canonicalLane`: maps `(-Q, 2Q)` into `[0, Q)` preserving residue mod `Q`. -/
theorem canonicalLane_spec (a : BitVec 32) (hlo : -(Q : Int) < a.toInt) (hhi : a.toInt < 2 * (Q : Int)) :
    0 ≤ (canonicalLane a).toInt ∧
    (canonicalLane a).toInt < (Q : Int) ∧
    (canonicalLane a).toInt % (Q : Int) = a.toInt % (Q : Int) := by
  unfold canonicalLane canonicalCenteredLane
  have hposQ : posQ32.toInt = (Q : Int) := by decide
  have hposQ_nat : posQ32.toNat = Q := by decide
  have hQ1 : (BitVec.ofNat 32 (Q - 1)).toNat = Q - 1 := by decide
  by_cases hneg : a.toInt < 0
  · have hadd_int : (a + posQ32).toInt = a.toInt + (Q : Int) := by
      rw [BitVec.toInt_add, hposQ]; unfold Int.bmod Q at *; dsimp only; split <;> omega
    have hadd_nat : (a + posQ32).toNat < Q := by
      have h1 := BitVec.toInt_eq_toNat_cond (a + posQ32)
      have h2 := (a + posQ32).isLt
      rw [hadd_int] at h1; unfold Q at *; split at h1 <;> omega
    simp only [hneg, ↓reduceIte, BitVec.ult, hQ1, show ¬(Q - 1 < (a + posQ32).toNat) by unfold Q at *; omega,
      decide_false, Bool.false_eq_true]
    rw [hadd_int]
    refine ⟨by omega, by omega, Int.add_emod_right a.toInt (Q : Int)⟩
  · simp only [hneg, ↓reduceIte, BitVec.ult, hQ1]
    have ha_nat : (a.toNat : Int) = a.toInt := by
      have h1 := BitVec.toInt_eq_toNat_cond a
      have h2 := a.isLt
      unfold Q at *; split at h1 <;> omega
    by_cases hge : Q - 1 < a.toNat
    · simp only [hge, decide_true, ↓reduceIte]
      have hsub_int : (a - posQ32).toInt = a.toInt - (Q : Int) := by
        rw [BitVec.toInt_sub, hposQ]; unfold Int.bmod Q at *; dsimp only; split <;> omega
      rw [hsub_int]
      refine ⟨by omega, by omega, ?_⟩
      rw [show a.toInt - (Q : Int) = a.toInt + (Q : Int) * (-1) by omega]
      exact Int.add_mul_emod_self_left a.toInt (Q : Int) (-1)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by unfold Q at *; omega, trivial⟩

/-! ## 8x8 `u64` lane-slice transpose specification -/

/-- Mathematical specification of the AVX-512F 8×8 `u64` lane-slice transpose:
    output word `w` of lane `lane` equals lane `lane` of input row `w`. -/
def transpose8x8Spec (rows : Nat → Nat → BitVec 64) (lane w : Nat) : BitVec 64 :=
  rows w lane

/-! ## FIPS 204 ML-DSA twiddle factors (primitive 512th root `zeta = 1753 mod Q`) -/

/-- 8-bit bit-reversal matching FIPS 204 `BitRev8`. -/
def mlDsaBitRev8 (i : Nat) : Nat :=
  ((i % 2) * 128) + ((i / 2 % 2) * 64) + ((i / 4 % 2) * 32) + ((i / 8 % 2) * 16) +
  ((i / 16 % 2) * 8) + ((i / 32 % 2) * 4) + ((i / 64 % 2) * 2) + (i / 128 % 2)

/-- Modular exponentiation `base^exp mod Q`. -/
def mlDsaPowMod (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (mlDsaPowMod base e * base) % Q

/-- Centered representative modulo `Q` in `[-(Q-1)/2, (Q-1)/2]`. -/
def mlDsaCenterModQ (x : Nat) : Int :=
  let r : Int := (x % Q : Nat)
  if r > (Q - 1) / 2 then r - (Q : Int) else r

/-- Shoup quotient multiplier `round(z * 2^32 / Q)` for a centered twiddle `z`. -/
def mlDsaShoupBarInt (z : Int) : Int :=
  if z ≥ 0 then ((z * (2 ^ 32 : Int)) + (Q / 2 : Int)) / (Q : Int)
  else -((((-z) * (2 ^ 32 : Int)) + (Q / 2 : Int)) / (Q : Int))

/-- Standard centered ML-DSA twiddle `ZETAS_STD[i]` as a 32-bit two's-complement word. -/
def mlDsaZetaStdInt (i : Nat) : Int :=
  mlDsaCenterModQ (mlDsaPowMod 1753 (mlDsaBitRev8 i))

def mlDsaZetaStd (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaZetaStdInt i)

/-- Shoup quotient multiplier `ZETAS_BAR[i]` as a 32-bit two's-complement word. -/
def mlDsaZetaBar (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt (mlDsaZetaStdInt i))

/-- Negated standard centered ML-DSA twiddle `-ZETAS_STD[i]` for inverse NTT. -/
def mlDsaNegZetaStd (i : Nat) : BitVec 32 := BitVec.ofInt 32 (-(mlDsaZetaStdInt i))

/-- Negated Shoup quotient multiplier `-ZETAS_BAR[i]` for inverse NTT. -/
def mlDsaNegZetaBar (i : Nat) : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt (-(mlDsaZetaStdInt i)))

/-- Inverse NTT final scaling constant `256^{-1} mod Q = 8347681`. -/
def mlDsaInv256 : Nat := 8347681

/-- Folded last-layer inverse NTT twiddle `(-zeta_1 * 256^{-1}) mod Q` (centered = `46690`). -/
def mlDsaScalingLastInt : Int :=
  mlDsaCenterModQ (((Q - mlDsaPowMod 1753 (mlDsaBitRev8 1)) * mlDsaInv256) % Q)

def mlDsaScalingLast : BitVec 32 := BitVec.ofInt 32 mlDsaScalingLastInt
def mlDsaScalingLastBar : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingLastInt)

/-- Folded inverse NTT scale factor `256^{-1} mod Q` (centered = `-32736`). -/
def mlDsaScalingScaleInt : Int := mlDsaCenterModQ mlDsaInv256
def mlDsaScalingScale : BitVec 32 := BitVec.ofInt 32 mlDsaScalingScaleInt
def mlDsaScalingScaleBar : BitVec 32 := BitVec.ofInt 32 (mlDsaShoupBarInt mlDsaScalingScaleInt)

/-! ## Full 8-layer 256-coefficient scalar NTT and inverse NTT specifications -/

/-- One scalar forward Cooley-Tukey Shoup NTT layer of half-stride `len`. -/
def scalarFwdLayer (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then
    f i + shoupMul (f (i + len)) (z blk) (zb blk)
  else
    f (i - len) - shoupMul (f i) (z blk) (zb blk)

/-- One scalar inverse Gentleman-Sande Shoup NTT layer of half-stride `len`. -/
def scalarInvLayer (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then
    f i + f (i + len)
  else
    shoupMul (f (i - len) - f i) (z blk) (zb blk)

/-- Eight Cooley-Tukey layers before Barrett and canonical reduction. -/
def scalarFwdNtt256Unreduced (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let l0 := scalarFwdLayer 128 (fun b => mlDsaZetaStd (1 + b))   (fun b => mlDsaZetaBar (1 + b))   f
  let l1 := scalarFwdLayer 64  (fun b => mlDsaZetaStd (2 + b))   (fun b => mlDsaZetaBar (2 + b))   l0
  let l2 := scalarFwdLayer 32  (fun b => mlDsaZetaStd (4 + b))   (fun b => mlDsaZetaBar (4 + b))   l1
  let l3 := scalarFwdLayer 16  (fun b => mlDsaZetaStd (8 + b))   (fun b => mlDsaZetaBar (8 + b))   l2
  let l4 := scalarFwdLayer 8   (fun b => mlDsaZetaStd (16 + b))  (fun b => mlDsaZetaBar (16 + b))  l3
  let l5 := scalarFwdLayer 4   (fun b => mlDsaZetaStd (32 + b))  (fun b => mlDsaZetaBar (32 + b))  l4
  let l6 := scalarFwdLayer 2   (fun b => mlDsaZetaStd (64 + b))  (fun b => mlDsaZetaBar (64 + b))  l5
  let l7 := scalarFwdLayer 1   (fun b => mlDsaZetaStd (128 + b)) (fun b => mlDsaZetaBar (128 + b)) l6
  l7 i

/-- Full 8-layer 256-coefficient forward ML-DSA NTT (FIPS 204 Algorithm 41) with Shoup butterflies
    and final Barrett + canonical reduction to `[0, Q)`. -/
def scalarFwdNtt256 (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  canonicalLane (reduceLane (scalarFwdNtt256Unreduced f i))

/-- Full 8-layer 256-coefficient inverse ML-DSA NTT (FIPS 204 Algorithm 42) with Gentleman-Sande
    Shoup butterflies, folded `256^{-1}` final scaling on layer 0, and canonical reduction. -/
def scalarInvNtt256 (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let l7 := scalarInvLayer 1   (fun b => mlDsaNegZetaStd (255 - b)) (fun b => mlDsaNegZetaBar (255 - b)) f
  let l6 := scalarInvLayer 2   (fun b => mlDsaNegZetaStd (127 - b)) (fun b => mlDsaNegZetaBar (127 - b)) l7
  let l5 := scalarInvLayer 4   (fun b => mlDsaNegZetaStd (63 - b))  (fun b => mlDsaNegZetaBar (63 - b))  l6
  let l4 := scalarInvLayer 8   (fun b => mlDsaNegZetaStd (31 - b))  (fun b => mlDsaNegZetaBar (31 - b))  l5
  let l3 := scalarInvLayer 16  (fun b => mlDsaNegZetaStd (15 - b))  (fun b => mlDsaNegZetaBar (15 - b))  l4
  let l2 := scalarInvLayer 32  (fun b => mlDsaNegZetaStd (7 - b))   (fun b => mlDsaNegZetaBar (7 - b))   l3
  let l1 := scalarInvLayer 64  (fun b => mlDsaNegZetaStd (3 - b))   (fun b => mlDsaNegZetaBar (3 - b))   l2
  let l0 := scalarInvLayer 128 (fun _ => mlDsaScalingLast)          (fun _ => mlDsaScalingLastBar)       l1
  if i < 128 then
    canonicalLane (shoupMul (l0 i) mlDsaScalingScale mlDsaScalingScaleBar)
  else
    canonicalLane (l0 i)

end MldsaAvx512X86
