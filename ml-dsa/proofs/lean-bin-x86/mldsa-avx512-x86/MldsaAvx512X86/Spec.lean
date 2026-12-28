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

end MldsaAvx512X86
