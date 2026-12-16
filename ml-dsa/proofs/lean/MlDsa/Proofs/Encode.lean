import Spec.Encoding
import MlDsa.Proofs.Algebra

/-!
# Functional Refinement Proofs for `ml-dsa/src/encode.rs`

Zero-`sorry` proofs for:
- Direct 64-bit `unpack_z` fast path (`encode.rs` lines 78–106) for `bits = 18` (`γ₁ = 2^17`)
  and `bits = 20` (`γ₁ = 2^19`)
- Branchless modular subtraction `diff = b - val; diff + (Q & -(diff >> 31))`
- Bit-pack / bit-unpack and simple-bit-pack round-trip & canonical decoding bounds
-/

namespace MlDsa.Proofs.Encode

open MLDSA MLDSA.Concrete MlDsaSpec

/-! ## 1. Branchless `b - val mod Q` in `encode.rs` lines 101–102 -/

/-- Rust `encode.rs` lines 101–102:
    `let diff = b.wrapping_sub(val); diff.wrapping_add(Q & (diff >> 31).wrapping_neg())`. -/
def subModQRust (b val : Nat) : Nat :=
  let diff : UInt32 := UInt32.ofNat b - UInt32.ofNat val
  let mask : UInt32 := (0 : UInt32) - (diff >>> 31)
  (diff + (UInt32.ofNat Q &&& mask)).toNat

/-- For `b = γ₁` and `val < 2 * γ₁ < Q`, `subModQRust b val` is canonical in `[0, Q)` and
    equals `(b - val : Coeff)`. -/
theorem subModQRust_eq (b val : Nat) (hb : b < Q) (hval : val ≤ 2 * b) (h2b : 2 * b < Q) :
    subModQRust b val < Q ∧ (subModQRust b val : Coeff) = ((b : ℤ) - (val : ℤ) : Coeff) := by
  unfold subModQRust
  dsimp only
  have hb_u32 : (UInt32.ofNat b).toNat = b := UInt32.toNat_ofNat_of_lt (lt_trans hb (by decide))
  have hval_u32 : (UInt32.ofNat val).toNat = val :=
    UInt32.toNat_ofNat_of_lt (lt_trans (Nat.lt_of_le_of_lt hval h2b) (by decide))
  have hq_u32 : (UInt32.ofNat Q).toNat = Q := UInt32.toNat_ofNat_of_lt (by decide)
  by_cases hle : val ≤ b
  · have hdiff : (UInt32.ofNat b - UInt32.ofNat val).toNat = b - val := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hb_u32, hval_u32]; exact hle)),
          hb_u32, hval_u32]
    have hshr : ((UInt32.ofNat b - UInt32.ofNat val) >>> 31) = 0 := by
      apply UInt32.ext
      rw [UInt32.toNat_shiftRight, hdiff]
      simp only [UInt32.toNat_ofNat_of_lt (by decide : 31 < 2 ^ 32), UInt32.toNat_zero,
                 Nat.reduceMod]
      have hq : Q = 8380417 := rfl
      omega
    have hmask : ((0 : UInt32) - ((UInt32.ofNat b - UInt32.ofNat val) >>> 31)) = 0 := by
      rw [hshr]; decide
    have hand : (UInt32.ofNat Q &&& ((0 : UInt32) - ((UInt32.ofNat b - UInt32.ofNat val) >>> 31))) = 0 := by
      rw [hmask]; decide
    rw [hand, UInt32.add_zero, hdiff]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  · have hgt : b < val := Nat.lt_of_not_le hle
    have hdiff : (UInt32.ofNat b - UInt32.ofNat val).toNat = 2 ^ 32 + b - val := by
      rw [UInt32.toNat_sub, hb_u32, hval_u32]
      have hq : Q = 8380417 := rfl
      change (2 ^ 32 - val + b) % 2 ^ 32 = 2 ^ 32 + b - val
      omega
    have hshr : ((UInt32.ofNat b - UInt32.ofNat val) >>> 31) = 1 := by
      apply UInt32.ext
      rw [UInt32.toNat_shiftRight, hdiff]
      simp only [UInt32.toNat_ofNat_of_lt (by decide : 31 < 2 ^ 32), UInt32.toNat_one,
                 Nat.reduceMod, Nat.reducePow]
      have hq : Q = 8380417 := rfl
      omega
    have hmask : ((0 : UInt32) - ((UInt32.ofNat b - UInt32.ofNat val) >>> 31)) = UInt32.ofNat (2 ^ 32 - 1) := by
      rw [hshr]; decide
    have hand : (UInt32.ofNat Q &&& ((0 : UInt32) - ((UInt32.ofNat b - UInt32.ofNat val) >>> 31))) = UInt32.ofNat Q := by
      rw [hmask]; decide
    rw [hand]
    have hsum : ((UInt32.ofNat b - UInt32.ofNat val) + UInt32.ofNat Q).toNat = Q + b - val := by
      rw [UInt32.toNat_add, hdiff, hq_u32]
      have hq : Q = 8380417 := rfl
      omega
    rw [hsum]
    refine ⟨by omega, ?_⟩
    have hle_q : val ≤ Q + b := by omega
    rw [Nat.cast_sub hle_q, Nat.cast_add, ZMod.natCast_self, zero_add]
    push_cast
    rfl

/-! ## 2. Direct 64-Bit `unpack_z` Fast Path (`encode.rs` lines 78–106) -/

/-- Read a little-endian `n`-byte unsigned integer from `bytes` starting at `off`. -/
def readLeBytes (bytes : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (getByteD bytes off).toNat + 256 * readLeBytes bytes (off + 1) n

/-- Direct 4-coefficient block decoder from `encode.rs` lines 86–104 for `bits ∈ {18, 20}`
    (reading `chunkBytes = bits / 2 ∈ {9, 10}` bytes per 4 coefficients). -/
def unpackZBlockRust (bits : Nat) (b : Nat) (bytes : ByteArray) (blk : Nat) (lane : Fin 4) : Nat :=
  let chunkBytes := bits / 2
  let off := blk * chunkBytes
  let raw := readLeBytes bytes off chunkBytes
  let val := (raw / 2 ^ (lane.val * bits)) % (2 ^ bits)
  subModQRust b val

/-- Direct `unpack_z` polynomial decoder for ML-DSA-44 (`bits = 18, γ₁ = 2^17`) and
    ML-DSA-65/87 (`bits = 20, γ₁ = 2^19`). -/
def unpackZPolyRust (p : Params) (bytes : ByteArray) : Rq :=
  let bits := rangeWidth (-(p.gamma1 : ℤ) + 1) (p.gamma1 : ℤ)
  Vector.ofFn fun i : Fin N =>
    (unpackZBlockRust bits p.gamma1 bytes (i.val / 4) ⟨i.val % 4, by omega⟩ : Coeff)

/-- Every coefficient produced by `unpackZPolyRust` has centered representative in
    `[-γ₁ + 1, γ₁]` for all approved parameter sets. -/
theorem unpackZPolyRust_coeff_mem (p : Params) (hp : p.isApproved) (bytes : ByteArray) (i : Fin N) :
    -(p.gamma1 : ℤ) < LatticeCrypto.centeredRepr ((unpackZPolyRust p bytes).get i) ∧
    LatticeCrypto.centeredRepr ((unpackZPolyRust p bytes).get i) ≤ p.gamma1 := by
  unfold unpackZPolyRust unpackZBlockRust
  simp only [Vector.get_ofFn]
  obtain ⟨hw, h2g⟩ := approved_gamma1_width p hp
  set bits := rangeWidth (-(p.gamma1 : ℤ) + 1) (p.gamma1 : ℤ)
  set raw := readLeBytes bytes (i.val / 4 * (bits / 2)) (bits / 2)
  set val := (raw / 2 ^ (i.val % 4 * bits)) % 2 ^ bits
  have hval_lt : val < 2 * p.gamma1 := by
    rw [← hw]
    exact Nat.mod_lt _ (by positivity)
  have h2g' : 2 * p.gamma1 < Q := h2g
  have hsub := subModQRust_eq p.gamma1 val (by omega) (by omega) h2g'
  rw [hsub.2, ← Int.cast_sub]
  have hbound : ((p.gamma1 : ℤ) - (val : ℤ)).natAbs ≤ p.gamma1 := by omega
  rw [LatticeCrypto.centeredRepr_intCast_eq_of_natAbs_le _ hbound (by omega)]
  omega

/-- Every polynomial unpacked by `unpackZPolyRust` has infinity norm `≤ γ₁`. -/
theorem unpackZPolyRust_norm_le (p : Params) (hp : p.isApproved) (bytes : ByteArray) :
    polyNorm (unpackZPolyRust p bytes) ≤ p.gamma1 := by
  rw [MLDSA.polyNorm_eq_cInfNorm, LatticeCrypto.cInfNorm_le_iff]
  intro i
  have h := unpackZPolyRust_coeff_mem p hp bytes i
  omega

/-! ## 3. `SimpleBitPack` & `w1Encode` Canonical Round-Trip -/

/-- `SimpleBitUnpack ∘ SimpleBitPack = id` on canonical `t₁` (`10` bits) and `w₁` (`4` or `6` bits). -/
theorem simpleBitPack_t1_roundtrip (r : Rq) :
    simpleBitUnpackPoly (simpleBitPackPoly (power2RoundHigh r) (2 ^ 10 - 1)) (2 ^ 10 - 1) =
      power2RoundHigh r := by
  apply fips_simpleBitPack_roundtrip
  intro i
  simp only [power2RoundHigh, Vector.get_ofFn]
  have hlt := power2RoundCoeff_high_lt (r.get i)
  rw [ZMod.val_natCast_of_lt (lt_trans hlt (by decide))]
  have hw : 2 ^ simpleWidth (2 ^ 10 - 1) = 1024 := by decide
  rw [hw]
  exact hlt

theorem simpleBitPack_w1_roundtrip (p : Params) (hp : p.isApproved) (r : Rq) :
    let b := (Q - 1) / (2 * p.gamma2) - 1
    simpleBitUnpackPoly (simpleBitPackPoly (highBits p r) b) b = highBits p r := by
  apply fips_simpleBitPack_roundtrip
  intro i
  exact highBits_coeff_val_lt_width p hp r i

end MlDsa.Proofs.Encode
