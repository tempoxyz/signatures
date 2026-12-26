module
public import CoreArchBridge.Helpers
public import Slhdsa.FunsExternal

@[expose] public section

/-! # Machine-Checked Equivalence: `lean-hw/Arm.lean` & `Slhdsa/FunsExternal` ↔ `CoreArch`

Pure kernel-checked proofs (standard Lean axioms only)
verifying that EVERY ARMv8 SHA-256, ARMv8.2 SHA-512, NEON register, and NEON
load/store wrapper in `Arm.lean` and `Slhdsa/FunsExternal.lean` agrees bit-for-bit
with the hardware-cosimulated `Aeneas.Std.CoreArch.Raw.AArch64` & `Raw.Memory`.
-/

namespace CoreArchBridge.ArmSha

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.AArch64
open Aeneas.Std.CoreArch.Raw.Memory

/-! ## Pure Bitwise & Lane Helpers -/

private theorem getLane_extractLsb'_mul {n m w : Nat} (v : BitVec n) (k i : Nat)
    (h : (i + 1) * w ≤ m) :
    getLane (v.extractLsb' (k * w) m) w i = getLane v w (k + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hmul : (i + 1) * w = i * w + w := by rw [Nat.add_mul, Nat.one_mul]
  have hlt : i * w + j < m := by omega
  have heq : k * w + (i * w + j) = (k + i) * w + j := by
    rw [Nat.add_mul]; omega
  simp [getLane, hj, hlt, heq]

private theorem choose64_eq (x y z : BitVec 64) :
    (x &&& y) ^^^ (~~~x &&& z) = ((y ^^^ z) &&& x) ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem maj64_eq (x y z : BitVec 64) :
    (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) = (y &&& z) ||| ((y ||| z) &&& x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem maj64_eq' (x y z : BitVec 64) :
    (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) = (x &&& y) ||| ((x ||| y) &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-! ## 1. All 17 `Arm.lean` Register Primitives ↔ `CoreArch.Raw.AArch64` -/

theorem arm_add_eq (a b : Arm.V) :
    armVToBV (Arm.ADD a b) = vaddq_u32 (armVToBV a) (armVToBV b) := by
  simp [armVToBV, Arm.ADD, vaddq_u32]

theorem arm_orr_eq (a b : Arm.V) :
    armVToBV (Arm.ORR a b) = vorrq_u32 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.ORR, vorrq_u32, getLane_or]

theorem arm_and_eq (a b : Arm.V) :
    armVToBV (Arm.AND a b) = vandq_u32 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.AND, vandq_u32, getLane_and]

theorem arm_ushr_eq (a : Arm.V) (n : Nat) :
    armVToBV (Arm.USHR a n) = vshrq_n_u32 n (armVToBV a) := by
  simp [armVToBV, Arm.USHR, vshrq_n_u32]

theorem arm_shl_eq (a : Arm.V) (n : Nat) :
    armVToBV (Arm.SHL a n) = vshlq_n_u32 n (armVToBV a) := by
  simp [armVToBV, Arm.SHL, vshlq_n_u32]

theorem arm_ext2_eq (a b : Arm.V) :
    armVToBV (Arm.EXT2 a b) = vextq_u32 2 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_0]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 0 (by decide),
        getLane_append_lo _ _ 2 (by decide), getLane_ofU32x4_2]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_1]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 1 (by decide),
        getLane_append_lo _ _ 3 (by decide), getLane_ofU32x4_3]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_2]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 2 (by decide),
        getLane_append_hi _ _ 4 4 (by decide) (by decide), getLane_ofU32x4_0]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_3]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 3 (by decide),
        getLane_append_hi _ _ 5 4 (by decide) (by decide), getLane_ofU32x4_1]

theorem arm_ext3_eq (a b : Arm.V) :
    armVToBV (Arm.EXT3 a b) = vextq_u32 3 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_0]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 0 (by decide),
        getLane_append_lo _ _ 3 (by decide), getLane_ofU32x4_3]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_1]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 1 (by decide),
        getLane_append_hi _ _ 4 4 (by decide) (by decide), getLane_ofU32x4_0]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_2]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 2 (by decide),
        getLane_append_hi _ _ 5 4 (by decide) (by decide), getLane_ofU32x4_1]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_3]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 3 (by decide),
        getLane_append_hi _ _ 6 4 (by decide) (by decide), getLane_ofU32x4_2]

theorem arm_sha256su0_eq (d n : Arm.V) :
    armVToBV (Arm.SHA256SU0 d n) = vsha256su0q_u32 (armVToBV d) (armVToBV n) := by
  simp only [armVToBV, Arm.SHA256SU0, Arm.ROR, Arm.LSR,
             vsha256su0q_u32, AArch64.sha256SmallSigma0, rotr32,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  congr 1 <;> ac_rfl

theorem arm_sha256su1_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256SU1 d n m) =
      vsha256su1q_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  simp only [armVToBV, Arm.SHA256SU1, Arm.ROR, Arm.LSR,
             vsha256su1q_u32, AArch64.sha256SmallSigma1, rotr32,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  have h0 : (m.e2.rotateRight 17 ^^^ m.e2.rotateRight 19 ^^^ m.e2 >>> 10) + d.e0 + n.e1 =
      d.e0 + n.e1 + (m.e2.rotateRight 17 ^^^ m.e2.rotateRight 19 ^^^ m.e2 >>> 10) := by ac_rfl
  have h1 : (m.e3.rotateRight 17 ^^^ m.e3.rotateRight 19 ^^^ m.e3 >>> 10) + d.e1 + n.e2 =
      d.e1 + n.e2 + (m.e3.rotateRight 17 ^^^ m.e3.rotateRight 19 ^^^ m.e3 >>> 10) := by ac_rfl
  rw [h0, h1]
  congr 1 <;> ac_rfl

private theorem arm_sha256_step_eq (X Y : Arm.V) (w : BitVec 32) :
    (armVToBV (Arm.SHA256hashStep X Y w).1, armVToBV (Arm.SHA256hashStep X Y w).2) =
      sha256Step1 (armVToBV X, armVToBV Y) w := by
  simp only [Arm.SHA256hashStep, Arm.SHAchoose, Arm.SHAmajority,
             Arm.SHAhashSIGMA0, Arm.SHAhashSIGMA1, Arm.ROR,
             sha256Step1, shaChoose32, shaMajority32,
             sha256BigSigma0, sha256BigSigma1, rotr32, armVToBV,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  refine Prod.ext ?_ ?_ <;> (congr 1; ac_rfl)

private theorem arm_sha256_four_eq (X Y W : Arm.V) :
    let (X1, Y1) := Arm.SHA256hashStep X Y W.e0
    let (X2, Y2) := Arm.SHA256hashStep X1 Y1 W.e1
    let (X3, Y3) := Arm.SHA256hashStep X2 Y2 W.e2
    let (X4, Y4) := Arm.SHA256hashStep X3 Y3 W.e3
    (armVToBV X4, armVToBV Y4) = sha256Step4 (armVToBV X) (armVToBV Y) (armVToBV W) := by
  simp only [sha256Step4]
  have hw0 : getLane (armVToBV W) 32 0 = W.e0 := getLane_ofU32x4_0 ..
  have hw1 : getLane (armVToBV W) 32 1 = W.e1 := getLane_ofU32x4_1 ..
  have hw2 : getLane (armVToBV W) 32 2 = W.e2 := getLane_ofU32x4_2 ..
  have hw3 : getLane (armVToBV W) 32 3 = W.e3 := getLane_ofU32x4_3 ..
  rw [hw0, hw1, hw2, hw3, ← arm_sha256_step_eq X Y W.e0,
      ← arm_sha256_step_eq _ _ W.e1, ← arm_sha256_step_eq _ _ W.e2, ← arm_sha256_step_eq _ _ W.e3]

theorem arm_sha256h_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256H d n m) =
      vsha256hq_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  exact congrArg Prod.fst (arm_sha256_four_eq d n m)

theorem arm_sha256h2_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256H2 d n m) =
      vsha256h2q_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  exact congrArg Prod.snd (arm_sha256_four_eq n d m)

theorem arm_add2_eq (a b : Arm.V2) :
    armV2ToBV (Arm.ADD2 a b) = vaddq_u64 (armV2ToBV a) (armV2ToBV b) := by
  simp [armV2ToBV, Arm.ADD2, vaddq_u64]

theorem arm_ext1_eq (a b : Arm.V2) :
    armV2ToBV (Arm.EXT1 a b) = vextq_u64 1 (armV2ToBV a) (armV2ToBV b) := by
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simp only [armV2ToBV, Arm.EXT1, vextq_u64, getLane_ofU64x2_0]
    rw [getLane_extractLsb'_mul (w := 64) _ 1 0 (by decide),
        getLane_append_lo _ _ 1 (by decide), getLane_ofU64x2_1]
  · simp only [armV2ToBV, Arm.EXT1, vextq_u64, getLane_ofU64x2_1]
    rw [getLane_extractLsb'_mul (w := 64) _ 1 1 (by decide),
        getLane_append_hi _ _ 2 2 (by decide) (by decide), getLane_ofU64x2_0]

theorem arm_sha512h_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512H d n m) =
      vsha512hq_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512H, Arm.ROR64, vsha512hq_u64,
             sha512BigSigma1, shaChoose64, rotr64,
             getLane_ofU64x2_0, getLane_ofU64x2_1]
  simp only [choose64_eq]

theorem arm_sha512h2_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512H2 d n m) =
      vsha512h2q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512H2, Arm.ROR64, vsha512h2q_u64,
             sha512BigSigma0, shaMajority64, rotr64,
             getLane_ofU64x2_0, getLane_ofU64x2_1]
  have hmod28 : 28 % 64 = 28 := rfl
  have hmod34 : 34 % 64 = 34 := rfl
  have hmod39 : 39 % 64 = 39 := rfl
  simp only [hmod28, hmod34, hmod39]
  have hm1 : (m.e1 &&& m.e0 ||| (m.e1 ||| m.e0) &&& n.e0) =
      (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) := by
    rw [BitVec.and_comm m.e1 m.e0, BitVec.or_comm m.e1 m.e0]
  rw [maj64_eq n.e0 m.e1 m.e0, hm1]
  have h1 : (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) +
        (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) + d.e1 =
      d.e1 + (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) +
        (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) := by ac_rfl
  rw [h1]
  generalize d.e1 + (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) +
      (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) = s
  have hm3 : (s &&& m.e0 ^^^ s &&& m.e1 ^^^ m.e1 &&& m.e0) =
      (s &&& m.e0 ||| (s ||| m.e0) &&& m.e1) := by
    rw [BitVec.and_comm m.e1 m.e0, maj64_eq' s m.e0 m.e1]
  rw [hm3]
  congr 1; ac_rfl

theorem arm_sha512su0_eq (d n : Arm.V2) :
    armV2ToBV (Arm.SHA512SU0 d n) =
      vsha512su0q_u64 (armV2ToBV d) (armV2ToBV n) := by
  simp [armV2ToBV, Arm.SHA512SU0, Arm.ROR64, Arm.LSR64, vsha512su0q_u64,
        sha512SmallSigma0, rotr64]

theorem arm_sha512su1_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512SU1 d n m) =
      vsha512su1q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512SU1, Arm.ROR64, Arm.LSR64, vsha512su1q_u64,
             sha512SmallSigma1, rotr64, getLane_ofU64x2_0, getLane_ofU64x2_1]
  congr 1 <;> ac_rfl

/-! ## 2. `Slhdsa/FunsExternal` ARM NEON Memory Wrappers ↔ `CoreArch.Raw.Memory` -/

private theorem getLane8_ofU64x2 (w0 w1 : BitVec 64) (i : Nat) (hi : i < 16) :
    getLane (ofU64x2 w0 w1) 8 i =
      if i < 8 then getLane w0 8 i else getLane w1 8 (i - 8) := by
  unfold ofU64x2
  by_cases h8 : i < 8
  · rw [getLane_append_lo _ _ i (by omega)]; simp [h8]
  · rw [getLane_append_hi _ _ i 8 (by decide) (by omega)]; simp [h8]

private theorem getLane8_ofU32x4 (w0 w1 w2 w3 : BitVec 32) (i : Nat) (hi : i < 16) :
    getLane (ofU32x4 w0 w1 w2 w3) 8 i =
      if i < 4 then getLane w0 8 i
      else if i < 8 then getLane w1 8 (i - 4)
      else if i < 12 then getLane w2 8 (i - 8)
      else getLane w3 8 (i - 12) := by
  unfold ofU32x4
  by_cases h4 : i < 4
  · rw [getLane_append_lo _ _ i (by omega)]; simp [h4]
  · rw [getLane_append_hi _ _ i 4 (by decide) (by omega)]
    by_cases h8 : i < 8
    · rw [getLane_append_lo _ _ (i - 4) (by omega)]; simp [h4, h8]
    · rw [getLane_append_hi _ _ (i - 4) 4 (by decide) (by omega)]
      by_cases h12 : i < 12
      · rw [getLane_append_lo _ _ (i - 4 - 4) (by omega)]; simp only [h4, h8, h12, ↓reduceIte]; congr 1
      · rw [getLane_append_hi _ _ (i - 4 - 4) 4 (by decide) (by omega)]; simp only [h4, h8, h12, ↓reduceIte]; congr 1

private theorem getLane8_bytes4 (b3 b2 b1 b0 : BitVec 8) (i : Nat) (hi : i < 4) :
    getLane (b3 ++ b2 ++ b1 ++ b0) 8 i = [b0, b1, b2, b3][i]! := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

private theorem getLane8_bytes8 (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) (i : Nat) (hi : i < 8) :
    getLane (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) 8 i = [b0, b1, b2, b3, b4, b5, b6, b7][i]! := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 6 1 (by decide) (by decide), getLane_append_hi _ _ 5 1 (by decide) (by decide),
        getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 7 1 (by decide) (by decide), getLane_append_hi _ _ 6 1 (by decide) (by decide),
        getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

private theorem getLane8_readLe64 (buf : List (BitVec 8)) (off i : Nat) (hi : i < 8) :
    getLane (readLe64 buf off) 8 i = buf[off + i]! := by
  rw [readLe64, getLane8_bytes8 _ _ _ _ _ _ _ _ i hi]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getLane8_readLe128 (buf : List (BitVec 8)) (off i : Nat) (hi : i < 16) :
    getLane (readLe128 buf off) 8 i = buf[off + i]! := by
  rw [readLe128, getLane8_ofU64x2 _ _ i hi]
  split
  · next hlt => exact getLane8_readLe64 buf off i hlt
  · next hge =>
    rw [getLane8_readLe64 buf (off + 8) (i - 8) (by omega)]
    congr 1; omega

/-- `sha256.hw.arm.load_be` matches `vrev32q_u8 (vld1q_u8 buf off)` bit-for-bit. -/
theorem arm_sha256_load_be_eq (b : Slice U8) (at' : Usize)
    (hfeat : Arm.haveSha2 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ v, slhdsa.sha256.hw.arm.load_be b at' = .ok v ∧
      vld1q_u8 (u8Bytes b.val) at'.val = some (vrev32q_u8 (armVToBV v)) := by
  have hblen : b.length = b.val.length := rfl
  let g (i : Nat) : BitVec 8 := (b.val[at'.val + i]!).bv
  refine ⟨⟨Arm.beWord (g 0) (g 1) (g 2) (g 3), Arm.beWord (g 4) (g 5) (g 6) (g 7),
           Arm.beWord (g 8) (g 9) (g 10) (g 11), Arm.beWord (g 12) (g 13) (g 14) (g 15)⟩,
          by simp [slhdsa.sha256.hw.arm.load_be, hfeat, h1, h2, g], ?_⟩
  have hlen : at'.val + 16 ≤ (u8Bytes b.val).length := by simp [u8Bytes]; omega
  simp only [vld1q_u8, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi, u8Bytes_getElem!]
  unfold vrev32q_u8
  rw [getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.beWord, getLane8_ofU32x4, getLane8_bytes4, g]

/-- `sha512.hw.arm.load_be` matches `vrev64q_u8 (vld1q_u8 buf off)` bit-for-bit. -/
theorem arm_sha512_load_be_eq (b : Slice U8) (at' : Usize)
    (hfeat : Arm.haveSha512 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ v, slhdsa.sha512.hw.arm.load_be b at' = .ok v ∧
      vld1q_u8 (u8Bytes b.val) at'.val = some (vrev64q_u8 (armV2ToBV v)) := by
  have hblen : b.length = b.val.length := rfl
  let g (i : Nat) : BitVec 8 := (b.val[at'.val + i]!).bv
  refine ⟨⟨Arm.beWord64 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7),
           Arm.beWord64 (g 8) (g 9) (g 10) (g 11) (g 12) (g 13) (g 14) (g 15)⟩,
          by simp [slhdsa.sha512.hw.arm.load_be, hfeat, h1, h2, g], ?_⟩
  have hlen : at'.val + 16 ≤ (u8Bytes b.val).length := by simp [u8Bytes]; omega
  simp only [vld1q_u8, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi, u8Bytes_getElem!]
  unfold vrev64q_u8
  rw [getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [armV2ToBV, Arm.beWord64, getLane8_ofU64x2, getLane8_bytes8, g]

/-- `sha256.hw.arm.store_be` writes the exact byte buffer produced by `vst1q_u8 buf off (vrev32q_u8 v)`. -/
theorem arm_sha256_store_be_eq (b : Slice U8) (at' : Usize) (v : Arm.V)
    (hfeat : Arm.haveSha2 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ out, slhdsa.sha256.hw.arm.store_be b at' v = .ok out ∧
      vst1q_u8 (u8Bytes b.val) at'.val (vrev32q_u8 (armVToBV v)) = some (u8Bytes out.val) := by
  have hblen : b.length = b.val.length := rfl
  refine ⟨b.setSlice! at'.val (slhdsa.sha256.hw.arm.be_bytes v),
          by simp [slhdsa.sha256.hw.arm.store_be, hfeat, h1, h2], ?_⟩
  have hbe : toLeBytes (k := 16) (vrev32q_u8 (armVToBV v)) =
      u8Bytes (slhdsa.sha256.hw.arm.be_bytes v) := by
    apply List.ext_getElem
    · simp [toLeBytes, u8Bytes, slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
    · intro i hi1 hi2
      have hi : i < 16 := by simpa [toLeBytes] using hi1
      simp only [toLeBytes, List.getElem_ofFn, u8Bytes, slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
      change getLane (vrev32q_u8 (armVToBV v)) 8 i = _
      unfold vrev32q_u8
      rw [getLane_packLanes _ i hi (by omega)]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armVToBV, getLane8_ofU32x4 _ _ _ _ _ (by decide)]
        rfl
  have hlen : at'.val + (toLeBytes (k := 16) (vrev32q_u8 (armVToBV v))).length ≤ (u8Bytes b.val).length := by
    simp [toLeBytes, u8Bytes]; omega
  have hmin : min 16 (b.val.length - at'.val) = 16 := by omega
  have hblen16 : (slhdsa.sha256.hw.arm.be_bytes v).length = 16 := by
    simp [slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
  rw [vst1q_u8, hbe, writeLeBytes]
  have hlen' : at'.val + (u8Bytes (slhdsa.sha256.hw.arm.be_bytes v)).length ≤ (u8Bytes b.val).length := by
    simp [u8Bytes, hblen16]; omega
  simp only [hlen', ↓reduceIte, Option.some.injEq]
  have hval : (b.setSlice! at'.val (slhdsa.sha256.hw.arm.be_bytes v)).val =
      b.val.take at'.val ++ slhdsa.sha256.hw.arm.be_bytes v ++ b.val.drop (at'.val + 16) := by
    rw [Slice.setSlice!_val, List.setSlice!, hblen16, hmin,
        List.take_of_length_le (l := slhdsa.sha256.hw.arm.be_bytes v) (by simp [hblen16])]
  rw [hval]
  simp [u8Bytes, hblen16]

/-! ## Additional `Slhdsa/FunsExternal` Word & Register Wrappers ↔ `CoreArch` -/

/-- `sha256.hw.arm.zero` matches `vdupq_n_u32 0#32`. -/
theorem arm_sha256_zero_eq (hfeat : Arm.haveSha2 = true) :
    ∃ v, slhdsa.sha256.hw.arm.zero = .ok v ∧
      armVToBV v = vdupq_n_u32 0#32 := by
  refine ⟨⟨0, 0, 0, 0⟩, by simp [slhdsa.sha256.hw.arm.zero, hfeat], rfl⟩

/-- `sha256.hw.arm.pair` matches two `vsetq_lane_u32` calls on `vdupq_n_u32 0#32`. -/
theorem arm_sha256_pair_eq (a b : U32) (hfeat : Arm.haveSha2 = true) :
    ∃ v, slhdsa.sha256.hw.arm.pair a b = .ok v ∧
      armVToBV v = vsetq_lane_u32 1 b.bv (vsetq_lane_u32 0 a.bv (vdupq_n_u32 0#32)) := by
  refine ⟨⟨a.bv, b.bv, 0, 0⟩, by simp [slhdsa.sha256.hw.arm.pair, hfeat], ?_⟩
  have hzero : ∀ x : BitVec 32, x.zeroExtend 128 = x.setWidth 128 := fun _ => rfl
  have hz : vdupq_n_u32 0#32 = 0#128 := by decide
  have hge32 : ∀ (x : BitVec 32) (m : Nat), 32 ≤ m → x.getLsbD m = false := by
    intro x m hm
    exact BitVec.getLsbD_of_ge x m hm
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨k, hk⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [armVToBV, getLane_ofU32x4_0]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [vsetq_lane_u32, hz, setLane, getLane, hzero,
               BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
               BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
    simp [hj, show j < 128 by omega]
  · rw [armVToBV, getLane_ofU32x4_1]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [vsetq_lane_u32, hz, setLane, getLane, hzero,
               BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
               BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
    simp [hj, show j < 128 by omega, show 32 + j < 128 by omega]
  · rw [armVToBV, getLane_ofU32x4_2]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [vsetq_lane_u32, hz, setLane, getLane, hzero,
               BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
               BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
    simp [hj, show 64 + j < 128 by omega, show 64 + j - 32 < 128 by omega,
          hge32 a.bv (64 + j) (by omega), hge32 b.bv (64 + j - 32) (by omega)]
  · rw [armVToBV, getLane_ofU32x4_3]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [vsetq_lane_u32, hz, setLane, getLane, hzero,
               BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
               BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
    simp [hj, show 96 + j < 128 by omega, show 96 + j - 32 < 128 by omega,
          hge32 a.bv (96 + j) (by omega), hge32 b.bv (96 + j - 32) (by omega)]

/-- Little-endian byte serialization of a `List U32`. -/
def u32Bytes (ws : List U32) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [w.bv.extractLsb' 0 8, w.bv.extractLsb' 8 8, w.bv.extractLsb' 16 8, w.bv.extractLsb' 24 8]

/-- Little-endian byte serialization of a `List U64`. -/
def u64Bytes (ws : List U64) : List (BitVec 8) :=
  ws.flatMap fun w =>
    [w.bv.extractLsb' 0 8, w.bv.extractLsb' 8 8, w.bv.extractLsb' 16 8, w.bv.extractLsb' 24 8,
     w.bv.extractLsb' 32 8, w.bv.extractLsb' 40 8, w.bv.extractLsb' 48 8, w.bv.extractLsb' 56 8]

private theorem u32Bytes_length (ws : List U32) : (u32Bytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [u32Bytes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem u32Bytes_getElem! (ws : List U32) (idx : Nat) (k : Nat)
    (hidx : idx < ws.length) (hk : k < 4) :
    (u32Bytes ws)[4 * idx + k]! = (ws[idx]!).bv.extractLsb' (8 * k) 8 := by
  induction ws generalizing idx with
  | nil => simp at hidx
  | cons w rest ih =>
    cases idx with
    | zero =>
      simp only [u32Bytes, List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    | succ idx' =>
      have hidx' : idx' < rest.length := by simpa using hidx
      have hlen4 : ([w.bv.extractLsb' 0 8, w.bv.extractLsb' 8 8,
                     w.bv.extractLsb' 16 8, w.bv.extractLsb' 24 8] : List (BitVec 8)).length = 4 := rfl
      have hge : 4 ≤ 4 * (idx' + 1) + k := by omega
      have hsub : 4 * (idx' + 1) + k - 4 = 4 * idx' + k := by omega
      have hlt : 4 * idx' + k < (u32Bytes rest).length := by rw [u32Bytes_length]; omega
      have htot : 4 * (idx' + 1) + k < 4 + (u32Bytes rest).length := by omega
      unfold u32Bytes
      rw [List.flatMap_cons, getElem!_pos _ _ (by rw [List.length_append, hlen4]; exact htot),
          List.getElem_append_right (by rw [hlen4]; exact hge)]
      simp only [hlen4, hsub]
      have := ih idx' hidx'
      rw [getElem!_pos (u32Bytes rest) (4 * idx' + k) hlt] at this
      exact this

private theorem u64Bytes_length (ws : List U64) : (u64Bytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [u64Bytes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem u64Bytes_getElem! (ws : List U64) (idx : Nat) (k : Nat)
    (hidx : idx < ws.length) (hk : k < 8) :
    (u64Bytes ws)[8 * idx + k]! = (ws[idx]!).bv.extractLsb' (8 * k) 8 := by
  induction ws generalizing idx with
  | nil => simp at hidx
  | cons w rest ih =>
    cases idx with
    | zero =>
      simp only [u64Bytes, List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | succ idx' =>
      have hidx' : idx' < rest.length := by simpa using hidx
      have hlen8 : ([w.bv.extractLsb' 0 8, w.bv.extractLsb' 8 8,
                     w.bv.extractLsb' 16 8, w.bv.extractLsb' 24 8,
                     w.bv.extractLsb' 32 8, w.bv.extractLsb' 40 8,
                     w.bv.extractLsb' 48 8, w.bv.extractLsb' 56 8] : List (BitVec 8)).length = 8 := rfl
      have hge : 8 ≤ 8 * (idx' + 1) + k := by omega
      have hsub : 8 * (idx' + 1) + k - 8 = 8 * idx' + k := by omega
      have hlt : 8 * idx' + k < (u64Bytes rest).length := by rw [u64Bytes_length]; omega
      have htot : 8 * (idx' + 1) + k < 8 + (u64Bytes rest).length := by omega
      unfold u64Bytes
      rw [List.flatMap_cons, getElem!_pos _ _ (by rw [List.length_append, hlen8]; exact htot),
          List.getElem_append_right (by rw [hlen8]; exact hge)]
      simp only [hlen8, hsub]
      have := ih idx' hidx'
      rw [getElem!_pos (u64Bytes rest) (8 * idx' + k) hlt] at this
      exact this

/-- `sha256.hw.arm.load_words` matches `vld1q_u32` on the little-endian byte buffer of `w`. -/
theorem arm_sha256_load_words_eq (w : Slice U32) (at' : Usize)
    (hfeat : Arm.haveSha2 = true) (h1 : 4 ≤ w.length) (h2 : at'.val ≤ w.length - 4) :
    ∃ v, slhdsa.sha256.hw.arm.load_words w at' = .ok v ∧
      vld1q_u32 (u32Bytes w.val) (4 * at'.val) = some (armVToBV v) := by
  have hwlen : w.length = w.val.length := rfl
  refine ⟨⟨(w.val[at'.val]!).bv, (w.val[at'.val + 1]!).bv,
           (w.val[at'.val + 2]!).bv, (w.val[at'.val + 3]!).bv⟩,
          by simp [slhdsa.sha256.hw.arm.load_words, hfeat, h1, h2], ?_⟩
  have hlen : 4 * at'.val + 16 ≤ (u32Bytes w.val).length := by rw [u32Bytes_length]; omega
  simp only [vld1q_u32, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi]
  have hq : at'.val + i / 4 < w.val.length := by omega
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hidx : 4 * at'.val + i = 4 * (at'.val + i / 4) + i % 4 := by omega
  rw [hidx, u32Bytes_getElem! w.val (at'.val + i / 4) (i % 4) hq hr]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [armVToBV, getLane8_ofU32x4 _ _ _ _ _ (by omega)]; rfl

/-- `sha256.hw.arm.store_words` matches two sequential `vst1q_u32` calls into a 32-byte buffer. -/
theorem arm_sha256_store_words_eq (a e : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ out, slhdsa.sha256.hw.arm.store_words a e = .ok out ∧
      (do let b1 ← vst1q_u32 (List.replicate 32 0#8) 0 (armVToBV a)
          vst1q_u32 b1 16 (armVToBV e)) = some (u32Bytes out.val) := by
  refine ⟨Array.make 8#usize [⟨a.e0⟩, ⟨a.e1⟩, ⟨a.e2⟩, ⟨a.e3⟩, ⟨e.e0⟩, ⟨e.e1⟩, ⟨e.e2⟩, ⟨e.e3⟩],
          by simp [slhdsa.sha256.hw.arm.store_words, hfeat], ?_⟩
  have hlen16 : ∀ v : BitVec 128, (toLeBytes (k := 16) v).length = 16 := by
    intro v; simp [toLeBytes]
  simp only [vst1q_u32, writeLeBytes, hlen16, List.length_replicate,
             show 0 + 16 ≤ 32 by decide, ↓reduceIte, Bind.bind, Option.bind,
             List.take_zero, List.nil_append, List.length_append, List.length_drop,
             show 16 + 16 ≤ 16 + (32 - 16) by decide, Option.some.injEq]
  apply List.ext_getElem
  · simp [u32Bytes, hlen16]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa [u32Bytes] using hi2
    have hq : i / 4 < 8 := by omega
    have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hidx : i = 4 * (i / 4) + i % 4 := by omega
    have h1 : (toLeBytes (k := 16) (armVToBV a) ++ List.drop 16 (List.replicate 32 0#8)).take 16 =
        toLeBytes (k := 16) (armVToBV a) := by
      rw [List.take_left' (hlen16 _)]
    have h2 : (toLeBytes (k := 16) (armVToBV a) ++ List.drop 16 (List.replicate 32 0#8)).drop 32 = [] := by
      rw [List.drop_eq_nil_iff]; simp [hlen16]
    simp only [h1, h2, List.append_nil]
    have hlhs : (toLeBytes (k := 16) (armVToBV a) ++ toLeBytes (k := 16) (armVToBV e))[i]'(by simp [hlen16]; omega) =
        if i < 16 then getLane (armVToBV a) 8 i else getLane (armVToBV e) 8 (i - 16) := by
      by_cases hlt : i < 16
      · rw [List.getElem_append_left (by simp [hlen16]; omega)]
        simp only [hlt, ↓reduceIte, toLeBytes, List.getElem_ofFn, getLane]
      · rw [List.getElem_append_right (by simp [hlen16]; omega)]
        simp only [hlt, ↓reduceIte, toLeBytes, List.getElem_ofFn, List.length_ofFn, getLane]
    rw [hlhs]
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armVToBV, getLane8_ofU32x4 _ _ _ _ _ (by decide)]; rfl
    · simp only [hlt, ↓reduceIte]
      have : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
             i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armVToBV, getLane8_ofU32x4 _ _ _ _ _ (by decide)]; rfl

/-- `sha512.hw.arm.load_words` matches `vld1q_u64` on the little-endian byte buffer of `w`. -/
theorem arm_sha512_load_words_eq (w : Slice U64) (at' : Usize)
    (hfeat : Arm.haveSha512 = true) (h1 : 2 ≤ w.length) (h2 : at'.val ≤ w.length - 2) :
    ∃ v, slhdsa.sha512.hw.arm.load_words w at' = .ok v ∧
      vld1q_u64 (u64Bytes w.val) (8 * at'.val) = some (armV2ToBV v) := by
  have hwlen : w.length = w.val.length := rfl
  refine ⟨⟨(w.val[at'.val]!).bv, (w.val[at'.val + 1]!).bv⟩,
          by simp [slhdsa.sha512.hw.arm.load_words, hfeat, h1, h2], ?_⟩
  have hlen : 8 * at'.val + 16 ≤ (u64Bytes w.val).length := by rw [u64Bytes_length]; omega
  simp only [vld1q_u64, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi]
  have hq : at'.val + i / 8 < w.val.length := by omega
  have hr : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hidx : 8 * at'.val + i = 8 * (at'.val + i / 8) + i % 8 := by omega
  rw [hidx, u64Bytes_getElem! w.val (at'.val + i / 8) (i % 8) hq hr]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [armV2ToBV, getLane8_ofU64x2 _ _ _ (by omega)]; rfl

/-- `sha512.hw.arm.store_words` matches two sequential `vst1q_u64` calls into a 32-byte buffer. -/
theorem arm_sha512_store_words_eq (a b : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ out, slhdsa.sha512.hw.arm.store_words a b = .ok out ∧
      (do let b1 ← vst1q_u64 (List.replicate 32 0#8) 0 (armV2ToBV a)
          vst1q_u64 b1 16 (armV2ToBV b)) = some (u64Bytes out.val) := by
  refine ⟨Array.make 4#usize [⟨a.e0⟩, ⟨a.e1⟩, ⟨b.e0⟩, ⟨b.e1⟩],
          by simp [slhdsa.sha512.hw.arm.store_words, hfeat], ?_⟩
  have hlen16 : ∀ v : BitVec 128, (toLeBytes (k := 16) v).length = 16 := by
    intro v; simp [toLeBytes]
  simp only [vst1q_u64, writeLeBytes, hlen16, List.length_replicate,
             show 0 + 16 ≤ 32 by decide, ↓reduceIte, Bind.bind, Option.bind,
             List.take_zero, List.nil_append, List.length_append, List.length_drop,
             show 16 + 16 ≤ 16 + (32 - 16) by decide, Option.some.injEq]
  apply List.ext_getElem
  · simp [u64Bytes, hlen16]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa [u64Bytes] using hi2
    have h1 : (toLeBytes (k := 16) (armV2ToBV a) ++ List.drop 16 (List.replicate 32 0#8)).take 16 =
        toLeBytes (k := 16) (armV2ToBV a) := by
      rw [List.take_left' (hlen16 _)]
    have h2 : (toLeBytes (k := 16) (armV2ToBV a) ++ List.drop 16 (List.replicate 32 0#8)).drop 32 = [] := by
      rw [List.drop_eq_nil_iff]; simp [hlen16]
    simp only [h1, h2, List.append_nil]
    have hlhs : (toLeBytes (k := 16) (armV2ToBV a) ++ toLeBytes (k := 16) (armV2ToBV b))[i]'(by simp [hlen16]; omega) =
        if i < 16 then getLane (armV2ToBV a) 8 i else getLane (armV2ToBV b) 8 (i - 16) := by
      by_cases hlt : i < 16
      · rw [List.getElem_append_left (by simp [hlen16]; omega)]
        simp only [hlt, ↓reduceIte, toLeBytes, List.getElem_ofFn, getLane]
      · rw [List.getElem_append_right (by simp [hlen16]; omega)]
        simp only [hlt, ↓reduceIte, toLeBytes, List.getElem_ofFn, List.length_ofFn, getLane]
    rw [hlhs]
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armV2ToBV, getLane8_ofU64x2 _ _ _ (by decide)]; rfl
    · simp only [hlt, ↓reduceIte]
      have : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
             i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armV2ToBV, getLane8_ofU64x2 _ _ _ (by decide)]; rfl

/-! ## Wrapper-Level Corollaries for `slhdsa.sha{256,512}.hw.arm.*` -/

theorem arm_sha256_add_wrapper_eq (a b : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.add a b = .ok r ∧ armVToBV r = vaddq_u32 (armVToBV a) (armVToBV b) :=
  ⟨Arm.ADD a b, by simp [slhdsa.sha256.hw.arm.add, hfeat], arm_add_eq a b⟩

theorem arm_sha256_or_wrapper_eq (a b : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.or a b = .ok r ∧ armVToBV r = vorrq_u32 (armVToBV a) (armVToBV b) :=
  ⟨Arm.ORR a b, by simp [slhdsa.sha256.hw.arm.or, hfeat], arm_orr_eq a b⟩

theorem arm_sha256_and_wrapper_eq (a b : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.and a b = .ok r ∧ armVToBV r = vandq_u32 (armVToBV a) (armVToBV b) :=
  ⟨Arm.AND a b, by simp [slhdsa.sha256.hw.arm.and, hfeat], arm_and_eq a b⟩

theorem arm_sha256_shr16_wrapper_eq (a : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.shr16 a = .ok r ∧ armVToBV r = vshrq_n_u32 16 (armVToBV a) :=
  ⟨Arm.USHR a 16, by simp [slhdsa.sha256.hw.arm.shr16, hfeat], arm_ushr_eq a 16⟩

theorem arm_sha256_shl16_wrapper_eq (a : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.shl16 a = .ok r ∧ armVToBV r = vshlq_n_u32 16 (armVToBV a) :=
  ⟨Arm.SHL a 16, by simp [slhdsa.sha256.hw.arm.shl16, hfeat], arm_shl_eq a 16⟩

theorem arm_sha256_ext2_wrapper_eq (a b : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.ext2 a b = .ok r ∧ armVToBV r = vextq_u32 2 (armVToBV a) (armVToBV b) :=
  ⟨Arm.EXT2 a b, by simp [slhdsa.sha256.hw.arm.ext2, hfeat], arm_ext2_eq a b⟩

theorem arm_sha256_ext3_wrapper_eq (a b : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.ext3 a b = .ok r ∧ armVToBV r = vextq_u32 3 (armVToBV a) (armVToBV b) :=
  ⟨Arm.EXT3 a b, by simp [slhdsa.sha256.hw.arm.ext3, hfeat], arm_ext3_eq a b⟩

theorem arm_sha256_sha256h_wrapper_eq (d n m : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.sha256h d n m = .ok r ∧
      armVToBV r = vsha256hq_u32 (armVToBV d) (armVToBV n) (armVToBV m) :=
  ⟨Arm.SHA256H d n m, by simp [slhdsa.sha256.hw.arm.sha256h, hfeat], arm_sha256h_eq d n m⟩

theorem arm_sha256_sha256h2_wrapper_eq (d n m : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.sha256h2 d n m = .ok r ∧
      armVToBV r = vsha256h2q_u32 (armVToBV d) (armVToBV n) (armVToBV m) :=
  ⟨Arm.SHA256H2 d n m, by simp [slhdsa.sha256.hw.arm.sha256h2, hfeat], arm_sha256h2_eq d n m⟩

theorem arm_sha256_sha256su0_wrapper_eq (d n : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.sha256su0 d n = .ok r ∧
      armVToBV r = vsha256su0q_u32 (armVToBV d) (armVToBV n) :=
  ⟨Arm.SHA256SU0 d n, by simp [slhdsa.sha256.hw.arm.sha256su0, hfeat], arm_sha256su0_eq d n⟩

theorem arm_sha256_sha256su1_wrapper_eq (d n m : Arm.V) (hfeat : Arm.haveSha2 = true) :
    ∃ r, slhdsa.sha256.hw.arm.sha256su1 d n m = .ok r ∧
      armVToBV r = vsha256su1q_u32 (armVToBV d) (armVToBV n) (armVToBV m) :=
  ⟨Arm.SHA256SU1 d n m, by simp [slhdsa.sha256.hw.arm.sha256su1, hfeat], arm_sha256su1_eq d n m⟩

theorem arm_sha512_add_wrapper_eq (a b : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.add a b = .ok r ∧ armV2ToBV r = vaddq_u64 (armV2ToBV a) (armV2ToBV b) :=
  ⟨Arm.ADD2 a b, by simp [slhdsa.sha512.hw.arm.add, hfeat], arm_add2_eq a b⟩

theorem arm_sha512_ext1_wrapper_eq (a b : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.ext1 a b = .ok r ∧ armV2ToBV r = vextq_u64 1 (armV2ToBV a) (armV2ToBV b) :=
  ⟨Arm.EXT1 a b, by simp [slhdsa.sha512.hw.arm.ext1, hfeat], arm_ext1_eq a b⟩

theorem arm_sha512_sha512h_wrapper_eq (d n m : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.sha512h d n m = .ok r ∧
      armV2ToBV r = vsha512hq_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) :=
  ⟨Arm.SHA512H d n m, by simp [slhdsa.sha512.hw.arm.sha512h, hfeat], arm_sha512h_eq d n m⟩

theorem arm_sha512_sha512h2_wrapper_eq (d n m : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.sha512h2 d n m = .ok r ∧
      armV2ToBV r = vsha512h2q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) :=
  ⟨Arm.SHA512H2 d n m, by simp [slhdsa.sha512.hw.arm.sha512h2, hfeat], arm_sha512h2_eq d n m⟩

theorem arm_sha512_sha512su0_wrapper_eq (d n : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.sha512su0 d n = .ok r ∧
      armV2ToBV r = vsha512su0q_u64 (armV2ToBV d) (armV2ToBV n) :=
  ⟨Arm.SHA512SU0 d n, by simp [slhdsa.sha512.hw.arm.sha512su0, hfeat], arm_sha512su0_eq d n⟩

theorem arm_sha512_sha512su1_wrapper_eq (d n m : Arm.V2) (hfeat : Arm.haveSha512 = true) :
    ∃ r, slhdsa.sha512.hw.arm.sha512su1 d n m = .ok r ∧
      armV2ToBV r = vsha512su1q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) :=
  ⟨Arm.SHA512SU1 d n m, by simp [slhdsa.sha512.hw.arm.sha512su1, hfeat], arm_sha512su1_eq d n m⟩

end CoreArchBridge.ArmSha
