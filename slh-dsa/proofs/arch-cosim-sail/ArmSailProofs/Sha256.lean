import ArmSailProofs.Lanes32

/-! Sail `execute` = `Raw.AArch64` for `SHA256SU0` and `SHA256SU1` (loops unrolled). -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem ROR32 (x : BitVec 32) (s : Nat) (h0 : 0 < s) (hs : s < 32) :
    ROR x s = rotr32 x s := by
  rw [ROR_eq x s h0 hs, rotr32, Nat.mod_eq_of_lt hs]

theorem catT_0 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb y 31 0 ++ Sail.BitVec.extractLsb x 127 32 : BitVec 128) 32 0 = getLane x 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have f0 : 0 + k < 96 := by omega
  have g0 : k < 96 := by omega
  have g1 : 32 + k = 1 * 32 + k := by omega
  have f1 : 0 * 32 + k < 96 := by omega
  have f2 : 32 + (0 + k) = 1 * 32 + k := by omega
  have f3 : 32 + (0 * 32 + k) = 1 * 32 + k := by omega
  simp (disch := omega) [hk, g0, g1, f0, f1, f2, f3]

theorem catT_1 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb y 31 0 ++ Sail.BitVec.extractLsb x 127 32 : BitVec 128) 32 1 = getLane x 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have f0 : 32 + k < 96 := by omega
  have f1 : 1 * 32 + k < 96 := by omega
  have f2 : 32 + (32 + k) = 2 * 32 + k := by omega
  have f3 : 32 + (1 * 32 + k) = 2 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem catT_2 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb y 31 0 ++ Sail.BitVec.extractLsb x 127 32 : BitVec 128) 32 2 = getLane x 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have f0 : 64 + k < 96 := by omega
  have f1 : 2 * 32 + k < 96 := by omega
  have f2 : 32 + (64 + k) = 3 * 32 + k := by omega
  have f3 : 32 + (2 * 32 + k) = 3 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem catT_3 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb y 31 0 ++ Sail.BitVec.extractLsb x 127 32 : BitVec 128) 32 3 = getLane y 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have f0 : ¬ (96 + k < 96) := by omega
  have f1 : ¬ (3 * 32 + k < 96) := by omega
  have f2 : 96 + k - 96 = k := by omega
  have f3 : 3 * 32 + k - 96 = k := by omega
  have f4 : k < 32 := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4]

/-- `SHA256SU0 Vd.4S, Vn.4S` = `vsha256su0q_u32` -/
theorem sched0_eq (d n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 d n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let op1 ← V_read d 128
          let op2 ← V_read n 128
          V_set d 128 (vsha256su0q_u32 op1 op2)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun op1 => ?_
  refine bind_congr fun op2 => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_128_0, Elem_set_128_0, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_128_1, Elem_set_128_1, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_128_2, Elem_set_128_2, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_128_3, Elem_set_128_3, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop, dif_neg (by decide)]
  simp only [pure_bind]
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp only [catT_0, catT_1, catT_2, catT_3, getLane32_upd_0_0, getLane32_upd_0_1, getLane32_upd_0_2, getLane32_upd_0_3, getLane32_upd_1_0, getLane32_upd_1_1, getLane32_upd_1_2, getLane32_upd_1_3, getLane32_upd_2_0, getLane32_upd_2_1, getLane32_upd_2_2, getLane32_upd_2_3, getLane32_upd_3_0, getLane32_upd_3_1, getLane32_upd_3_2, getLane32_upd_3_3,
    ROR32 _ 7 (by decide) (by decide), ROR32 _ 18 (by decide) (by decide),
    vsha256su0q_u32, sha256SmallSigma0]
  congr 1 <;> ac_rfl

theorem half_127_64_0 (x : BitVec 128) :
    getLane (Sail.BitVec.extractLsb x 127 64 : BitVec 64) 32 0 = getLane x 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']
  have f0 : 0 + k < 64 := by omega
  have f1 : 0 * 32 + k < 64 := by omega
  have f2 : 64 + (0 + k) = 2 * 32 + k := by omega
  have f3 : 64 + (0 * 32 + k) = 2 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem half_63_0_0 (x : BitVec 128) :
    getLane (Sail.BitVec.extractLsb x 63 0 : BitVec 64) 32 0 = getLane x 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']
  have f0 : 0 + k < 64 := by omega
  have f1 : 0 * 32 + k < 64 := by omega
  have f2 : 0 + (0 + k) = 0 * 32 + k := by omega
  have f3 : 0 + (0 * 32 + k) = 0 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem half_127_64_1 (x : BitVec 128) :
    getLane (Sail.BitVec.extractLsb x 127 64 : BitVec 64) 32 1 = getLane x 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']
  have f0 : 32 + k < 64 := by omega
  have f1 : 1 * 32 + k < 64 := by omega
  have f2 : 64 + (32 + k) = 3 * 32 + k := by omega
  have f3 : 64 + (1 * 32 + k) = 3 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem half_63_0_1 (x : BitVec 128) :
    getLane (Sail.BitVec.extractLsb x 63 0 : BitVec 64) 32 1 = getLane x 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']
  have f0 : 32 + k < 64 := by omega
  have f1 : 1 * 32 + k < 64 := by omega
  have f2 : 0 + (32 + k) = 1 * 32 + k := by omega
  have f3 : 0 + (1 * 32 + k) = 1 * 32 + k := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3]
  all_goals (try intro _)
  all_goals omega

theorem su1_shape (s : BitVec 32 → BitVec 32) (a0 a1 a2 a3 b1 b2 b3 c0 c2 c3 : BitVec 32) :
    ofU32x4 (s c2 + a0 + b1) (s c3 + a1 + b2) (s (s c2 + a0 + b1) + a2 + b3)
        (s (s c3 + a1 + b2) + a3 + c0) =
      ofU32x4 (a0 + b1 + s c2) (a1 + b2 + s c3) (a2 + b3 + s (a0 + b1 + s c2))
        (a3 + c0 + s (a1 + b2 + s c3)) := by
  have h0 : s c2 + a0 + b1 = a0 + b1 + s c2 := by ac_rfl
  have h1 : s c3 + a1 + b2 = a1 + b2 + s c3 := by ac_rfl
  rw [h0, h1]
  have h2 : s (a0 + b1 + s c2) + a2 + b3 = a2 + b3 + s (a0 + b1 + s c2) := by ac_rfl
  have h3 : s (a1 + b2 + s c3) + a3 + c0 = a3 + c0 + s (a1 + b2 + s c3) := by ac_rfl
  rw [h2, h3]

/-- `SHA256SU1 Vd.4S, Vn.4S, Vm.4S` = `vsha256su1q_u32` -/
theorem sched1_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let op1 ← V_read d 128
          let op2 ← V_read n 128
          let op3 ← V_read m 128
          V_set d 128 (vsha256su1q_u32 op1 op2 op3)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun op1 => ?_
  refine bind_congr fun op2 => ?_
  refine bind_congr fun op3 => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_64_0, Elem_read_128_0, Elem_set_128_0, pure_bind, Int.reduceAdd, Int.reduceSub]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_64_1, Elem_read_128_1, Elem_set_128_1, pure_bind, Int.reduceAdd, Int.reduceSub]
  rw [IntRange.forIn'.loop, dif_neg (by decide)]
  simp only [pure_bind]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_64_0, Elem_read_128_2, Elem_set_128_2, pure_bind, Int.reduceAdd, Int.reduceSub]
  rw [IntRange.forIn'.loop, dif_pos (by decide)]
  simp only [Elem_read_64_1, Elem_read_128_3, Elem_set_128_3, pure_bind, Int.reduceAdd, Int.reduceSub]
  rw [IntRange.forIn'.loop, dif_neg (by decide)]
  simp only [pure_bind]
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp only [catT_0, catT_1, catT_2, catT_3, half_127_64_0, half_127_64_1, half_63_0_0, half_63_0_1,
    getLane32_upd_0_0, getLane32_upd_0_1, getLane32_upd_0_2, getLane32_upd_0_3, getLane32_upd_1_0, getLane32_upd_1_1, getLane32_upd_1_2, getLane32_upd_1_3, getLane32_upd_2_0, getLane32_upd_2_1, getLane32_upd_2_2, getLane32_upd_2_3, getLane32_upd_3_0, getLane32_upd_3_1, getLane32_upd_3_2, getLane32_upd_3_3,
    ROR32 _ 17 (by decide) (by decide), ROR32 _ 19 (by decide) (by decide)]
  exact su1_shape sha256SmallSigma1 (getLane op1 32 0) (getLane op1 32 1) (getLane op1 32 2)
    (getLane op1 32 3) (getLane op2 32 1) (getLane op2 32 2) (getLane op2 32 3)
    (getLane op3 32 0) (getLane op3 32 2) (getLane op3 32 3)

end ArmSailProofs
