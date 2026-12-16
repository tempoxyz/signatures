import ArmSailProofs.Sha256

/-! Sail `execute` = `Raw.AArch64` for `SHA256H` and `SHA256H2`: one Sail loop iteration equals one `sha256Step1` round. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem gl_eq {n : Nat} (v : BitVec n) {i j : Nat} (h : i = j) : v.getLsbD i = v.getLsbD j := h ▸ rfl

theorem ex32_0 (v : BitVec 128) : Sail.BitVec.extractLsb v 31 0 = getLane v 32 0 := rfl
theorem ex32_1 (v : BitVec 128) : Sail.BitVec.extractLsb v 63 32 = getLane v 32 1 := rfl
theorem ex32_2 (v : BitVec 128) : Sail.BitVec.extractLsb v 95 64 = getLane v 32 2 := rfl
theorem ex32_3 (v : BitVec 128) : Sail.BitVec.extractLsb v 127 96 = getLane v 32 3 := rfl

theorem rot_hi_0 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 255 128 : BitVec 128) 32 0
      = getLane x 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_hi_1 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 255 128 : BitVec 128) 32 1
      = getLane y 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_hi_2 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 255 128 : BitVec 128) 32 2
      = getLane y 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_hi_3 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 255 128 : BitVec 128) 32 3
      = getLane y 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_lo_0 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 127 0 : BitVec 128) 32 0
      = getLane y 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_lo_1 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 127 0 : BitVec 128) 32 1
      = getLane x 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_lo_2 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 127 0 : BitVec 128) 32 2
      = getLane x 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem rot_lo_3 (x y : BitVec 128) :
    getLane (Sail.BitVec.extractLsb ((y ++ x).rotateRight 224) 127 0 : BitVec 128) 32 3
      = getLane x 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_append]
  simp only [Bool.cond_eq_ite, hk, decide_true, Bool.true_and, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false, Bool.true_and,
    Bool.and_true]
  exact gl_eq _ (by omega)

theorem ROL_256_32 (v : BitVec 256) : ROL v 32 = (pure (v.rotateRight 224) : SailM (BitVec 256)) := by
  have h : ROL v 32 = (pure (ROR v 224) : SailM (BitVec 256)) := rfl
  rw [h, ROR_eq v 224 (by decide) (by decide)]

theorem round_lo (x y : BitVec 128) (wl : BitVec 32) :
    (Sail.BitVec.extractLsb (((Sail.BitVec.updateSubrange y 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + SHAhashSIGMA0 (Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange x 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + Sail.BitVec.extractLsb x 127 96)) 31 0) + SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64))) +++ (Sail.BitVec.updateSubrange x 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + Sail.BitVec.extractLsb x 127 96))).rotateRight 224) 127 0 : BitVec 128)
      = (sha256Step1 (x, y) wl).1 := by
  apply (split128_32 _).trans
  simp only [rot_hi_0, rot_hi_1, rot_hi_2, rot_hi_3, rot_lo_0, rot_lo_1, rot_lo_2, rot_lo_3, getLane32_upd_3_0, getLane32_upd_3_1, getLane32_upd_3_2, getLane32_upd_3_3, ex32_0, ex32_1, ex32_2, ex32_3, sha256Step1, SHAhashSIGMA0, SHAhashSIGMA1,
    SHAchoose, SHAmajority, ROR32 _ 2 (by decide) (by decide), ROR32 _ 13 (by decide) (by decide),
    ROR32 _ 22 (by decide) (by decide), ROR32 _ 6 (by decide) (by decide),
    ROR32 _ 11 (by decide) (by decide), ROR32 _ 25 (by decide) (by decide), sha256BigSigma0,
    sha256BigSigma1, shaChoose32, shaMajority32]
  congr 1 <;> ac_rfl

theorem round_hi (x y : BitVec 128) (wl : BitVec 32) :
    (Sail.BitVec.extractLsb (((Sail.BitVec.updateSubrange y 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + SHAhashSIGMA0 (Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange x 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + Sail.BitVec.extractLsb x 127 96)) 31 0) + SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64))) +++ (Sail.BitVec.updateSubrange x 127 96 ((Sail.BitVec.extractLsb y 127 96 + SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0) + SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32) (Sail.BitVec.extractLsb y 95 64) + wl) + Sail.BitVec.extractLsb x 127 96))).rotateRight 224) 255 128 : BitVec 128)
      = (sha256Step1 (x, y) wl).2 := by
  apply (split128_32 _).trans
  simp only [rot_hi_0, rot_hi_1, rot_hi_2, rot_hi_3, rot_lo_0, rot_lo_1, rot_lo_2, rot_lo_3, getLane32_upd_3_0, getLane32_upd_3_1, getLane32_upd_3_2, getLane32_upd_3_3, ex32_0, ex32_1, ex32_2, ex32_3, sha256Step1, SHAhashSIGMA0, SHAhashSIGMA1,
    SHAchoose, SHAmajority, ROR32 _ 2 (by decide) (by decide), ROR32 _ 13 (by decide) (by decide),
    ROR32 _ 22 (by decide) (by decide), ROR32 _ 6 (by decide) (by decide),
    ROR32 _ 11 (by decide) (by decide), ROR32 _ 25 (by decide) (by decide), sha256BigSigma0,
    sha256BigSigma1, shaChoose32, shaMajority32]
  congr 1 <;> ac_rfl

theorem hash_true (x y w : BitVec 128) :
    SHA256hash x y w true = pure (vsha256hq_u32 x y w) := by
  unfold SHA256hash
  simp only [undefined_bitvector_eq, pure_bind]
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_0, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_1, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_2, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_3, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_neg (by decide)]
  simp only [pure_bind, ROL_256_32, round_lo, round_hi, ite_true]
  rfl

theorem hash_false (x y w : BitVec 128) :
    SHA256hash x y w false = pure (vsha256h2q_u32 y x w) := by
  unfold SHA256hash
  simp only [undefined_bitvector_eq, pure_bind]
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_0, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_1, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_2, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [ROL_256_32, Elem_read_128_3, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_neg (by decide)]
  simp only [pure_bind, ROL_256_32, round_lo, round_hi, ite_false, Bool.false_eq_true]
  rfl

/-- `SHA256H Qd, Qn, Vm.4S` = `vsha256hq_u32` -/
theorem sha256h_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d m n true =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vd ← V_read d 128
          let Vn ← V_read n 128
          let Vm ← V_read m 128
          V_set d 128 (vsha256hq_u32 Vd Vn Vm)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash
  simp only [undefined_bitvector_eq, pure_bind, ite_true, bind_assoc, hash_true]

/-- `SHA256H2 Qd, Qn, Vm.4S` = `vsha256h2q_u32` -/
theorem sha256h2_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d m n false =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vn ← V_read n 128
          let Vd ← V_read d 128
          let Vm ← V_read m 128
          V_set d 128 (vsha256h2q_u32 Vd Vn Vm)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash
  simp only [undefined_bitvector_eq, pure_bind, ite_false, Bool.false_eq_true, bind_assoc, hash_false]

end ArmSailProofs
