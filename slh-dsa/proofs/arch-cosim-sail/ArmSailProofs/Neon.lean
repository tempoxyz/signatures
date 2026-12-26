import ArmSailProofs.Sha256Hash

/-! Sail `execute` = `Raw.AArch64` for NEON `AND`, `ORR`, `BIC`, `EOR`, `ADD .4S`, `ADD .2D` (128-bit forms). -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem Elem_read_128_64_0 (v : BitVec 128) : Elem_read v 0 64 = pure (getLane v 64 0) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_64_0 (v : BitVec 128) (a : BitVec 64) :
    Elem_set v 0 64 a = pure (Sail.BitVec.updateSubrange v 63 0 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_128_64_1 (v : BitVec 128) : Elem_read v 1 64 = pure (getLane v 64 1) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_64_1 (v : BitVec 128) (a : BitVec 64) :
    Elem_set v 1 64 a = pure (Sail.BitVec.updateSubrange v 127 64 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

/-- `AND Vd.16B, Vn.16B, Vm.16B` -/
theorem and_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d 128 false m n .LogicalOp_AND =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (vandq_u32 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
  simp only [undefined_bitvector_eq, pure_bind]
  rfl

/-- `ORR Vd.16B, Vn.16B, Vm.16B` -/
theorem orr_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d 128 false m n .LogicalOp_ORR =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (vorrq_u32 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
  simp only [undefined_bitvector_eq, pure_bind]
  rfl

/-- `BIC Vd.16B, Vn.16B, Vm.16B` -/
theorem bic_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d 128 true m n .LogicalOp_AND =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (vbicq_u64 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
  simp only [undefined_bitvector_eq, pure_bind]
  rfl

theorem eor_core (a b : BitVec 128) : b ^^^ ((BitVec.zero 128 ^^^ a) &&& sail_ones 128) = a ^^^ b := by
  have h1 : sail_ones 128 = BitVec.allOnes 128 := rfl
  have h2 : BitVec.zero 128 = 0#128 := rfl
  rw [h1, h2, BitVec.zero_xor, BitVec.and_allOnes, BitVec.xor_comm]

/-- `EOR Vd.16B, Vn.16B, Vm.16B` -/
theorem eor_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor d 128 m n .VBitOp_VEOR =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (veorq_u64 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
  simp only [undefined_bitvector_eq, pure_bind, bind_assoc]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  refine bind_congr fun b => ?_
  exact congrArg (V_set d 128) (eor_core a b)

/-- `ADD Vd.4S, Vn.4S, Vm.4S` -/
theorem add4s_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd d 128 4 32 m n false =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (vaddq_u32 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  refine bind_congr fun b => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub, Bool.false_eq_true, ite_false]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_0, Elem_set_128_0, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_1, Elem_set_128_1, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_2, Elem_set_128_2, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_3, Elem_set_128_3, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_neg (by decide)]
  simp only [pure_bind]
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp only [getLane32_upd_0_0, getLane32_upd_0_1, getLane32_upd_0_2, getLane32_upd_0_3, getLane32_upd_1_0, getLane32_upd_1_1, getLane32_upd_1_2, getLane32_upd_1_3, getLane32_upd_2_0, getLane32_upd_2_1, getLane32_upd_2_2, getLane32_upd_2_3, getLane32_upd_3_0, getLane32_upd_3_1, getLane32_upd_3_2, getLane32_upd_3_3]
  rfl

/-- `ADD Vd.2D, Vn.2D, Vm.2D` -/
theorem add2d_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd d 128 2 64 m n false =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          let b ← V_read m 128
          V_set d 128 (vaddq_u64 a b)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  refine bind_congr fun b => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub, Bool.false_eq_true, ite_false]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_64_0, Elem_set_128_64_0, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_pos (by decide)]
  simp only [Elem_read_128_64_1, Elem_set_128_64_1, pure_bind, Int.reduceAdd]
  rw [IntRange.forIn'.loop.eq_1, dif_neg (by decide)]
  simp only [pure_bind]
  refine congrArg (V_set d 128) ?_
  apply (split128 _).trans
  simp only [getLane_upd_hi_0, getLane_upd_hi_1, getLane_upd_lo_0, getLane_upd_lo_1]
  rfl

end ArmSailProofs
