import ArmSailProofs.Crypto

/-! 32-bit lane views of Sail `Elem_read`/`Elem_set`/`updateSubrange` on 128-bit registers. -/

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem Elem_read_128_0 (v : BitVec 128) : Elem_read v 0 32 = pure (getLane v 32 0) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_128_1 (v : BitVec 128) : Elem_read v 1 32 = pure (getLane v 32 1) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_128_2 (v : BitVec 128) : Elem_read v 2 32 = pure (getLane v 32 2) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_128_3 (v : BitVec 128) : Elem_read v 3 32 = pure (getLane v 32 3) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_64_0 (v : BitVec 64) : Elem_read v 0 32 = pure (getLane v 32 0) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_read_64_1 (v : BitVec 64) : Elem_read v 1 32 = pure (getLane v 32 1) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_0 (v : BitVec 128) (a : BitVec 32) :
    Elem_set v 0 32 a = pure (Sail.BitVec.updateSubrange v 31 0 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_1 (v : BitVec 128) (a : BitVec 32) :
    Elem_set v 1 32 a = pure (Sail.BitVec.updateSubrange v 63 32 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_2 (v : BitVec 128) (a : BitVec 32) :
    Elem_set v 2 32 a = pure (Sail.BitVec.updateSubrange v 95 64 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem Elem_set_128_3 (v : BitVec 128) (a : BitVec 32) :
    Elem_set v 3 32 a = pure (Sail.BitVec.updateSubrange v 127 96 a) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp)]
  simp only [pure_bind]
  rfl

theorem getLane32_upd_0_0 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 31 0 a) 32 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 0 + k < 128 := by omega
  have f2 : 0 * 32 + k < 128 := by omega
  have f3 : ¬ (0 + k < 0) := by omega
  have f4 : ¬ (0 * 32 + k < 0) := by omega
  have f5 : 0 + k - 0 = 0 + k := by omega
  have f6 : 0 * 32 + k - 0 = 0 + k := by omega
  have f7 : 0 + k < 32 := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, BitVec.getLsbD_of_ge]

theorem getLane32_upd_0_1 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 31 0 a) 32 1 = getLane v 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 32 + k < 128 := by omega
  have f2 : 1 * 32 + k < 128 := by omega
  have f3 : ¬ (32 + k < 0) := by omega
  have f4 : ¬ (1 * 32 + k < 0) := by omega
  have f5 : ¬ (32 + k < 32) := by omega
  have f6 : 32 + k - 0 = 32 + k := by omega
  have f7 : 1 * 32 + k - 0 = 32 + k := by omega
  have f8 : ¬ (32 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_0_2 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 31 0 a) 32 2 = getLane v 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 64 + k < 128 := by omega
  have f2 : 2 * 32 + k < 128 := by omega
  have f3 : ¬ (64 + k < 0) := by omega
  have f4 : ¬ (2 * 32 + k < 0) := by omega
  have f5 : ¬ (64 + k < 32) := by omega
  have f6 : 64 + k - 0 = 64 + k := by omega
  have f7 : 2 * 32 + k - 0 = 64 + k := by omega
  have f8 : ¬ (64 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_0_3 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 31 0 a) 32 3 = getLane v 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 96 + k < 128 := by omega
  have f2 : 3 * 32 + k < 128 := by omega
  have f3 : ¬ (96 + k < 0) := by omega
  have f4 : ¬ (3 * 32 + k < 0) := by omega
  have f5 : ¬ (96 + k < 32) := by omega
  have f6 : 96 + k - 0 = 96 + k := by omega
  have f7 : 3 * 32 + k - 0 = 96 + k := by omega
  have f8 : ¬ (96 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_1_0 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 63 32 a) 32 0 = getLane v 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 0 + k < 128 := by omega
  have f2 : 0 * 32 + k < 128 := by omega
  have f3 : 0 + k < 32 := by omega
  have g0 : k < 32 := by omega
  have f4 : 0 * 32 + k < 32 := by omega
  simp (disch := omega) [hk, g0, f0, f1, f2, f3, f4, BitVec.getLsbD_of_ge]

theorem getLane32_upd_1_1 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 63 32 a) 32 1 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 32 + k < 128 := by omega
  have f2 : 1 * 32 + k < 128 := by omega
  have f3 : ¬ (32 + k < 32) := by omega
  have f4 : ¬ (1 * 32 + k < 32) := by omega
  have f5 : ¬ (32 + k < 32) := by omega
  have f6 : 32 + k - 32 = 0 + k := by omega
  have f7 : 1 * 32 + k - 32 = 0 + k := by omega
  have f8 : 0 + k < 32 := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_1_2 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 63 32 a) 32 2 = getLane v 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 64 + k < 128 := by omega
  have f2 : 2 * 32 + k < 128 := by omega
  have f3 : ¬ (64 + k < 32) := by omega
  have f4 : ¬ (2 * 32 + k < 32) := by omega
  have f5 : ¬ (64 + k < 32) := by omega
  have f6 : 64 + k - 32 = 32 + k := by omega
  have f7 : 2 * 32 + k - 32 = 32 + k := by omega
  have f8 : ¬ (32 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_1_3 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 63 32 a) 32 3 = getLane v 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 96 + k < 128 := by omega
  have f2 : 3 * 32 + k < 128 := by omega
  have f3 : ¬ (96 + k < 32) := by omega
  have f4 : ¬ (3 * 32 + k < 32) := by omega
  have f5 : ¬ (96 + k < 32) := by omega
  have f6 : 96 + k - 32 = 64 + k := by omega
  have f7 : 3 * 32 + k - 32 = 64 + k := by omega
  have f8 : ¬ (64 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_2_0 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 95 64 a) 32 0 = getLane v 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 0 + k < 128 := by omega
  have f2 : 0 * 32 + k < 128 := by omega
  have f3 : 0 + k < 64 := by omega
  have g0 : k < 64 := by omega
  have f4 : 0 * 32 + k < 64 := by omega
  simp (disch := omega) [hk, g0, f0, f1, f2, f3, f4, BitVec.getLsbD_of_ge]

theorem getLane32_upd_2_1 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 95 64 a) 32 1 = getLane v 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 32 + k < 128 := by omega
  have f2 : 1 * 32 + k < 128 := by omega
  have f3 : 32 + k < 64 := by omega
  have f4 : 1 * 32 + k < 64 := by omega
  have f5 : ¬ (32 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, BitVec.getLsbD_of_ge]

theorem getLane32_upd_2_2 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 95 64 a) 32 2 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 64 + k < 128 := by omega
  have f2 : 2 * 32 + k < 128 := by omega
  have f3 : ¬ (64 + k < 64) := by omega
  have f4 : ¬ (2 * 32 + k < 64) := by omega
  have f5 : ¬ (64 + k < 32) := by omega
  have f6 : 64 + k - 64 = 0 + k := by omega
  have f7 : 2 * 32 + k - 64 = 0 + k := by omega
  have f8 : 0 + k < 32 := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_2_3 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 95 64 a) 32 3 = getLane v 32 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 96 + k < 128 := by omega
  have f2 : 3 * 32 + k < 128 := by omega
  have f3 : ¬ (96 + k < 64) := by omega
  have f4 : ¬ (3 * 32 + k < 64) := by omega
  have f5 : ¬ (96 + k < 32) := by omega
  have f6 : 96 + k - 64 = 32 + k := by omega
  have f7 : 3 * 32 + k - 64 = 32 + k := by omega
  have f8 : ¬ (32 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem getLane32_upd_3_0 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 127 96 a) 32 0 = getLane v 32 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 0 + k < 128 := by omega
  have f2 : 0 * 32 + k < 128 := by omega
  have f3 : 0 + k < 96 := by omega
  have g0 : k < 96 := by omega
  have f4 : 0 * 32 + k < 96 := by omega
  simp (disch := omega) [hk, g0, f0, f1, f2, f3, f4, BitVec.getLsbD_of_ge]

theorem getLane32_upd_3_1 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 127 96 a) 32 1 = getLane v 32 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 32 + k < 128 := by omega
  have f2 : 1 * 32 + k < 128 := by omega
  have f3 : 32 + k < 96 := by omega
  have f4 : 1 * 32 + k < 96 := by omega
  have f5 : ¬ (32 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, BitVec.getLsbD_of_ge]

theorem getLane32_upd_3_2 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 127 96 a) 32 2 = getLane v 32 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 64 + k < 128 := by omega
  have f2 : 2 * 32 + k < 128 := by omega
  have f3 : 64 + k < 96 := by omega
  have f4 : 2 * 32 + k < 96 := by omega
  have f5 : ¬ (64 + k < 32) := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, BitVec.getLsbD_of_ge]

theorem getLane32_upd_3_3 (v : BitVec 128) (a : BitVec 32) :
    getLane (Sail.BitVec.updateSubrange v 127 96 a) 32 3 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have f0 : k < 128 := by omega
  have f1 : 96 + k < 128 := by omega
  have f2 : 3 * 32 + k < 128 := by omega
  have f3 : ¬ (96 + k < 96) := by omega
  have f4 : ¬ (3 * 32 + k < 96) := by omega
  have f5 : ¬ (96 + k < 32) := by omega
  have f6 : 96 + k - 96 = 0 + k := by omega
  have f7 : 3 * 32 + k - 96 = 0 + k := by omega
  have f8 : 0 + k < 32 := by omega
  simp (disch := omega) [hk, f0, f1, f2, f3, f4, f5, f6, f7, f8, BitVec.getLsbD_of_ge]

theorem split128_32 (v : BitVec 128) :
    v = ofU32x4 (getLane v 32 0) (getLane v 32 1) (getLane v 32 2) (getLane v 32 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ofU32x4, getLane, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 32
  · simp [h0]
  by_cases h1 : i - 32 < 32
  · have e : 1 * 32 + (i - 32) = i := by omega
    simp [h0, h1, e]
  by_cases h2 : i - 32 - 32 < 32
  · have e : 2 * 32 + (i - 32 - 32) = i := by omega
    simp [h0, h1, h2, e]
  · have h3 : i - 32 - 32 - 32 < 32 := by omega
    have e : 3 * 32 + (i - 32 - 32 - 32) = i := by omega
    simp [h0, h1, h2, h3, e]

end ArmSailProofs

