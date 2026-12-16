import ArmSailSimd
import Aeneas.Std.CoreArch.Raw.AArch64

/-! 64-bit lane views of Sail `extractLsb`/`updateSubrange` on 128-bit registers. -/

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem ex_hi (v : BitVec 128) : Sail.BitVec.extractLsb v 127 64 = getLane v 64 1 := rfl
theorem ex_lo (v : BitVec 128) : Sail.BitVec.extractLsb v 63 0 = getLane v 64 0 := rfl

theorem split128 (v : BitVec 128) : v = ofU64x2 (getLane v 64 0) (getLane v 64 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ofU64x2, getLane, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · have h1 : i - 64 < 64 := by omega
    have h2 : 64 + (i - 64) = i := by omega
    simp [h, h1, h2]

theorem getLane_upd_hi_1 (v : BitVec 128) (a : BitVec 64) :
    getLane (Sail.BitVec.updateSubrange v 127 64 a) 64 1 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h1 : 64 + i < 128 := by omega
  have h2 : ¬ (64 + i < 64) := by omega
  have h3 : 64 + i - 64 = i := by omega
  have h4 : i < 128 := by omega
  simp [hi, h1, h2, h3, h4]

theorem getLane_upd_hi_0 (v : BitVec 128) (a : BitVec 64) :
    getLane (Sail.BitVec.updateSubrange v 127 64 a) 64 0 = getLane v 64 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h1 : 0 * 64 + i < 128 := by omega
  have h4 : i < 128 := by omega
  simp [hi, h4]

theorem getLane_upd_lo_0 (v : BitVec 128) (a : BitVec 64) :
    getLane (Sail.BitVec.updateSubrange v 63 0 a) 64 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h1 : i < 128 := by omega
  simp [hi, h1]

theorem getLane_upd_lo_1 (v : BitVec 128) (a : BitVec 64) :
    getLane (Sail.BitVec.updateSubrange v 63 0 a) 64 1 = getLane v 64 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h1 : 1 * 64 + i < 128 := by omega
  have h2 : ¬ (1 * 64 + i < 64) := by omega
  simp [hi, h1, h2]

end ArmSailProofs
