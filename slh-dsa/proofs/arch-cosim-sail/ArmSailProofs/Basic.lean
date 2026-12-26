import ArmSailSimd
import Aeneas.Std.CoreArch.Raw.AArch64

/-! Shared rewriting lemmas for Sail primitives (`undefined_bitvector`, `ROR`, `ROL`) and `BCAX`. -/

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem undefined_bitvector_eq (n : Nat) :
    (undefined_bitvector n : SailM (BitVec n)) = pure 0 := by
  funext s; cases s; rfl

theorem shiftLeft_int_ofNat {w : Nat} (x : BitVec w) (k : Nat) :
    x <<< ((k : Nat) : Int) = x <<< k := rfl

theorem ROR_eq {w : Nat} (x : BitVec w) (s : Nat) (h0 : 0 < s) (hs : s < w) :
    ROR x s = x.rotateRight s := by
  unfold ROR
  have hne : (s == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ite_false, Sail.BitVec.length]
  rw [BitVec.rotateRight, Nat.mod_eq_of_lt hs]
  have hm : s.mod w = s := Nat.mod_eq_of_lt hs
  have hi : ((w : Int) - (s : Int)) = ((w - s : Nat) : Int) := by omega
  rw [hm, hi, shiftLeft_int_ofNat]
  rfl

theorem rotateRight_63 (x : BitVec 64) : x.rotateRight 63 = x.rotateLeft 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  done

theorem ROL_one (x : BitVec 64) : ROL x 1 = (pure (rotl64 x 1) : SailM (BitVec 64)) := by
  have h : ROL x 1 = (pure (ROR x 63) : SailM (BitVec 64)) := rfl
  rw [h, ROR_eq x 63 (by decide) (by decide), rotateRight_63]
  rfl

/-- `BCAX Vd.16B, Vn.16B, Vm.16B, Va.16B` = `vbcaxq_u64` -/
theorem bcax_eq (a d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3_bcax a d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vm ← V_read m 128
          let Vn ← V_read n 128
          let Va ← V_read a 128
          V_set d 128 (vbcaxq_u64 Vn Vm Va)) := rfl
