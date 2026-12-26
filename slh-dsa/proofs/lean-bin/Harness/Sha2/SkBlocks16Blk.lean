/-
sk_blocks::<16> (0x217f2c): one 64-byte block as byte cells, before (zeros) and after
(`skBlk`) the loop body writes it.
-/
import Harness.Sha2.SkBlocks16Prep
import Harness.Sha2.Kg16Ref
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16

arm64_proof_prelude

theorem adc_bytes (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    adc layer tree typ kp w2 w3 =
      [layer.extractLsb' 0 8,
       tree.extractLsb' 56 8, tree.extractLsb' 48 8, tree.extractLsb' 40 8, tree.extractLsb' 32 8,
       tree.extractLsb' 24 8, tree.extractLsb' 16 8, tree.extractLsb' 8 8, tree.extractLsb' 0 8,
       typ.extractLsb' 0 8,
       kp.extractLsb' 24 8, kp.extractLsb' 16 8, kp.extractLsb' 8 8, kp.extractLsb' 0 8,
       w2.extractLsb' 24 8, w2.extractLsb' 16 8, w2.extractLsb' 8 8, w2.extractLsb' 0 8,
       w3.extractLsb' 24 8, w3.extractLsb' 16 8, w3.extractLsb' 8 8, w3.extractLsb' 0 8] := by
  simp only [adc, Harness.Adrs.toSpec, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append]
  rfl

theorem pts22 (B : BitVec 64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
    x19 x20 x21 : BitVec 8) (F : SepProp) :
    ((B ↦ₛ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
      x19, x20, x21]) ∗ F) =
      ((B ↦₈ x0) ∗ ((B + 1#64) ↦₈ x1) ∗ ((B + 2#64) ↦₈ x2) ∗ ((B + 3#64) ↦₈ x3) ∗
       ((B + 4#64) ↦₈ x4) ∗ ((B + 5#64) ↦₈ x5) ∗ ((B + 6#64) ↦₈ x6) ∗ ((B + 7#64) ↦₈ x7) ∗
       ((B + 8#64) ↦₈ x8) ∗ ((B + 9#64) ↦₈ x9) ∗ ((B + 10#64) ↦₈ x10) ∗
       ((B + 11#64) ↦₈ x11) ∗ ((B + 12#64) ↦₈ x12) ∗ ((B + 13#64) ↦₈ x13) ∗
       ((B + 14#64) ↦₈ x14) ∗ ((B + 15#64) ↦₈ x15) ∗ ((B + 16#64) ↦₈ x16) ∗
       ((B + 17#64) ↦₈ x17) ∗ ((B + 18#64) ↦₈ x18) ∗ ((B + 19#64) ↦₈ x19) ∗
       ((B + 20#64) ↦₈ x20) ∗ ((B + 21#64) ↦₈ x21) ∗ F) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem blk_split (B : BitVec 64) (l m r : List (BitVec 8)) (hl : l.length = 22)
    (hm : m.length = 16) (hr : r.length = 23) (x38 x62 x63 : BitVec 8) :
    (B ↦ₛ (l ++ m ++ [x38] ++ r ++ [x62, x63])) =
      ((B ↦ₛ l) ∗ ((B + 22#64) ↦ₛ m) ∗ ((B + 38#64) ↦₈ x38) ∗ ((B + 39#64) ↦ₛ r) ∗
       ((B + 62#64) ↦₈ x62) ∗ ((B + 63#64) ↦₈ x63)) := by
  simp only [List.append_assoc, pointsToBytes_append, List.length_append, List.length_cons,
    List.length_nil, hl, hm, hr, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    sepConj_assoc, BitVec.add_assoc]
  rfl

theorem rep64_split : List.replicate 64 (0#8) =
    [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
      0#8, 0#8, 0#8, 0#8] ++ List.replicate 16 0#8 ++ [0#8] ++ List.replicate 23 0#8 ++
      [0#8, 0#8] := rfl

theorem trunc_layer (layer : BitVec 32) : BitVec.truncate 8 layer = layer.extractLsb' 0 8 := by
  ext j hj; simp [BitVec.getElem_extractLsb']

theorem ext_app0 (a b : BitVec 64) : BitVec.extractLsb' 0 8 (a ++ b) = BitVec.setWidth 8 b := by
  ext j hj; simp [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append]; simp; omega

theorem zext_i (i : Nat) :
    BitVec.zeroExtend 8 (BitVec.ofNat 64 i) = (BitVec.ofNat 32 i).extractLsb' 0 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem hi_i (i k : Nat) (hi : i < 35) (hk : 8 ≤ k) :
    (BitVec.ofNat 32 i).extractLsb' k 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  have h2 : i < 2 ^ k := Nat.lt_of_lt_of_le (show i < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) hk)
  rw [h1, Nat.div_eq_of_lt h2]

theorem five_b : (5#32 : BitVec 32).extractLsb' 0 8 = 5#8 := by decide
theorem zero_b (k : Nat) : (0#32 : BitVec 32).extractLsb' k 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq; simp

end Harness.Sha2.SkBlocks16
