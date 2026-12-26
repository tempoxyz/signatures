/-
Shared pieces for thash_values::<16> (0x2190c0), the SHA2 T_35 of n = 16 WOTS+ key
generation: the two extra ushl count tables it reads, the 22 bytes of ADRSc one by one, and the
640-byte padded buffer it hashes from the seed state (padFrom 64 of ADRSc ‖ v_0 ‖ … ‖ v_34).
-/
import Harness.Sha2.ThashVals16Code
import Harness.Sha2.Kg16Math
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude
open ProofLib.ProgramReflection

/-- The two ushl count tables at 0x200250 and 0x200270 that Harness.Adrs.Tables leaves out. -/
abbrev Tab2 : SepProp :=
  (0x200250#64 ↦₆₄ᵣ 0x0#64) ∗ (0x200258#64 ↦₆₄ᵣ 0xfffffff0fffffff8#64) ∗
  (0x200270#64 ↦₆₄ᵣ 0x00000000ffffffe8#64) ∗ (0x200278#64 ↦₆₄ᵣ 0xfffffff0fffffff8#64)

/-- The tables' words are the ELF's bytes (.rodata is at file offset 0x190, address
0x200190). -/
theorem tab2_eq_elf :
    (Harness.elfBytes.drop 0x250).take 16 =
      unpack64 0x0#64 ++ unpack64 0xfffffff0fffffff8#64 ∧
    (Harness.elfBytes.drop 0x270).take 16 =
      unpack64 0x00000000ffffffe8#64 ++ unpack64 0xfffffff0fffffff8#64 := by
  refine ⟨?_, ?_⟩ <;> rfl_kernel

/-! ## ADRSc byte by byte -/

/-- ADRSc of the Rust fields, one byte at a time. -/
theorem adc_eq (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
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

/-! ## The values and the padded buffer -/

/-- Bytes 22..38 of block i: the chain value v_i. -/
def val (bs : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  ((Spec.SHA256.blockAt bs i).drop 22).take 16

/-- v_0 ‖ … ‖ v_(k-1). -/
def vpre (bs : List (BitVec 8)) (k : Nat) : List (BitVec 8) :=
  (List.range k).flatMap (val bs)

theorem valsMsg_eq (ac bs : List (BitVec 8)) : valsMsg ac bs = ac ++ vpre bs 35 := rfl

theorem vpre_zero (bs : List (BitVec 8)) : vpre bs 0 = [] := rfl

theorem vpre_succ (bs : List (BitVec 8)) (k : Nat) : vpre bs (k + 1) = vpre bs k ++ val bs k := by
  simp [vpre, List.range_succ, List.flatMap_append]

theorem val_eq (bs : List (BitVec 8)) (i : Nat) : val bs i = (bs.drop (64 * i + 22)).take 16 := by
  simp only [val, Spec.SHA256.blockAt, List.drop_take, List.drop_drop, List.take_take]
  rfl

theorem val_length (bs : List (BitVec 8)) (hbs : bs.length = 2240) (i : Nat) (hi : i < 35) :
    (val bs i).length = 16 := by
  rw [val_eq]; simp only [List.length_take, List.length_drop, hbs]; omega

theorem vpre_length (bs : List (BitVec 8)) (hbs : bs.length = 2240) :
    ∀ k, k ≤ 35 → (vpre bs k).length = 16 * k
  | 0, _ => rfl
  | k + 1, h => by
    rw [vpre_succ, List.length_append, vpre_length bs hbs k (by omega), val_length bs hbs k (by omega)]
    omega

/-- The 640 bytes thash_values hashes from the seed state. -/
def buf (ac bs : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ vpre bs 35 ++ [0x80#8] ++ List.replicate 55 0#8 ++ [0x14#8, 0x30#8]

theorem toByte5168 : Spec.toByte (8 * (64 + 582)) 8 = List.replicate 6 0#8 ++ [0x14#8, 0x30#8] := by
  decide

theorem padFrom_vals (ac bs : List (BitVec 8)) (hac : ac.length = 22) (hbs : bs.length = 2240) :
    padFrom 64 (valsMsg ac bs) = buf ac bs := by
  have hv := vpre_length bs hbs 35 (Nat.le_refl _)
  simp only [padFrom, buf, valsMsg_eq, List.length_append, hac, hv, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceSub]
  rw [toByte5168, show List.replicate 55 (0#8) = List.replicate 49 0#8 ++ List.replicate 6 0#8 from
    by decide]
  simp only [List.append_assoc]

theorem buf_length (ac bs : List (BitVec 8)) (hac : ac.length = 22) (hbs : bs.length = 2240) :
    (buf ac bs).length = 640 := by
  have hv := vpre_length bs hbs 35 (Nat.le_refl _)
  simp [buf, hac, hv]

/-- What thash_values writes: the first 16 bytes of the digest after the ten blocks. -/
theorem result_eq (st : List (BitVec 32)) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 2240) :
    sha256From st 64 (valsMsg ac bs) = digest (foldB st (buf ac bs) 10) := by
  simp only [sha256From, padFrom_vals ac bs hac hbs, buf_length ac bs hac hbs]

end Harness.Sha2.ThashVals16
