/-
sk_blocks::<16> (0x217f2c) after the loop: the chain call (0x218500..0x21852c), the 35 type-byte
stores, the copy to out and the epilogue (0x21852c..0x2185ec).
-/
import Harness.Sha2.SkBlocks16Loop
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16 Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- Bytes 0..9 of every block: layer and tree. -/
def preA (layer : BitVec 32) (tree : BitVec 64) : List (BitVec 8) :=
  [layer.extractLsb' 0 8,
   tree.extractLsb' 56 8, tree.extractLsb' 48 8, tree.extractLsb' 40 8, tree.extractLsb' 32 8,
   tree.extractLsb' 24 8, tree.extractLsb' 16 8, tree.extractLsb' 8 8, tree.extractLsb' 0 8]

/-- Bytes 10..64 of a short block. -/
def postC (kp w2 w3 : BitVec 32) (m : List (BitVec 8)) : List (BitVec 8) :=
  [kp.extractLsb' 24 8, kp.extractLsb' 16 8, kp.extractLsb' 8 8, kp.extractLsb' 0 8,
   w2.extractLsb' 24 8, w2.extractLsb' 16 8, w2.extractLsb' 8 8, w2.extractLsb' 0 8,
   w3.extractLsb' 24 8, w3.extractLsb' 16 8, w3.extractLsb' 8 8, w3.extractLsb' 0 8] ++
  m ++ [0x80#8] ++ List.replicate 23 0#8 ++ [0x03#8, 0x30#8]

theorem preA_length (layer : BitVec 32) (tree : BitVec 64) : (preA layer tree).length = 9 := rfl

theorem postC_length (kp w2 w3 : BitVec 32) (m : List (BitVec 8)) (hm : m.length = 16) :
    (postC kp w2 w3 m).length = 54 := by
  simp [postC, hm]

theorem blk_typ (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (m : List (BitVec 8)) :
    shortBlk (adc layer tree typ kp w2 w3) m =
      preA layer tree ++ [typ.extractLsb' 0 8] ++ postC kp w2 w3 m := by
  simp [shortBlk, adc_bytes, preA, postC]

/-- n blocks A ‖ b ‖ C i as cells, with the type byte b on its own. -/
def TB (B : BitVec 64) (A : List (BitVec 8)) (b : BitVec 8) (C : Nat → List (BitVec 8)) :
    Nat → SepProp
  | 0 => emp
  | n + 1 => TB B A b C n ∗ ((B + BitVec.ofNat 64 (64 * n)) ↦ₛ A) ∗
      ((B + BitVec.ofNat 64 (64 * n + 9)) ↦₈ b) ∗ ((B + BitVec.ofNat 64 (64 * n + 10)) ↦ₛ C n)

theorem tb_len (A : List (BitVec 8)) (b : BitVec 8) (C : Nat → List (BitVec 8))
    (hA : A.length = 9) (hC : ∀ i, (C i).length = 54) (n : Nat) :
    ((List.range n).flatMap (fun i => A ++ [b] ++ C i)).length = 64 * n :=
  flatMap_length64 _ (fun i => by simp [hA, hC]) n

theorem tb_eq (B : BitVec 64) (A : List (BitVec 8)) (b : BitVec 8) (C : Nat → List (BitVec 8))
    (hA : A.length = 9) (hC : ∀ i, (C i).length = 54) (n : Nat) :
    (B ↦ₛ (List.range n).flatMap (fun i => A ++ [b] ++ C i)) = TB B A b C n := by
  induction n with
  | zero => simp [TB]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, pointsToBytes_append, ih, tb_len A b C hA hC]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pointsToBytes_append,
      pointsToBytes_singleton, hA, List.length_append, List.length_singleton, TB]
    have h9 : B + BitVec.ofNat 64 (64 * n + 9) = B + BitVec.ofNat 64 (64 * n) + 9#64 := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have h10 : B + BitVec.ofNat 64 (64 * n + 10) =
        B + BitVec.ofNat 64 (64 * n) + BitVec.ofNat 64 (9 + 1) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [h9, h10]
    simp only [sepConj_assoc]

theorem onesL_length : onesL.length = 67 := by simp [onesL]
theorem zerosL_length : zerosL.length = 67 := by simp [zerosL]

theorem call_chain1 (h : subroutine_ok Harness.Text.textProg 0x2185f0#64 Chain16.chainSpec)
    (s : State) (stp bp : BitVec 64) (st : List (BitVec 32)) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp) (hx2 : s.readReg64 (.gpr 2#5) = 35#64)
    (hx3 : s.readReg64 (.gpr 3#5) = 0x2002f0#64) (hx4 : s.readReg64 (.gpr 4#5) = 67#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 0x200508#64) (hx6 : s.readReg64 (.gpr 6#5) = 67#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs zerosL onesL 35) ∗ Zeros ∗ Ones ∗ KTab ∗
          stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ Zeros ∗ Ones ∗ KTab ∗ stackFrameAt s.sp 816 ∗ F)
      post := by
  refine SepWP.call_subroutine_frame h
    (x := (stp, st, bp, bs, 35, 0x2002f0#64, zerosL, 0x200508#64, onesL))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain16.chainSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2, hx3, by rw [hx4, zerosL_length], hx5,
      by rw [hx6, onesL_length], hst, by rw [hbs], by rw [zerosL_length]; omega,
      by rw [onesL_length]; omega, by omega, by rw [zerosL_length]; omega,
      by rw [onesL_length]; omega⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Chain16.chainSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain16.chainSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Chain16.chainSpec, sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x218500: the chain call, one step from 0 on every block. -/
theorem tailA (hch : subroutine_ok Harness.Text.textProg 0x2185f0#64 Chain16.chainSpec)
    (s : State) (S seed : BitVec 64) (st : List (BitVec 32)) (hst : st.length = 8)
    (bs : List (BitVec 8)) (hbs : bs.length = 2240) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (hnext : ∀ s' : State, s'.pc = 0x21852c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 8#64) ↦₆₄ seed) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗
          ((S + 112#64) ↦ₛ chainOut st bs zerosL onesL 35) ∗ Zeros ∗ Ones ∗ KTab ∗
          stackFrameAt S 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 8#64) ↦₆₄ seed) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ ((S + 112#64) ↦ₛ bs) ∗
        Zeros ∗ Ones ∗ KTab ∗ stackFrameAt S 816 ∗ F) post := by
  have hcode := skb_hasCode
  subst hsp
  wp_sym_steps 11
  refine KeccakBin.Round.sepWP_of_pre_eq (P' := ((seed + 64#64) ↦ₛ enc32 st) ∗
    ((s.sp + 112#64) ↦ₛ bs) ∗ Zeros ∗ Ones ∗ KTab ∗ stackFrameAt s.sp 816 ∗
    (((s.sp + 8#64) ↦₆₄ seed) ∗ F)) (by ac_rfl) ?_
  refine call_chain1 hch _ _ _ st bs hst hbs _ 0x21852c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf h1 h2 h3 h4 hcs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cv⟩ := hcs
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf h1 h2 h3 (by rw [h4]; simp [wp_norm]) (by rw [cv]; simp [wp_norm]))
  simp only [wp_norm]
  ac_rfl

end Harness.Sha2.SkBlocks16
