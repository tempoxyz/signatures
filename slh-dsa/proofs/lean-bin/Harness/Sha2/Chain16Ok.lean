/-
chain_blocks_portable::<16> (0x2185f0): prologue, epilogue and the contract `chain_ok`.
-/
import Harness.Sha2.Chain16Outer
import Harness.Sha2.Chain16Spec
import Harness.Sha2.Sha256FromOk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem cpro (s : State) (S stp bp c3 c5 : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32)
    (n lS lE : Nat) (hn : n < 2 ^ 32) (hnS : n ≤ lS) (hnE : n ≤ lE) (hlS : lS < 2 ^ 61)
    (hlE : lE < 2 ^ 61) (o08 o10 o18 o30 : BitVec 64) (o3c o40 o44 o48 o4c o50 o54 o58 : BitVec 32)
    (e2c0 e29 e30 e28 e27 e26 e25 e24 e23 e22 e21 e20 e19 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hS : S = s.sp - 816#64)
    (hx0 : s.readReg64 (.gpr 0#5) = stp) (hx1 : s.readReg64 (.gpr 1#5) = bp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 n) (hx3 : s.readReg64 (.gpr 3#5) = c3)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 lS) (hx5 : s.readReg64 (.gpr 5#5) = c5)
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 lE)
    (hz : n = 0 → ∀ s1 : State, s1.pc = 0x218bec#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = S → calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((S + 0x2c0#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗ ((S + 0x2d0#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((S + 0x2d8#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((S + 0x2e0#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗ ((S + 0x2e8#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗ ((S + 0x2f0#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((S + 0x2f8#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗ ((S + 0x300#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((S + 0x308#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((S + 0x310#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((S + 0x318#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗ ((S + 0x320#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((S + 0x328#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         ((S + 0x8#64) ↦₆₄ o08) ∗ ((S + 0x10#64) ↦₆₄ o10) ∗ ((S + 0x18#64) ↦₆₄ o18) ∗
         ((S + 0x30#64) ↦₆₄ o30) ∗ ((S + 0x3c#64) ↦₃₂ o3c) ∗ ((S + 0x40#64) ↦₃₂ o40) ∗
         ((S + 0x44#64) ↦₃₂ o44) ∗ ((S + 0x48#64) ↦₃₂ o48) ∗ ((S + 0x4c#64) ↦₃₂ o4c) ∗
         ((S + 0x50#64) ↦₃₂ o50) ∗ ((S + 0x54#64) ↦₃₂ o54) ∗ ((S + 0x58#64) ↦₃₂ o58) ∗
         (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
         ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗ ((stp + 28#64) ↦₃₂ a7) ∗ F) post)
    (hnz : n ≠ 0 → ∀ s1 : State, s1.pc = 0x218748#64 → s1.status = .Running →
      s1.spAligned = true → s1.sp = S → s1.readReg64 (.gpr 11#5) = bp →
      s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 0 → s1.readReg64 (.gpr 3#5) = c3 →
      s1.readReg64 (.gpr 5#5) = c5 → s1.readReg64 (.gpr 24#5) = S + 0x1c0#64 →
      s1.readReg64 (.gpr 20#5) = S + 0xc0#64 → s1.readReg64 (.gpr 23#5) = 0x200708#64 →
      calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((S + 0x2c0#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗ ((S + 0x2d0#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((S + 0x2d8#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((S + 0x2e0#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗ ((S + 0x2e8#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗ ((S + 0x2f0#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((S + 0x2f8#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗ ((S + 0x300#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((S + 0x308#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((S + 0x310#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((S + 0x318#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗ ((S + 0x320#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((S + 0x328#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         ((S + 0x8#64) ↦₆₄ bp) ∗ ((S + 0x10#64) ↦₆₄ c3) ∗ ((S + 0x18#64) ↦₆₄ c5) ∗
         ((S + 0x30#64) ↦₆₄ BitVec.ofNat 64 n) ∗ ((S + 0x3c#64) ↦₃₂ a1) ∗ ((S + 0x40#64) ↦₃₂ a2) ∗
         ((S + 0x44#64) ↦₃₂ a3) ∗ ((S + 0x48#64) ↦₃₂ a0) ∗ ((S + 0x4c#64) ↦₃₂ a7) ∗
         ((S + 0x50#64) ↦₃₂ a6) ∗ ((S + 0x54#64) ↦₃₂ a5) ∗ ((S + 0x58#64) ↦₃₂ a4) ∗
         (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
         ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗ ((stp + 28#64) ↦₃₂ a7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 0x2c0#64) ↦₆₄ e2c0) ∗ ((S + 0x2d0#64) ↦₆₄ e29) ∗ ((S + 0x2d8#64) ↦₆₄ e30) ∗
         ((S + 0x2e0#64) ↦₆₄ e28) ∗ ((S + 0x2e8#64) ↦₆₄ e27) ∗ ((S + 0x2f0#64) ↦₆₄ e26) ∗
         ((S + 0x2f8#64) ↦₆₄ e25) ∗ ((S + 0x300#64) ↦₆₄ e24) ∗ ((S + 0x308#64) ↦₆₄ e23) ∗
         ((S + 0x310#64) ↦₆₄ e22) ∗ ((S + 0x318#64) ↦₆₄ e21) ∗ ((S + 0x320#64) ↦₆₄ e20) ∗
         ((S + 0x328#64) ↦₆₄ e19) ∗
       ((S + 0x8#64) ↦₆₄ o08) ∗ ((S + 0x10#64) ↦₆₄ o10) ∗ ((S + 0x18#64) ↦₆₄ o18) ∗
         ((S + 0x30#64) ↦₆₄ o30) ∗ ((S + 0x3c#64) ↦₃₂ o3c) ∗ ((S + 0x40#64) ↦₃₂ o40) ∗
         ((S + 0x44#64) ↦₃₂ o44) ∗ ((S + 0x48#64) ↦₃₂ o48) ∗ ((S + 0x4c#64) ↦₃₂ o4c) ∗
         ((S + 0x50#64) ↦₃₂ o50) ∗ ((S + 0x54#64) ↦₃₂ o54) ∗ ((S + 0x58#64) ↦₃₂ o58) ∗
       (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
         ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗ ((stp + 28#64) ↦₃₂ a7) ∗ F) post := by
  have hcode := chain_hasCode
  have h1 := ult_iff lS n (by omega) (by omega)
  have h2 := ult_iff lE n (by omega) (by omega)
  have h3 : decide (lS < n) = false := by simp; omega
  have h4 : decide (lE < n) = false := by simp; omega
  subst hS hx0 hx1 hx3 hx5
  by_cases hn0 : n = 0
  · subst hn0
    wp_sym_steps 13
    refine hz rfl _ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
    · simp [wp_norm]
    · simp [wp_norm]
  · have h5 : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h6 : (BitVec.ofNat 64 n == 0#64) = false := by simpa using h5
    wp_sym_steps 31
    refine hnz hn0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
      | simp [wp_norm, hrun]
    all_goals done

set_option maxHeartbeats 16000000 in
theorem cepi (s : State) (S vD v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218bec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S + 816#64 → s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 → s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 → s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 → s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 → s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 → s'.readReg64 (.gpr 29#5) = v29 →
      (calleeSavedVRegs s').1 = vD → (calleeSavedVRegs s').2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target s' (((S + 0x2c0#64) ↦₆₄ vD) ∗ ((S + 0x2d0#64) ↦₆₄ v29) ∗ ((S + 0x2d8#64) ↦₆₄ v30) ∗
         ((S + 0x2e0#64) ↦₆₄ v28) ∗ ((S + 0x2e8#64) ↦₆₄ v27) ∗ ((S + 0x2f0#64) ↦₆₄ v26) ∗
         ((S + 0x2f8#64) ↦₆₄ v25) ∗ ((S + 0x300#64) ↦₆₄ v24) ∗ ((S + 0x308#64) ↦₆₄ v23) ∗
         ((S + 0x310#64) ↦₆₄ v22) ∗ ((S + 0x318#64) ↦₆₄ v21) ∗ ((S + 0x320#64) ↦₆₄ v20) ∗
         ((S + 0x328#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((S + 0x2c0#64) ↦₆₄ vD) ∗ ((S + 0x2d0#64) ↦₆₄ v29) ∗ ((S + 0x2d8#64) ↦₆₄ v30) ∗
         ((S + 0x2e0#64) ↦₆₄ v28) ∗ ((S + 0x2e8#64) ↦₆₄ v27) ∗ ((S + 0x2f0#64) ↦₆₄ v26) ∗
         ((S + 0x2f8#64) ↦₆₄ v25) ∗ ((S + 0x300#64) ↦₆₄ v24) ∗ ((S + 0x308#64) ↦₆₄ v23) ∗
         ((S + 0x310#64) ↦₆₄ v22) ∗ ((S + 0x318#64) ↦₆₄ v21) ∗ ((S + 0x320#64) ↦₆₄ v20) ∗
         ((S + 0x328#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := chain_hasCode
  subst hsp
  wp_sym_steps 9
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (unfold State.spAligned at *; simp only [wp_norm]; revert hal; bv_bits)
    | simp [wp_norm, hrun]
    | simp [wp_norm, calleeSavedVRegs, VRegFile.calleeSaved]
  all_goals done

theorem chainOut_zero (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    chainOut st bs sL eL 0 = [] := by simp [chainOut]

theorem chainOut_zero_app (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    chainOut st bs sL eL 0 ++ bs.drop (64 * 0) = bs := by simp [chainOut]

theorem frame816 (sp : BitVec 64) :
    stackFrameAt sp 816 =
      memRegion (sp - 816#64) 8 ∗
      memRegion (sp - 816#64 + 8#64) 8 ∗
      memRegion (sp - 816#64 + 16#64) 8 ∗
      memRegion (sp - 816#64 + 24#64) 8 ∗
      memRegion (sp - 816#64 + 32#64) 8 ∗
      memRegion (sp - 816#64 + 40#64) 8 ∗
      memRegion (sp - 816#64 + 48#64) 8 ∗
      memRegion (sp - 816#64 + 56#64) 4 ∗
      memRegion (sp - 816#64 + 60#64) 4 ∗
      memRegion (sp - 816#64 + 64#64) 4 ∗
      memRegion (sp - 816#64 + 68#64) 4 ∗
      memRegion (sp - 816#64 + 72#64) 4 ∗
      memRegion (sp - 816#64 + 76#64) 4 ∗
      memRegion (sp - 816#64 + 80#64) 4 ∗
      memRegion (sp - 816#64 + 84#64) 4 ∗
      memRegion (sp - 816#64 + 88#64) 4 ∗
      memRegion (sp - 816#64 + 92#64) 4 ∗
      memRegion (sp - 816#64 + 96#64) 8 ∗
      memRegion (sp - 816#64 + 104#64) 8 ∗
      memRegion (sp - 816#64 + 112#64) 8 ∗
      memRegion (sp - 816#64 + 120#64) 8 ∗
      memRegion (sp - 816#64 + 128#64) 12 ∗
      memRegion (sp - 816#64 + 140#64) 4 ∗
      memRegion (sp - 816#64 + 144#64) 8 ∗
      memRegion (sp - 816#64 + 152#64) 8 ∗
      memRegion (sp - 816#64 + 160#64) 8 ∗
      memRegion (sp - 816#64 + 168#64) 8 ∗
      memRegion (sp - 816#64 + 176#64) 8 ∗
      memRegion (sp - 816#64 + 184#64) 8 ∗
      memRegion (sp - 816#64 + 192#64) 256 ∗
      memRegion (sp - 816#64 + 448#64) 256 ∗
      memRegion (sp - 816#64 + 704#64) 8 ∗
      memRegion (sp - 816#64 + 712#64) 4 ∗
      memRegion (sp - 816#64 + 716#64) 4 ∗
      memRegion (sp - 816#64 + 720#64) 8 ∗
      memRegion (sp - 816#64 + 728#64) 8 ∗
      memRegion (sp - 816#64 + 736#64) 8 ∗
      memRegion (sp - 816#64 + 744#64) 8 ∗
      memRegion (sp - 816#64 + 752#64) 8 ∗
      memRegion (sp - 816#64 + 760#64) 8 ∗
      memRegion (sp - 816#64 + 768#64) 8 ∗
      memRegion (sp - 816#64 + 776#64) 8 ∗
      memRegion (sp - 816#64 + 784#64) 8 ∗
      memRegion (sp - 816#64 + 792#64) 8 ∗
      memRegion (sp - 816#64 + 800#64) 8 ∗
      memRegion (sp - 816#64 + 808#64) 8 := by
  rw [stackFrameAt_eq_memRegion sp 816 (by decide)]
  generalize sp - BitVec.ofNat 64 816 = S
  rw [cut0 S 8 816 808 rfl (by decide) (by decide),
    cut S 8 8 808 16 800 rfl rfl (by decide) (by decide),
    cut S 16 8 800 24 792 rfl rfl (by decide) (by decide),
    cut S 24 8 792 32 784 rfl rfl (by decide) (by decide),
    cut S 32 8 784 40 776 rfl rfl (by decide) (by decide),
    cut S 40 8 776 48 768 rfl rfl (by decide) (by decide),
    cut S 48 8 768 56 760 rfl rfl (by decide) (by decide),
    cut S 56 4 760 60 756 rfl rfl (by decide) (by decide),
    cut S 60 4 756 64 752 rfl rfl (by decide) (by decide),
    cut S 64 4 752 68 748 rfl rfl (by decide) (by decide),
    cut S 68 4 748 72 744 rfl rfl (by decide) (by decide),
    cut S 72 4 744 76 740 rfl rfl (by decide) (by decide),
    cut S 76 4 740 80 736 rfl rfl (by decide) (by decide),
    cut S 80 4 736 84 732 rfl rfl (by decide) (by decide),
    cut S 84 4 732 88 728 rfl rfl (by decide) (by decide),
    cut S 88 4 728 92 724 rfl rfl (by decide) (by decide),
    cut S 92 4 724 96 720 rfl rfl (by decide) (by decide),
    cut S 96 8 720 104 712 rfl rfl (by decide) (by decide),
    cut S 104 8 712 112 704 rfl rfl (by decide) (by decide),
    cut S 112 8 704 120 696 rfl rfl (by decide) (by decide),
    cut S 120 8 696 128 688 rfl rfl (by decide) (by decide),
    cut S 128 12 688 140 676 rfl rfl (by decide) (by decide),
    cut S 140 4 676 144 672 rfl rfl (by decide) (by decide),
    cut S 144 8 672 152 664 rfl rfl (by decide) (by decide),
    cut S 152 8 664 160 656 rfl rfl (by decide) (by decide),
    cut S 160 8 656 168 648 rfl rfl (by decide) (by decide),
    cut S 168 8 648 176 640 rfl rfl (by decide) (by decide),
    cut S 176 8 640 184 632 rfl rfl (by decide) (by decide),
    cut S 184 8 632 192 624 rfl rfl (by decide) (by decide),
    cut S 192 256 624 448 368 rfl rfl (by decide) (by decide),
    cut S 448 256 368 704 112 rfl rfl (by decide) (by decide),
    cut S 704 8 112 712 104 rfl rfl (by decide) (by decide),
    cut S 712 4 104 716 100 rfl rfl (by decide) (by decide),
    cut S 716 4 100 720 96 rfl rfl (by decide) (by decide),
    cut S 720 8 96 728 88 rfl rfl (by decide) (by decide),
    cut S 728 8 88 736 80 rfl rfl (by decide) (by decide),
    cut S 736 8 80 744 72 rfl rfl (by decide) (by decide),
    cut S 744 8 72 752 64 rfl rfl (by decide) (by decide),
    cut S 752 8 64 760 56 rfl rfl (by decide) (by decide),
    cut S 760 8 56 768 48 rfl rfl (by decide) (by decide),
    cut S 768 8 48 776 40 rfl rfl (by decide) (by decide),
    cut S 776 8 40 784 32 rfl rfl (by decide) (by decide),
    cut S 784 8 32 792 24 rfl rfl (by decide) (by decide),
    cut S 792 8 24 800 16 rfl rfl (by decide) (by decide),
    cut S 800 8 16 808 8 rfl rfl (by decide) (by decide)]

theorem close816 (sp : BitVec 64) (o08 o10 o18 o20 o28 o30 o60 o68 o70 o78 o90 o98 oa0 oa8 ob0 ob8 e2c0 e29 e30 e28 e27 e26 e25 e24 e23 e22 e21 e20 e19 : BitVec 64) (o3c o40 o44 o48 o4c o50 o54 o58 o5c o8c o2c8 o2cc : BitVec 32)
    (Q : SepProp) :
    memRegion (sp - 816#64) 8 ∗
      ((sp - 816#64 + 8#64) ↦₆₄ o08) ∗
      ((sp - 816#64 + 16#64) ↦₆₄ o10) ∗
      ((sp - 816#64 + 24#64) ↦₆₄ o18) ∗
      ((sp - 816#64 + 32#64) ↦₆₄ o20) ∗
      ((sp - 816#64 + 40#64) ↦₆₄ o28) ∗
      ((sp - 816#64 + 48#64) ↦₆₄ o30) ∗
      memRegion (sp - 816#64 + 56#64) 4 ∗
      ((sp - 816#64 + 60#64) ↦₃₂ o3c) ∗
      ((sp - 816#64 + 64#64) ↦₃₂ o40) ∗
      ((sp - 816#64 + 68#64) ↦₃₂ o44) ∗
      ((sp - 816#64 + 72#64) ↦₃₂ o48) ∗
      ((sp - 816#64 + 76#64) ↦₃₂ o4c) ∗
      ((sp - 816#64 + 80#64) ↦₃₂ o50) ∗
      ((sp - 816#64 + 84#64) ↦₃₂ o54) ∗
      ((sp - 816#64 + 88#64) ↦₃₂ o58) ∗
      ((sp - 816#64 + 92#64) ↦₃₂ o5c) ∗
      ((sp - 816#64 + 96#64) ↦₆₄ o60) ∗
      ((sp - 816#64 + 104#64) ↦₆₄ o68) ∗
      ((sp - 816#64 + 112#64) ↦₆₄ o70) ∗
      ((sp - 816#64 + 120#64) ↦₆₄ o78) ∗
      memRegion (sp - 816#64 + 128#64) 12 ∗
      ((sp - 816#64 + 140#64) ↦₃₂ o8c) ∗
      ((sp - 816#64 + 144#64) ↦₆₄ o90) ∗
      ((sp - 816#64 + 152#64) ↦₆₄ o98) ∗
      ((sp - 816#64 + 160#64) ↦₆₄ oa0) ∗
      ((sp - 816#64 + 168#64) ↦₆₄ oa8) ∗
      ((sp - 816#64 + 176#64) ↦₆₄ ob0) ∗
      ((sp - 816#64 + 184#64) ↦₆₄ ob8) ∗
      memRegion (sp - 816#64 + 192#64) 256 ∗
      memRegion (sp - 816#64 + 448#64) 256 ∗
      ((sp - 816#64 + 704#64) ↦₆₄ e2c0) ∗
      ((sp - 816#64 + 712#64) ↦₃₂ o2c8) ∗
      ((sp - 816#64 + 716#64) ↦₃₂ o2cc) ∗
      ((sp - 816#64 + 720#64) ↦₆₄ e29) ∗
      ((sp - 816#64 + 728#64) ↦₆₄ e30) ∗
      ((sp - 816#64 + 736#64) ↦₆₄ e28) ∗
      ((sp - 816#64 + 744#64) ↦₆₄ e27) ∗
      ((sp - 816#64 + 752#64) ↦₆₄ e26) ∗
      ((sp - 816#64 + 760#64) ↦₆₄ e25) ∗
      ((sp - 816#64 + 768#64) ↦₆₄ e24) ∗
      ((sp - 816#64 + 776#64) ↦₆₄ e23) ∗
      ((sp - 816#64 + 784#64) ↦₆₄ e22) ∗
      ((sp - 816#64 + 792#64) ↦₆₄ e21) ∗
      ((sp - 816#64 + 800#64) ↦₆₄ e20) ∗
      ((sp - 816#64 + 808#64) ↦₆₄ e19) ∗ Q ⊢
    stackFrameAt sp 816 ∗ Q := by
  have p := pointsTo64_entails_memRegion
  rw [frame816]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono_right (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono_right (sepConj_mono (p32 _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono (p _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (Entails.refl _))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem chain_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2185f0#64 chainSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨stp, st, bp, bs, n, c3, sL, c5, eL⟩ R s0 hpc hrun hpre hal
  simp only [chainSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hst, hbs, hnS, hnE, hn, hlS, hlE⟩, hm⟩ := hpre
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list8 st hst
  refine ⟨_, hm, ?_⟩
  clear hm
  rw [frame816, enc32_cells8]
  rw [memRegion_eight (s0.sp - 816#64 + 8#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o08 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 16#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o10 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 24#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o18 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 32#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o20 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 40#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o28 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 48#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o30 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 60#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o3c => ?_
  rw [memRegion_four (s0.sp - 816#64 + 64#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o40 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 68#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o44 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 72#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o48 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 76#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o4c => ?_
  rw [memRegion_four (s0.sp - 816#64 + 80#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o50 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 84#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o54 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 88#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o58 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 92#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o5c => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 96#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o60 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 104#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o68 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 112#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o70 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 120#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o78 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 140#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o8c => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 144#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o90 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 152#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o98 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 160#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun oa0 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 168#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun oa8 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 176#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun ob0 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 184#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun ob8 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 704#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e2c0 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 712#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o2c8 => ?_
  rw [memRegion_four (s0.sp - 816#64 + 716#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o2cc => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 720#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e29 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 728#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e30 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 736#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e28 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 744#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e27 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 752#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e26 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 760#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e25 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 768#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e24 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 776#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e23 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 784#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e22 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 792#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e21 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 800#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e20 => ?_
  rw [memRegion_eight (s0.sp - 816#64 + 808#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e19 => ?_
  refine Sched.pre_eq (Eq.symm (by sep_frame)) (cpro s0 (s0.sp - 816#64) stp bp c3 c5 a0 a1 a2 a3 a4 a5 a6 a7 n sL.length
    eL.length hn hnS hnE hlS hlE o08 o10 o18 o30 o3c o40 o44 o48 o4c o50 o54 o58
    e2c0 e29 e30 e28 e27 e26 e25 e24 e23 e22 e21 e20 e19 _ _ _ hpc hrun hal rfl hx0 hx1 hx2 hx3 hx4
    hx5 hx6 ?_ ?_)
  · intro hn0 s1 h1pc h1run h1al h1sp h1v
    subst hn0
    have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
    subst hb0
    refine Sched.pre_eq (Eq.symm (by sep_frame)) (cepi s1 (s0.sp - 816#64) (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) _ _ _ h1pc h1run
      h1al h1sp ?_)
    intro s' h3pc h3run h3al h3sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv1 hv2
    refine SepWP.done h3pc h3run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [chainSpec]
      rw [enc32_cells8, chainOut_zero]
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans (close816 s0.sp o08 o10 o18 o20 o28 o30 o60 o68 o70 o78 o90 o98 oa0 oa8 ob0 ob8 (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) o3c o40 o44 o48 o4c o50 o54 o58 o5c o8c o2c8 o2cc (((stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
          ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
          ((stp + 28#64) ↦₃₂ a7)) ∗ (bp ↦ₛ ([] : List (BitVec 8))) ∗ (c3 ↦ᵣ enc32 sL) ∗ (c5 ↦ᵣ enc32 eL) ∗ KTab))
        (Entails.of_eq ?_))
      · sep_frame
      · sep_frame
    · rw [h3sp]; exact BitVec.sub_add_cancel _ _
    · refine ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, Prod.ext ?_ (hv2.trans (congrArg Prod.snd h1v))⟩
      rw [hv1]; simp [calleeSavedVRegs, VRegFile.calleeSaved, State.readVReg128]
  · intro hn0 s1 h1pc h1run h1al h1sp h1x11 h1x1 h1x3 h1x5 h1x24 h1x20 h1x23 h1v
    refine Sched.pre_eq (Eq.symm (by unfold CMem; rw [chainOut_zero_app]; sep_frame))
      (oloop hms hmc (s0.sp - 816#64) bp c3 c5 a0 a1 a2 a3 a4 a5 a6 a7 bs sL eL n hbs hnS hnE hn _ _ _ (n - 1) 0 s1
        o8c o5c o2c8 o2cc o20 o28 o60 o68 o70 o78 oa0 oa8 ob0 ob8 o90 o98 (by omega) h1pc h1run
        h1al h1sp h1x11 h1x1 h1x3 h1x5 h1x24 h1x20 h1x23 ?_)
    intro s2 k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 h2pc h2run h2al h2sp h2kr
    refine Sched.pre_eq (Eq.symm (by unfold CMem; sep_frame)) (cepi s2 (s0.sp - 816#64) (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) _ _ _
      h2pc h2run h2al h2sp ?_)
    intro s' h3pc h3run h3al h3sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv1 hv2
    refine SepWP.done h3pc h3run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [chainSpec]
      rw [enc32_cells8]
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans (close816 s0.sp bp c3 c5 k20 k28 (BitVec.ofNat 64 n) k60 k68 k70 k78 k90 k98 ka0 ka8 kb0 kb8 (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) a1 a2 a3 a0 a7 a6 a5 a4 k5c k8c k2c8 k2cc (((stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
          ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
          ((stp + 28#64) ↦₃₂ a7)) ∗ (bp ↦ₛ chainOut [a0, a1, a2, a3, a4, a5, a6, a7] bs sL eL n) ∗ (c3 ↦ᵣ enc32 sL) ∗ (c5 ↦ᵣ enc32 eL) ∗ KTab))
        (Entails.of_eq ?_))
      · sep_frame
      · sep_frame
    · rw [h3sp]; exact BitVec.sub_add_cancel _ _
    · refine ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, Prod.ext ?_ (hv2.trans (h2kr.2.trans (congrArg Prod.snd h1v)))⟩
      rw [hv1]; simp [calleeSavedVRegs, VRegFile.calleeSaved, State.readVReg128]

/-- The statement the coordinator asked for. -/
theorem chainOk : ChainOk := chain_ok

end Harness.Sha2.Chain16
