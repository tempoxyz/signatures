/-
The recursive case of `xmss_node_with::<Sha2, 16>` (`z + 1`, 0x218c2c): the two children into
`sp` and `sp + 16`, then `thash_pair` into `out` under a `TREE` address at `sp + 32`.
-/
import Harness.Sha2.Xmss16Calls
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Xmss16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option linter.unusedSimpArgs false

/-- `bfi w2, w25, #1, #31` on `w2 = 1`: the right child's index. -/
theorem bfi_eq (v : BitVec 64) :
    BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (1#64 ||| (BitVec.setWidth 64 (BitVec.setWidth 32 v) &&& 2147483647#64) <<< 1))) =
    (BitVec.truncate 32 v <<< 1) ||| 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_one]
  by_cases h0 : j = 0
  · simp [h0]
  · have hc : (2147483647#32).getLsbD (j - 1) = true := by
      rw [show (2147483647#32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp; omega
    simp [h0, hc, hj, show j - 1 < 32 by omega]

theorem frame_split (sp : BitVec 64) (z : Nat) (hz : z < 32) :
    stackFrameAt sp (xFrame z) = stackFrameAt sp 416 ∗ stackFrameAt (sp - BitVec.ofNat 64 416) (xFrame z - 416) := by
  have e : xFrame z = 416 + (xFrame z - 416) := by simp only [xFrame, wotsFrame, skbFrame]; omega
  conv => lhs; rw [e]
  exact stackFrameAt_split sp 416 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem xrec (z : Nat) (hz : z + 1 < 32)
    (ih : subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z))
    (hp : subroutine_ok Harness.Text.textProg 0x219664#64 ThashPair16.thashPairSpec)
    (s : State) (sk pk : List (BitVec 8)) (hsk : sk.length = 16)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218c2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 (z + 1))
    (hnext : ∀ s' : State, s'.pc = 0x218cb4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KX s s' →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 0#5) ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) (z + 1) ((s.readReg64 (.gpr 2#5)).truncate 32)) ∗
         (s.sp ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) z ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1)) ∗
         ((s.sp + 16#64) ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) z (((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) ||| 1#32)) ∗
         Ad (s.sp + 32#64) ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) 2#32
           0#32 (BitVec.ofNat 32 (z + 1)) ((s.readReg64 (.gpr 2#5)).truncate 32) ∗
         ((s.readReg64 (.gpr 4#5) + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
         RoX ∗ stackFrameAt s.sp (xFrame z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 0#5)) 16 ∗ memRegion s.sp 16 ∗ memRegion (s.sp + 16#64) 16 ∗
       Ad (s.sp + 32#64) o1 o0 o2 o3 o4 o5 ∗
       ((s.readReg64 (.gpr 4#5) + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
       RoX ∗ stackFrameAt s.sp (xFrame z) ∗ F) post := by
  have hcode := xmss_hasCode
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (call_xmss z ih _ s.sp (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) sk pk ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) hsk (by omega)
    (memRegion (s.readReg64 (.gpr 0#5)) 16 ∗ memRegion (s.sp + 16#64) 16 ∗
      Ad (s.sp + 32#64) o1 o0 o2 o3 o4 o5 ∗ F)
    0x218c5c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    all_goals omega
  · simp only [wp_norm]
    have h3 := congrArg BitVec.toNat hx3
    apply BitVec.eq_of_toNat_eq
    simp at h3 ⊢
    omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  have hk1 := keep_cs hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_xmss z ih _ (s.sp + 16#64) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) sk pk ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) (((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1) ||| 1#32) hsk (by omega)
    ((s.sp ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32)
        (s.readReg64 (.gpr 5#5)) z ((s.readReg64 (.gpr 2#5)).truncate 32 <<< 1)) ∗
      memRegion (s.readReg64 (.gpr 0#5)) 16 ∗ Ad (s.sp + 32#64) o1 o0 o2 o3 o4 o5 ∗ F)
    0x218c80#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  · simp [wp_norm, c20]
  · simp only [wp_norm, c25]; exact bfi_eq _
  · simp only [wp_norm, c24]
    have h3 := congrArg BitVec.toNat hx3
    apply BitVec.eq_of_toNat_eq
    simp at h3 ⊢
    omega
  · simp [wp_norm, c21]
  · simp [wp_norm, c22]
  · simp [wp_norm, c23]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have hk2 := keep_cs hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  simp only [wp_norm]
  simp only [RoX, RoW, TreeTyp, Ad, hsp1]
  rw [frame_split s.sp z (by omega)]
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (call_pair hp _ (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 4#5))
    (s.sp + 32#64) s.sp (s.sp + 16#64) (seedSt pk) ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) 2#32 0#32
    (BitVec.ofNat 32 (z + 1)) ((s.readReg64 (.gpr 2#5)).truncate 32) (xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) z (((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1))
    (xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) z ((((s.readReg64 (.gpr 2#5)).truncate 32) <<< 1) ||| 1#32)) (seedSt_length pk)
    (xmssS_length _ _ _ _ _ _) (xmssS_length _ _ _ _ _ _)
    ((s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ (0x2001c8#64 ↦₆₄ᵣ 2#64) ∗ Harness.Adrs.Tables ∗
      ThashVals16.Tab2 ∗ Zeros ∗ Fifteens ∗ Ones ∗
      stackFrameAt (s.sp - BitVec.ofNat 64 416) (xFrame z - 416) ∗ F)
    0x218cb4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Ad, hsp1, hsp2, hx3, c22, RoX, RoW, TreeTyp, BitVec.truncate_eq_setWidth]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm, hsp2, hsp1] using hal2
  · simp [wp_norm]
  · simp [wp_norm, d19, c19]
  · simp [wp_norm, d21, c21]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hsp2, hsp1]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  have hk3 := keep_cs hcs3
  refine sepWP_of_pre_eq ?_ (hnext s3 hpc3 hrun3 hal3 ?_ ?_)
  · rw [frame_split s.sp z (by omega)]
    simp only [xmssS, RoX, RoW, TreeTyp, wp_norm, hsp2, hsp1]
    ac_rfl
  · rw [hsp3]; simp [wp_norm, hsp2, hsp1]
  · have kstep : ∀ (a b : State), (∀ r ∈ KX, b.readReg64 (.gpr r) = a.readReg64 (.gpr r)) →
        b.readReg64 Reg.fp = a.readReg64 Reg.fp → calleeSavedVRegs b = calleeSavedVRegs a →
        KeepRegs KX a b := fun a b h1 h2 h3 => ⟨h1, h2, h3⟩
    refine KeepRegs.trans (KeepRegs.trans (KeepRegs.trans (KeepRegs.trans (KeepRegs.trans
      (kstep _ _ ?_ ?_ ?_) hk1) (kstep _ _ ?_ ?_ ?_)) hk2) (kstep _ _ ?_ ?_ ?_)) hk3
    all_goals first
      | (intro r hr; simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with h | h | h <;> subst h <;> simp [wp_norm])
      | simp [wp_norm]

end Harness.Sha2.Xmss16
