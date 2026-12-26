/-
thash_pair::<16>'s prologue up to the return from memset (0x219664 to 0x219778): the frame
opened, the callee-saved registers stored, the address and the first bytes of left and right read
into registers and stack temporaries, W_16..W_63 zeroed.
-/
import Harness.Sha2.ThashPair16Code
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashPair16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

macro "tp_bit" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, Harness.Adrs.rev32_64_getLsbD, Harness.Adrs.rev64_getLsbD]
  iterate 64 (rcases i with _ | i; · simp [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, Harness.Adrs.rev32_64_getLsbD, Harness.Adrs.rev64_getLsbD,
    BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getElem_setWidth, BitVec.getElem_or,
    BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    Harness.Adrs.rev32_64_getElem, Harness.Adrs.rev64_getElem])
  omega))

theorem sh16_eq (a b : BitVec 32) : BitVec.setWidth 64
      (BitVec.setWidth 32
        ((BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 a)) ++
            BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 b))) >>> 16)) =
    BitVec.setWidth 64 (a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++ b.extractLsb' 0 8 ++
      b.extractLsb' 8 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, Harness.Adrs.rev32_64_getLsbD]
  iterate 64 (rcases i with _ | i; · simp)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem pro1 (hms : MemsetOk) (s : State) (out seed ad lp rp tree : BitVec 64) (L : BitVec 8)
    (typ kp wd2 wd3 : BitVec 32) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : BitVec 8)
    (c08 c0c c10 c14 c18 c1c : BitVec 32)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219664#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = seed)
    (hx2 : s.readReg64 (.gpr 2#5) = ad) (hx3 : s.readReg64 (.gpr 3#5) = lp)
    (hx4 : s.readReg64 (.gpr 4#5) = rp)
    (hnext : ∀ (s1 : State) (t08 t0c t10 t14 t18 t1c : BitVec 32),
      t08 = tree.extractLsb' 8 8 ++ tree.extractLsb' 16 8 ++ tree.extractLsb' 24 8 ++ tree.extractLsb' 32 8 →
      t0c = tree.extractLsb' 40 8 ++ tree.extractLsb' 48 8 ++ tree.extractLsb' 56 8 ++ L →
      t10 = r1 ++ r0 ++ l15 ++ l14 →
      t14 = l13 ++ l12 ++ l11 ++ l10 →
      t18 = r13 ++ r12 ++ r11 ++ r10 →
      t1c = 0#8 ++ 0#8 ++ r15 ++ r14 →
      s1.pc = 0x219778#64 → s1.status = .Running → s1.spAligned = true → s1.sp = s.sp - 416#64 →
      s1.readReg64 (.gpr 19#5) = out → s1.readReg64 (.gpr 20#5) = seed →
      s1.readReg64 (.gpr 21#5) = s.sp - 416#64 + 128#64 → s1.readReg64 (.gpr 22#5) = rp →
      s1.readReg64 (.gpr 23#5) = lp →
      s1.readReg64 (.gpr 24#5) = BitVec.setWidth 64 (wd3.extractLsb' 0 8 ++ wd3.extractLsb' 8 8 ++ wd3.extractLsb' 16 8 ++ wd3.extractLsb' 24 8) →
      s1.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (wd2.extractLsb' 16 8 ++ wd2.extractLsb' 24 8 ++ kp.extractLsb' 0 8 ++ kp.extractLsb' 8 8) →
      s1.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (kp.extractLsb' 16 8 ++ kp.extractLsb' 24 8 ++ typ.extractLsb' 0 8 ++ tree.extractLsb' 0 8) →
      s1.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (wd3.extractLsb' 16 8 ++ wd3.extractLsb' 24 8 ++ wd2.extractLsb' 0 8 ++ wd2.extractLsb' 8 8) →
      s1.readReg64 (.gpr 28#5) = BitVec.setWidth 64 l1 → s1.readReg64 (.gpr 29#5) = BitVec.setWidth 64 l0 →
      calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 416#64 + 128#64) ↦ₛ List.replicate 192 0#8) ∗
         ((s.sp - 416#64 + 320#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 416#64 + 328#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 416#64 + 336#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ((s.sp - 416#64 + 344#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 416#64 + 352#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 416#64 + 360#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 416#64 + 368#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 416#64 + 376#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 416#64 + 384#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 416#64 + 392#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 416#64 + 400#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 416#64 + 408#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         ((s.sp - 416#64 + 8#64) ↦₃₂ t08) ∗
         ((s.sp - 416#64 + 12#64) ↦₃₂ t0c) ∗
         ((s.sp - 416#64 + 16#64) ↦₃₂ t10) ∗
         ((s.sp - 416#64 + 20#64) ↦₃₂ t14) ∗
         ((s.sp - 416#64 + 24#64) ↦₃₂ t18) ∗
         ((s.sp - 416#64 + 28#64) ↦₃₂ t1c) ∗
         (ad ↦₆₄ tree) ∗
         ((ad + 8#64) ↦₈ L) ∗
         ((ad + 12#64) ↦₃₂ typ) ∗
         ((ad + 16#64) ↦₃₂ kp) ∗
         ((ad + 20#64) ↦₃₂ wd2) ∗
         ((ad + 24#64) ↦₃₂ wd3) ∗
         (lp ↦₈ l0) ∗
         ((lp + 1#64) ↦₈ l1) ∗
         ((lp + 2#64) ↦₈ l2) ∗
         ((lp + 3#64) ↦₈ l3) ∗
         ((lp + 4#64) ↦₈ l4) ∗
         ((lp + 5#64) ↦₈ l5) ∗
         ((lp + 6#64) ↦₈ l6) ∗
         ((lp + 7#64) ↦₈ l7) ∗
         ((lp + 8#64) ↦₈ l8) ∗
         ((lp + 9#64) ↦₈ l9) ∗
         ((lp + 10#64) ↦₈ l10) ∗
         ((lp + 11#64) ↦₈ l11) ∗
         ((lp + 12#64) ↦₈ l12) ∗
         ((lp + 13#64) ↦₈ l13) ∗
         ((lp + 14#64) ↦₈ l14) ∗
         ((lp + 15#64) ↦₈ l15) ∗
         (rp ↦₈ r0) ∗
         ((rp + 1#64) ↦₈ r1) ∗
         ((rp + 2#64) ↦₈ r2) ∗
         ((rp + 3#64) ↦₈ r3) ∗
         ((rp + 4#64) ↦₈ r4) ∗
         ((rp + 5#64) ↦₈ r5) ∗
         ((rp + 6#64) ↦₈ r6) ∗
         ((rp + 7#64) ↦₈ r7) ∗
         ((rp + 8#64) ↦₈ r8) ∗
         ((rp + 9#64) ↦₈ r9) ∗
         ((rp + 10#64) ↦₈ r10) ∗
         ((rp + 11#64) ↦₈ r11) ∗
         ((rp + 12#64) ↦₈ r12) ∗
         ((rp + 13#64) ↦₈ r13) ∗
         ((rp + 14#64) ↦₈ r14) ∗
         ((rp + 15#64) ↦₈ r15) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 416#64 + 128#64) 192 ∗
         ((s.sp - 416#64 + 320#64) ↦₆₄ d0) ∗
         ((s.sp - 416#64 + 328#64) ↦₆₄ d1) ∗
         ((s.sp - 416#64 + 336#64) ↦₆₄ d2) ∗
         ((s.sp - 416#64 + 344#64) ↦₆₄ d3) ∗
         ((s.sp - 416#64 + 352#64) ↦₆₄ d4) ∗
         ((s.sp - 416#64 + 360#64) ↦₆₄ d5) ∗
         ((s.sp - 416#64 + 368#64) ↦₆₄ d6) ∗
         ((s.sp - 416#64 + 376#64) ↦₆₄ d7) ∗
         ((s.sp - 416#64 + 384#64) ↦₆₄ d8) ∗
         ((s.sp - 416#64 + 392#64) ↦₆₄ d9) ∗
         ((s.sp - 416#64 + 400#64) ↦₆₄ d10) ∗
         ((s.sp - 416#64 + 408#64) ↦₆₄ d11) ∗
         ((s.sp - 416#64 + 8#64) ↦₃₂ c08) ∗
         ((s.sp - 416#64 + 12#64) ↦₃₂ c0c) ∗
         ((s.sp - 416#64 + 16#64) ↦₃₂ c10) ∗
         ((s.sp - 416#64 + 20#64) ↦₃₂ c14) ∗
         ((s.sp - 416#64 + 24#64) ↦₃₂ c18) ∗
         ((s.sp - 416#64 + 28#64) ↦₃₂ c1c) ∗
         (ad ↦₆₄ tree) ∗
         ((ad + 8#64) ↦₈ L) ∗
         ((ad + 12#64) ↦₃₂ typ) ∗
         ((ad + 16#64) ↦₃₂ kp) ∗
         ((ad + 20#64) ↦₃₂ wd2) ∗
         ((ad + 24#64) ↦₃₂ wd3) ∗
         (lp ↦₈ l0) ∗
         ((lp + 1#64) ↦₈ l1) ∗
         ((lp + 2#64) ↦₈ l2) ∗
         ((lp + 3#64) ↦₈ l3) ∗
         ((lp + 4#64) ↦₈ l4) ∗
         ((lp + 5#64) ↦₈ l5) ∗
         ((lp + 6#64) ↦₈ l6) ∗
         ((lp + 7#64) ↦₈ l7) ∗
         ((lp + 8#64) ↦₈ l8) ∗
         ((lp + 9#64) ↦₈ l9) ∗
         ((lp + 10#64) ↦₈ l10) ∗
         ((lp + 11#64) ↦₈ l11) ∗
         ((lp + 12#64) ↦₈ l12) ∗
         ((lp + 13#64) ↦₈ l13) ∗
         ((lp + 14#64) ↦₈ l14) ∗
         ((lp + 15#64) ↦₈ l15) ∗
         (rp ↦₈ r0) ∗
         ((rp + 1#64) ↦₈ r1) ∗
         ((rp + 2#64) ↦₈ r2) ∗
         ((rp + 3#64) ↦₈ r3) ∗
         ((rp + 4#64) ↦₈ r4) ∗
         ((rp + 5#64) ↦₈ r5) ∗
         ((rp + 6#64) ↦₈ r6) ∗
         ((rp + 7#64) ↦₈ r7) ∗
         ((rp + 8#64) ↦₈ r8) ∗
         ((rp + 9#64) ↦₈ r9) ∗
         ((rp + 10#64) ↦₈ r10) ∗
         ((rp + 11#64) ↦₈ r11) ∗
         ((rp + 12#64) ↦₈ r12) ∗
         ((rp + 13#64) ↦₈ r13) ∗
         ((rp + 14#64) ↦₈ r14) ∗
         ((rp + 15#64) ↦₈ r15) ∗
         F) post := by
  have hcode := tp_hasCode
  subst hx0 hx1 hx2 hx3 hx4
  wp_sym_steps 69
  refine call_memset hms _ (s.sp - 416#64 + 128#64) 0#8 192 (by decide) _ 0x219778#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine hnext sf _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hpcf hrunf half hspf c19 c20 ?_ c22 c23 ?_ ?_ ?_ ?_ ?_ ?_ cv
  rotate_left 6
  · rw [c21]; bv_omega
  · rw [c24]; tp_bit
  · rw [c25]; exact sh16_eq wd2 kp
  · rw [c26]; tp_bit
  · rw [c27]; exact sh16_eq wd3 wd2
  · rw [c28]
  · rw [cfp]
  all_goals tp_bit

end Harness.Sha2.ThashPair16
