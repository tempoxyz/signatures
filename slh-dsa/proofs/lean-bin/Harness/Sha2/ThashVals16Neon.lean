/-
thash_values::<16>'s address block, 0x219100 to 0x219274: the 22 compressed ADRS bytes written to the
stack buffer at sp + 16.
-/
import Harness.Sha2.ThashVals16NeonC
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem bytes22 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]) =
      (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) := by
  conv => lhs; rw [show a = a + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

theorem cells22 (S : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) (R : SepProp) :
    (((S + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]) ∗ R) =
      (((S + 16#64) ↦₈ b0) ∗ ((S + 17#64) ↦₈ b1) ∗ ((S + 18#64) ↦₈ b2) ∗ ((S + 19#64) ↦₈ b3) ∗ ((S + 20#64) ↦₈ b4) ∗ ((S + 21#64) ↦₈ b5) ∗ ((S + 22#64) ↦₈ b6) ∗ ((S + 23#64) ↦₈ b7) ∗ ((S + 24#64) ↦₈ b8) ∗ ((S + 25#64) ↦₈ b9) ∗ ((S + 26#64) ↦₈ b10) ∗ ((S + 27#64) ↦₈ b11) ∗ ((S + 28#64) ↦₈ b12) ∗ ((S + 29#64) ↦₈ b13) ∗ ((S + 30#64) ↦₈ b14) ∗ ((S + 31#64) ↦₈ b15) ∗ ((S + 32#64) ↦₈ b16) ∗ ((S + 33#64) ↦₈ b17) ∗ ((S + 34#64) ↦₈ b18) ∗ ((S + 35#64) ↦₈ b19) ∗ ((S + 36#64) ↦₈ b20) ∗ ((S + 37#64) ↦₈ b21) ∗ R) := by
  rw [bytes22]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x219100 to 0x219274: the compressed address written to sp + 16. -/
theorem neon (s : State) (S a bp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219100#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (hx22 : s.readReg64 (.gpr 22#5) = a) (hx23 : s.readReg64 (.gpr 23#5) = S + 16#64)
    (hx21 : s.readReg64 (.gpr 21#5) = bp)
    (hnext : ∀ s' : State, s'.pc = 0x219274#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 0#5) = S + 38#64 → s'.readReg64 (.gpr 1#5) = bp + 22#64 →
      s'.readReg64 (.gpr 2#5) = 16#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
        ((S + 16#64) ↦ₛ adc layer tree typ kp w2 w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
      ((S + 16#64) ↦ₛ [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21]) ∗ F) post := by
  rw [cells22]
  subst hsp
  refine nA s a bp layer tree typ kp w2 w3 _ target post hpc hrun hal hx22 hx23 hx21 ?_
  intro s1 h1pc h1run h1al h1sp hv0 hv1 hv3 hv4 hv2 h1x0 h1x1 h1x2 h1x9 h1x12 h1x8 h1x10 hk1
  refine nB s1 a bp (rev64 tree) layer tree typ kp w2 w3 _ target post h1pc h1run h1al
    ((hk1.1 22#5 (by decide)).trans hx22) hv0 hv1 hv3 hv4 hv2 h1x9 h1x8 h1x10 ?_
  intro s2 h2pc h2run h2al h2sp g0 g1 g2 g3 g4 g5 h2x8 h2x9 h2x0 h2x1 h2x2 h2x12 hk2
  have e2 : s.sp = s2.sp := (h2sp.trans h1sp).symm
  rw [e2]
  refine nC1 s2 a layer tree typ kp w2 w3 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 F target post h2pc h2run h2al
    (by rw [hk2.1 23#5 (by decide), hk1.1 23#5 (by decide), hx23, e2])
    (by rw [h2x12, h1x12, e2]) g0 g1 g2 g3 g4 g5 h2x8 h2x9 ?_
  intro s3 q0 q1 q2 q4 q5 q6 q7 q8 q21 hq0 hq1 hq2 hq4 hq5 hq6 hq7 hq8 hq21 h3pc h3run h3al h3sp h3v0 h3x10 h3x12 h3x0 h3x1 h3x2 hk3
  rw [← h3sp]
  refine nC2 s3 a layer tree typ kp w2 w3 q0 q1 q2 o3 q4 q5 q6 q7 q8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 q21 F target post
    h3pc h3run h3al (by rw [hk3.1 23#5 (by decide), hk2.1 23#5 (by decide), hk1.1 23#5 (by decide), hx23, e2, h3sp])
    h3v0 h3x10 h3x12 ?_
  intro s4 r3 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 hr3 hr9 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 h4pc h4run h4al h4sp h4x0 h4x1 h4x2 hk4
  subst hq0 hq1 hq2 hq4 hq5 hq6 hq7 hq8 hq21 hr3 hr9 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20
  have e4 : s4.sp = s.sp := h4sp.trans (h3sp.trans e2.symm)
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext s4 h4pc h4run h4al e4
    (by rw [h4x0, h3x0, h2x0, h1x0])
    (by rw [h4x1, h3x1, h2x1, h1x1])
    (by rw [h4x2, h3x2, h2x2, h1x2])
    (hk1.trans (hk2.trans (hk3.trans hk4))))
  rw [adc_eq, cells22, h3sp, ← e2]

end Harness.Sha2.ThashVals16
