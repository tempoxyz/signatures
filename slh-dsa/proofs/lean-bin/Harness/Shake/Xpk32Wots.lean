/-
`xmss_pk_from_sig::<32>`'s chain loop: `fchain` runs the chain step from hash index `j` up to 14
on the value at `sp + 304`.
-/
import Harness.Shake.Xpk32Chain
import Harness.Shake.Wots32Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Wots32 (chainH Fh chainH_length)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem fchain (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 32) (seedp : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (kp c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 32 → j + n + 1 = 15 →
    s.pc = 0x231794#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 784#64 →
    s.readReg64 (.gpr 25#5) = s.sp + 368#64 → s.readReg64 (.gpr 27#5) = s.sp + 304#64 →
    s.readReg64 (.gpr 29#5) = s.sp + 576#64 → s.readReg64 (.gpr 21#5) = seedp →
    (s.readReg64 (.gpr 26#5)).truncate 32 = layer →
    (s.readReg64 (.gpr 22#5)).truncate 32 = kp → (s.readReg64 (.gpr 24#5)).truncate 32 = c →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x231714#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 304#64) ↦ₛ chainH seed layer tree 0#32 kp c j (n + 1) m) ∗
         At (s.sp + 336#64) layer tree 0#32 kp c 14#32 ∗ memRegion (s.sp + 368#64) 208 ∗
         memRegion (s.sp + 576#64) 208 ∗ memRegion (s.sp + 784#64) 32 ∗
         ((s.sp + 64#64) ↦₆₄ tree) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 304#64) ↦ₛ m) ∗ At (s.sp + 336#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 576#64) 208 ∗
       memRegion (s.sp + 784#64) 32 ∗ ((s.sp + 64#64) ↦₆₄ tree) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  induction n with
  | zero =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h25 h27 h29 h21 hl hk
      hc hj hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine fstep hmc hs32 s seed m hseed hm seedp tree layer kp c 14#32 al at' ty ak aw2 aw3 F target
      post hpc hrun hal h19 h25 h27 h29 h21 hl hk hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' hk'
  | succ n ih =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h19 h25 h27 h29 h21 hl hk
      hc hj hnext
    have hj' : (s.readReg64 (.gpr 23#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine fstep hmc hs32 s seed m hseed hm seedp tree layer kp c (BitVec.ofNat 32 j) al at' ty ak
      aw2 aw3 F target post hpc hrun hal h19 h25 h27 h29 h21 hl hk hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx23' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r : ∀ r ∈ KS, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r) := hk'.1
    have e19 := r 19#5 (by decide)
    have e21 := r 21#5 (by decide)
    have e22 := r 22#5 (by decide)
    have e24 := r 24#5 (by decide)
    have e25 := r 25#5 (by decide)
    have e26 := r 26#5 (by decide)
    have e27 := r 27#5 (by decide)
    have e29 : s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := hk'.2.1
    rw [← hsp']
    refine ih s' (Fh seed layer tree 0#32 kp c (BitVec.ofNat 32 j) m) (j + 1) layer tree 0#32 kp c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e19, h19, hsp']) (by rw [e25, h25, hsp']) (by rw [e27, h27, hsp'])
      (by rw [e29, h29, hsp']) (by rw [e21, h21]) (by rw [e26, hl]) (by rw [e22, hk])
      (by rw [e24, hc])
      (by rw [hx23']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') (hk'.trans hk2)
    rw [hsp2, hsp'] at *
    exact this

end Harness.Shake.Xpk32
