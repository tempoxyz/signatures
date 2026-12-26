/-
`fors_pk_from_sig::<24>` between the digits and the tree loop (`0x22e21c` to `0x22e2b4`): the
`FORS_ROOTS` address, `start` on the roots sponge, and the loop's frame cells.
-/
import Harness.Shake.Fpk24Trees
import Harness.Shake.Fpk16Mid
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24

namespace Harness.Shake.Fpk24

arm64_proof_prelude
set_option linter.unusedSimpArgs false

/-- The roots sponge after `start` over the `FORS_ROOTS` address. -/
abbrev tStart (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Sponge.Lanes × Nat :=
  result seed layer tree 4#32 kp 0#32 0#32

theorem m24 : ∀ a < 24, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 133143986207#64)) = BitVec.ofNat 64 a := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e21c` to the first tree: the address, `start`, the loop's cells and registers. -/
theorem fset (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (dp seedp adrsp c600 c616 z16 z24 z40 z72 : BitVec 64)
    (c624 z60 z64 z68 : BitVec 32) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64) (a K : Nat)
    (ha24 : a < 24) (hK0 : 0 < K) (hK32 : K < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e21c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = 4#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 K)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K)
    (hnext : ∀ s' : State, s'.pc = 0x22e2b4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 29#5) = dp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K →
      s'.readReg64 (.gpr 19#5) = s.sp + 104#64 →
      s'.readReg64 (.gpr 20#5) = s.sp + 336#64 → s'.readReg64 (.gpr 22#5) = s.sp + 312#64 →
      s'.readReg64 (.gpr 24#5) = s.sp + 392#64 → s'.readReg64 (.gpr 21#5) = s.sp + 808#64 →
      s'.readReg64 (.gpr 28#5) = s.sp + 600#64 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 104#64) ↦₆₄* (tStart seed layer tree kp).1) ∗
         ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2) ∗
         At (s.sp + 600#64) layer tree 4#32 kp 0#32 0#32 ∗
         ((s.sp + 16#64) ↦₆₄ dp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 60#64) ↦₃₂ typ) ∗
         ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
         ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
         ((s.sp + 928#64) ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 600#64) ↦₆₄ c600) ∗ ((s.sp + 608#64) ↦₆₄ dp) ∗ ((s.sp + 616#64) ↦₆₄ c616) ∗
       ((s.sp + 624#64) ↦₃₂ c624) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 40#64) ↦₆₄ z40) ∗
       ((s.sp + 60#64) ↦₃₂ z60) ∗ ((s.sp + 64#64) ↦₃₂ z64) ∗ ((s.sp + 68#64) ↦₃₂ z68) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ memRegion (s.sp + 104#64) 208 ∗
       ((s.sp + 928#64) ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := fpk24_hasCode
  simp only [At]
  rw [pointsTo64_split32 (adrsp + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 1
  rw [pointsTo64_split32 (s.sp + 608#64), pointsTo64_split32 (s.sp + 616#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 18
  refine sepWP_of_pre_eq ?_ (Thash24.call_start hst _ (s.sp + 104#64) seedp (s.sp + 600#64) seed hseed
    layer tree 4#32 kp 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 40#64) ↦₆₄ z40) ∗
     ((s.sp + 60#64) ↦₃₂ z60) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
     ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 96#64) ↦₆₄ seedp) ∗ ((s.sp + 928#64) ↦₆₄ adrsp) ∗
     (adrsp ↦₆₄ tree) ∗ ((adrsp + 8#64) ↦₃₂ layer) ∗ ((adrsp + 12#64) ↦₃₂ typ) ∗
     ((adrsp + 16#64) ↦₃₂ kp) ∗ ((adrsp + 20#64) ↦₃₂ w2) ∗ ((adrsp + 24#64) ↦₃₂ w3) ∗ F)
    0x22e268#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, At]
    rw [pointsTo64_split32 (s.sp + 608#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [hx23] at c23
  rw [hx24] at c24
  have hK1 : BitVec.setWidth 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 K := w32_of K hK32
  have hK2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 K) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have hK3 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 K)) == 0#64) = false := by
    rw [hK1]; exact hK2
  have ha1 : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := w32_of a (by omega)
  rw [← hspf]
  wp_sym_steps 14
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [w64_of32 a (by omega), add1, pointsTo64_split32 (adrsp + 8#64)]
    simp only [lo_append, hi_append, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  all_goals simp (config := {}) [wp_norm, hspf, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv, hx23,
    hx27, m24 a ha24, Fpk16.mask31' a ha24]

end Harness.Shake.Fpk24
