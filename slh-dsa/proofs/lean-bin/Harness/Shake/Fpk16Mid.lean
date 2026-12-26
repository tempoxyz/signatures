/-
`fors_pk_from_sig::<16>` between the digits and the tree loop (`0x22b950` to `0x22ba18`): the
`FORS_ROOTS` address, `start` on the roots sponge, and the loop's frame cells.
-/
import Harness.Shake.Fpk16Trees
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The roots sponge after `start` over the `FORS_ROOTS` address. -/
abbrev tStart (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Sponge.Lanes × Nat :=
  result seed layer tree 4#32 kp 0#32 0#32

theorem ofNat_ze (x : Nat) (h : x < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem mask31' : ∀ a < 24, BitVec.setWidth 64 (BitVec.ofNat 32 a) &&& 31#64 = BitVec.ofNat 64 a := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22b950` to the first tree: the address, `start`, the loop's cells and registers. -/
theorem fset (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (out dp seedp adrsp c672 c688 z16 z24 z32 z120 z136 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (c696 z132 : BitVec 32) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64) (a K : Nat)
    (ha24 : a < 24) (hK0 : 0 < K) (hK32 : K < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b950#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = 4#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 K)
    (hx29 : s.readReg64 (.gpr 29#5) = out)
    (hnext : ∀ s' : State, s'.pc = 0x22ba18#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 21#5) = dp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
      (s'.readReg64 (.gpr 25#5)).truncate 32 = layer →
      (s'.readReg64 (.gpr 29#5)).truncate 32 = kp →
      s'.readReg64 (.gpr 20#5) = s.sp + 416#64 → s'.readReg64 (.gpr 22#5) = s.sp + 400#64 →
      s'.readReg64 (.gpr 27#5) = s.sp + 464#64 → s'.readReg64 (.gpr 28#5) = s.sp + 192#64 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 192#64) ↦₆₄* (tStart seed layer tree kp).1) ∗
         ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2) ∗
         At (s.sp + 672#64) layer tree 4#32 kp 0#32 0#32 ∗
         ((s.sp + 16#64) ↦₆₄ out) ∗ ((s.sp + 24#64) ↦₆₄ dp) ∗
         ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ TabF s.sp ∗
         ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 a) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗
         ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
         ((s.sp + 976#64) ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
         Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 672#64) ↦₆₄ c672) ∗ ((s.sp + 680#64) ↦₆₄ dp) ∗ ((s.sp + 688#64) ↦₆₄ c688) ∗
       ((s.sp + 696#64) ↦₃₂ c696) ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 48#64) ↦₆₄ t0) ∗ ((s.sp + 56#64) ↦₆₄ t1) ∗ ((s.sp + 64#64) ↦₆₄ t2) ∗
       ((s.sp + 72#64) ↦₆₄ t3) ∗ ((s.sp + 80#64) ↦₆₄ t4) ∗ ((s.sp + 88#64) ↦₆₄ t5) ∗
       ((s.sp + 96#64) ↦₆₄ t6) ∗ ((s.sp + 104#64) ↦₆₄ t7) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗ ((s.sp + 132#64) ↦₃₂ z132) ∗ ((s.sp + 136#64) ↦₆₄ z136) ∗
       ((s.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ memRegion (s.sp + 192#64) 208 ∗
       ((s.sp + 976#64) ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [At]
  rw [pointsTo64_split32 (adrsp + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 1
  rw [pointsTo64_split32 (s.sp + 680#64), pointsTo64_split32 (s.sp + 688#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 17
  refine sepWP_of_pre_eq ?_ (Thash16.call_start16 h16 _ (s.sp + 192#64) seedp (s.sp + 672#64) seed hseed
    layer tree 4#32 kp 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ out) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 32#64) ↦₆₄ z32) ∗
     ((s.sp + 48#64) ↦₆₄ t0) ∗ ((s.sp + 56#64) ↦₆₄ t1) ∗ ((s.sp + 64#64) ↦₆₄ t2) ∗
     ((s.sp + 72#64) ↦₆₄ t3) ∗ ((s.sp + 80#64) ↦₆₄ t4) ∗ ((s.sp + 88#64) ↦₆₄ t5) ∗
     ((s.sp + 96#64) ↦₆₄ t6) ∗ ((s.sp + 104#64) ↦₆₄ t7) ∗
     ((s.sp + 120#64) ↦₆₄ z120) ∗ ((s.sp + 132#64) ↦₃₂ z132) ∗ ((s.sp + 136#64) ↦₆₄ tree) ∗
     ((s.sp + 168#64) ↦₆₄ seedp) ∗ ((s.sp + 976#64) ↦₆₄ adrsp) ∗
     (adrsp ↦₆₄ tree) ∗ ((adrsp + 8#64) ↦₃₂ layer) ∗ ((adrsp + 12#64) ↦₃₂ typ) ∗
     ((adrsp + 16#64) ↦₃₂ kp) ∗ ((adrsp + 20#64) ↦₃₂ w2) ∗ ((adrsp + 24#64) ↦₃₂ w3) ∗
     Thash16.Tables2 ∗ F)
    0x22b998#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 680#64), lo_append, hi_append]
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
  simp only [Thash16.Tables2]
  rw [← hspf]
  wp_sym_steps 26
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, At, TabF, Thash16.Tables2, BitVec.add_assoc,
      BitVec.reduceAdd]
    rw [w64_of32 a (by omega), add1, pointsTo64_split32 (adrsp + 8#64)]
    simp only [lo_append, hi_append, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  all_goals simp [wp_norm, hspf, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv, hx23, mask31 a ha24, mask31' a ha24]


end Harness.Shake.Fpk16
