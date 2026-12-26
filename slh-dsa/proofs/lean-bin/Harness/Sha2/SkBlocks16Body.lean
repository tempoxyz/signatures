/-
sk_blocks::<16> (0x217f2c), loop body 0x218440..0x2184fc: write block i (ADRSc with chain
address i, the secret seed, padding) into the zeroed block at sp + 112 + 64 i.
-/
import Harness.Sha2.SkBlocks16Blk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16

arm64_proof_prelude

/-- The stack cells the loop reads: the four kp vectors, layer and the sk pointer. -/
abbrev QC (sp c32 c40 c48 c56 c64 c72 c80 c88 : BitVec 64) (layer : BitVec 32) (skp : BitVec 64) :
    SepProp :=
  ((sp + 32#64) ↦₆₄ c32) ∗ ((sp + 40#64) ↦₆₄ c40) ∗ ((sp + 48#64) ↦₆₄ c48) ∗
  ((sp + 56#64) ↦₆₄ c56) ∗ ((sp + 64#64) ↦₆₄ c64) ∗ ((sp + 72#64) ↦₆₄ c72) ∗
  ((sp + 80#64) ↦₆₄ c80) ∗ ((sp + 88#64) ↦₆₄ c88) ∗
  ((sp + 100#64) ↦₃₂ layer) ∗ ((sp + 104#64) ↦₆₄ skp)

/-- Registers holding tree bytes, kept by the loop (x29 is fp). -/
abbrev KB : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5]

theorem call_memcpy16 (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (hn : bs.length = 16) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 16)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  rw [← hn] at hx2 ⊢
  exact call_memcpy hmc s dst src bs (by omega) F ret target post hpc hrun hal hlr hx0 hx1 hx2 hnext

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem body_cells (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (tree skp : BitVec 64)
    (layer kp : BitVec 32) (sk : List (BitVec 8)) (hsk : sk.length = 16) (i : Nat) (hi : i < 35)
    (c32 c40 c48 c56 c64 c72 c80 c88 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (64 * i))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 i)
    (b25 : BitVec.setWidth 8 (s.readReg64 (.gpr 25#5)) = tree.extractLsb' 56 8)
    (b21 : BitVec.setWidth 8 (s.readReg64 (.gpr 21#5)) = tree.extractLsb' 48 8)
    (b19 : BitVec.setWidth 8 (s.readReg64 (.gpr 19#5)) = tree.extractLsb' 40 8)
    (b29 : BitVec.setWidth 8 (s.readReg64 (.gpr 29#5)) = tree.extractLsb' 32 8)
    (b20 : BitVec.setWidth 8 (s.readReg64 (.gpr 20#5)) = tree.extractLsb' 24 8)
    (b26 : BitVec.setWidth 8 (s.readReg64 (.gpr 26#5)) = tree.extractLsb' 16 8)
    (b23 : BitVec.setWidth 8 (s.readReg64 (.gpr 23#5)) = tree.extractLsb' 8 8)
    (b22 : BitVec.setWidth 8 (s.readReg64 (.gpr 22#5)) = tree.extractLsb' 0 8)
    (e80 : BitVec.setWidth 8 c80 = kp.extractLsb' 24 8)
    (e32 : BitVec.setWidth 8 c32 = kp.extractLsb' 16 8)
    (e48 : BitVec.setWidth 8 c48 = kp.extractLsb' 8 8)
    (e64 : BitVec.setWidth 8 c64 = kp.extractLsb' 0 8)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = 35 then 0x218500#64 else 0x218440#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (64 * (i + 1)) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (i + 1) → KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s'
        (QC s.sp c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
         ((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ skBlk layer tree kp sk i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 22#64) ↦ₛ List.replicate 16 0#8) ∗ (skp ↦ₛ sk) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 39#64) ↦ₛ List.replicate 23 0#8) ∗
       QC s.sp c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗
       ((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 1#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 2#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 3#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 4#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 5#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 6#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 7#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 8#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 9#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 10#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 11#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 12#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 13#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 14#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 15#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 16#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 17#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 18#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 19#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 20#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 21#64) ↦₈ 0#8) ∗
       (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 38#64) ↦₈ 0#8) ∗ (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 62#64) ↦₈ 0#8) ∗ (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := skb_hasCode
  refine SepWP.weaken_pre (sepConj_mono (pointsToBytes_entails_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left (pointsToBytes_entails_memRegion _ _)))) ?_
  simp only [List.length_replicate, QC, sepConj_assoc]
  wp_sym_steps 34
  refine call_memcpy16 hmc _ ((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 22#64) skp sk hsk _ 0x2184c8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  wp_sym_steps 6
  rw [sepConj_left_comm (skp ↦ₛ sk), sepConj_left_comm (((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 22#64) ↦ₛ sk)]
  refine call_memset hms _ ((s.sp + 112#64 + BitVec.ofNat 64 (64 * i)) + 39#64) 0#8 23 (by decide) _ 0x2184e0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 _
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  wp_sym_steps 8
  have h4 : BitVec.ofNat 64 (64 * i) + 64#64 = BitVec.ofNat 64 (64 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [QC, skBlk, shortBlk, adc_bytes]
    rw [blk_split _ _ _ _ (by simp) hsk (by simp), pts22]
    simp only [sepConj_assoc, trunc_layer, ext_app0, e80, e32, e48, e64, zext_i,
      hi_i i 24 hi (by omega), hi_i i 16 hi (by omega), hi_i i 8 hi (by omega), five_b, zero_b]
    ac_rfl
  · simp only [wp_norm]
    rw [h4]
    by_cases hl : i + 1 = 35
    · rw [hl]; simp; omega
    · have hne : BitVec.ofNat 64 (64 * (i + 1)) ≠ 2240#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [hl, hne]; omega
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, h4]
  · simp [wp_norm, h1]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wp_norm, d19, d20, d21, d22, d23, d25, d26, c19, c20, c21, c22, c23, c25, c26]
    · simp [wp_norm, dfp, cfp]
    · simp [wp_norm] at dv cv ⊢; rw [dv, cv]

end Harness.Sha2.SkBlocks16
