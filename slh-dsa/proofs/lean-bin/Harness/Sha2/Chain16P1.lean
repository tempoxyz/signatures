import Harness.Sha2.BvBits
import Harness.Sha2.Chain16Sched
import Harness.MemOps
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16

arm64_proof_prelude

theorem rev4 (a b c d : BitVec 8) : BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (a ++ b ++ c ++ d))) =
    d ++ c ++ b ++ a := by simp only [rev32_64]; bv_lanes

theorem p1_e1 (c17 c16 t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (0#16 ++ c17 ++ c16 ||| (t0 ++ t1 ++ t2 ++ t3) <<< 16))) =
    c16 ++ c17 ++ t3 ++ t2 := by simp only [rev32_64]; bv_lanes

theorem p1_e2 (h16 : BitVec 16) (c23 c22 t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 ((h16 ++ c23 ++ c22 ++ (t0 ++ t1 ++ t2 ++ t3)) >>> 16)) &&& 18446744073709551360#64 |||
      BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3) >>> 16 &&& 255#64)))) = t1 ++ t0 ++ c22 ++ c23 := by
  simp only [rev32_64]; bv_lanes

theorem p1_e7 (c17 c16 t0 t1 t2 t3 : BitVec 8) :
    (0#16 ++ c17 ++ c16 ||| (t0 ++ t1 ++ t2 ++ t3) <<< 16) = t2 ++ t3 ++ c17 ++ c16 := by bv_lanes

theorem p1_x21 (t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3) >>> 16 &&& 255#64)) =
    BitVec.setWidth 64 t1 := by bv_lanes

theorem p1_x19 (t0 t1 t2 t3 : BitVec 8) :
    BitVec.zeroExtend 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16) &&& 65280#64 = BitVec.setWidth 64 (0#16 ++ t0 ++ 0#8) := by
  bv_lanes

set_option maxHeartbeats 16000000 in
/-- After the memset: the first 16 schedule words laid out, the chain bytes spilled. -/
theorem p1b (s : State)
    (c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 t0 t1 t2 t3 : BitVec 8)
    (h16 : BitVec 16) (a60 a68 a70 a78 a90 a98 u1c0 u1c8 : BitVec 64) (u1d0 u1d4 u1d8 u1dc u1e0 u1e4 u2c8 u2cc : BitVec 32)
    (u1e8 u1f0 u1f8 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2189f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3))
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ c23 ++ c22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (c27 ++ c26 ++ c25 ++ c24))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (c31 ++ c30 ++ c29 ++ c28))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (c35 ++ c34 ++ c33 ++ c32))
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36))
    (hnext : ∀ s' : State, s'.pc = 0x218a5c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = 0#64 → s'.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64 →
      s'.readReg64 (.gpr 21#5) = BitVec.setWidth 64 t1 →
      s'.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (0#16 ++ t0 ++ 0#8) →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36) →
      KeepRegs [20#5, 22#5, 23#5, 25#5, 26#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 0x200#64) ↦ₛ List.replicate 192 0#8) ∗ ((s.sp + 0x5c#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
         ((s.sp + 0x60#64) ↦₆₄ a60) ∗ ((s.sp + 0x68#64) ↦₆₄ a68) ∗
         ((s.sp + 0x70#64) ↦₆₄ a70) ∗ ((s.sp + 0x78#64) ↦₆₄ a78) ∗
         ((s.sp + 0x90#64) ↦₆₄ a60) ∗ ((s.sp + 0x98#64) ↦₆₄ a68) ∗
         ((s.sp + 0x1c0#64) ↦₆₄ a70) ∗ ((s.sp + 0x1c8#64) ↦₆₄ a78) ∗
         ((s.sp + 0x1d0#64) ↦₃₂ (c16 ++ c17 ++ t3 ++ t2)) ∗
         ((s.sp + 0x1d4#64) ↦₃₂ (t1 ++ t0 ++ c22 ++ c23)) ∗ ((s.sp + 0x1d8#64) ↦₃₂ (c24 ++ c25 ++ c26 ++ c27)) ∗
         ((s.sp + 0x1dc#64) ↦₃₂ (c28 ++ c29 ++ c30 ++ c31)) ∗
         ((s.sp + 0x1e0#64) ↦₃₂ (c32 ++ c33 ++ c34 ++ c35)) ∗ ((s.sp + 0x1e4#64) ↦₃₂ (c36 ++ c37 ++ c38 ++ c39)) ∗
         ((s.sp + 0x1e8#64) ↦₆₄ a60) ∗ ((s.sp + 0x1f0#64) ↦₆₄ a68) ∗
         ((s.sp + 0x1f8#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
         ((s.sp + 0x2c8#64) ↦₃₂ (t2 ++ t3 ++ c17 ++ c16)) ∗
         ((s.sp + 0x2cc#64) ↦₃₂ (c39 ++ c38 ++ c37 ++ c36)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 0x200#64) ↦ₛ List.replicate 192 0#8) ∗ ((s.sp + 0x5c#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 0x60#64) ↦₆₄ a60) ∗ ((s.sp + 0x68#64) ↦₆₄ a68) ∗
       ((s.sp + 0x70#64) ↦₆₄ a70) ∗ ((s.sp + 0x78#64) ↦₆₄ a78) ∗
       ((s.sp + 0x90#64) ↦₆₄ a90) ∗ ((s.sp + 0x98#64) ↦₆₄ a98) ∗
       ((s.sp + 0x1c0#64) ↦₆₄ u1c0) ∗ ((s.sp + 0x1c8#64) ↦₆₄ u1c8) ∗ ((s.sp + 0x1d0#64) ↦₃₂ u1d0) ∗
       ((s.sp + 0x1d4#64) ↦₃₂ u1d4) ∗ ((s.sp + 0x1d8#64) ↦₃₂ u1d8) ∗ ((s.sp + 0x1dc#64) ↦₃₂ u1dc) ∗
       ((s.sp + 0x1e0#64) ↦₃₂ u1e0) ∗ ((s.sp + 0x1e4#64) ↦₃₂ u1e4) ∗ ((s.sp + 0x1e8#64) ↦₆₄ u1e8) ∗
       ((s.sp + 0x1f0#64) ↦₆₄ u1f0) ∗ ((s.sp + 0x1f8#64) ↦₆₄ u1f8) ∗ ((s.sp + 0x2c8#64) ↦₃₂ u2c8) ∗
       ((s.sp + 0x2cc#64) ↦₃₂ u2cc) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 27
  rw [p1_e1, p1_e2, p1_e7, rev4, rev4, rev4, rev4]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_ (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, hx24]) ?_ ?_ (by simp [wp_norm, hx27]) ?_
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp only [wp_norm]; exact p1_x21 _ _ _ _
  · simp only [wp_norm]; exact p1_x19 _ _ _ _
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem p1_x19a (t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3) >>> 16)) =
    BitVec.setWidth 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16) := by bv_lanes

set_option maxHeartbeats 16000000 in
/-- The inner loop head through the memset to the schedule loop. -/
theorem p1 (hms : MemsetOk) (s : State)
    (c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 t0 t1 t2 t3 : BitVec 8)
    (h16 : BitVec 16) (a60 a68 a70 a78 a90 a98 u1c0 u1c8 : BitVec 64) (u1d0 u1d4 u1d8 u1dc u1e0 u1e4 u2c8 u2cc : BitVec 32)
    (u1e8 u1f0 u1f8 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2189d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (t3 ++ t2 ++ t1 ++ t0))
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ c23 ++ c22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (c27 ++ c26 ++ c25 ++ c24))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (c31 ++ c30 ++ c29 ++ c28))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (c35 ++ c34 ++ c33 ++ c32))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36))
    (hnext : ∀ s' : State, s'.pc = 0x218a5c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = 0#64 → s'.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64 →
      s'.readReg64 (.gpr 21#5) = BitVec.setWidth 64 t1 →
      s'.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (0#16 ++ t0 ++ 0#8) →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36) →
      KeepRegs [20#5, 22#5, 23#5, 25#5, 26#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 0x200#64) ↦ₛ List.replicate 192 0#8) ∗ ((s.sp + 0x5c#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
         ((s.sp + 0x60#64) ↦₆₄ a60) ∗ ((s.sp + 0x68#64) ↦₆₄ a68) ∗
         ((s.sp + 0x70#64) ↦₆₄ a70) ∗ ((s.sp + 0x78#64) ↦₆₄ a78) ∗
         ((s.sp + 0x90#64) ↦₆₄ a60) ∗ ((s.sp + 0x98#64) ↦₆₄ a68) ∗
         ((s.sp + 0x1c0#64) ↦₆₄ a70) ∗ ((s.sp + 0x1c8#64) ↦₆₄ a78) ∗
         ((s.sp + 0x1d0#64) ↦₃₂ (c16 ++ c17 ++ t3 ++ t2)) ∗
         ((s.sp + 0x1d4#64) ↦₃₂ (t1 ++ t0 ++ c22 ++ c23)) ∗ ((s.sp + 0x1d8#64) ↦₃₂ (c24 ++ c25 ++ c26 ++ c27)) ∗
         ((s.sp + 0x1dc#64) ↦₃₂ (c28 ++ c29 ++ c30 ++ c31)) ∗
         ((s.sp + 0x1e0#64) ↦₃₂ (c32 ++ c33 ++ c34 ++ c35)) ∗ ((s.sp + 0x1e4#64) ↦₃₂ (c36 ++ c37 ++ c38 ++ c39)) ∗
         ((s.sp + 0x1e8#64) ↦₆₄ a60) ∗ ((s.sp + 0x1f0#64) ↦₆₄ a68) ∗
         ((s.sp + 0x1f8#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗
         ((s.sp + 0x2c8#64) ↦₃₂ (t2 ++ t3 ++ c17 ++ c16)) ∗
         ((s.sp + 0x2cc#64) ↦₃₂ (c39 ++ c38 ++ c37 ++ c36)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 0x200#64) 192 ∗ ((s.sp + 0x5c#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 0x60#64) ↦₆₄ a60) ∗ ((s.sp + 0x68#64) ↦₆₄ a68) ∗
       ((s.sp + 0x70#64) ↦₆₄ a70) ∗ ((s.sp + 0x78#64) ↦₆₄ a78) ∗
       ((s.sp + 0x90#64) ↦₆₄ a90) ∗ ((s.sp + 0x98#64) ↦₆₄ a98) ∗
       ((s.sp + 0x1c0#64) ↦₆₄ u1c0) ∗ ((s.sp + 0x1c8#64) ↦₆₄ u1c8) ∗ ((s.sp + 0x1d0#64) ↦₃₂ u1d0) ∗
       ((s.sp + 0x1d4#64) ↦₃₂ u1d4) ∗ ((s.sp + 0x1d8#64) ↦₃₂ u1d8) ∗ ((s.sp + 0x1dc#64) ↦₃₂ u1dc) ∗
       ((s.sp + 0x1e0#64) ↦₃₂ u1e0) ∗ ((s.sp + 0x1e4#64) ↦₃₂ u1e4) ∗ ((s.sp + 0x1e8#64) ↦₆₄ u1e8) ∗
       ((s.sp + 0x1f0#64) ↦₆₄ u1f0) ∗ ((s.sp + 0x1f8#64) ↦₆₄ u1f8) ∗ ((s.sp + 0x2c8#64) ↦₃₂ u2c8) ∗
       ((s.sp + 0x2cc#64) ↦₃₂ u2cc) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 7
  refine call_memset hms _ (s.sp + 512#64) 0#8 192 (by decide) _ 0x2189f0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, cc22, cc23, cc24, cc25, cc26, cc27, cc28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 cc22 cc23 cc24 cc25 cc26 cc27 cc28 cfp cv
  have hd8 : BitVec.truncate 64 (sf.readVReg128 8#5) = BitVec.truncate 64 (s.readVReg128 8#5) := by
    have := congrArg Prod.fst cv
    simpa [calleeSavedVRegs, VRegFile.calleeSaved, State.readVReg128] using this
  rw [← hspf]
  refine p1b sf c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 t0 t1 t2 t3
    h16 a60 a68 a70 a78 a90 a98 u1c0 u1c8 u1d0 u1d4 u1d8 u1dc u1e0 u1e4 u2c8 u2cc u1e8 u1f0 u1f8 F target post
    hpcf hrunf half ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cc24, hx24, hspf]
  · rw [c21, rev4]
  · rw [c19, rev4, p1_x19a]
  · rw [cc28, hx28]
  · rw [cc26, hx26]
  · rw [cfp]; exact hx29
  · rw [cc25, hx25]
  · rw [cc27]
  intro s' hpc' hrun' hal' hsp' h8 h24 h21 h19 h27 hk
  rw [hd8, hspf]
  refine hnext s' hpc' hrun' hal' (hsp'.trans hspf) h8 (by rw [h24, hspf]) h21 h19 h27 ?_
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [k1 r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c20
    · exact cc22
    · exact cc23
    · exact cc25
    · exact cc26
    · exact cc28
  · rw [k2]; exact cfp
  · rw [k3]; exact cv

end Harness.Sha2.Chain16
