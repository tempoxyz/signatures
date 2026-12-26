import Harness.Sha2.BvBits
import Harness.Sha2.Chain16Head

open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16

open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem xm28 (h16 : BitVec 16) (d22 d23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (h16 ++ d23 ++ d22) &&& 281470681808895#64)) =
      BitVec.setWidth 64 (0#16 ++ d23 ++ d22) := by
  bv_lanes

theorem xm12 (c21 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (0#16 ++ c21 ++ 0#8))) =
      BitVec.setWidth 64 (0#16 ++ c21 ++ 0#8) := by
  bv_lanes

set_option maxHeartbeats 16000000 in
theorem xtail (s : State) (sp0 a iv n bp c3 c5 : BitVec 64) (h16 : BitVec 16) (c20 c21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 : BitVec 8)
    (v : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218bd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp0)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (0#16 ++ c21 ++ 0#8))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 c20)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ d23 ++ d22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (d27 ++ d26 ++ d25 ++ d24))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (d31 ++ d30 ++ d29 ++ d28))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (d35 ++ d34 ++ d33 ++ d32))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (d39 ++ d38 ++ d37 ++ d36))
    (hk : ∀ s' : State, s'.pc = (if iv + 1#64 = n then 0x218bec#64 else 0x218748#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 1#5) = iv + 1#64 → s'.readReg64 (.gpr 2#5) = n →
      s'.readReg64 (.gpr 3#5) = c3 → s'.readReg64 (.gpr 5#5) = c5 → s'.readReg64 (.gpr 11#5) = bp →
      KeepRegsV [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((sp0 + 0x8#64) ↦₆₄ bp) ∗ ((sp0 + 0x10#64) ↦₆₄ c3) ∗ ((sp0 + 0x18#64) ↦₆₄ c5) ∗
         ((sp0 + 0x20#64) ↦₆₄ a) ∗ ((sp0 + 0x28#64) ↦₆₄ iv) ∗ ((sp0 + 0x30#64) ↦₆₄ n) ∗
         ((sp0 + 0x2c8#64) ↦₃₂ v) ∗ ((a + 16#64) ↦₈ (v.extractLsb' 0 8)) ∗ ((a + 17#64) ↦₈ (v.extractLsb' 8 8)) ∗
         ((a + 18#64) ↦₈ (v.extractLsb' 16 8)) ∗ ((a + 19#64) ↦₈ (v.extractLsb' 24 8)) ∗
         ((a + 20#64) ↦₈ c20) ∗ ((a + 21#64) ↦₈ c21) ∗ ((a + 22#64) ↦₈ d22) ∗ ((a + 23#64) ↦₈ d23) ∗ ((a + 24#64) ↦₈ d24) ∗ ((a + 25#64) ↦₈ d25) ∗ ((a + 26#64) ↦₈ d26) ∗ ((a + 27#64) ↦₈ d27) ∗ ((a + 28#64) ↦₈ d28) ∗ ((a + 29#64) ↦₈ d29) ∗ ((a + 30#64) ↦₈ d30) ∗ ((a + 31#64) ↦₈ d31) ∗ ((a + 32#64) ↦₈ d32) ∗ ((a + 33#64) ↦₈ d33) ∗ ((a + 34#64) ↦₈ d34) ∗ ((a + 35#64) ↦₈ d35) ∗ ((a + 36#64) ↦₈ d36) ∗ ((a + 37#64) ↦₈ d37) ∗ ((a + 38#64) ↦₈ d38) ∗ ((a + 39#64) ↦₈ d39) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((sp0 + 0x8#64) ↦₆₄ bp) ∗ ((sp0 + 0x10#64) ↦₆₄ c3) ∗ ((sp0 + 0x18#64) ↦₆₄ c5) ∗
       ((sp0 + 0x20#64) ↦₆₄ a) ∗ ((sp0 + 0x28#64) ↦₆₄ iv) ∗ ((sp0 + 0x30#64) ↦₆₄ n) ∗
       ((sp0 + 0x2c8#64) ↦₃₂ v) ∗ ((a + 16#64) ↦₈ u16) ∗ ((a + 17#64) ↦₈ u17) ∗ ((a + 18#64) ↦₈ u18) ∗ ((a + 19#64) ↦₈ u19) ∗ ((a + 20#64) ↦₈ u20) ∗ ((a + 21#64) ↦₈ u21) ∗ ((a + 22#64) ↦₈ u22) ∗ ((a + 23#64) ↦₈ u23) ∗ ((a + 24#64) ↦₈ u24) ∗ ((a + 25#64) ↦₈ u25) ∗ ((a + 26#64) ↦₈ u26) ∗ ((a + 27#64) ↦₈ u27) ∗ ((a + 28#64) ↦₈ u28) ∗ ((a + 29#64) ↦₈ u29) ∗ ((a + 30#64) ↦₈ u30) ∗ ((a + 31#64) ↦₈ u31) ∗ ((a + 32#64) ↦₈ u32) ∗ ((a + 33#64) ↦₈ u33) ∗ ((a + 34#64) ↦₈ u34) ∗ ((a + 35#64) ↦₈ u35) ∗ ((a + 36#64) ↦₈ u36) ∗ ((a + 37#64) ↦₈ u37) ∗ ((a + 38#64) ↦₈ u38) ∗ ((a + 39#64) ↦₈ u39) ∗ F) post := by
  subst hsp
  have hcode := chain_hasCode
  wp_sym_steps 7
  refine Sched.pre_eq (Eq.symm (by sep_frame)) (wback _ s.sp a iv n c20 c21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39
    v _ target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp only [wp_norm])
    (by simp [wp_norm, hx21]) (by simp only [wp_norm]; exact xm28 _ _ _)
    (by simp [wp_norm, hx26]) (by simp [wp_norm, hx29]) (by simp [wp_norm, hx25]) (by simp [wp_norm, hx6]) ?_)
  intro s' hpc' hrun' hal' hsp' hx1' hkv
  refine Sched.pre_eq ?_ (hk s' hpc' hrun' hal' hsp' hx1' ?_ ?_ ?_ ?_ ?_)
  · sep_frame
  · rw [hkv.1 2#5 (by simp)]; simp [wp_norm]
  · rw [hkv.1 3#5 (by simp)]; simp [wp_norm]
  · rw [hkv.1 5#5 (by simp)]; simp [wp_norm]
  · rw [hkv.1 11#5 (by simp)]; simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (rw [hkv.1 _ (by simp)]; simp [wp_norm])
    · rw [hkv.2.2]; simp [wp_norm]

end Harness.Sha2.Chain16
