import Harness.Sha2.BvBits
import Harness.Sha2.Chain16Round
import Harness.MemOps
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16

arm64_proof_prelude

/-- The word `rev` stores: `x` byte-reversed. -/
abbrev rv (x : BitVec 32) : BitVec 32 := BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 x))

theorem p3_x28 (a : BitVec 32) : BitVec.setWidth 64 (rv a) =
    BitVec.setWidth 64 (a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem p3_x26 (a b : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (rv a) >>> 16) |||
      BitVec.setWidth 32 (BitVec.zeroExtend 64 (rv b) &&& 65535#64) <<< 16) =
    BitVec.setWidth 64 (b.extractLsb' 16 8 ++ b.extractLsb' 24 8 ++ a.extractLsb' 0 8 ++ a.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem p3_x29 (b c : BitVec 32) :
    BitVec.setWidth 64 (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 16 (rv b)) |||
      BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 (rv c)) <<< 16) =
    BitVec.setWidth 64 (c.extractLsb' 16 8 ++ c.extractLsb' 24 8 ++ b.extractLsb' 0 8 ++ b.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem p3_x25 (c d : BitVec 32) :
    BitVec.setWidth 64 (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 16 (rv c)) |||
      BitVec.setWidth 32 (BitVec.zeroExtend 64 (rv d) &&& 65535#64) <<< 16) =
    BitVec.setWidth 64 (d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++ c.extractLsb' 0 8 ++ c.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem p3_x6 (d v : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v &&& 18446744073709486080#64 |||
      BitVec.setWidth 64 (rv d) >>> 16 &&& 65535#64)) =
    BitVec.setWidth 64 (v.extractLsb' 16 16 ++ d.extractLsb' 0 8 ++ d.extractLsb' 8 8) := by
  simp only [rv, rev32_64]; bv_lanes

theorem split16_back (a b : BitVec 64) (v : BitVec 32) (hab : a + 2#64 = b) :
    ((a ↦₁₆ v.extractLsb' 0 16) ∗ (b ↦₁₆ v.extractLsb' 16 16)) = (a ↦₃₂ v) := by
  rw [pointsTo32_split16, hab]

set_option maxHeartbeats 16000000 in
/-- The feed-forward of the first four words, the chain bytes rebuilt, the counter bumped. -/
theorem p3 (s : State) (A B C D w0 w1 w2 w3 tw ew u0 u1 u2 u3 v2cc : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218b64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx16 : s.readReg64 (.gpr 16#5) = BitVec.setWidth 64 A)
    (hx15 : s.readReg64 (.gpr 15#5) = BitVec.setWidth 64 B)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 C)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 D)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 w0)
    (hx30 : s.readReg64 (.gpr 30#5) = BitVec.setWidth 64 w1)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w2)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.setWidth 64 w3)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 tw)
    (hnext : ∀ s' : State, s'.pc = (if tw + 1#32 = ew then 0x218bd0#64 else 0x2189d4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (tw + 1#32) →
      s'.readReg64 (.gpr 28#5) = BitVec.setWidth 64 ((A + w0).extractLsb' 0 8 ++ (A + w0).extractLsb' 8 8 ++
        (A + w0).extractLsb' 16 8 ++ (A + w0).extractLsb' 24 8) →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 ((B + w1).extractLsb' 16 8 ++ (B + w1).extractLsb' 24 8 ++
        (A + w0).extractLsb' 0 8 ++ (A + w0).extractLsb' 8 8) →
      s'.readReg64 (.gpr 29#5) = BitVec.setWidth 64 ((C + w2).extractLsb' 16 8 ++ (C + w2).extractLsb' 24 8 ++
        (B + w1).extractLsb' 0 8 ++ (B + w1).extractLsb' 8 8) →
      s'.readReg64 (.gpr 25#5) = BitVec.setWidth 64 ((D + w3).extractLsb' 16 8 ++ (D + w3).extractLsb' 24 8 ++
        (C + w2).extractLsb' 0 8 ++ (C + w2).extractLsb' 8 8) →
      s'.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (v2cc.extractLsb' 16 16 ++ (D + w3).extractLsb' 0 8 ++
        (D + w3).extractLsb' 8 8) →
      KeepRegsV [4#5, 7#5, 19#5, 20#5, 21#5, 23#5, 24#5, 27#5, 30#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 0x1c0#64) ↦₃₂ rv (A + w0)) ∗ ((s.sp + 0x1c4#64) ↦₃₂ rv (B + w1)) ∗
         ((s.sp + 0x1c8#64) ↦₃₂ rv (C + w2)) ∗ ((s.sp + 0x1cc#64) ↦₃₂ rv (D + w3)) ∗
         ((s.sp + 0x2cc#64) ↦₃₂ v2cc) ∗ ((s.sp + 0x8c#64) ↦₃₂ ew) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 0x1c0#64) ↦₃₂ u0) ∗ ((s.sp + 0x1c4#64) ↦₃₂ u1) ∗ ((s.sp + 0x1c8#64) ↦₃₂ u2) ∗
       ((s.sp + 0x1cc#64) ↦₃₂ u3) ∗ ((s.sp + 0x2cc#64) ↦₃₂ v2cc) ∗ ((s.sp + 0x8c#64) ↦₃₂ ew) ∗ F)
      post := by
  have hcode := chain_hasCode
  wp_sym_steps 13
  rw [pointsTo32_split16 (s.sp + 452#64), pointsTo32_split16 (s.sp + 456#64),
    show s.sp + 452#64 + 2#64 = s.sp + 454#64 by bv_omega,
    show s.sp + 456#64 + 2#64 = s.sp + 458#64 by bv_omega]
  wp_sym_steps 15
  rw [split16_back (s.sp + 452#64) (s.sp + 454#64) _ (by bv_omega),
    split16_back (s.sp + 456#64) (s.sp + 458#64) _ (by bv_omega)]
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases h : tw + 1#32 = ew <;> simp [wp_norm, h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; exact p3_x28 _
  · simp only [wp_norm]; exact p3_x26 _ _
  · simp only [wp_norm]; exact p3_x29 _ _
  · simp only [wp_norm]; exact p3_x25 _ _
  · simp only [wp_norm]; exact p3_x6 _ _
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain16
