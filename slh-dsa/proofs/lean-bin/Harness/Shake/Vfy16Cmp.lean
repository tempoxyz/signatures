/-
`slh_verify_with::<Shake, 16>`'s final compare (`0x232ce4`): the public key's root, reassembled
from the halfwords spilled before `h_msg`, against the hypertree's node at `sp + 0x90`.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Climb16
import Harness.MemOps
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Vfy16

arm64_proof_prelude

theorem pack_eq_iff (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 = c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0) ↔
      [b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  constructor
  · intro h; rw [← unpack64_pack64, h, unpack64_pack64]
  · intro h; simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

set_option maxHeartbeats 8000000 in
/-- The root word the compare builds from four halfwords. -/
theorem rootw (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (BitVec.zeroExtend 64 (c1 ++ c0) ||| BitVec.zeroExtend 64 (c3 ++ c2) <<< 16 |||
      BitVec.setWidth 64 (BitVec.zeroExtend 32 (c5 ++ c4) ||| BitVec.zeroExtend 32 (c7 ++ c6) <<< 16) <<< 32) =
    c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 64 (
    rcases j with _ | j
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append]
      simp)
  omega

theorem cmp_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (if (if (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 ==
              c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0) = true then
            (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 !=
              c15 ++ c14 ++ c13 ++ c12 ++ c11 ++ c10 ++ c9 ++ c8)
          else true) = true then 0#64 else 1#64) =
      (if [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64 else 0#64) := by
  have e : ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
      [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ↔
      ([b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] ∧
       [b8, b9, b10, b11, b12, b13, b14, b15] = [c8, c9, c10, c11, c12, c13, c14, c15]) := by
    simp only [List.cons.injEq, and_true, and_assoc]
  have k1 := pack_eq_iff b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
  have k2 := pack_eq_iff b8 b9 b10 b11 b12 b13 b14 b15 c8 c9 c10 c11 c12 c13 c14 c15
  by_cases e1 : [b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] <;>
  by_cases e2 : [b8, b9, b10, b11, b12, b13, b14, b15] = [c8, c9, c10, c11, c12, c13, c14, c15] <;>
  simp only [e, e1, e2, ← k1, ← k2] at * <;> simp_all

/-- What the compare leaves alone. -/
abbrev KM : List (BitVec 5) :=
  [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 32000000 in
/-- `0x232ce4`: the root, reassembled from its spilled halfwords, against the node at
`sp + 0x90`; `x0 = 1` exactly when they are equal. -/
theorem vcmp (s : State) (node : List (BitVec 8)) (hnode : node.length = 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ce4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x232a24#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 0#5) =
        (if node = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      KeepRegsV KM s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 16#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
         ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
         ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
         ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
         ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
         ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
         ((s.sp + 144#64) ↦ₛ node) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
       ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
       ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
       ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
       ((s.sp + 144#64) ↦ₛ node) ∗ F) post := by
  have hcode := vfy16_hasCode
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    Climb16.len16 node hnode
  rw [Climb16.split16 (s.sp + 144#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 144#64 + 8#64 = s.sp + 152#64 from by bv_omega]
  wp_sym_steps 15
  rw [rootw c0 c1 c2 c3 c4 c5 c6 c7, rootw c8 c9 c10 c11 c12 c13 c14 c15]
  rw [cmp_eq]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · rw [Climb16.split16 (s.sp + 144#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 144#64 + 8#64 = s.sp + 152#64 from by bv_omega]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KM, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy16
