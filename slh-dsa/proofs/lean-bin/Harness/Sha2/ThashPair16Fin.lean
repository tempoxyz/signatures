/-
`thash_pair::<16>` around the round loop: the setup before it (`0x2198f0`: the chaining state
from `seed + 64` into the working variables and a second copy, the table and array pointers,
`t = 0`) and the end after it (`0x2199ac`: add-back of the first four words, their big-endian
bytes to `out`, the registers restored, the return).
-/
import Harness.Sha2.ThashPair16Round
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.ThashPair16

arm64_proof_prelude

/-- The copy of the first four chaining words the loop leaves alone, for the add-back. -/
def HT (s : State) (h0 h1 h2 h3 : BitVec 32) : Prop :=
  s.readReg64 (.gpr 13#5) = BitVec.setWidth 64 h0 ∧ s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 h1 ∧
  s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 h2 ∧ s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 h3

theorem HT.of_keep {s s' : State} {h0 h1 h2 h3 : BitVec 32} (h : HT s h0 h1 h2 h3)
    (hk : KeepRegs RKt s s') : HT s' h0 h1 h2 h3 := by
  obtain ⟨h13, h11, h9, h8⟩ := h
  exact ⟨(hk.1 13#5 (by decide)).trans h13, (hk.1 11#5 (by decide)).trans h11,
    (hk.1 9#5 (by decide)).trans h9, (hk.1 8#5 (by decide)).trans h8⟩

set_option maxHeartbeats 16000000 in
/-- The setup before the round loop. -/
theorem init (s : State) (seed : BitVec 64) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2198f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = seed)
    (hnext : ∀ s' : State, s'.pc = 0x219920#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 16#5) = 0x200708#64 →
      s'.readReg64 (.gpr 18#5) = s.sp + 64#64 →
      s'.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (4 * 0) →
      RegsT s' (h0, h1, h2, h3, h4, h5, h6, h7) → HT s' h0 h1 h2 h3 →
      KeepRegs [1#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] s s' →
      SepWP Harness.Text.textProg target s' (((seed + 64#64) ↦₃₂ h0) ∗ ((seed + 68#64) ↦₃₂ h1) ∗ ((seed + 72#64) ↦₃₂ h2) ∗ ((seed + 76#64) ↦₃₂ h3) ∗ ((seed + 80#64) ↦₃₂ h4) ∗ ((seed + 84#64) ↦₃₂ h5) ∗ ((seed + 88#64) ↦₃₂ h6) ∗ ((seed + 92#64) ↦₃₂ h7) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((seed + 64#64) ↦₃₂ h0) ∗ ((seed + 68#64) ↦₃₂ h1) ∗ ((seed + 72#64) ↦₃₂ h2) ∗ ((seed + 76#64) ↦₃₂ h3) ∗ ((seed + 80#64) ↦₃₂ h4) ∗ ((seed + 84#64) ↦₃₂ h5) ∗ ((seed + 88#64) ↦₃₂ h6) ∗ ((seed + 92#64) ↦₃₂ h7) ∗ F) post := by
  have hcode := tp_hasCode
  wp_sym_steps 12
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 64000000 in
/-- After the round loop, on the expanded cells: each out byte is the specified byte of an
added-back word, the callee-saved registers restored and the frame popped. -/
theorem fin (s : State) (S out : BitVec 64) (a b c d h0 h1 h2 h3 : BitVec 32)
    (o0 o1 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2199ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 a)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.setWidth 64 b)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.setWidth 64 c)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 d)
    (hh : HT s h0 h1 h2 h3)
    (hnext : ∀ (s' : State) (t0 t1 t2 t3 : BitVec 32) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8),
      t0 = a + h0 → t1 = b + h1 → t2 = c + h2 → t3 = d + h3 →
      d0 = t0.extractLsb' 24 8 → d1 = t0.extractLsb' 16 8 → d2 = t0.extractLsb' 8 8 → d3 = t0.extractLsb' 0 8 → d4 = t1.extractLsb' 24 8 → d5 = t1.extractLsb' 16 8 → d6 = t1.extractLsb' 8 8 → d7 = t1.extractLsb' 0 8 → d8 = t2.extractLsb' 24 8 → d9 = t2.extractLsb' 16 8 → d10 = t2.extractLsb' 8 8 → d11 = t2.extractLsb' 0 8 → d12 = t3.extractLsb' 24 8 → d13 = t3.extractLsb' 16 8 → d14 = t3.extractLsb' 8 8 → d15 = t3.extractLsb' 0 8 →
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 416#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15) ∗
       ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗
       ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := tp_hasCode
  subst hsp
  obtain ⟨h13, h11, h9, h8⟩ := hh
  rw [Harness.Shake.Thash32.tword out o0, Harness.Shake.Thash32.tword (out + 8#64) o1]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 47
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  all_goals try simp only [db0, db8, db16, db24]
  all_goals try (simp [wp_norm]; done)

end Harness.Sha2.ThashPair16
