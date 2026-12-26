/-
`slh_sign_internal_with::<Shake, 16>`: the head of one hypertree layer (`0x22a794` to `0x22a7cc`):
the WOTS+ digits of the current root by `wots_digits::<16>`, the empty WOTS+ signature `Vec<u8>`
at `sp + 0x178`, the chain count at `sp + 0x40`, the digit pointer at `sp + 0xa0`.
-/
import Harness.Shake.Sign16WChain
import Harness.Shake.Xpk16Pro
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the head keeps. -/
abbrev KLH : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 29#5]

set_option maxHeartbeats 8000000 in
/-- `0x22a794`: the arguments of `wots_digits::<16>(sp + 0x160, sp + 0x150)` and the call. -/
theorem lhA (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x217d2c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x22a7a0#64 →
      s'.readReg64 (.gpr 0#5) = s.sp + 352#64 → s'.readReg64 (.gpr 1#5) = s.sp + 336#64 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign16_hasCode
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- `0x22a7a0`: the empty signature `Vec`, the count `35` saved, the digit pointer saved. -/
theorem lhB (s : State) (dp z0 z1 z2 z3 z4 z5 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a7a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hnext : ∀ s' : State, s'.pc = 0x22a7cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 27#5) = 0#64 → s'.readReg64 (.gpr 28#5) = 0#64 →
      KeepRegsV KLH s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 360#64) ↦₆₄ dp) ∗ ((s.sp + 368#64) ↦₆₄ 35#64) ∗
         ((s.sp + 376#64) ↦₆₄ 0#64) ∗ ((s.sp + 384#64) ↦₆₄ 1#64) ∗
         ((s.sp + 392#64) ↦₆₄ 0#64) ∗ ((s.sp + 64#64) ↦₆₄ 35#64) ∗
         ((s.sp + 160#64) ↦₆₄ dp) ∗ ((s.sp + 56#64) ↦₆₄ 1#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 360#64) ↦₆₄ dp) ∗ ((s.sp + 368#64) ↦₆₄ 35#64) ∗
       ((s.sp + 376#64) ↦₆₄ z0) ∗ ((s.sp + 384#64) ↦₆₄ z1) ∗
       ((s.sp + 392#64) ↦₆₄ z2) ∗ ((s.sp + 64#64) ↦₆₄ z3) ∗
       ((s.sp + 160#64) ↦₆₄ z4) ∗ ((s.sp + 56#64) ↦₆₄ z5) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 5
  try simp only [hx27]
  have hz : ((35#64 : BitVec 64) == 0#64) = false := by decide
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 6
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KLH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]


/-- What the whole head keeps. -/
abbrev KLA : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5]

set_option maxHeartbeats 16000000 in
/-- The layer head, `0x22a794` to `0x22a7cc`: the digits of the root at `sp + 0x150` in a fresh
arena buffer, the empty signature `Vec` at `sp + 0x178`. -/
theorem lhead (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (s : State) (root : List (BitVec 8)) (hroot : root.length = 16) (off0 : Nat)
    (hoff : off0 + 1200 ≤ 0x1000000) (z0 z1 z2 z3 z4 z5 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hnext : ∀ (s' : State) (capF pOff off : Nat),
      off0 ≤ pOff → pOff + 140 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1200 →
      s'.pc = 0x22a7cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 27#5) = 0#64 → s'.readReg64 (.gpr 28#5) = 0#64 →
      KeepRegsV KLA s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 360#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗ ((s.sp + 368#64) ↦₆₄ 35#64) ∗
         ((s.sp + 376#64) ↦₆₄ 0#64) ∗ ((s.sp + 384#64) ↦₆₄ 1#64) ∗
         ((s.sp + 392#64) ↦₆₄ 0#64) ∗ ((s.sp + 64#64) ↦₆₄ 35#64) ∗
         ((s.sp + 160#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗ ((s.sp + 56#64) ↦₆₄ 1#64) ∗
         (((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
          memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
          ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig16.wdig root)) ∗
          memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
          HeapAt off ∗ ((s.sp + 336#64) ↦ₛ root) ∗ stackFrameAt s.sp 224 ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 352#64) 24 ∗ ((s.sp + 336#64) ↦ₛ root) ∗ HeapAt off0 ∗
       stackFrameAt s.sp 224 ∗
       (((s.sp + 376#64) ↦₆₄ z0) ∗ ((s.sp + 384#64) ↦₆₄ z1) ∗
        ((s.sp + 392#64) ↦₆₄ z2) ∗ ((s.sp + 64#64) ↦₆₄ z3) ∗
        ((s.sp + 160#64) ↦₆₄ z4) ∗ ((s.sp + 56#64) ↦₆₄ z5) ∗ F)) post := by
  refine lhA s _ target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 h0 h1 k1
  rw [show stackFrameAt s.sp 224 = stackFrameAt s1.sp 224 by rw [hsp1]]
  refine Xpk16.call_wdig16 hwd s1 (s.sp + 352#64) (s.sp + 336#64) root off0 hroot hoff _ _ _ _
    hpc1 hrun1 hal1 hlr1 h0 h1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 capF pOff off q1 q2 q3 q4
  have k2 : KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s1 s2 :=
    KeepRegsV.of_calleeSaved (by decide) hcs2
  have e2 : s2.sp = s.sp := hsp2.trans hsp1
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepWP_of_pre_eq ?_ (lhB s2 (0x244638#64 + BitVec.ofNat 64 pOff) z0 z1 z2 z3 z4 z5
    (((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig16.wdig root)) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
      HeapAt off ∗ ((s.sp + 336#64) ↦ₛ root) ∗ stackFrameAt s.sp 224 ∗ F)
    target post hpc2 hrun2 hal2 (by rw [k2.1 27#5 (by decide), k1.1 27#5 (by decide), hx27]) ?_)
  · rw [e2, hsp1]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h27 h28 k3
  refine sepWP_of_pre_eq ?_ (hnext s3 capF pOff off q1 q2 q3 q4 hpc3 hrun3 hal3
    (hsp3.trans e2) h27 h28
    (KeepRegsV.trans (KeepRegsV.mono (by decide) k1)
      (KeepRegsV.trans (KeepRegsV.mono (by decide) k2) (KeepRegsV.mono (by decide) k3))))
  rw [e2]

end Harness.Shake.Sign16
