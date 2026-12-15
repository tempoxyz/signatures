/-
`xmss_pk_from_sig::<16>`'s prologue: the frame, the call to `wots_digits::<16>`, the setup up to
the outer loop (`0x22c738`).
-/
import Harness.Shake.Xpk16Core
import Harness.Shake.WDig16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc Harness.Shake.WDig

namespace Harness.Shake.Xpk16

arm64_proof_prelude

/-- The call to `wots_digits::<16>`. -/
theorem call_wdig16 (h : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (s : State) (out msgp : BitVec 64) (msg : List (BitVec 8)) (off0 : Nat)
    (hm : msg.length = 16) (hoff : off0 + 1200 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217d2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → ∀ capF pOff off : Nat,
      off0 ≤ pOff → pOff + 140 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1200 →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((out + 16#64) ↦₆₄ 35#64) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig16.wdig msg)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
         HeapAt off ∗ (msgp ↦ₛ msg) ∗ stackFrameAt s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 224 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, msgp, msg, off0)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [WDig16.wdig16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hm, hoff⟩, by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [WDig16.wdig16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [WDig16.wdig16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [WDig16.wdig16Spec, sepExists_sepConj_left]
    refine SepWP.exists_elim fun capF => SepWP.exists_elim fun pOff => SepWP.exists_elim fun off => ?_
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun ⟨h1, h2, h3, h4⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs capF pOff off h1 h2 h3 h4)
    simp only [sepConj_assoc]

set_option maxHeartbeats 8000000 in
/-- The prologue: save, open the 928-byte frame, store the arguments, call `wots_digits`. The
layer is the stack argument at the entry `sp`. -/
theorem ppro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 a0 a2 a3 : BitVec 64)
    (a1 layer : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c650#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x217d2c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 928#64 → s'.readReg64 .lr = 0x22c698#64 →
      s'.readReg64 (.gpr 0#5) = s.sp - 792#64 →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 5#5) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 7#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 6#5) →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 ((s.readReg64 (.gpr 2#5)).truncate 32) →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 928#64 + 8#64) ↦₆₄ s.readReg64 (.gpr 0#5)) ∗
         ((s.sp - 928#64 + 20#64) ↦₃₂ (s.readReg64 (.gpr 1#5)).truncate 32) ∗
         ((s.sp - 928#64 + 24#64) ↦₆₄ s.readReg64 (.gpr 4#5)) ∗
         ((s.sp - 928#64 + 56#64) ↦₆₄ s.readReg64 (.gpr 3#5)) ∗ (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 928#64 + 8#64) ↦₆₄ a0) ∗ ((s.sp - 928#64 + 20#64) ↦₃₂ a1) ∗
       ((s.sp - 928#64 + 24#64) ↦₆₄ a2) ∗ ((s.sp - 928#64 + 56#64) ↦₆₄ a3) ∗
       (s.sp ↦₃₂ layer) ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 18
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- After `wots_digits`: `start::<16>` of the public-key sponge at `sp + 160` with
`ADRS = (layer, tree, WOTS_PK, kp, 0, 0)` at `sp + 624`, the loop's slots and tables, the loop's
registers. -/
theorem pset (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seedp tree cap ptr siglen : BitVec 64) (seed : List (BitVec 8))
    (hseed : seed.length = 16) (layer kp : BitVec 32)
    (u1 u2 u3 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c698#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree) (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (hnext : ∀ s' : State, s'.pc = 0x22c738#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsP s' seedp tree layer kp → s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 160#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1) ∗
         ((s.sp + 160#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2) ∗
         At (s.sp + 624#64) layer tree 1#32 kp 0#32 0#32 ∗
         ((s.sp + 136#64) ↦₆₄ cap) ∗ ((s.sp + 144#64) ↦₆₄ ptr) ∗ ((s.sp + 152#64) ↦₆₄ 35#64) ∗
         ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 35#64) ∗
         ((s.sp + 40#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ (siglen >>> 4)) ∗ TabP s.sp ∗
         (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 160#64) 208 ∗ memRegion (s.sp + 624#64) 28 ∗
       ((s.sp + 136#64) ↦₆₄ cap) ∗ ((s.sp + 144#64) ↦₆₄ ptr) ∗
       ((s.sp + 152#64) ↦₆₄ 35#64) ∗ ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ u1) ∗
       ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗
       ((s.sp + 64#64) ↦₆₄ t0) ∗ ((s.sp + 72#64) ↦₆₄ t1) ∗ ((s.sp + 80#64) ↦₆₄ t2) ∗
       ((s.sp + 88#64) ↦₆₄ t3) ∗ ((s.sp + 96#64) ↦₆₄ t4) ∗ ((s.sp + 104#64) ↦₆₄ t5) ∗
       ((s.sp + 112#64) ↦₆₄ t6) ∗ ((s.sp + 120#64) ↦₆₄ t7) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk16_hasCode
  rw [sepConj_left_comm]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [sepConj_left_comm]
  simp only [Cells]
  wp_sym_steps 13
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash16.call_start16 h16 _ (s.sp + 160#64)
    seedp (s.sp + 624#64) seed hseed layer tree 1#32 kp 0#32 0#32
    (((s.sp + 136#64) ↦₆₄ cap) ∗ ((s.sp + 144#64) ↦₆₄ ptr) ∗
     ((s.sp + 152#64) ↦₆₄ 35#64) ∗ ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ u1) ∗
     ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗
     ((s.sp + 64#64) ↦₆₄ t0) ∗ ((s.sp + 72#64) ↦₆₄ t1) ∗ ((s.sp + 80#64) ↦₆₄ t2) ∗
     ((s.sp + 88#64) ↦₆₄ t3) ∗ ((s.sp + 96#64) ↦₆₄ t4) ∗ ((s.sp + 104#64) ↦₆₄ t5) ∗
     ((s.sp + 112#64) ↦₆₄ t6) ∗ ((s.sp + 120#64) ↦₆₄ t7) ∗ Thash16.Tables2 ∗ F)
    0x22c6cc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, pointsTo64_split32, lo_append, hi_append]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm, Thash16.Tables2]
  rw [← hspf]
  simp only [TabP] at hnext
  wp_sym_steps 23
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, Thash16.Tables2, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

/-- The digits: 35 of them, each below 16. -/
theorem wdig_length (msg : List (BitVec 8)) (hm : msg.length = 16) : (WDig16.wdig msg).length = 35 := by
  simp [WDig16.wdig, WDig.digs_length, hm]

theorem wdig_lt (msg : List (BitVec 8)) : ∀ j (hj : j < (WDig16.wdig msg).length),
    (WDig16.wdig msg)[j] < 16 := by
  intro j hj
  have hm : (WDig16.wdig msg)[j] ∈ WDig16.wdig msg := List.getElem_mem hj
  generalize (WDig16.wdig msg)[j] = x at hm ⊢
  simp only [WDig16.wdig, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · have := WDig.digs_le msg _ hm; omega
  all_goals (subst hm; exact Nat.mod_lt _ (by decide))

end Harness.Shake.Xpk16
