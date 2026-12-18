/-
`xmss_pk_from_sig::<32>`'s prologue: the frame, the call to `wots_digits::<32>`, the setup up to
the outer loop (`0x2315c0`).
-/
import Harness.Shake.Xpk32Core
import Harness.Shake.WDig32Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32 Harness.Alloc Harness.Shake.WDig
open Harness.Shake.Xmss16 (Saved Cells sepWP_mem28 merge32R)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

/-- The call to `wots_digits::<32>`. -/
theorem call_wdig32 (h : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (s : State) (out msgp : BitVec 64) (msg : List (BitVec 8)) (off0 : Nat)
    (hm : msg.length = 32) (hoff : off0 + 1800 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22600c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → ∀ capF pOff off : Nat,
      off0 ≤ pOff → pOff + 268 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((out + 16#64) ↦₆₄ 67#64) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig32.wdig msg)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
         HeapAt off ∗ (msgp ↦ₛ msg) ∗ stackFrameAt s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s.sp 224 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, msgp, msg, off0)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [WDig32.wdig32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hm, hoff⟩, by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [WDig32.wdig32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [WDig32.wdig32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [WDig32.wdig32Spec, sepExists_sepConj_left]
    refine SepWP.exists_elim fun capF => SepWP.exists_elim fun pOff => SepWP.exists_elim fun off => ?_
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun ⟨h1, h2, h3, h4⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs capF pOff off h1 h2 h3 h4)
    simp only [sepConj_assoc]

set_option maxHeartbeats 8000000 in
/-- The prologue: save, open the 912-byte frame, store the arguments, call `wots_digits`. The
layer is the stack argument at the entry `sp`. -/
theorem ppro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 a0 a2 a3 : BitVec 64)
    (a1 layer : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22600c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 912#64 → s'.readReg64 .lr = 0x23154c#64 →
      s'.readReg64 (.gpr 0#5) = s.sp - 840#64 →
      s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 5#5) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 7#5) →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 6#5) →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 ((s.readReg64 (.gpr 2#5)).truncate 32) →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer →
      s'.readReg64 (.gpr 27#5) = s.sp - 608#64 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 912#64 + 8#64) ↦₆₄ s.readReg64 (.gpr 0#5)) ∗
         ((s.sp - 912#64 + 20#64) ↦₃₂ (s.readReg64 (.gpr 1#5)).truncate 32) ∗
         ((s.sp - 912#64 + 24#64) ↦₆₄ s.readReg64 (.gpr 4#5)) ∗
         ((s.sp - 912#64 + 56#64) ↦₆₄ s.readReg64 (.gpr 3#5)) ∗ (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 912#64 + 8#64) ↦₆₄ a0) ∗ ((s.sp - 912#64 + 20#64) ↦₃₂ a1) ∗
       ((s.sp - 912#64 + 24#64) ↦₆₄ a2) ∗
       ((s.sp - 912#64 + 56#64) ↦₆₄ a3) ∗ (s.sp ↦₃₂ layer) ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 19
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  all_goals simp [wp_norm]

/-- The `lsr` by 5: division by 32. -/
theorem ulsr5 (x : Nat) (h : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 5 = BitVec.ofNat 64 (x / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem m576c (x : BitVec 64) :
    memRegion (x + 576#64) 208 = memRegion (x + 576#64) 28 ∗ memRegion (x + 604#64) 180 := by
  rw [show memRegion (x + 576#64) 208 = memRegion (x + 576#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- After `wots_digits`: `start::<32>` of the public-key sponge at `sp + 96` with
`ADRS = (layer, tree, WOTS_PK, kp, 0, 0)` at `sp + 576`, the loop's slots, the loop's registers. -/
theorem pset (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seedp tree cap ptr : BitVec 64) (siglen : Nat) (hsl : siglen < 2 ^ 32)
    (seed : List (BitVec 8)) (hseed : seed.length = 32) (layer kp : BitVec 32)
    (u0 u1 u2 u3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23154c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree) (h21 : s.readReg64 (.gpr 21#5) = seedp)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64)
    (hnext : ∀ s' : State, s'.pc = 0x2315c0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsP s' seedp layer kp → s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 96#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1) ∗
         ((s.sp + 96#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2) ∗
         At (s.sp + 576#64) layer tree 1#32 kp 0#32 0#32 ∗ ((s.sp + 64#64) ↦₆₄ tree) ∗
         ((s.sp + 72#64) ↦₆₄ cap) ∗ ((s.sp + 80#64) ↦₆₄ ptr) ∗ ((s.sp + 88#64) ↦₆₄ 67#64) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 32#64) ↦₆₄ 67#64) ∗
         ((s.sp + 40#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (siglen / 32)) ∗
         (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 96#64) 208 ∗ memRegion (s.sp + 576#64) 28 ∗
       ((s.sp + 72#64) ↦₆₄ cap) ∗ ((s.sp + 80#64) ↦₆₄ ptr) ∗ ((s.sp + 88#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 32#64) ↦₆₄ u1) ∗
       ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗ ((s.sp + 64#64) ↦₆₄ u0) ∗
       (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xpk32_hasCode
  rw [sepConj_left_comm]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [sepConj_left_comm]
  simp only [Cells]
  have a8 : s.sp + 576#64 + 8#64 = s.sp + 584#64 := by bv_omega
  have a16 : s.sp + 576#64 + 16#64 = s.sp + 592#64 := by bv_omega
  have a20 : s.sp + 576#64 + 20#64 = s.sp + 596#64 := by bv_omega
  have a24 : s.sp + 576#64 + 24#64 = s.sp + 600#64 := by bv_omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 14
  have e12 : s.sp + 588#64 = s.sp + 584#64 + 4#64 := by bv_omega
  rw [e12, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash32.call_start hs32 _ (s.sp + 96#64)
    seedp (s.sp + 576#64) seed hseed layer tree 1#32 kp 0#32 0#32
    (((s.sp + 64#64) ↦₆₄ tree) ∗ ((s.sp + 72#64) ↦₆₄ cap) ∗ ((s.sp + 80#64) ↦₆₄ ptr) ∗
     ((s.sp + 88#64) ↦₆₄ 67#64) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
     ((s.sp + 32#64) ↦₆₄ u1) ∗ ((s.sp + 40#64) ↦₆₄ u2) ∗ ((s.sp + 48#64) ↦₆₄ u3) ∗ F)
    0x231584#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At, a8, a16, a20, a24]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h21]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  wp_sym_steps 11
  rw [ulsr5 siglen (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

/-- The digits: 67 of them, each below 16. -/
theorem wdig_length (msg : List (BitVec 8)) (hm : msg.length = 32) : (WDig32.wdig msg).length = 67 := by
  simp [WDig32.wdig, WDig.digs_length, hm]

theorem wdig_lt (msg : List (BitVec 8)) : ∀ j (hj : j < (WDig32.wdig msg).length),
    (WDig32.wdig msg)[j] < 16 := by
  intro j hj
  have hm : (WDig32.wdig msg)[j] ∈ WDig32.wdig msg := List.getElem_mem hj
  generalize (WDig32.wdig msg)[j] = x at hm ⊢
  simp only [WDig32.wdig, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · have := WDig.digs_le msg _ hm; omega
  all_goals (subst hm; exact Nat.mod_lt _ (by decide))

end Harness.Shake.Xpk32
