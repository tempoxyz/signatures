/-
`slh_verify_with::<Shake, 16>` (`0x2329d0`): the prologue and the signature-length check, the
epilogue, the early return of `0`, the `with_context` call, and the `h_msg` setup/call.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Xmss16Frame
import Harness.Shake.HMsg16Ok
import Harness.Shake.WithContext
import Harness.Alloc.Heap
import Harness.Shake.Vfy16Nat
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Sponge.Finish

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The parameter structure the verifier reads through `x0`. -/
abbrev Prm (P : BitVec 64) (n m h d hp a k : Nat) : SepProp :=
  (P ↦₆₄ BitVec.ofNat 64 n) ∗ ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗
  ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 d) ∗
  ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗
  ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k)

theorem saved272 (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 176#64) ↦₆₄ x29) ∗ ((sp + 184#64) ↦₆₄ x30) ∗ ((sp + 192#64) ↦₆₄ x28) ∗
       ((sp + 200#64) ↦₆₄ x27) ∗ ((sp + 208#64) ↦₆₄ x26) ∗ ((sp + 216#64) ↦₆₄ x25) ∗
       ((sp + 224#64) ↦₆₄ x24) ∗ ((sp + 232#64) ↦₆₄ x23) ∗ ((sp + 240#64) ↦₆₄ x22) ∗
       ((sp + 248#64) ↦₆₄ x21) ∗ ((sp + 256#64) ↦₆₄ x20) ∗ ((sp + 264#64) ↦₆₄ x19)) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 272#64 - 96#64 = sp + 176#64 from by bv_omega,
    show sp + 272#64 - 88#64 = sp + 184#64 from by bv_omega,
    show sp + 272#64 - 80#64 = sp + 192#64 from by bv_omega,
    show sp + 272#64 - 72#64 = sp + 200#64 from by bv_omega,
    show sp + 272#64 - 64#64 = sp + 208#64 from by bv_omega,
    show sp + 272#64 - 56#64 = sp + 216#64 from by bv_omega,
    show sp + 272#64 - 48#64 = sp + 224#64 from by bv_omega,
    show sp + 272#64 - 40#64 = sp + 232#64 from by bv_omega,
    show sp + 272#64 - 32#64 = sp + 240#64 from by bv_omega,
    show sp + 272#64 - 24#64 = sp + 248#64 from by bv_omega,
    show sp + 272#64 - 16#64 = sp + 256#64 from by bv_omega,
    show sp + 272#64 - 8#64 = sp + 264#64 from by bv_omega]

/-- The epilogue at `0x232a24`: restore, close the 272-byte frame, return; `x0` is the result. -/
theorem vepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := vfy16_hasCode
  rw [saved272]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved272]; try ac_rfl
  all_goals simp [wp_norm, hrun]

/-- `0x232a20`: a signature of the wrong length; return `0`. -/
theorem vzero (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) = 0#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 1
  refine vepi _ x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 F post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal) ?_
  intro s' h1 h2 h3 h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv
  refine cast (congrArg (post _) (by simp [wp_norm])) (hnext s' h1 h2 (by rw [h3]; simp [wp_norm])
    (by rw [h0]; simp [wp_norm]) h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 (by rw [hv]; simp [wp_norm]))

theorem umaddl_ka (k a : Nat) (ha : a < 2 ^ 32) (hk : k * (a + 1) < 2 ^ 32) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 k * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (k * (a + 1)) := by
  rw [Nat.mul_succ] at hk ⊢
  have hk64 : k < 2 ^ 64 := by omega
  have ha64 : a < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt ha64]
  omega

theorem xB16 (hp : Nat) (h : hp < 2 ^ 20) :
    (BitVec.ofNat 64 hp + 35#64) * 16#64 = BitVec.ofNat 64 ((hp + 35) * 16) := by
  have _ := h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 16000000 in
/-- `0x2329d0` to the length check: save, open the 272-byte frame, read the parameters,
compute `X = (h' + 35)·16`, `k·(a + 1)`, and the signature size, compare with `x3`. -/
theorem vchk (s : State) (P : BitVec 64) (n m h d hp a k siglen : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (hn : n = 16) (hd : d < 2 ^ 32) (hhp : hp < 2 ^ 20) (ha : a < 2 ^ 8) (hk : k * (a + 1) < 2 ^ 32)
    (hsl : siglen < 2 ^ 64) (hd' : d * ((hp + 35) * 16) < 2 ^ 40)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2329d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State,
      s'.pc = (if siglen = 16 + 16 * (k * (a + 1)) + d * ((hp + 35) * 16) then 0x232a44#64
        else 0x232a20#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 272#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((hp + 35) * 16) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (k * (a + 1)) →
      s'.readReg64 (.gpr 25#5) = 16#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d * ((hp + 35) * 16)) →
      s'.readReg64 (.gpr 0#5) = P → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen →
      s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) →
      s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         Prm P n m h d hp a k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       Prm P n m h d hp a k ∗ F) post := by
  have hcode := vfy16_hasCode
  subst hn
  simp only [Prm]
  wp_sym_steps 20
  have hX := xB16 hp hhp
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) hk
  have hKA := umaddl_ka k a (by omega) hk
  have hD : (hp + 35) * 16 * d < 2 ^ 64 := by rw [Nat.mul_comm]; omega
  have hMulD : BitVec.ofNat 64 ((hp + 35) * 16) * BitVec.ofNat 64 d =
      BitVec.ofNat 64 (d * ((hp + 35) * 16)) := by
    rw [mulN _ _ hD, Nat.mul_comm]
  have hS : BitVec.ofNat 64 (d * ((hp + 35) * 16)) +
      (16#64 + 16#64 * BitVec.ofNat 64 (k * (a + 1))) =
      BitVec.ofNat 64 (16 + 16 * (k * (a + 1)) + d * ((hp + 35) * 16)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, mulN 16 _ (by omega),
      addN, addN]
    congr 1; omega
  simp only [z32 a (by omega), z32 k hk32, z32 d hd, z32 hp (by omega), hX, hKA, hMulD, hS]
  rw [beqN siglen _ hsl (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, hx3]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]

/-- What the `with_context` call setup leaves alone. -/
abbrev KCtx : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x232a44` to the `bl with_context` at `0x232a58`. -/
theorem vctx (s : State) (P : BitVec 64) (siglen : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s1 : State, s1.pc = 0x232464#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x232a5c#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 64#64 →
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 5#5) →
      s1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 siglen →
      s1.readReg64 (.gpr 27#5) = P → KeepRegsV KCtx s s1 →
      SepWP Harness.Text.textProg target s1 F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 6
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx3]) (by simp [wp_norm, hx0]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KCtx, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- The call to `with_context`. -/
theorem call_withContext (h : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (s : State) (out msgp ctxp : BitVec 64) (msg ctx : List (BitVec 8)) (off0 : Nat)
    (hctx : ctx.length < 256) (hmsg : msg.length < 2 ^ 24) (hoff0 : off0 < 2 ^ 32)
    (hbud : off0 + wcBudget ctx.length msg.length ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232464#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = ctxp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ctx.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      ∀ capF pOff offF : Nat,
      off0 ≤ pOff → pOff + (2 + ctx.length + msg.length) ≤ offF → offF ≤ 0x1000000 →
      offF ≤ off0 + wcBudget ctx.length msg.length →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄ BitVec.ofNat 64 capF) ∗
         ((out + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
           (offF - (pOff + (2 + ctx.length + msg.length))) ∗
         Harness.Alloc.HeapAt offF ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
         stackFrameAt s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ Harness.Alloc.HeapAt off0 ∗
       stackFrameAt s.sp 224 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, msgp, ctxp, msg, ctx, off0))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [withContextSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hctx, hmsg, hoff0, hbud⟩,
      by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [withContextSpec, sepExists_sepConj_left, sepConj_assoc]
    refine SepWP.exists_elim fun capF => SepWP.exists_elim fun pOff =>
      SepWP.exists_elim fun offF => ?_
    refine SepWP.pure_elim fun ⟨h1, h2, h3, h4⟩ => ?_
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs capF pOff offF h1 h2 h3 h4)
    simp only [sepConj_assoc]

/-- The public key's root as the verifier reads it: eight halfwords at `0x1244652`. -/
abbrev Root16 (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) : SepProp :=
  (0x1244652#64 ↦₁₆ h0) ∗ (0x1244654#64 ↦₁₆ h1) ∗ (0x1244656#64 ↦₁₆ h2) ∗ (0x1244658#64 ↦₁₆ h3) ∗
  (0x124465a#64 ↦₁₆ h4) ∗ (0x124465c#64 ↦₁₆ h5) ∗ (0x124465e#64 ↦₁₆ h6) ∗ (0x1244660#64 ↦₁₆ h7)

/-- What the argument block leaves alone. -/
abbrev KA : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 24#5, 26#5, 27#5]

set_option maxHeartbeats 16000000 in
/-- `0x232a5c` to the call of `h_msg`: confirm the signature length again, spill the root's
halfwords (two stay in `x28`, `x29`), `x0 = sp + 0x58` the digest `Vec`, `x1 = m`, `R` at
`0x1244662`, `PK.seed` at `0x1244642`, `PK.root` at `0x1244652`, and `with_context`'s buffer. -/
theorem vargs (s : State) (P wcp : BitVec 64) (m wcl ka dX : Nat)
    (hka : ka < 2 ^ 32) (hdX : dX < 2 ^ 40)
    (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (u0 u1 u2 u3 : BitVec 32) (v0 v1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ka)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 + 16 * ka + dX))
    (hx25 : s.readReg64 (.gpr 25#5) = 16#64)
    (hx27 : s.readReg64 (.gpr 27#5) = P)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 dX)
    (hnext : ∀ s1 : State, s1.pc = 0x22b2dc#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x232ac8#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 88#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m →
      s1.readReg64 (.gpr 2#5) = 0x1244662#64 → s1.readReg64 (.gpr 3#5) = 0x1244642#64 →
      s1.readReg64 (.gpr 4#5) = 0x1244652#64 → s1.readReg64 (.gpr 5#5) = wcp →
      s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 wcl →
      s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (16 * ka) →
      s1.readReg64 (.gpr 25#5) = 0x1244642#64 →
      s1.readReg64 (.gpr 28#5) = BitVec.zeroExtend 64 h5 →
      s1.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 h4 → KeepRegsV KA s s1 →
      SepWP Harness.Text.textProg target s1
        (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ Root16 h0 h1 h2 h3 h4 h5 h6 h7 ∗
         ((s.sp + 72#64) ↦₆₄ wcp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
         ((s.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 h2) ∗ ((s.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 h3) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 h0) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 h1) ∗
         ((s.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 h6) ∗ ((s.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 h7) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ Root16 h0 h1 h2 h3 h4 h5 h6 h7 ∗
       ((s.sp + 72#64) ↦₆₄ wcp) ∗ ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 wcl) ∗
       ((s.sp + 32#64) ↦₃₂ u0) ∗ ((s.sp + 36#64) ↦₃₂ u1) ∗ ((s.sp + 40#64) ↦₆₄ v0) ∗
       ((s.sp + 48#64) ↦₆₄ v1) ∗ ((s.sp + 56#64) ↦₃₂ u2) ∗ ((s.sp + 60#64) ↦₃₂ u3) ∗ F) post := by
  have hcode := vfy16_hasCode
  simp only [Root16]
  wp_sym_steps 5
  have hfs : BitVec.ofNat 64 ka * 16#64 = BitVec.ofNat 64 (16 * ka) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, mulN _ _ (by omega), Nat.mul_comm]
  have hsum : BitVec.ofNat 64 (16 * ka) + 16#64 + BitVec.ofNat 64 dX =
      BitVec.ofNat 64 (16 + 16 * ka + dX) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN, addN]
    congr 1; omega
  simp only [hfs, hsum, bne_self_eq_false, Bool.false_eq_true, ite_false]
  wp_sym_steps 22
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [Root16, wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- The call to `h_msg::<16>`. -/
theorem call_hmsg (h : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (s : State) (vec pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (m off : Nat)
    (hr : r.length = 16) (hseed : seed.length = 16) (hroot : root.length = 16)
    (hmsg : msg.length < 2 ^ 64) (hm : 0 < m) (hoff : off + m ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vec)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m) (hx2 : s.readReg64 (.gpr 2#5) = pr)
    (hx3 : s.readReg64 (.gpr 3#5) = ps) (hx4 : s.readReg64 (.gpr 4#5) = pk)
    (hx5 : s.readReg64 (.gpr 5#5) = pm) (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
         ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ
           Sponge.finishRef (HMsg16.result r seed root msg).1 (HMsg16.result r seed root msg).2 m) ∗
         Harness.Alloc.HeapAt (off + m) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
         rc ∗ stackFrameAt s.sp 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion vec 24 ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
       Harness.Alloc.HeapAt off ∗ rc ∗ stackFrameAt s.sp 720 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (vec, m, pr, ps, pk, pm, r, seed, root, msg, off))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [HMsg16.hMsg16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hr, hseed, hroot, hmsg, hm, hoff⟩,
      by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [HMsg16.hMsg16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [HMsg16.hMsg16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [HMsg16.hMsg16Spec, sepConj_assoc]

end Harness.Shake.Vfy16
