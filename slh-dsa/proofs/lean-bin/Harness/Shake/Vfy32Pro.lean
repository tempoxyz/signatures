/-
`slh_verify_with::<Shake, 32>` (`0x2330f8`): the prologue and the signature-length check, the
epilogue, the early return of `0`, and the `with_context` call setup.
-/
import Harness.Shake.Vfy32Code
import Harness.Shake.VfyGen
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Sponge.Finish
  Harness.Shake.VfyGen
open Harness.Shake.Vfy16 (Prm beqN bneN z32 mulN addN umaddl_ka)

namespace Harness.Shake.Vfy32

arm64_proof_prelude

theorem saved288 (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 288#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 192#64) ↦₆₄ x29) ∗ ((sp + 200#64) ↦₆₄ x30) ∗ ((sp + 208#64) ↦₆₄ x28) ∗
       ((sp + 216#64) ↦₆₄ x27) ∗ ((sp + 224#64) ↦₆₄ x26) ∗ ((sp + 232#64) ↦₆₄ x25) ∗
       ((sp + 240#64) ↦₆₄ x24) ∗ ((sp + 248#64) ↦₆₄ x23) ∗ ((sp + 256#64) ↦₆₄ x22) ∗
       ((sp + 264#64) ↦₆₄ x21) ∗ ((sp + 272#64) ↦₆₄ x20) ∗ ((sp + 280#64) ↦₆₄ x19)) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 288#64 - 96#64 = sp + 192#64 from by bv_omega,
    show sp + 288#64 - 88#64 = sp + 200#64 from by bv_omega,
    show sp + 288#64 - 80#64 = sp + 208#64 from by bv_omega,
    show sp + 288#64 - 72#64 = sp + 216#64 from by bv_omega,
    show sp + 288#64 - 64#64 = sp + 224#64 from by bv_omega,
    show sp + 288#64 - 56#64 = sp + 232#64 from by bv_omega,
    show sp + 288#64 - 48#64 = sp + 240#64 from by bv_omega,
    show sp + 288#64 - 40#64 = sp + 248#64 from by bv_omega,
    show sp + 288#64 - 32#64 = sp + 256#64 from by bv_omega,
    show sp + 288#64 - 24#64 = sp + 264#64 from by bv_omega,
    show sp + 288#64 - 16#64 = sp + 272#64 from by bv_omega,
    show sp + 288#64 - 8#64 = sp + 280#64 from by bv_omega]

/-- The epilogue at `0x23314c`: restore, close the 288-byte frame, return; `x0` is the result. -/
theorem vepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23314c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 288#64 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 288#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 288#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := vfy32_hasCode
  rw [saved288]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved288]; try ac_rfl
  all_goals simp [wp_norm, hrun]

/-- `0x233148`: a signature of the wrong length; return `0`. -/
theorem vzero (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233148#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 288#64 →
      s'.readReg64 (.gpr 0#5) = 0#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 288#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 288#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 1
  refine vepi _ x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 F post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal) ?_
  intro s' h1 h2 h3 h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv
  refine cast (congrArg (post _) (by simp [wp_norm])) (hnext s' h1 h2 (by rw [h3]; simp [wp_norm])
    (by rw [h0]; simp [wp_norm]) h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 (by rw [hv]; simp [wp_norm]))

theorem xB32 (hp : Nat) (h : hp < 2 ^ 20) :
    (BitVec.ofNat 64 hp + 67#64) * 32#64 = BitVec.ofNat 64 ((hp + 67) * 32) := by
  have _ := h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 16000000 in
/-- `0x2330f8` to the length check: save, open the 288-byte frame, read the parameters,
compute `X = (h' + 67)·32`, `k·(a + 1)`, and the signature size, compare with `x3`. -/
theorem vchk (s : State) (P : BitVec 64) (n m h d hp a k siglen : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (hn : n = 32) (hd : d < 2 ^ 32) (hhp : hp < 2 ^ 20) (ha : a < 2 ^ 8) (hk : k * (a + 1) < 2 ^ 32)
    (hsl : siglen < 2 ^ 64) (hd' : d * ((hp + 67) * 32) < 2 ^ 40)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2330f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State,
      s'.pc = (if siglen = 32 + 32 * (k * (a + 1)) + d * ((hp + 67) * 32) then 0x23316c#64
        else 0x233148#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 288#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((hp + 67) * 32) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (k * (a + 1)) →
      s'.readReg64 (.gpr 25#5) = 32#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d * ((hp + 67) * 32)) →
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
  have hcode := vfy32_hasCode
  subst hn
  simp only [Prm]
  wp_sym_steps 20
  have hX := xB32 hp hhp
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) hk
  have hKA := umaddl_ka k a (by omega) hk
  have hD : (hp + 67) * 32 * d < 2 ^ 64 := by rw [Nat.mul_comm]; omega
  have hMulD : BitVec.ofNat 64 ((hp + 67) * 32) * BitVec.ofNat 64 d =
      BitVec.ofNat 64 (d * ((hp + 67) * 32)) := by
    rw [mulN _ _ hD, Nat.mul_comm]
  have hS : BitVec.ofNat 64 (d * ((hp + 67) * 32)) +
      (32#64 + 32#64 * BitVec.ofNat 64 (k * (a + 1))) =
      BitVec.ofNat 64 (32 + 32 * (k * (a + 1)) + d * ((hp + 67) * 32)) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, mulN 32 _ (by omega),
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

abbrev KCtx32 : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x23316c` to the `bl with_context` at `0x233180`. -/
theorem vctx (s : State) (P : BitVec 64) (siglen : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23316c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s1 : State, s1.pc = 0x232464#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x233184#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 16#64 →
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 5#5) →
      s1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 siglen →
      s1.readReg64 (.gpr 27#5) = P → KeepRegsV KCtx32 s s1 →
      SepWP Harness.Text.textProg target s1 F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 6
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx3]) (by simp [wp_norm, hx0]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KCtx32, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Vfy32
