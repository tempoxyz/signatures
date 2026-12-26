/-
`xmss_node_with::<Sha2, 16>` (0x218c14)'s frame: prologue (saves, branch on `z`), the two
epilogues, and call wrappers for its callees (itself, `wots_pk_gen`, `thash_pair`).
-/
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Xmss16Code
import Harness.Sha2.ThashPair16Spec
import Harness.Keep
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Xmss16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem cbz_cond (v : BitVec 32) : ((BitVec.zeroExtend 64 v == 0#64) = true) = (v = 0#32) := by
  apply propext
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have := v.isLt
    simp at h1 ⊢
    omega
  · intro h; subst h; rfl

/-- The registers the prologue keeps (arguments and the callee-saved ones it does not use). -/
abbrev KA : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The callee-saved registers the routine never writes. -/
abbrev KX : List (BitVec 5) := [26#5, 27#5, 28#5]

theorem keep_cs {a b : State} (h : CalleeSavedPreserved a b) : KeepRegs KX a b :=
  KeepRegs.of_calleeSaved (by decide) h

/-- The eight registers the prologue saves, below the entry `sp`. -/
abbrev Saved8 (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 56#64) ↦₆₄ x25) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

theorem xpro (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218c14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 3#5)).truncate 32 = 0#32 then 0x218ccc#64 else 0x218c2c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 128#64 → KeepRegs KA s s' →
      SepWP Harness.Text.textProg target s'
        (Saved8 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 64#64) ↦₆₄ w0) ∗ ((s.sp - 56#64) ↦₆₄ w1) ∗ ((s.sp - 48#64) ↦₆₄ w2) ∗
       ((s.sp - 40#64) ↦₆₄ w3) ∗ ((s.sp - 32#64) ↦₆₄ w4) ∗ ((s.sp - 24#64) ↦₆₄ w5) ∗
       ((s.sp - 16#64) ↦₆₄ w6) ∗ ((s.sp - 8#64) ↦₆₄ w7) ∗ F) post := by
  have hcode := xmss_hasCode
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Saved8, sepConj_assoc]
  · simp only [wp_norm, cbz_cond]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KA, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem saved128 (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) :
    Saved8 (sp + 128#64) x19 x20 x21 x22 x23 x24 x25 x30 =
      (((sp + 64#64) ↦₆₄ x30) ∗ ((sp + 72#64) ↦₆₄ x25) ∗ ((sp + 80#64) ↦₆₄ x24) ∗
       ((sp + 88#64) ↦₆₄ x23) ∗ ((sp + 96#64) ↦₆₄ x22) ∗ ((sp + 104#64) ↦₆₄ x21) ∗
       ((sp + 112#64) ↦₆₄ x20) ∗ ((sp + 120#64) ↦₆₄ x19)) := by
  simp only [Saved8]
  rw [show sp + 128#64 - 64#64 = sp + 64#64 from by bv_omega,
    show sp + 128#64 - 56#64 = sp + 72#64 from by bv_omega,
    show sp + 128#64 - 48#64 = sp + 80#64 from by bv_omega,
    show sp + 128#64 - 40#64 = sp + 88#64 from by bv_omega,
    show sp + 128#64 - 32#64 = sp + 96#64 from by bv_omega,
    show sp + 128#64 - 24#64 = sp + 104#64 from by bv_omega,
    show sp + 128#64 - 16#64 = sp + 112#64 from by bv_omega,
    show sp + 128#64 - 8#64 = sp + 120#64 from by bv_omega]

/-- The epilogue at `0x218cb4`: restore, close the frame, return. -/
theorem xepiR (s : State) (x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218cb4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 128#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → KeepRegs KX s s' →
      post s' (Saved8 (s.sp + 128#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved8 (s.sp + 128#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F) post := by
  have hcode := xmss_hasCode
  rw [saved128]
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved128]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- The epilogue at `0x218ce8`: restore, close the frame, return. -/
theorem xepiL (s : State) (x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218ce8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 128#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → KeepRegs KX s s' →
      post s' (Saved8 (s.sp + 128#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved8 (s.sp + 128#64) x19 x20 x21 x22 x23 x24 x25 x30 ∗ F) post := by
  have hcode := xmss_hasCode
  rw [saved128]
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved128]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Xmss16
