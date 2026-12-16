/-
sk_blocks::<16> (0x217f2c): the 35 type-byte stores (0x21852c..0x2185c8), the copy to out and the
epilogue (0x2185c8..0x2185ec).
-/
import Harness.Sha2.SkBlocks16Tail
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16 Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- The type byte of each of the 35 blocks at S + 112. -/
def By (S : BitVec 64) (v : BitVec 8) : SepProp :=
    ((S + 121#64) ↦₈ v) ∗
    ((S + 185#64) ↦₈ v) ∗
    ((S + 249#64) ↦₈ v) ∗
    ((S + 313#64) ↦₈ v) ∗
    ((S + 377#64) ↦₈ v) ∗
    ((S + 441#64) ↦₈ v) ∗
    ((S + 505#64) ↦₈ v) ∗
    ((S + 569#64) ↦₈ v) ∗
    ((S + 633#64) ↦₈ v) ∗
    ((S + 697#64) ↦₈ v) ∗
    ((S + 761#64) ↦₈ v) ∗
    ((S + 825#64) ↦₈ v) ∗
    ((S + 889#64) ↦₈ v) ∗
    ((S + 953#64) ↦₈ v) ∗
    ((S + 1017#64) ↦₈ v) ∗
    ((S + 1081#64) ↦₈ v) ∗
    ((S + 1145#64) ↦₈ v) ∗
    ((S + 1209#64) ↦₈ v) ∗
    ((S + 1273#64) ↦₈ v) ∗
    ((S + 1337#64) ↦₈ v) ∗
    ((S + 1401#64) ↦₈ v) ∗
    ((S + 1465#64) ↦₈ v) ∗
    ((S + 1529#64) ↦₈ v) ∗
    ((S + 1593#64) ↦₈ v) ∗
    ((S + 1657#64) ↦₈ v) ∗
    ((S + 1721#64) ↦₈ v) ∗
    ((S + 1785#64) ↦₈ v) ∗
    ((S + 1849#64) ↦₈ v) ∗
    ((S + 1913#64) ↦₈ v) ∗
    ((S + 1977#64) ↦₈ v) ∗
    ((S + 2041#64) ↦₈ v) ∗
    ((S + 2105#64) ↦₈ v) ∗
    ((S + 2169#64) ↦₈ v) ∗
    ((S + 2233#64) ↦₈ v) ∗
    ((S + 2297#64) ↦₈ v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem tailB1 (s : State) (S : BitVec 64) (hsp : s.sp = S) (a out : BitVec 64) (t v : BitVec 8) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21852c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x2185c8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 0#5) = out → s'.readReg64 (.gpr 1#5) = S + 112#64 →
      s'.readReg64 (.gpr 2#5) = 4288#64 → KeepRegs KR s s' →
      SepWP Harness.Text.textProg target s'
        (((S + 16#64) ↦₆₄ a) ∗ ((S + 24#64) ↦₆₄ out) ∗ ((a + 12#64) ↦₈ t) ∗ By S t ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((S + 16#64) ↦₆₄ a) ∗ ((S + 24#64) ↦₆₄ out) ∗ ((a + 12#64) ↦₈ t) ∗ By S v ∗ F)
      post := by
  subst hsp
  have hcode := skb_hasCode
  simp only [By, sepConj_assoc]
  wp_sym_steps 39
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [By, sepConj_assoc, wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The twelve saved-register cells at the top of the 4496-byte frame. -/
def SvT (S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) : SepProp :=
  ((S + 4400#64) ↦₆₄ v29) ∗ ((S + 4408#64) ↦₆₄ v30) ∗ ((S + 4416#64) ↦₆₄ v28) ∗
  ((S + 4424#64) ↦₆₄ v27) ∗ ((S + 4432#64) ↦₆₄ v26) ∗ ((S + 4440#64) ↦₆₄ v25) ∗
  ((S + 4448#64) ↦₆₄ v24) ∗ ((S + 4456#64) ↦₆₄ v23) ∗ ((S + 4464#64) ↦₆₄ v22) ∗
  ((S + 4472#64) ↦₆₄ v21) ∗ ((S + 4480#64) ↦₆₄ v20) ∗ ((S + 4488#64) ↦₆₄ v19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem tailB2 (hmc : MemcpyOk) (s : State) (S : BitVec 64) (hsp : s.sp = S) (out : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 4288)
    (v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = S + 112#64)
    (hx2 : s.readReg64 (.gpr 2#5) = 4288#64)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S + 4496#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 .fp = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ bs) ∗ ((S + 112#64) ↦ₛ bs) ∗
          SvT S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 4288 ∗ ((S + 112#64) ↦ₛ bs) ∗
        SvT S v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F) post := by
  subst hsp
  have hcode := skb_hasCode
  wp_sym_steps 1
  rw [show (4288 : Nat) = bs.length from hbs.symm]
  refine call_memcpy hmc _ out (s.sp + 112#64) bs (by rw [hbs]; decide) _ 0x2185cc#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx0]
  · simp [wp_norm, hx1]
  · simp [wp_norm, hx2, hbs]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [SvT, sepConj_assoc]
  wp_sym_steps 9
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [SvT, sepConj_assoc, wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simp [wp_norm, hsp1]
    simpa using hal
  · simp [wp_norm, hsp1]
  all_goals simp [wp_norm, cv]

end Harness.Sha2.SkBlocks16
