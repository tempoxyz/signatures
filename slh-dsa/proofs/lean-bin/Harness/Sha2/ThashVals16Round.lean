/-
thash_values::<16>'s round loop (0x219500): round t of FIPS 180-4 §6.2.2 step 3, K_t from the
table at x19 = 0x200708, W_t from the array at x28, index x13 = 4t. Working variables
a … h live in w15, w16, w9, w10, w17, w18, w8, w11.
-/
import Harness.Sha2.ThashVals16Code
import Harness.Sha2.Sha256FromR1
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.ThashVals16

arm64_proof_prelude

/-- The working variables in the registers the loop keeps them in. -/
def RegsV (s : State) (v : Spec.SHA256.State) : Prop :=
  s.readReg64 (.gpr 15#5) = BitVec.setWidth 64 v.1 ∧
  s.readReg64 (.gpr 16#5) = BitVec.setWidth 64 v.2.1 ∧
  s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 v.2.2.1 ∧
  s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 v.2.2.2.1 ∧
  s.readReg64 (.gpr 17#5) = BitVec.setWidth 64 v.2.2.2.2.1 ∧
  s.readReg64 (.gpr 18#5) = BitVec.setWidth 64 v.2.2.2.2.2.1 ∧
  s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1 ∧
  s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2

abbrev RKv : List (BitVec 5) :=
  [3#5, 4#5, 5#5, 6#5, 7#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5]

set_option maxHeartbeats 16000000 in
/-- One round. -/
theorem round_body (s : State) (p : BitVec 64) (wl : List (BitVec 32)) (t : Nat) (ht : t < 64)
    (a b c d e f g h w : BitVec 32) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx16 : s.readReg64 (.gpr 19#5) = 0x200708#64) (hx18 : s.readReg64 (.gpr 28#5) = p)
    (hx14 : s.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (4 * t))
    (hr : RegsV s (a, b, c, d, e, f, g, h)) (hw : wl[t]! = w)
    (hnext : ∀ s' : State, s'.pc = (if t + 1 = 64 then 0x219588#64 else 0x219500#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (4 * (t + 1)) →
      RegsV s' (Spec.SHA256.round wl (a, b, c, d, e, f, g, h) t) →
      s'.readReg64 (.gpr 14#5) = BitVec.setWidth 64 a →
      s'.readReg64 (.gpr 12#5) = BitVec.setWidth 64 e →
      KeepRegs RKv s s' →
      SepWP Harness.Text.textProg target s'
        (((0x200708#64 + BitVec.ofNat 64 (4 * t)) ↦₃₂ᵣ Spec.SHA256.K.getD t 0#32) ∗
         ((p + BitVec.ofNat 64 (4 * t)) ↦₃₂ w) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((0x200708#64 + BitVec.ofNat 64 (4 * t)) ↦₃₂ᵣ Spec.SHA256.K.getD t 0#32) ∗
       ((p + BitVec.ofNat 64 (4 * t)) ↦₃₂ w) ∗ F) post := by
  have hcode := tv_hasCode
  obtain ⟨h15, h16, h9, h10, h17, h18, h8, h11⟩ := hr
  simp only at h15 h16 h9 h10 h17 h18 h8 h11
  wp_sym_steps 34
  have h4' : BitVec.ofNat 64 (4 * t) + 4#64 = BitVec.ofNat 64 (4 * (t + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK := K_getD t ht
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, h4']) ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · simp only [wp_norm]
    rw [h4']
    by_cases h63 : t = 63
    · subst h63; simp
    · have hne : BitVec.ofNat 64 (4 * (t + 1)) ≠ 256#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [h63, hne]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm, Spec.SHA256.round] <;>
      try rfl
    · rw [ror32_eq a 2 (by decide), ror32_eq e 6 (by decide), ch32_eq, maj32_eq, hK, hw]
      simp only [Spec.SHA256.bsig0, Spec.SHA256.bsig1]
      ac_rfl
    · rw [ror32_eq e 6 (by decide), ch32_eq, hK, hw]
      simp only [Spec.SHA256.bsig1]
      ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- The round loop from its header with r rounds to go. -/
theorem round_loop (p : BitVec 64) (wl : List (BitVec 32)) (hwl : wl.length = 64)
    (st0 : Spec.SHA256.State) (r : Nat) :
    ∀ (t : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    t + r = 64 → 0 < r →
    s.pc = 0x219500#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = 0x200708#64 → s.readReg64 (.gpr 28#5) = p →
    s.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (4 * t) → RegsV s (rounds wl st0 t) →
    (∀ s' : State, s'.pc = 0x219588#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsV s' (rounds wl st0 64) →
      s'.readReg64 (.gpr 14#5) = BitVec.setWidth 64 (rounds wl st0 64).2.1 →
      s'.readReg64 (.gpr 12#5) = BitVec.setWidth 64 (rounds wl st0 64).2.2.2.2.2.1 →
      KeepRegs RKv s s' →
      SepWP Harness.Text.textProg target s' (KTab ∗ cellsO p 0 (wl.map some) ∗ F) post) →
    SepWP Harness.Text.textProg target s (KTab ∗ cellsO p 0 (wl.map some) ∗ F) post := by
  induction r with
  | zero => intro t s F target post hr h0; omega
  | succ r ih =>
    intro t s F target post hr _ hpc hrun hal hx16 hx18 hx14 hregs hnext
    have ht : t < 64 := by omega
    have hK := ktab_focus t ht
    have hW := cellsO_focus p (wl.map some) 0 t (wl[t]!) (wcell wl t (by omega))
    simp only [Nat.zero_add] at hW
    have hfold : (KTab ∗ cellsO p 0 (wl.map some) ∗ F) =
        (((0x200708#64 + BitVec.ofNat 64 (4 * t)) ↦₃₂ᵣ Spec.SHA256.K.getD t 0#32) ∗
         ((p + BitVec.ofNat 64 (4 * t)) ↦₃₂ wl[t]!) ∗
         ((pointsToArray 4 (· ↦₃₂ᵣ ·) 0x200708#64 (Spec.SHA256.K.take t) ∗
          pointsToArray 4 (· ↦₃₂ᵣ ·) (0x200708#64 + BitVec.ofNat 64 (4 * (t + 1)))
            (Spec.SHA256.K.drop (t + 1))) ∗
          cellsO p 0 ((wl.map some).set t none) ∗ F)) := by
      rw [hK, hW]; ac_rfl
    rw [hfold]
    refine round_body s p wl t ht _ _ _ _ _ _ _ _ _ _ target post hpc hrun hal hx16 hx18 hx14
      hregs rfl ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h14 hr1 h1 h12 hk1
    rw [← hfold]
    have hr1' : RegsV s1 (rounds wl st0 (t + 1)) := by rw [rounds_succ]; exact hr1
    by_cases hlast : t + 1 = 64
    · simp only [hlast, ↓reduceIte] at hpc1
      rw [hlast] at hr1'
      refine hnext s1 hpc1 hrun1 hal1 hsp1 hr1' ?_ ?_ hk1
      · rw [h1, ← hlast, rounds_succ]; rfl
      · rw [h12, ← hlast, rounds_succ]; rfl
    · simp only [hlast, ↓reduceIte] at hpc1
      refine ih (t + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1
        ((hk1.1 19#5 (by simp)).trans hx16) ((hk1.1 28#5 (by simp)).trans hx18) h14 hr1' ?_
      intro s' hpc' hrun' hal' hsp' hr' h1' h12' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) hr' h1' h12' (hk1.trans hk')

end Harness.Sha2.ThashVals16
