/-
`seed_ctx`'s round loop (`0x216724`): round t of FIPS 180-4 §6.2.2 step 3, K_t from the table at
`x4 = 0x200708`, W_t from the array at `x5`, index `x16 = 4t`. Working variables a … h live in
w20, w7, w18, w0, w21, w22, w17, w2.
-/
import Harness.Sha2.SeedCtx16Code
import Harness.Sha2.Sha256FromR1
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.SeedCtx16

arm64_proof_prelude

/-- The working variables in the registers the loop keeps them in. -/
def RegsC (s : State) (v : Spec.SHA256.State) : Prop :=
  s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 v.1 ∧
  s.readReg64 (.gpr 7#5) = BitVec.setWidth 64 v.2.1 ∧
  s.readReg64 (.gpr 18#5) = BitVec.setWidth 64 v.2.2.1 ∧
  s.readReg64 (.gpr 0#5) = BitVec.setWidth 64 v.2.2.2.1 ∧
  s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 v.2.2.2.2.1 ∧
  s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 v.2.2.2.2.2.1 ∧
  s.readReg64 (.gpr 17#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1 ∧
  s.readReg64 (.gpr 2#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2

abbrev RK : List (BitVec 5) :=
  [1#5, 4#5, 5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 19#5, 26#5, 27#5, 28#5, 29#5, 30#5]

set_option maxHeartbeats 16000000 in
/-- One round. -/
theorem round_body (s : State) (p : BitVec 64) (wl : List (BitVec 32)) (t : Nat) (ht : t < 64)
    (a b c d e f g h w : BitVec 32) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216724#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx4 : s.readReg64 (.gpr 4#5) = 0x200708#64) (hx5 : s.readReg64 (.gpr 5#5) = p)
    (hx16 : s.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (4 * t))
    (hr : RegsC s (a, b, c, d, e, f, g, h)) (hw : wl[t]! = w)
    (hnext : ∀ s' : State, s'.pc = (if t + 1 = 64 then 0x2167ac#64 else 0x216724#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (4 * (t + 1)) →
      RegsC s' (Spec.SHA256.round wl (a, b, c, d, e, f, g, h) t) →
      s'.readReg64 (.gpr 6#5) = BitVec.setWidth 64 a →
      s'.readReg64 (.gpr 3#5) = BitVec.setWidth 64 e →
      KeepRegs RK s s' →
      SepWP Harness.Text.textProg target s'
        (((0x200708#64 + BitVec.ofNat 64 (4 * t)) ↦₃₂ᵣ Spec.SHA256.K.getD t 0#32) ∗
         ((p + BitVec.ofNat 64 (4 * t)) ↦₃₂ w) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((0x200708#64 + BitVec.ofNat 64 (4 * t)) ↦₃₂ᵣ Spec.SHA256.K.getD t 0#32) ∗
       ((p + BitVec.ofNat 64 (4 * t)) ↦₃₂ w) ∗ F) post := by
  have hcode := seedCtx_hasCode
  obtain ⟨h20, h7, h18, h0, h21, h22, h17, h2⟩ := hr
  simp only at h20 h7 h18 h0 h21 h22 h17 h2
  wp_sym_steps 34
  have h4 : BitVec.ofNat 64 (4 * t) + 4#64 = BitVec.ofNat 64 (4 * (t + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK := K_getD t ht
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, h4]) ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · simp only [wp_norm]
    rw [h4]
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
    s.pc = 0x216724#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 4#5) = 0x200708#64 → s.readReg64 (.gpr 5#5) = p →
    s.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (4 * t) → RegsC s (rounds wl st0 t) →
    (∀ s' : State, s'.pc = 0x2167ac#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsC s' (rounds wl st0 64) →
      s'.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (rounds wl st0 64).2.1 →
      s'.readReg64 (.gpr 3#5) = BitVec.setWidth 64 (rounds wl st0 64).2.2.2.2.2.1 →
      KeepRegs RK s s' →
      SepWP Harness.Text.textProg target s' (KTab ∗ cellsO p 0 (wl.map some) ∗ F) post) →
    SepWP Harness.Text.textProg target s (KTab ∗ cellsO p 0 (wl.map some) ∗ F) post := by
  induction r with
  | zero => intro t s F target post hr h0; omega
  | succ r ih =>
    intro t s F target post hr _ hpc hrun hal hx4 hx5 hx16 hregs hnext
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
    refine round_body s p wl t ht _ _ _ _ _ _ _ _ _ _ target post hpc hrun hal hx4 hx5 hx16
      hregs rfl ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h16 hr1 h6 h3 hk1
    rw [← hfold]
    have hr1' : RegsC s1 (rounds wl st0 (t + 1)) := by rw [rounds_succ]; exact hr1
    by_cases hlast : t + 1 = 64
    · simp only [hlast, ↓reduceIte] at hpc1
      rw [hlast] at hr1'
      refine hnext s1 hpc1 hrun1 hal1 hsp1 hr1' ?_ ?_ hk1
      · rw [h6, ← hlast, rounds_succ]; rfl
      · rw [h3, ← hlast, rounds_succ]; rfl
    · simp only [hlast, ↓reduceIte] at hpc1
      refine ih (t + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1
        ((hk1.1 4#5 (by simp)).trans hx4) ((hk1.1 5#5 (by simp)).trans hx5) h16 hr1' ?_
      intro s' hpc' hrun' hal' hsp' hr' h6' h3' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) hr' h6' h3' (hk1.trans hk')

end Harness.Sha2.SeedCtx16
