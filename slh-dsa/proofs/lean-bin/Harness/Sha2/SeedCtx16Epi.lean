/-
`seed_ctx` around the round loop: the setup before it (`0x216694`: `H^(0)` into the working
variables and a second copy, the table and array pointers, `t = 0`) and the end after it
(`0x2167ac`: add-back, `state512` zeroed, `pk_seed` copied, `state` stored, return).
-/
import Harness.Sha2.SeedCtx16Round
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.SeedCtx16

arm64_proof_prelude

/-- `H^(0)` as the working-variable tuple. -/
abbrev st0 : Spec.SHA256.State :=
  (0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32,
    0x1f83d9ab#32, 0x5be0cd19#32)

/-- The copy of `H^(0)` the loop leaves alone, for the add-back. -/
def HC (s : State) : Prop :=
  s.readReg64 (.gpr 13#5) = 0x6a09e667#64 ∧ s.readReg64 (.gpr 11#5) = 0xbb67ae85#64 ∧
  s.readReg64 (.gpr 15#5) = 0x3c6ef372#64 ∧ s.readReg64 (.gpr 9#5) = 0xa54ff53a#64 ∧
  s.readReg64 (.gpr 12#5) = 0x510e527f#64 ∧ s.readReg64 (.gpr 8#5) = 0x9b05688c#64 ∧
  s.readReg64 (.gpr 14#5) = 0x1f83d9ab#64 ∧ s.readReg64 (.gpr 10#5) = 0x5be0cd19#64

theorem HC.of_keep {s s' : State} (h : HC s) (hk : KeepRegs RK s s') : HC s' := by
  obtain ⟨h13, h11, h15, h9, h12, h8, h14, h10⟩ := h
  exact ⟨(hk.1 13#5 (by decide)).trans h13, (hk.1 11#5 (by decide)).trans h11,
    (hk.1 15#5 (by decide)).trans h15, (hk.1 9#5 (by decide)).trans h9,
    (hk.1 12#5 (by decide)).trans h12, (hk.1 8#5 (by decide)).trans h8,
    (hk.1 14#5 (by decide)).trans h14, (hk.1 10#5 (by decide)).trans h10⟩

set_option maxHeartbeats 16000000 in
/-- The setup before the round loop. -/
theorem init (s : State) (P : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216694#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x216724#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 4#5) = 0x200708#64 →
      s'.readReg64 (.gpr 5#5) = s.sp + 16#64 →
      s'.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (4 * 0) → RegsC s' st0 → HC s' →
      KeepRegs [1#5, 19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] s s' →
      SepWP Harness.Text.textProg target s' P post) :
    SepWP Harness.Text.textProg target s P post := by
  have hcode := seedCtx_hasCode
  wp_sym_steps 36
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> decide
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- After the round loop: add-back, `state512` zeroed, `pk_seed` copied, `state` stored, the
registers restored, the return. -/
theorem epi (hmc : MemcpyOk) (s : State) (S out pk : BitVec 64) (seed : List (BitVec 8))
    (hseed : seed.length = 16) (a b c d e f g h : BitVec 32) (z0 z1 z2 z3 z4 z5 z6 z7 : BitVec 64)
    (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32)
    (v29 v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2167ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx19 : s.readReg64 (.gpr 19#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = pk)
    (hr : RegsC s (a, b, c, d, e, f, g, h)) (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 b)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.setWidth 64 f) (hc : HC s)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = S + 368#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) →
      s'.readReg64 Reg.fp = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((out + 96#64) ↦ₛ seed) ∗ (pk ↦ₛ seed) ∗
         (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ 0#64) ∗ ((out + 16#64) ↦₆₄ 0#64) ∗
         ((out + 24#64) ↦₆₄ 0#64) ∗ ((out + 32#64) ↦₆₄ 0#64) ∗ ((out + 40#64) ↦₆₄ 0#64) ∗
         ((out + 48#64) ↦₆₄ 0#64) ∗ ((out + 56#64) ↦₆₄ 0#64) ∗
         ((out + 64#64) ↦₃₂ (a + 0x6a09e667#32)) ∗ ((out + 68#64) ↦₃₂ (b + 0xbb67ae85#32)) ∗
         ((out + 72#64) ↦₃₂ (c + 0x3c6ef372#32)) ∗ ((out + 76#64) ↦₃₂ (d + 0xa54ff53a#32)) ∗
         ((out + 80#64) ↦₃₂ (e + 0x510e527f#32)) ∗ ((out + 84#64) ↦₃₂ (f + 0x9b05688c#32)) ∗
         ((out + 88#64) ↦₃₂ (g + 0x1f83d9ab#32)) ∗ ((out + 92#64) ↦₃₂ (h + 0x5be0cd19#32)) ∗
         ((S + 272#64) ↦₆₄ v29) ∗ ((S + 288#64) ↦₆₄ v30) ∗ ((S + 296#64) ↦₆₄ v27) ∗
         ((S + 304#64) ↦₆₄ v26) ∗ ((S + 312#64) ↦₆₄ v25) ∗ ((S + 320#64) ↦₆₄ v24) ∗
         ((S + 328#64) ↦₆₄ v23) ∗ ((S + 336#64) ↦₆₄ v22) ∗ ((S + 344#64) ↦₆₄ v21) ∗
         ((S + 352#64) ↦₆₄ v20) ∗ ((S + 360#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (out + 96#64) 16 ∗ (pk ↦ₛ seed) ∗
       (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗
       ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗
       ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗
       ((out + 64#64) ↦₃₂ u0) ∗ ((out + 68#64) ↦₃₂ u1) ∗ ((out + 72#64) ↦₃₂ u2) ∗
       ((out + 76#64) ↦₃₂ u3) ∗ ((out + 80#64) ↦₃₂ u4) ∗ ((out + 84#64) ↦₃₂ u5) ∗
       ((out + 88#64) ↦₃₂ u6) ∗ ((out + 92#64) ↦₃₂ u7) ∗
       ((S + 272#64) ↦₆₄ v29) ∗ ((S + 288#64) ↦₆₄ v30) ∗ ((S + 296#64) ↦₆₄ v27) ∗
       ((S + 304#64) ↦₆₄ v26) ∗ ((S + 312#64) ↦₆₄ v25) ∗ ((S + 320#64) ↦₆₄ v24) ∗
       ((S + 328#64) ↦₆₄ v23) ∗ ((S + 336#64) ↦₆₄ v22) ∗ ((S + 344#64) ↦₆₄ v21) ∗
       ((S + 352#64) ↦₆₄ v20) ∗ ((S + 360#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := seedCtx_hasCode
  obtain ⟨h20, h7, h18, h0, h21, h22, h17, h2⟩ := hr
  obtain ⟨h13, h11, h15, h9, h12, h8, h14, h10⟩ := hc
  simp only at h20 h7 h18 h0 h21 h22 h17 h2
  subst hsp
  wp_sym_steps 15
  rw [show memRegion (out + 96#64) 16 = memRegion (out + 96#64) seed.length by rw [hseed]]
  refine call_memcpy hmc _ (out + 96#64) pk seed (by omega) _ 0x2167e8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  · simp [wp_norm, hx1]
  · simp [wp_norm, hseed]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals simp [wp_norm, hrun1, c28, cv]

end Harness.Sha2.SeedCtx16
