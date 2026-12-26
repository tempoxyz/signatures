/-
`h_msg::<16>`'s absorb: `R`, `PK.seed`, `PK.root` (16 bytes each) and the message, from the
zeroed sponge (`0x22b328` to `0x22b4b4`).
-/
import Harness.Shake.HMsg16Loops
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish

namespace Harness.Shake.HMsg16

arm64_proof_prelude

/-- What the absorb leaves alone. -/
abbrev KMid (s0 s : State) : Prop := KeepRegs [19#5, 20#5, 28#5] s0 s

/-- Discharge `KMid s s'` for a state stepped without calls. -/
macro "k_mid" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]))

set_option maxHeartbeats 16000000 in
theorem mid (s : State) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8))
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16)
    (hm : msg.length < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b328#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length)
    (hx22 : s.readReg64 (.gpr 22#5) = pm) (hx23 : s.readReg64 (.gpr 23#5) = pk)
    (hx24 : s.readReg64 (.gpr 24#5) = ps) (hx25 : s.readReg64 (.gpr 25#5) = pr)
    (hx26 : s.readReg64 (.gpr 26#5) = s.sp)
    (hnext : ∀ sf : State, sf.pc = 0x22b4b4#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KMid s sf →
      SepWP Harness.Text.textProg target sf
        ((s.sp ↦₆₄* (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1) ∗
         ((s.sp + 200#64) ↦₆₄
           BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2) ∗
         (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₆₄* Sponge.zeroLanes) ∗ ((s.sp + 200#64) ↦₆₄ 0#64) ∗
       (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ rc ∗
       stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := hMsg16_hasCode
  have hA0 : Sponge.zeroLanes.length = 25 := rfl
  wp_sym_steps 3
  -- `R`
  refine sepWP_of_pre_eq ?_ (rl_loop r hr 15 _ (s.sp + 0#64) pr Sponge.zeroLanes 0 0
    ((ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ F)
    _ _ hA0 (by decide) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_rl, wp_norm, BitVec.add_zero]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx25]
  · simp [wp_norm, hx26]
  intro s1 hpc1 hrun1 hal1 hsp1 hx8a hx25a hx26a hk1
  simp only [wp_norm, List.drop_zero] at hsp1 hx8a ⊢
  have hm1 : KMid s s1 := KeepRegs.trans (by k_mid) (KeepRegs.mono (by decide) hk1)
  have h24 := hk1.1 24#5 (by decide)
  have h23 := hk1.1 23#5 (by decide)
  have h22 := hk1.1 22#5 (by decide)
  have h21 := hk1.1 21#5 (by decide)
  simp only [wp_norm] at h24 h23 h22 h21
  generalize hA1 : Sponge.absorbL (Sponge.zeroLanes, 0) r = A1 at *
  have hA1l : A1.1.length = 25 := by rw [← hA1]; exact Sponge.absorbL_length _ _ hA0
  have hA1k : A1.2 < 136 := by rw [← hA1]; exact Sponge.absorbL_pos _ _ (by decide)
  -- `PK.seed`
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (sl_loop seed hs 15 _ (s1.sp + 0#64) ps A1.1 A1.2 0
    ((pr ↦ₛ r) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ F)
    _ _ hA1l hA1k rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_rl, Inv_sl, wp_norm, BitVec.add_zero, hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hx8a]
  · simp [wp_norm]
  · simp [wp_norm, h24, hx24]
  · simp [wp_norm, hsp1]
  intro s2 hpc2 hrun2 hal2 hsp2 hx8b hx24b hx26b hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx8b ⊢
  have hm2 : KMid s s2 := KeepRegs.trans hm1
    (KeepRegs.trans (by k_mid) (KeepRegs.mono (by decide) hk2))
  have g23 := hk2.1 23#5 (by decide)
  have g22 := hk2.1 22#5 (by decide)
  have g21 := hk2.1 21#5 (by decide)
  simp only [wp_norm] at g23 g22 g21
  generalize hA2 : Sponge.absorbL A1 seed = A2 at *
  have hA2l : A2.1.length = 25 := by rw [← hA2]; exact Sponge.absorbL_length _ _ hA1l
  have hA2k : A2.2 < 136 := by rw [← hA2]; exact Sponge.absorbL_pos _ _ hA1k
  -- `PK.root`
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (pl_loop root hk 15 _ (s2.sp + 0#64) pk A2.1 A2.2 0
    ((pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pm ↦ₛ msg) ∗ F)
    _ _ hA2l hA2k rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_sl, Inv_pl, wp_norm, BitVec.add_zero, hsp1, hsp2]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hx8b]
  · simp [wp_norm]
  · simp [wp_norm, g23, h23, hx23]
  · simp [wp_norm, hsp1, hsp2]
  intro s3 hpc3 hrun3 hal3 hsp3 hx8c hx23c hx25c hk3
  simp only [wp_norm, List.drop_zero] at hsp3 hx8c ⊢
  have hm3 : KMid s s3 := KeepRegs.trans hm2
    (KeepRegs.trans (by k_mid) (KeepRegs.mono (by decide) hk3))
  have i22 := hk3.1 22#5 (by decide)
  have i21 := hk3.1 21#5 (by decide)
  simp only [wp_norm] at i22 i21
  generalize hA3 : Sponge.absorbL A2 root = A3 at *
  have hA3l : A3.1.length = 25 := by rw [← hA3]; exact Sponge.absorbL_length _ _ hA2l
  have hA3k : A3.2 < 136 := by rw [← hA3]; exact Sponge.absorbL_pos _ _ hA2k
  have hres : Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg) =
      Sponge.absorbL A3 msg := by
    rw [Sponge.absorbL_append, Sponge.absorbL_append, Sponge.absorbL_append, hA1, hA2, hA3]
  rw [hres] at hnext
  have e21 : s3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length := by
    rw [i21, g21, h21, hx21]
  have e22 : s3.readReg64 (.gpr 22#5) = pm := by rw [i22, g22, h22, hx22]
  -- the message
  by_cases h0 : msg.length = 0
  · have hnil : msg = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have e21' : s3.readReg64 (.gpr 21#5) = 0#64 := e21
    wp_sym_steps 1
    refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_)
    · simp only [Inv_pl, Sponge.absorbL, List.foldl_nil, wp_norm, BitVec.add_zero, hsp1, hsp2,
        hsp3]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun3]
    · unfold State.spAligned at *; simpa [wp_norm] using hal3
    · simp [wp_norm, hsp1, hsp2, hsp3]
    · exact KeepRegs.trans hm3 (by k_mid)
  · have hc : (BitVec.ofNat 64 msg.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    wp_sym_steps 3
    refine sepWP_of_pre_eq ?_ (ml_loop msg hm (msg.length - 1) _ (s3.sp + 0#64) pm A3.1 A3.2 0
      ((pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ F)
      _ _ hA3l hA3k (by omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [Inv_pl, Inv_ml, wp_norm, BitVec.add_zero, hsp1, hsp2, hsp3]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun3]
    · unfold State.spAligned at *; simpa [wp_norm] using hal3
    · simp [wp_norm, hx8c]
    · simp [wp_norm, e21]
    · simp [wp_norm, e22]
    · simp [wp_norm, hsp1, hsp2, hsp3]
    intro sf hpcf hrunf half hspf hx8f hx23f hkf
    simp only [wp_norm, List.drop_zero] at hspf ⊢
    refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half ?_ ?_)
    · simp only [Inv_ml, wp_norm, BitVec.add_zero, hsp1, hsp2, hsp3]; ac_rfl
    · rw [hspf, hsp3, hsp2, hsp1]
    · exact KeepRegs.trans hm3 (KeepRegs.trans (by k_mid) (KeepRegs.mono (by decide) hkf))

end Harness.Shake.HMsg16
