/-
`slh_sign_internal::<16>`'s WOTS+ chain hashes in the hypertree loop (`0x22a924` to `0x22aa6c`):
`dv` applications of `F` to the chain value at `sp + 0x190`, from hash index 0.
-/
import Harness.Shake.Sign16WStep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- The hash loop at `0x22a928`: hashes `j .. j + n` of chain `c`. -/
theorem hloop (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 16) (L c leaf dg : Nat) (hdg : dg < 2 ^ 32)
    (tree : BitVec 64) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat) (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 16 → j + n + 1 = dg →
    s.pc = 0x22a928#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 448#64 → s.readReg64 (.gpr 21#5) = s.sp + 400#64 →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L → s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j → s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c → s.readReg64 (.gpr 29#5) = tree →
    (∀ sf : State, sf.pc = 0x22aa6c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 448#64 → sf.readReg64 (.gpr 21#5) = s.sp + 400#64 →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 dg →
      sf.readReg64 (.gpr 29#5) = tree → KeepRegsV KWS s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 400#64) ↦ₛ Xmss16.chainH seed (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf)
            (BitVec.ofNat 32 c) j (n + 1) m) ∗
         memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
           (BitVec.ofNat 32 c) (BitVec.ofNat 32 (j + n)) ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ m) ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  induction n with
  | zero =>
    intro s m j o0 o1 o2 o3 o4 o5 F target post hm hjn hpc hrun hal h19 h21 h23 h25 h26 h27 h28
      h29 hnext
    refine wstep hmc h16 s seed m hseed hm L c leaf j dg (by omega) hdg tree o0 o1 o2 o3 o4 o5
      F target post hpc hrun hal h19 h21 h23 h25 h26 h27 h28 h29 ?_
    intro sf hpcf hrunf half hspf h19f h21f h26f h29f hkf
    have he : j + 1 = dg := by omega
    simp only [he, ite_true] at hpcf
    rw [he] at h26f
    exact hnext sf hpcf hrunf half hspf h19f h21f h26f h29f hkf
  | succ n ih =>
    intro s m j o0 o1 o2 o3 o4 o5 F target post hm hjn hpc hrun hal h19 h21 h23 h25 h26 h27 h28
      h29 hnext
    refine wstep hmc h16 s seed m hseed hm L c leaf j dg (by omega) hdg tree o0 o1 o2 o3 o4 o5
      F target post hpc hrun hal h19 h21 h23 h25 h26 h27 h28 h29 ?_
    intro sf hpcf hrunf half hspf h19f h21f h26f h29f hkf
    have hne : ¬ (j + 1 = dg) := by omega
    simp only [hne, ite_false] at hpcf
    have e23 := hkf.1 23#5 (by decide)
    have e25 := hkf.1 25#5 (by decide)
    have e27 := hkf.1 27#5 (by decide)
    have e28 := hkf.1 28#5 (by decide)
    rw [← hspf, ← Xmss16.cells_at]
    refine ih sf _ (j + 1) tree _ _ _ _ _ F target post
      (by simp [Xmss16.Fh]) (by omega) hpcf hrunf half
      (by rw [h19f, hspf]) (by rw [h21f, hspf]) (by rw [e23, h23]) (by rw [e25, h25]) h26f
      (by rw [e27, h27]) (by rw [e28, h28]) h29f ?_
    intro s2 hpc2 hrun2 hal2 hsp2 h192 h212 h262 h292 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf) (by rw [h192, hspf]) (by rw [h212, hspf])
      h262 h292 (KeepRegsV.trans hkf hk2)
    rw [show j + 1 + n = j + (n + 1) by omega] at *
    rw [hspf] at *
    exact this

set_option maxRecDepth 16384 in
/-- `0x22a924` (`mov w26, wzr`) and the hash loop: `dv ≠ 0` hashes from index 0. -/
theorem hchain (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 16) (hm : m.length = 16)
    (L c leaf : Nat) (dv : BitVec 32) (hdv : dv ≠ 0#32) (tree o0 : BitVec 64)
    (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a924#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (h21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 dv)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (h29 : s.readReg64 (.gpr 29#5) = tree)
    (hnext : ∀ sf : State, sf.pc = 0x22aa6c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 448#64 → sf.readReg64 (.gpr 21#5) = s.sp + 400#64 →
      sf.readReg64 (.gpr 29#5) = tree → KeepRegsV KWS s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 400#64) ↦ₛ Xmss16.chainH seed (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf)
            (BitVec.ofNat 32 c) 0 dv.toNat m) ∗
         memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         At (s.sp + 416#64) (BitVec.ofNat 32 L) tree 0#32 (BitVec.ofNat 32 leaf)
           (BitVec.ofNat 32 c) (BitVec.ofNat 32 (dv.toNat - 1)) ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ m) ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ TabG s.sp ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := sign16_hasCode
  have hpos : 0 < dv.toNat := by
    rcases Nat.eq_zero_or_pos dv.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hdv
    · exact h
  have hlt := dv.isLt
  have hw : BitVec.setWidth 64 dv = BitVec.ofNat 64 dv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  wp_sym_steps 1
  have hd : 0 + (dv.toNat - 1) + 1 = dv.toNat := by omega
  refine hloop hmc h16 seed hseed L c leaf dv.toNat hlt tree (dv.toNat - 1) _ m 0 o0 o1 o2 o3 o4 o5
    F target post hm hd (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm, h19]) (by simp [wp_norm, h21]) (by simp [wp_norm, h23])
    (by simp [wp_norm, h25]) (by simp [wp_norm]) (by simp [wp_norm, h27])
    (by simp [wp_norm, h28]) (by simp [wp_norm, h29]) ?_
  intro sf hpcf hrunf half hspf h19f h21f _ h29f hkf
  have hk0 : KeepRegsV KWS s sf := by
    refine ⟨fun r hr => ?_, trivial, ?_⟩
    · rw [hkf.1 r hr]
      simp only [KWS, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · rw [hkf.2.2]; simp [wp_norm]
  have := hnext sf hpcf hrunf half (by simpa [wp_norm] using hspf) (by simpa [wp_norm] using h19f)
    (by simpa [wp_norm] using h21f) (by simpa [wp_norm] using h29f) hk0
  rw [show dv.toNat - 1 + 1 = dv.toNat by omega, Nat.zero_add]
  exact this

end Harness.Shake.Sign16
