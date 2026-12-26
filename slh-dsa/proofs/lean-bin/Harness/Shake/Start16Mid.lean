/-
`hash::start::<16>` between its two calls (`memset` at entry, `memcpy` at exit): the seed loop,
the address block and the address loop, composed. The sponge goes from zero to
`absorbL (zero, 0) (seed ++ Adrs.bytes)`.
-/
import Harness.Shake.Start16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs

namespace Harness.Shake.Start16

arm64_proof_prelude

/-- Kept across the whole body: neither loop nor the address block writes these. -/
abbrev KMid (s0 s : State) : Prop := KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s0 s

theorem KMid.of_seed {a b : State} (h : K_seed a b) : KMid a b := KeepRegs.mono (by decide) h

theorem KMid.of_adrs {a b : State} (h : K_adrs a b) : KMid a b := KeepRegs.mono (by decide) h

/-- The address loop after the address block: 32 bytes from `sp + 240`. -/
theorem after_neon (s : State) (layer : BitVec 32)
    (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (A : Sponge.Lanes) (k : Nat) (hA : A.length = 25)
    (hk : k < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c15c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 240#64) (hx21 : s.readReg64 (.gpr 21#5) = 0#64)
    (hx22 : s.readReg64 (.gpr 22#5) = s.sp + 32#64)
    (hexit : ∀ sf : State, sf.pc = 0x22c1a8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → K_adrs s sf →
      SepWP Harness.Text.textProg target sf
        (Inv_adrs s.sp (s.sp + 32#64) (s.sp + 240#64) (bytesOf layer tree typ kp w2 w3)
          (Sponge.absorbL (A, k) (bytesOf layer tree typ kp w2 w3)).1
          (Sponge.absorbL (A, k) (bytesOf layer tree typ kp w2 w3)).2 F) post) :
    SepWP Harness.Text.textProg target s
      (Inv_adrs s.sp (s.sp + 32#64) (s.sp + 240#64) (bytesOf layer tree typ kp w2 w3) A k F)
      post := by
  have hlen : (bytesOf layer tree typ kp w2 w3).length = 32 := by simp [bytesOf]
  refine adrs_loop _ hlen 31 s (s.sp + 32#64) (s.sp + 240#64) A k 0 F target post hA hk rfl rfl
    hpc hrun hal hx8 hx21 hx20 hx22 ?_
  intro sf hpcf hrunf half hspf _ _ _ hkf
  exact hexit sf hpcf hrunf half hspf hkf

/-- Rest assertions carried through the body. -/
abbrev Rest (sp src a : BitVec 64) (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (u0 u1 u2 u3 : BitVec 64) (F : SepProp) : SepProp :=
  (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ (sp ↦₆₄ u0) ∗ ((sp + 8#64) ↦₆₄ u1) ∗
    ((sp + 16#64) ↦₆₄ u2) ∗ ((sp + 24#64) ↦₆₄ u3) ∗ F

set_option maxHeartbeats 8000000 in
/-- From after `memset` to before `memcpy`: the zeroed sponge absorbs `seed ‖ Adrs.bytes`. -/
theorem mid (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 16) (src a : BitVec 64)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (u0 u1 u2 u3 : BitVec 64)
    (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bfec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = a) (hx21 : s.readReg64 (.gpr 21#5) = src)
    (hx22 : s.readReg64 (.gpr 22#5) = s.sp + 32#64)
    (hexit : ∀ (sf : State) (u0' u1' u2' u3' : BitVec 64), sf.pc = 0x22c1a8#64 →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KMid s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 32#64) ↦₆₄* (Sponge.absorbL (Sponge.zeroLanes, 0)
            (seed ++ (toSpec layer tree typ kp w2 w3).bytes)).1) ∗
         ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0)
            (seed ++ (toSpec layer tree typ kp w2 w3).bytes)).2) ∗
         ((s.sp + 240#64) ↦ₛ bytesOf layer tree typ kp w2 w3) ∗ rc ∗ stackFrameAt s.sp 176 ∗
         Rest s.sp src a seed layer tree typ kp w2 w3 u0' u1' u2' u3' F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄* Sponge.zeroLanes) ∗ ((s.sp + 232#64) ↦₆₄ 0#64) ∗
       ((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ rc ∗ stackFrameAt s.sp 176 ∗
       Rest s.sp src a seed layer tree typ kp w2 w3 u0 u1 u2 u3 F) post := by
  have hcode := start16_hasCode
  wp_sym_steps 3
  generalize hs1 : ((s.writeReg64 (Reg.gpr 8#5) 0#64).writeReg64 (Reg.gpr 23#5) 0#64).setPC
    0x22c004#64 = s1
  have h1pc : s1.pc = 0x22c004#64 := by rw [← hs1]; simp [wp_norm]
  have h1run : s1.status = .Running := by rw [← hs1]; simp [wp_norm, hrun]
  have h1al : s1.spAligned = true := by
    rw [← hs1]; unfold State.spAligned at *; simpa [wp_norm] using hal
  have h1sp : s1.sp = s.sp := by rw [← hs1]; simp [wp_norm]
  have h1x8 : s1.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0 := by rw [← hs1]; simp [wp_norm]
  have h1x23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 := by rw [← hs1]; simp [wp_norm]
  have h1x21 : s1.readReg64 (.gpr 21#5) = src := by rw [← hs1]; simp [wp_norm, hx21]
  have h1x22 : s1.readReg64 (.gpr 22#5) = s.sp + 32#64 := by rw [← hs1]; simp [wp_norm, hx22]
  have h1x20 : s1.readReg64 (.gpr 20#5) = a := by rw [← hs1]; simp [wp_norm, hx20]
  have hk1 : KMid s s1 := by
    rw [← hs1]
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  clear hs1
  have hz : Sponge.zeroLanes.length = 25 := by simp [Sponge.zeroLanes]
  refine sepWP_of_pre_eq ?_ (seed_loop seed hseed 15 s1 (s.sp + 32#64) src Sponge.zeroLanes 0 0
    (((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ At a layer tree typ kp w2 w3 ∗
       Tables ∗ (s.sp ↦₆₄ u0) ∗ ((s.sp + 8#64) ↦₆₄ u1) ∗ ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ F)
    target post hz (by decide) rfl (by rw [h1sp]) h1pc h1run h1al h1x8 h1x23 h1x21 h1x22 ?_)
  · rw [h1sp]; simp only [Inv_seed, Rest]; ac_rfl
  intro sf hpcf hrunf half hspf hx8f hx21f hx22f hkf
  simp only [List.drop_zero] at hx8f ⊢
  have hfx20 : sf.readReg64 (.gpr 20#5) = a := by rw [hkf.1 20#5 (by decide), h1x20]
  have hA1 := Sponge.absorbL_length (Sponge.zeroLanes, 0) seed hz
  have hk1' := Sponge.absorbL_pos (Sponge.zeroLanes, 0) seed (by decide)
  refine sepWP_of_pre_eq ?_ (neon sf a layer tree typ kp w2 w3 u0 u1 u2 u3
    (BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) seed).2) o0 o1 o2 o3 o4 o5 o6 o7
    (((s.sp + 32#64) ↦₆₄* (Sponge.absorbL (Sponge.zeroLanes, 0) seed).1) ∗ (src ↦ₛ seed) ∗ rc ∗
      stackFrameAt s.sp 176 ∗ F) target post hpcf hrunf half hfx20 ?_)
  · rw [hspf, h1sp]; simp only [Inv_seed]; ac_rfl
  intro s2 u0' u1' u2' u3' hpc2 hrun2 hal2 hsp2 hx8_2 hx20_2 hx21_2 hx22_2 hk2
  have hsp2' : s2.sp = s.sp := by rw [hsp2, hspf, h1sp]
  rw [hspf, h1sp] at hx20_2 hx22_2
  refine sepWP_of_pre_eq ?_ (after_neon s2 layer tree typ kp w2 w3 _ _ hA1 hk1'
    (Rest s.sp src a seed layer tree typ kp w2 w3 u0' u1' u2' u3' F) target post hpc2 hrun2 hal2
    hx8_2 (by rw [hsp2']; exact hx20_2) hx21_2 (by rw [hsp2']; exact hx22_2) ?_)
  · rw [hsp2', hspf, h1sp]; simp only [Inv_adrs, Rest]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  have habs : Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0) seed)
      (bytesOf layer tree typ kp w2 w3) =
      Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) := by
    rw [Sponge.absorbL_append, bytesOf_eq]
  refine sepWP_of_pre_eq ?_ (hexit s3 u0' u1' u2' u3' hpc3 hrun3 hal3 (hsp3.trans hsp2')
    (((hk1.trans (KMid.of_seed hkf)).trans (KMid.of_adrs hk2)).trans (KMid.of_adrs hk3)))
  rw [hsp2', ← habs]

end Harness.Shake.Start16
