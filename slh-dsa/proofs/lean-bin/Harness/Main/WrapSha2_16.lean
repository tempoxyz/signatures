/-
The SLH-DSA-SHA2 n = 16 api::keygen wrappers: 0x2327b8 (SHA2-128f: w0 = 22, w1 = 3) and
0x232834 (SHA2-128s: w0 = 7, w1 = 9, then a branch into the shared body at 0x2327cc). The body
copies SK.seed from the input buffer (0x1244642) onto its stack as eight halfwords, calls
slh_keygen_internal::<Sha2, 16> (0x229e64, through the tail b at 0x229e60) and returns.
-/
import Harness.Main.Wrap
import Harness.Main.CodeSha2
import Harness.Sha2.Kg16Top
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Main
open Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- 0x2327b8 to the entry of slh_keygen_internal::<Sha2, 16> at 0x229e64. -/
theorem wrapS_pro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) (v0 v1 v2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2327b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x229e64#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 32#64 → s1.readReg64 .lr = 0x232828#64 →
      (s1.readReg64 (.gpr 0#5)).truncate 32 = 22#32 → (s1.readReg64 (.gpr 1#5)).truncate 32 = 3#32 →
      s1.readReg64 (.gpr 2#5) = s.sp - 32#64 → s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 1#5) → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 32#64) ↦₆₄ Harness.Shake.Kg16.lo4 h0 h1 h2 h3) ∗ ((s.sp - 24#64) ↦₆₄ Harness.Shake.Kg16.lo4 h4 h5 h6 h7) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ SeedA16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 32#64) ↦₆₄ v0) ∗ ((s.sp - 24#64) ↦₆₄ v1) ∗ ((s.sp - 16#64) ↦₆₄ v2) ∗
       SeedA16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post := by
  have hcode := wrapS_hasCode
  have ht := tailS_hasCode
  simp only [SeedA16]
  wp_sym_steps 40
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  simp only [wp_norm, SeedA16, Harness.Shake.Kg16.lo4, sepConj_assoc, sw32]

set_option maxHeartbeats 16000000 in
/-- 0x232834 to the entry of slh_keygen_internal::<Sha2, 16> at 0x229e64. -/
theorem wrapS0_pro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) (v0 v1 v2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232834#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x229e64#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 32#64 → s1.readReg64 .lr = 0x232828#64 →
      (s1.readReg64 (.gpr 0#5)).truncate 32 = 7#32 → (s1.readReg64 (.gpr 1#5)).truncate 32 = 9#32 →
      s1.readReg64 (.gpr 2#5) = s.sp - 32#64 → s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 1#5) → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 32#64) ↦₆₄ Harness.Shake.Kg16.lo4 h0 h1 h2 h3) ∗ ((s.sp - 24#64) ↦₆₄ Harness.Shake.Kg16.lo4 h4 h5 h6 h7) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ SeedA16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 32#64) ↦₆₄ v0) ∗ ((s.sp - 24#64) ↦₆₄ v1) ∗ ((s.sp - 16#64) ↦₆₄ v2) ∗
       SeedA16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post := by
  have hcode0 := wrapS0_hasCode
  have hcode := wrapS_hasCode
  have ht := tailS_hasCode
  simp only [SeedA16]
  wp_sym_steps 40
  wp_sym_step
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  simp only [wp_norm, SeedA16, Harness.Shake.Kg16.lo4, sepConj_assoc, sw32]

/-- A call to slh_keygen_internal::<Sha2, 16> with w0 = d, w1 = h'. -/
theorem call_kgS (s : State) (skp sko pko : BitVec 64) (skSeed skPrf pkSeed : List (BitVec 8))
    (d : BitVec 32) (hp : Nat) (hhp : hp < 32)
    (hss : skSeed.length = 16) (hsp : skPrf.length = 16) (hps : pkSeed.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229e64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret)
    (hx0 : (s.readReg64 (.gpr 0#5)).truncate 32 = d)
    (hx1 : (s.readReg64 (.gpr 1#5)).truncate 32 = BitVec.ofNat 32 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = skp) (hx3 : s.readReg64 (.gpr 3#5) = sko)
    (hx4 : s.readReg64 (.gpr 4#5) = pko)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.trace = s.trace →
      SepWP Harness.Text.mainProg target sf
        ((sko ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed d hp)) ∗
         (pko ↦ₛ (pkSeed ++ kgRoot skSeed pkSeed d hp)) ∗ (skp ↦ₛ skSeed) ∗
         (0x1244652#64 ↦ₛ skPrf) ∗ (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗
         stackFrameAt s.sp (192 + xFrame hp) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion sko 64 ∗ memRegion pko 32 ∗ (skp ↦ₛ skSeed) ∗ (0x1244652#64 ↦ₛ skPrf) ∗
        (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗ stackFrameAt s.sp (192 + xFrame hp) ∗ F) post := by
  refine call_textProg_frame Harness.Sha2.Kg16Top.kg_ok
    (x := (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [kgSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hss, hsp, hps, hhp⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [kgSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [kgSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [kgSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' _ htr'
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' htr')
    simp only [kgSpec, sepConj_assoc]

set_option maxHeartbeats 4000000 in
/-- The wrappers' shared epilogue at 0x232828: reload x30, pop 32 bytes, return. -/
theorem wrapS_epi (s : State) (r : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232828#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = r → s1.status = .Running → s1.sp = s.sp + 32#64 →
      s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1 (((s.sp + 16#64) ↦₆₄ r) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (((s.sp + 16#64) ↦₆₄ r) ∗ F) post := by
  have hcode := wrapS_hasCode
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by simp [wp_norm])
    (by simp [wp_norm])

/-- What the SHA2 keygen call leaves besides the outputs and the reloaded return slot. -/
abbrev KgRestS (sp : BitVec 64) (hp : Nat) (skSeed skPrf pkSeed : List (BitVec 8)) : SepProp :=
  ((sp - 32#64) ↦ₛ skSeed) ∗ (0x1244642#64 ↦ₛ skSeed) ∗ (0x1244652#64 ↦ₛ skPrf) ∗
    (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗ stackFrameAt (sp - 32#64) (192 + xFrame hp)

set_option maxHeartbeats 16000000 in
/-- api::keygen for SLH-DSA-SHA2-128f (0x2327b8), called with x0 = sp (the SK buffer) and
x1 = sp + 0x80 (the PK buffer), from entry to its return. -/
theorem wrapS_kg (s : State) (skSeed skPrf pkSeed : List (BitVec 8))
    (hss : skSeed.length = 16) (hsp : skPrf.length = 16) (hps : pkSeed.length = 16)
    (v0 v1 v2 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2327b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = s.sp + 0x80#64)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 (.gpr 30#5) → s1.status = .Running →
      s1.spAligned = true → s1.sp = s.sp → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         (s.sp ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed 22#32 3)) ∗
         ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot skSeed pkSeed 22#32 3)) ∗
         KgRestS s.sp 3 skSeed skPrf pkSeed ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 32#64) ↦₆₄ v0) ∗ ((s.sp - 24#64) ↦₆₄ v1) ∗ ((s.sp - 16#64) ↦₆₄ v2) ∗
       (0x1244642#64 ↦ₛ skSeed) ∗ memRegion s.sp 64 ∗ memRegion (s.sp + 0x80#64) 32 ∗
       (0x1244652#64 ↦ₛ skPrf) ∗ (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗
       stackFrameAt (s.sp - 32#64) (192 + xFrame 3) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    Harness.Shake.Kg16.len16 skSeed hss
  rw [seedA_eq]
  refine wrapS_pro s _ _ _ _ _ _ _ _ v0 v1 v2
    (memRegion s.sp 64 ∗ memRegion (s.sp + 0x80#64) 32 ∗ (0x1244652#64 ↦ₛ skPrf) ∗
      (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗ stackFrameAt (s.sp - 32#64) (192 + xFrame 3) ∗ F)
      target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 htr1
  rw [pointsTo64_eq_pointsToBytes (s.sp - 32#64), Harness.Shake.Kg16.gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 24#64), Harness.Shake.Kg16.gather_hw,
    show s.sp - 24#64 = s.sp - 32#64 + 8#64 from by bv_omega,
    ← sepConj_assoc ((s.sp - 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7]),
    ← Harness.Shake.Kg16.split16, ← seedA_eq]
  refine sepWP_of_pre_eq ?_ (call_kgS s1 (s.sp - 32#64) s.sp (s.sp + 0x80#64) [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skPrf pkSeed
    22#32 3 (by decide)
    rfl hsp hps (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ F)
    0x232828#64 target post hpc1 hrun1 hal1 hlr1 y0 y1 y2 (y3.trans hx0) (y4.trans hx1) ?_)
  · rw [hsp1]; ac_rfl
  intro sf hpcf hrunf half hspf htrf
  rw [hsp1] at hspf
  rw [show s.sp - 16#64 = sf.sp + 16#64 from by rw [hspf]; bv_omega]
  refine sepWP_of_pre_eq ?_ (wrapS_epi sf (s.readReg64 (.gpr 30#5))
    ((s.sp ↦ₛ ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ skPrf ++ pkSeed ++ kgRoot [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] pkSeed 22#32 3)) ∗
     ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] pkSeed 22#32 3)) ∗
     KgRestS s.sp 3 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skPrf pkSeed ∗ F) target post hpcf hrunf half ?_)
  · rw [hsp1]; simp only [KgRestS]; ac_rfl
  intro s2 hpc2 hrun2 hsp2 htr2
  have hs2 : s2.sp = s.sp := by rw [hsp2, hspf]; bv_omega
  have hal2 : s2.spAligned = true := by unfold State.spAligned at *; rw [hs2]; exact hal
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (by rw [htr2, htrf, htr1]))
  rw [show sf.sp + 16#64 = s.sp - 16#64 from by rw [hspf]; bv_omega]

set_option maxHeartbeats 16000000 in
/-- api::keygen for SLH-DSA-SHA2-128s (0x232834), called with x0 = sp (the SK buffer) and
x1 = sp + 0x80 (the PK buffer), from entry to its return. -/
theorem wrapS0_kg (s : State) (skSeed skPrf pkSeed : List (BitVec 8))
    (hss : skSeed.length = 16) (hsp : skPrf.length = 16) (hps : pkSeed.length = 16)
    (v0 v1 v2 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232834#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = s.sp + 0x80#64)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 (.gpr 30#5) → s1.status = .Running →
      s1.spAligned = true → s1.sp = s.sp → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         (s.sp ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed 7#32 9)) ∗
         ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot skSeed pkSeed 7#32 9)) ∗
         KgRestS s.sp 9 skSeed skPrf pkSeed ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 32#64) ↦₆₄ v0) ∗ ((s.sp - 24#64) ↦₆₄ v1) ∗ ((s.sp - 16#64) ↦₆₄ v2) ∗
       (0x1244642#64 ↦ₛ skSeed) ∗ memRegion s.sp 64 ∗ memRegion (s.sp + 0x80#64) 32 ∗
       (0x1244652#64 ↦ₛ skPrf) ∗ (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗
       stackFrameAt (s.sp - 32#64) (192 + xFrame 9) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    Harness.Shake.Kg16.len16 skSeed hss
  rw [seedA_eq]
  refine wrapS0_pro s _ _ _ _ _ _ _ _ v0 v1 v2
    (memRegion s.sp 64 ∗ memRegion (s.sp + 0x80#64) 32 ∗ (0x1244652#64 ↦ₛ skPrf) ∗
      (0x1244662#64 ↦ₛ pkSeed) ∗ RoX ∗ stackFrameAt (s.sp - 32#64) (192 + xFrame 9) ∗ F)
      target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 htr1
  rw [pointsTo64_eq_pointsToBytes (s.sp - 32#64), Harness.Shake.Kg16.gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 24#64), Harness.Shake.Kg16.gather_hw,
    show s.sp - 24#64 = s.sp - 32#64 + 8#64 from by bv_omega,
    ← sepConj_assoc ((s.sp - 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7]),
    ← Harness.Shake.Kg16.split16, ← seedA_eq]
  refine sepWP_of_pre_eq ?_ (call_kgS s1 (s.sp - 32#64) s.sp (s.sp + 0x80#64) [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skPrf pkSeed
    7#32 9 (by decide)
    rfl hsp hps (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ F)
    0x232828#64 target post hpc1 hrun1 hal1 hlr1 y0 y1 y2 (y3.trans hx0) (y4.trans hx1) ?_)
  · rw [hsp1]; ac_rfl
  intro sf hpcf hrunf half hspf htrf
  rw [hsp1] at hspf
  rw [show s.sp - 16#64 = sf.sp + 16#64 from by rw [hspf]; bv_omega]
  refine sepWP_of_pre_eq ?_ (wrapS_epi sf (s.readReg64 (.gpr 30#5))
    ((s.sp ↦ₛ ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ skPrf ++ pkSeed ++ kgRoot [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] pkSeed 7#32 9)) ∗
     ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] pkSeed 7#32 9)) ∗
     KgRestS s.sp 9 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skPrf pkSeed ∗ F) target post hpcf hrunf half ?_)
  · rw [hsp1]; simp only [KgRestS]; ac_rfl
  intro s2 hpc2 hrun2 hsp2 htr2
  have hs2 : s2.sp = s.sp := by rw [hsp2, hspf]; bv_omega
  have hal2 : s2.spAligned = true := by unfold State.spAligned at *; rw [hs2]; exact hal
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (by rw [htr2, htrf, htr1]))
  rw [show sf.sp + 16#64 = s.sp - 16#64 from by rw [hspf]; bv_omega]

end Harness.Main
