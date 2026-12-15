/-
The `api::keygen` wrappers for SLH-DSA-SHAKE-256f (`0x2326e4`, `w0 = 17`, `w1 = 4`) and
SHAKE-256s (`0x2327a4`, `w0 = 8`, `w1 = 8`): both branch into the shared `n = 32` body at `0x2326f8`,
which copies `SK.seed` onto its stack and calls `slh_keygen_internal::<32>` (`0x23230c`).
-/
import Harness.Main.Wrap
import Harness.Main.CodeAll
import Harness.Shake.Kg32Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Xmss16 Harness.Shake.Kg16 Harness.Shake.Kg32

namespace Harness.Main

arm64_proof_prelude

/-- `SK.seed` at `0x1244642`, as the n = 32 wrapper reads it: 16 halfwords. -/
def SeedA32 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) : SepProp :=
  (0x1244642#64 ↦₁₆ h0) ∗ (0x1244644#64 ↦₁₆ h1) ∗ (0x1244646#64 ↦₁₆ h2) ∗ (0x1244648#64 ↦₁₆ h3) ∗ (0x124464a#64 ↦₁₆ h4) ∗ (0x124464c#64 ↦₁₆ h5) ∗ (0x124464e#64 ↦₁₆ h6) ∗ (0x1244650#64 ↦₁₆ h7) ∗ (0x1244652#64 ↦₁₆ h8) ∗ (0x1244654#64 ↦₁₆ h9) ∗ (0x1244656#64 ↦₁₆ h10) ∗ (0x1244658#64 ↦₁₆ h11) ∗ (0x124465a#64 ↦₁₆ h12) ∗ (0x124465c#64 ↦₁₆ h13) ∗ (0x124465e#64 ↦₁₆ h14) ∗ (0x1244660#64 ↦₁₆ h15)

theorem seeda32_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) =
      SeedA32 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30) := by
  simp only [SeedA32, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- `0x2326e4` (SHAKE-256f) to the entry of `slh_keygen_internal::<32>` at `0x23230c`. -/
theorem wrap11_pro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) (v0 v1 v2 v3 v4 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2326e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x23230c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 48#64 → s1.readReg64 .lr = 0x232798#64 →
      (s1.readReg64 (.gpr 0#5)).truncate 32 = 17#32 → (s1.readReg64 (.gpr 1#5)).truncate 32 = 4#32 →
      s1.readReg64 (.gpr 2#5) = s.sp - 48#64 → s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 1#5) → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 48#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗
         ((s.sp - 40#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         ((s.sp - 32#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗
         ((s.sp - 24#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         SeedA32 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 48#64) ↦₆₄ v0) ∗ ((s.sp - 40#64) ↦₆₄ v1) ∗ ((s.sp - 32#64) ↦₆₄ v2) ∗ ((s.sp - 24#64) ↦₆₄ v3) ∗ ((s.sp - 16#64) ↦₆₄ v4) ∗
       SeedA32 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post := by
  have hcode0 := wrap11_hasCode
  have hcode := body32_hasCode
  have ht := tail32_hasCode
  simp only [SeedA32]
  wp_sym_steps 60
  wp_sym_step
  wp_sym_steps 60
  wp_sym_steps 60
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  simp only [wp_norm, SeedA32, lo4, sepConj_assoc, sw32]

set_option maxHeartbeats 16000000 in
/-- `0x2327a4` (SHAKE-256s) to the entry of `slh_keygen_internal::<32>` at `0x23230c`. -/
theorem wrap10_pro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) (v0 v1 v2 v3 v4 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2327a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x23230c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 48#64 → s1.readReg64 .lr = 0x232798#64 →
      (s1.readReg64 (.gpr 0#5)).truncate 32 = 8#32 → (s1.readReg64 (.gpr 1#5)).truncate 32 = 8#32 →
      s1.readReg64 (.gpr 2#5) = s.sp - 48#64 → s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 1#5) → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 48#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗
         ((s.sp - 40#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         ((s.sp - 32#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗
         ((s.sp - 24#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         SeedA32 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 48#64) ↦₆₄ v0) ∗ ((s.sp - 40#64) ↦₆₄ v1) ∗ ((s.sp - 32#64) ↦₆₄ v2) ∗ ((s.sp - 24#64) ↦₆₄ v3) ∗ ((s.sp - 16#64) ↦₆₄ v4) ∗
       SeedA32 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ∗ F) post := by
  have hcode0 := wrap10_hasCode
  have hcode := body32_hasCode
  have ht := tail32_hasCode
  simp only [SeedA32]
  wp_sym_steps 60
  wp_sym_step
  wp_sym_steps 60
  wp_sym_steps 60
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]))
  simp only [wp_norm, SeedA32, lo4, sepConj_assoc, sw32]

/-- A call to `slh_keygen_internal::<32>` with `w0 = d`, `w1 = h'`. -/
theorem call_kg32 (s : State) (skp sko pko : BitVec 64) (skSeed skPrf pkSeed : List (BitVec 8))
    (d : BitVec 32) (hp : Nat) (hhp : hp < 32)
    (hss : skSeed.length = 32) (hsp : skPrf.length = 32) (hps : pkSeed.length = 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23230c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret)
    (hx0 : (s.readReg64 (.gpr 0#5)).truncate 32 = d)
    (hx1 : (s.readReg64 (.gpr 1#5)).truncate 32 = BitVec.ofNat 32 hp)
    (hx2 : s.readReg64 (.gpr 2#5) = skp) (hx3 : s.readReg64 (.gpr 3#5) = sko)
    (hx4 : s.readReg64 (.gpr 4#5) = pko)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.trace = s.trace →
      SepWP Harness.Text.mainProg target sf
        ((sko ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot32 skSeed pkSeed d hp)) ∗
         (pko ↦ₛ (pkSeed ++ kgRoot32 skSeed pkSeed d hp)) ∗ (skp ↦ₛ skSeed) ∗
         (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗
         TreeTyp ∗ rc ∗ stackFrameAt s.sp (112 + Harness.Shake.Xmss32.frameN hp) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion sko 128 ∗ memRegion pko 64 ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗
        (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
        stackFrameAt s.sp (112 + Harness.Shake.Xmss32.frameN hp) ∗ F) post := by
  refine call_textProg_frame
    (kg32_ok Harness.MemOpsProof.memset_ok Harness.MemOpsProof.memcpy_ok)
    (x := (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [kg32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hss, hsp, hps, hhp⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [kg32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [kg32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [kg32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' _ htr'
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' htr')
    simp only [kg32Spec, sepConj_assoc]

set_option maxHeartbeats 4000000 in
/-- The n = 32 wrapper's epilogue at `0x232798`: reload `x30`, pop 48 bytes, return. -/
theorem wrap32_epi (s : State) (r : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232798#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = r → s1.status = .Running → s1.sp = s.sp + 48#64 →
      s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1 (((s.sp + 32#64) ↦₆₄ r) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (((s.sp + 32#64) ↦₆₄ r) ∗ F) post := by
  have hcode := body32_hasCode
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by simp [wp_norm])
    (by simp [wp_norm])

/-- What an n = 32 keygen call leaves besides the outputs and the reloaded return slot. -/
abbrev KgRest32 (sp : BitVec 64) (hp : Nat) (skSeed skPrf pkSeed : List (BitVec 8)) : SepProp :=
  ((sp - 48#64) ↦ₛ skSeed) ∗ (0x1244642#64 ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗
    (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
    stackFrameAt (sp - 48#64) (112 + Harness.Shake.Xmss32.frameN hp)

set_option maxHeartbeats 16000000 in
/-- `api::keygen` for SLH-DSA-SHAKE-256f (`0x2326e4`), called with `x0 = sp` (the SK buffer) and
`x1 = sp + 0x80` (the PK buffer), from entry to its return. -/
theorem wrap11_kg (s : State) (skSeed skPrf pkSeed : List (BitVec 8))
    (hss : skSeed.length = 32) (hsp : skPrf.length = 32) (hps : pkSeed.length = 32)
    (v0 v1 v2 v3 v4 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2326e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = s.sp + 0x80#64)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 (.gpr 30#5) → s1.status = .Running →
      s1.spAligned = true → s1.sp = s.sp → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         (s.sp ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot32 skSeed pkSeed 17#32 4)) ∗
         ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot32 skSeed pkSeed 17#32 4)) ∗
         KgRest32 s.sp 4 skSeed skPrf pkSeed ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 48#64) ↦₆₄ v0) ∗ ((s.sp - 40#64) ↦₆₄ v1) ∗ ((s.sp - 32#64) ↦₆₄ v2) ∗ ((s.sp - 24#64) ↦₆₄ v3) ∗ ((s.sp - 16#64) ↦₆₄ v4) ∗
       (0x1244642#64 ↦ₛ skSeed) ∗ memRegion s.sp 128 ∗ memRegion (s.sp + 0x80#64) 64 ∗
       (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
       stackFrameAt (s.sp - 48#64) (112 + Harness.Shake.Xmss32.frameN 4) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := Harness.Shake.Kg32.len32 skSeed hss
  rw [seeda32_eq]
  refine wrap11_pro s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4
    (memRegion s.sp 128 ∗ memRegion (s.sp + 0x80#64) 64 ∗ (0x1244662#64 ↦ₛ skPrf) ∗
      (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
      stackFrameAt (s.sp - 48#64) (112 + Harness.Shake.Xmss32.frameN 4) ∗ F) target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 htr1
  rw [pointsTo64_eq_pointsToBytes (s.sp - 48#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 40#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 32#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 24#64), gather_hw,
    ← seeda32_eq]
  refine sepWP_of_pre_eq ?_ (call_kg32 s1 (s.sp - 48#64) s.sp (s.sp + 0x80#64) [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skPrf pkSeed
    17#32 4 (by decide)
    rfl hsp hps (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ F)
    0x232798#64 target post hpc1 hrun1 hal1 hlr1 y0 y1 y2 (y3.trans hx0) (y4.trans hx1) ?_)
  · rw [hsp1, Harness.Shake.Kg32.split32 (s.sp - 48#64),
      show s.sp - 48#64 + 8#64 = s.sp - 40#64 from by bv_omega,
      show s.sp - 48#64 + 16#64 = s.sp - 32#64 from by bv_omega,
      show s.sp - 48#64 + 24#64 = s.sp - 24#64 from by bv_omega]
    ac_rfl
  intro sf hpcf hrunf half hspf htrf
  rw [hsp1] at hspf
  rw [show s.sp - 16#64 = sf.sp + 32#64 from by rw [hspf]; bv_omega]
  refine sepWP_of_pre_eq ?_ (wrap32_epi sf (s.readReg64 (.gpr 30#5))
    ((s.sp ↦ₛ ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ skPrf ++ pkSeed ++ kgRoot32 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] pkSeed 17#32 4)) ∗
     ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot32 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] pkSeed 17#32 4)) ∗
     KgRest32 s.sp 4 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skPrf pkSeed ∗ F) target post hpcf hrunf half ?_)
  · rw [hsp1]; simp only [KgRest32]; ac_rfl
  intro s2 hpc2 hrun2 hsp2 htr2
  have hs2 : s2.sp = s.sp := by rw [hsp2, hspf]; bv_omega
  have hal2 : s2.spAligned = true := by unfold State.spAligned at *; rw [hs2]; exact hal
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (by rw [htr2, htrf, htr1]))
  rw [show sf.sp + 32#64 = s.sp - 16#64 from by rw [hspf]; bv_omega]

set_option maxHeartbeats 16000000 in
/-- `api::keygen` for SLH-DSA-SHAKE-256s (`0x2327a4`), called with `x0 = sp` (the SK buffer) and
`x1 = sp + 0x80` (the PK buffer), from entry to its return. -/
theorem wrap10_kg (s : State) (skSeed skPrf pkSeed : List (BitVec 8))
    (hss : skSeed.length = 32) (hsp : skPrf.length = 32) (hps : pkSeed.length = 32)
    (v0 v1 v2 v3 v4 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2327a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp) (hx1 : s.readReg64 (.gpr 1#5) = s.sp + 0x80#64)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 (.gpr 30#5) → s1.status = .Running →
      s1.spAligned = true → s1.sp = s.sp → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         (s.sp ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot32 skSeed pkSeed 8#32 8)) ∗
         ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot32 skSeed pkSeed 8#32 8)) ∗
         KgRest32 s.sp 8 skSeed skPrf pkSeed ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (((s.sp - 48#64) ↦₆₄ v0) ∗ ((s.sp - 40#64) ↦₆₄ v1) ∗ ((s.sp - 32#64) ↦₆₄ v2) ∗ ((s.sp - 24#64) ↦₆₄ v3) ∗ ((s.sp - 16#64) ↦₆₄ v4) ∗
       (0x1244642#64 ↦ₛ skSeed) ∗ memRegion s.sp 128 ∗ memRegion (s.sp + 0x80#64) 64 ∗
       (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
       stackFrameAt (s.sp - 48#64) (112 + Harness.Shake.Xmss32.frameN 8) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := Harness.Shake.Kg32.len32 skSeed hss
  rw [seeda32_eq]
  refine wrap10_pro s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4
    (memRegion s.sp 128 ∗ memRegion (s.sp + 0x80#64) 64 ∗ (0x1244662#64 ↦ₛ skPrf) ∗
      (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
      stackFrameAt (s.sp - 48#64) (112 + Harness.Shake.Xmss32.frameN 8) ∗ F) target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 htr1
  rw [pointsTo64_eq_pointsToBytes (s.sp - 48#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 40#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 32#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s.sp - 24#64), gather_hw,
    ← seeda32_eq]
  refine sepWP_of_pre_eq ?_ (call_kg32 s1 (s.sp - 48#64) s.sp (s.sp + 0x80#64) [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skPrf pkSeed
    8#32 8 (by decide)
    rfl hsp hps (((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ (0x1244642#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ F)
    0x232798#64 target post hpc1 hrun1 hal1 hlr1 y0 y1 y2 (y3.trans hx0) (y4.trans hx1) ?_)
  · rw [hsp1, Harness.Shake.Kg32.split32 (s.sp - 48#64),
      show s.sp - 48#64 + 8#64 = s.sp - 40#64 from by bv_omega,
      show s.sp - 48#64 + 16#64 = s.sp - 32#64 from by bv_omega,
      show s.sp - 48#64 + 24#64 = s.sp - 24#64 from by bv_omega]
    ac_rfl
  intro sf hpcf hrunf half hspf htrf
  rw [hsp1] at hspf
  rw [show s.sp - 16#64 = sf.sp + 32#64 from by rw [hspf]; bv_omega]
  refine sepWP_of_pre_eq ?_ (wrap32_epi sf (s.readReg64 (.gpr 30#5))
    ((s.sp ↦ₛ ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ++ skPrf ++ pkSeed ++ kgRoot32 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] pkSeed 8#32 8)) ∗
     ((s.sp + 0x80#64) ↦ₛ (pkSeed ++ kgRoot32 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] pkSeed 8#32 8)) ∗
     KgRest32 s.sp 8 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skPrf pkSeed ∗ F) target post hpcf hrunf half ?_)
  · rw [hsp1]; simp only [KgRest32]; ac_rfl
  intro s2 hpc2 hrun2 hsp2 htr2
  have hs2 : s2.sp = s.sp := by rw [hsp2, hspf]; bv_omega
  have hal2 : s2.spAligned = true := by unfold State.spAligned at *; rw [hs2]; exact hal
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 hs2 (by rw [htr2, htrf, htr1]))
  rw [show sf.sp + 32#64 = s.sp - 16#64 from by rw [hspf]; bv_omega]

end Harness.Main
