/-
`xmss_node::<24>`'s leaf (`z = 0`): `wots_pk_gen` inlined, from `0x22ebe4` to the epilogue.
-/
import Harness.Shake.Xmss24Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

/-- The WOTS+ public key the leaf computes: `T_len` of the 51 chain ends. -/
abbrev wotsH (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32) :
    List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 1#32 i 0#32 0#32).bytes ++ tmpL seed sk layer tree i 51) 24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The leaf's setup: `start::<24>` of the public-key sponge at `sp + 32` with
`ADRS = (layer, tree, WOTS_PK, i, 0, 0)` at `sp + 504`, `out` and `SK.seed` saved, and the chain
registers set. -/
theorem lset (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (u0 u1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ebe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22ec30#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      RegsC s' (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 25#5))
        ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
        ((s.readReg64 (.gpr 21#5)).truncate 32) →
      s'.readReg64 (.gpr 27#5) = 0#64 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).1) ∗
         ((s.sp + 32#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
            ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32).2) ∗
         At (s.sp + 504#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
           ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 ∗
         ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 208 ∗ Cells (s.sp + 504#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 16#64) ↦₆₄ u0) ∗ ((s.sp + 24#64) ↦₆₄ u1) ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xmss24_hasCode
  simp only [Cells]
  wp_sym_steps 13
  rw [show s.sp + 504#64 + 12#64 = s.sp + 504#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 32#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 504#64) seed hseed
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 1#32
    ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((s.sp + 24#64) ↦₆₄ u1) ∗ F)
    0x22ec18#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  rw [← hspf]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · constructor <;> simp [wp_norm, hspf, *]
  · simp [wp_norm]
  · simp [wp_norm, cv]

set_option maxHeartbeats 16000000 in
/-- Finish the public-key sponge via `Sponge::finish`, copy the 24-byte root to `out`, and jump to
the epilogue at `0x22ebc4`. -/
theorem lfin (hmc : MemcpyOk) (s : State) (out : BitVec 64) (A : Sponge.Lanes) (hA : A.length = 25)
    (pos : Nat) (hpos : pos < 136) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ee44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22ebc4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ Sponge.finishRef A pos 24) ∗
         memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 296#64) 24 ∗
         ((s.sp + 32#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 pos])) ∗
         ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 208 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 24 ∗ memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 296#64) 24 ∗
       ((s.sp + 32#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 pos])) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 208 ∗ F) post := by
  have hcode := xmss24_hasCode
  have hbs : (unpackL (A ++ [BitVec.ofNat 64 pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 504#64) 208 = memRegion (s.sp + 504#64) (unpackL (A ++ [BitVec.ofNat 64 pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.sp + 504#64) (s.sp + 32#64) (unpackL (A ++ [BitVec.ofNat 64 pos])) (by omega)
    (memRegion out 24 ∗ memRegion (s.sp + 296#64) 24 ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗
     stackFrameAt s.sp 208 ∗ F) 0x22ee54#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cv1⟩ := hcs1
  simp only [wp_norm] at hsp1 cv1
  rw [← sponge_bytes _ A hA (BitVec.ofNat 64 pos), ← hsp1]
  wp_reframe [memRegion (s1.sp + 296#64) 24]
  refine sepWP_mem24 fun z0 z1 z2 => ?_
  wp_sym_steps 6
  wp_reframe [(s1.sp + 296#64) ↦₆₄ 0#64, (s1.sp + 304#64) ↦₆₄ 0#64, (s1.sp + 312#64) ↦₆₄ 0#64]
  refine atom_weaken (mem24w s1.sp 0#64 0#64 0#64) ?_
  refine sepWP_of_pre_eq ?_ (call_finish _ s1.sp (s1.sp + 504#64) (s1.sp + 296#64) A pos 24
    hA hpos (by decide)
    (memRegion out 24 ∗ ((s1.sp + 32#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 pos])) ∗
     ((s1.sp + 16#64) ↦₆₄ out) ∗ F)
    0x22ee6c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]; try bv_omega
  · simp [wp_norm]; try bv_omega
  · simp [wp_norm]; try decide
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cv2⟩ := hcs2
  simp only [wp_norm] at hsp2 cv2
  simp only [sepExists_sepConj_left, sepConj_assoc]
  refine SepWP.exists_elim fun L' => ?_
  refine SepWP.pure_elim fun hL' => ?_
  have hfinlen : (Sponge.finishRef A pos 24).length = 24 := by
    simp [Sponge.finishRef, Sponge.sqz]
  rw [← hsp2]
  wp_sym_steps 4
  rw [show memRegion out 24 = memRegion out (Sponge.finishRef A pos 24).length by rw [hfinlen]]
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ out (s2.sp + 296#64) (Sponge.finishRef A pos 24) (by omega)
    (((s2.sp + 504#64) ↦₆₄* L') ∗ ((s2.sp + 504#64 + 200#64) ↦₆₄ BitVec.ofNat 64 pos) ∗
     ((s2.sp + 32#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 pos])) ∗ ((s2.sp + 16#64) ↦₆₄ out) ∗ rc ∗
     stackFrameAt s2.sp 208 ∗ F)
    0x22ee7c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hsp2, hsp1]
  · simp [wp_norm, hfinlen]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3 _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cv3⟩ := hcs3
  simp only [wp_norm] at hsp3 cv3
  wp_sym_step
  have hs3 : s3.sp = s.sp := by rw [hsp3, hsp2, hsp1]
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hs2]
  wp_reframe [(s.sp + 504#64) ↦₆₄* L', (s.sp + 504#64 + 200#64) ↦₆₄ BitVec.ofNat 64 pos]
  rw [sponge_bytes (s.sp + 504#64) L' hL' (BitVec.ofNat 64 pos)]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hL'])) ?_
  wp_reframe [(s.sp + 296#64) ↦ₛ Sponge.finishRef A pos 24]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hfinlen) ?_
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun3]
  · unfold State.spAligned at *; simpa [wp_norm] using hal3
  · simp [wp_norm, hs3]
  · simp only [wp_norm]; rw [cv3, cv2, cv1]

where
  mem24w (a w0 w1 w2 : BitVec 64) :
      ((a + 296#64) ↦₆₄ w0) ∗ ((a + 304#64) ↦₆₄ w1) ∗ ((a + 312#64) ↦₆₄ w2) ⊢ memRegion (a + 296#64) 24 := by
    rw [show a + 304#64 = a + 296#64 + 8#64 by bv_omega,
      show a + 312#64 = a + 296#64 + 16#64 by bv_omega, ← Harness.Shake.Xmss24.words3]
    exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem mem16w (x a b : BitVec 64) :
    ((x + 16#64) ↦₆₄ a) ∗ ((x + 24#64) ↦₆₄ b) ⊢ memRegion (x + 16#64) 16 := by
  rw [show x + 24#64 = x + 16#64 + 8#64 by bv_omega, ← Harness.Shake.Xmss16.words2]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem m296 (x : BitVec 64) :
    memRegion (x + 296#64) 208 = memRegion (x + 296#64) 24 ∗ memRegion (x + 320#64) 184 := by
  rw [show memRegion (x + 296#64) 208 = memRegion (x + 296#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

/-- The frame's pieces between `sp + 16` and `sp + 736`, coalesced. -/
theorem mem720 (sp : BitVec 64) :
    (memRegion (sp + 16#64) 16 ∗ memRegion (sp + 32#64) 208 ∗ memRegion (sp + 240#64) 24 ∗
      memRegion (sp + 264#64) 28 ∗ memRegion (sp + 292#64) 4 ∗ memRegion (sp + 296#64) 24 ∗
      memRegion (sp + 320#64) 184 ∗ memRegion (sp + 504#64) 208 ∗ memRegion (sp + 712#64) 24) =
      memRegion (sp + 16#64) 720 := by
  rw [show (720 : Nat) = 16 + (208 + (24 + (28 + (4 + (24 + (184 + (208 + 24))))))) from rfl,
    memRegion_split _ 16 _ (by decide), memRegion_split _ 208 _ (by decide),
    memRegion_split _ 24 _ (by decide), memRegion_split _ 28 _ (by decide),
    memRegion_split _ 4 _ (by decide), memRegion_split _ 24 _ (by decide),
    memRegion_split _ 184 _ (by decide), memRegion_split _ 208 24 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem leaf (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (ht24 : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ebe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22ebc4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.readReg64 (.gpr 24#5)) ↦ₛ wotsH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32)) ∗
         memRegion (s.sp + 16#64) 720 ∗ ((s.readReg64 (.gpr 20#5)) ↦ₛ seed) ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 24#5)) 24 ∗ memRegion (s.sp + 16#64) 720 ∗ ((s.readReg64 (.gpr 20#5)) ↦ₛ seed) ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  rw [← mem720, m504a]
  wp_reframe [memRegion (s.sp + 504#64) 28, memRegion (s.sp + 16#64) 16]
  simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [memRegion (s.sp + 16#64) 16]
  refine Harness.Shake.Xmss16.sepWP_mem16 fun u0 u1 => ?_
  rw [f1008]
  refine SepWP.weaken_pre ?_ (lset hs24 s seed hseed o0 o1 o2 o3 o4 o5 u0 u1
    (memRegion (s.readReg64 (.gpr 24#5)) 24 ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ stackFrameAt (s.sp - 512#64) 496 ∗
     memRegion (s.sp + 532#64) 180 ∗ memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗
     memRegion (s.sp + 292#64) 4 ∗ memRegion (s.sp + 296#64) 24 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ F)
    target post hpc hrun hal ?_)
  · sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 h271 hv1
  wp_reframe [At (s.sp + 504#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
    1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc hs24 ht24 seed sk hseed hsk (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 25#5))
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32) 50 s1 0
    (((s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 24#5))) ∗ memRegion (s.readReg64 (.gpr 24#5)) 24 ∗ memRegion (s.sp + 292#64) 4 ∗ F)
    target post (by decide) hpc1 hrun1 hal1 hR1 (by rw [h271]) ?_)
  · rw [hsp1]; simp only [InvC]
    rw [f1008, show pkSt seed sk ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
      ((s.readReg64 (.gpr 21#5)).truncate 32) 0 = result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
      (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 from rfl, m504a, m296,
      show s.sp + 32#64 + 200#64 = s.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hR2 hv2
  simp only [InvC]
  generalize hL : (s.readReg64 (.gpr 22#5)).truncate 32 = L at *
  generalize hI : (s.readReg64 (.gpr 21#5)).truncate 32 = I at *
  have hA51 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1.length = 25 :=
    Sponge.absorbL_length _ _ (result_length _ _ _ _ _ _ _)
  have hk51 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 < 136 :=
    Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  have hbytes : Sponge.finishRef (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 24 =
      wotsH seed sk L (s.readReg64 (.gpr 23#5)) I := by
    rw [wotsH, Sponge.shake256_eq, Sponge.absorbL_append]
  rw [hsp1, m296]
  refine SepWP.weaken_pre ?_ (lfin hmc s2 (s.readReg64 (.gpr 24#5))
    (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 hA51
    (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2 hk51
    (memRegion (s.sp + 240#64) 24 ∗ memRegion (s.sp + 264#64) 28 ∗ memRegion (s.sp + 320#64) 184 ∗
     memRegion (s.sp + 712#64) 24 ∗ ((s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))) ∗
     ((s.readReg64 (.gpr 20#5)) ↦ₛ seed) ∗ ((s.readReg64 (.gpr 25#5)) ↦ₛ sk) ∗ Tables ∗
     stackFrameAt (s.sp - 208#64) 800 ∗ memRegion (s.sp + 292#64) 4 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hs2, ← sponge_bytes _ _ hA51,
      show (1008 : Nat) = 208 + 800 from rfl, stackFrameAt_split s.sp 208 800,
      show s.sp + 32#64 + 200#64 = s.sp + 232#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hv3
  rw [hs2, hbytes]
  wp_reframe [(s.sp + 32#64) ↦ₛ unpackL ((pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).1 ++
    [BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 51).2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA51])) ?_
  wp_reframe [(s.sp + 16#64) ↦₆₄ (s.readReg64 (.gpr 24#5)), (s.sp + 24#64) ↦₆₄ (s.readReg64 (.gpr 25#5))]
  refine atom_weaken (mem16w _ _ _) ?_
  refine SepWP.weaken_pre ?_ (hnext s3 hpc3 hrun3 hal3 (by rw [hsp3, hs2]) (by rw [hv3, hv2, hv1]))
  rw [← mem720, show (1008 : Nat) = 208 + 800 from rfl, stackFrameAt_split s.sp 208 800]
  sep_entail

end Harness.Shake.Xmss24
