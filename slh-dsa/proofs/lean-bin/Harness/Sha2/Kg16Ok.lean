/-
`kg_ok`: `slh_keygen_internal_with::<Sha2, 16>` (0x229e64) writes
`SK = SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` and `PK = PK.seed ‖ PK.root`, with `PK.root` the
`xmss_node` root at layer `d - 1`, tree 0, from the `Seed` context `seed_ctx` builds on the stack.
-/
import Harness.Sha2.Kg16Frame
import Harness.Sha2.Xmss16Calls
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Kg16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

set_option linter.unusedSimpArgs false

theorem call_seed (h : subroutine_ok Harness.Text.textProg 0x216568#64 SeedCtx16.seedCtxSpec)
    (s : State) (out pk fsp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hfsp : s.sp = fsp)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = pk)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((out ↦ₛ seedBytes seed) ∗ (pk ↦ₛ seed) ∗ KTab ∗
        stackFrameAt fsp 368 ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion out 112 ∗ (pk ↦ₛ seed) ∗ KTab ∗
        stackFrameAt fsp 368 ∗ F) post := by
  subst hfsp
  refine SepWP.call_subroutine_frame h (x := (out, pk, seed)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [SeedCtx16.seedCtxSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hseed⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [SeedCtx16.seedCtxSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [SeedCtx16.seedCtxSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [SeedCtx16.seedCtxSpec, sepConj_assoc]

theorem kpro_m (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229e64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x216568#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 192#64 → s1.readReg64 .lr = 0x229ea0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 192#64 → s1.readReg64 (.gpr 1#5) = 0x1244662#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 22#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      (s1.readReg64 (.gpr 23#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 24#5) = 0x1244652#64 → KeepRegs KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved7 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 64#64) 8 ∗ memRegion (s.sp - 48#64) 8 ∗ memRegion (s.sp - 40#64) 8 ∗
       memRegion (s.sp - 32#64) 8 ∗ memRegion (s.sp - 24#64) 8 ∗ memRegion (s.sp - 16#64) 8 ∗
       memRegion (s.sp - 8#64) 8 ∗ F) post := by
  rw [memRegion_eight (s.sp - 64#64), memRegion_eight (s.sp - 48#64), memRegion_eight (s.sp - 40#64),
    memRegion_eight (s.sp - 32#64), memRegion_eight (s.sp - 24#64), memRegion_eight (s.sp - 16#64),
    memRegion_eight (s.sp - 8#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => ?_
  exact kpro s _ _ _ _ _ _ _ F target post hpc hrun hal hnext

theorem seedBytes_split (a : BitVec 64) (pk : List (BitVec 8)) :
    (a ↦ₛ seedBytes pk) = ((a ↦ₛ List.replicate 64 0#8) ∗ ((a + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
      ((a + 96#64) ↦ₛ pk)) := by
  simp only [seedBytes]
  rw [pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_append, List.length_replicate, enc32_length, seedSt_length,
    Nat.reduceMul, Nat.reduceAdd, sepConj_assoc]

theorem call_x (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z))
    (s : State) (out skp seed sa fsp : BitVec 64) (sk pk : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (hsk : sk.length = 16) (hz : z < 32)
    (hsa : seed + 64#64 = sa) (hfsp : s.sp = fsp)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218c14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seed) (hx5 : s.readReg64 (.gpr 5#5) = tree)
    (hx6 : (s.readReg64 (.gpr 6#5)).truncate 32 = layer)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((out ↦ₛ xmssS pk sk layer tree z i) ∗
        (sa ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt fsp (xFrame z) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion out 16 ∗ (sa ↦ₛ enc32 (seedSt pk)) ∗
        (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt fsp (xFrame z) ∗ F) post := by
  subst hsa hfsp
  exact Xmss16.call_xmss z h s out skp seed sk pk layer tree i hsk hz F ret target post hpc hrun hal
    hlr hx0 hx1 hx2 hx3 hx4 hx5 hx6 hnext

theorem kepi' (s : State) (sp0 x19 x20 x21 x22 x23 x24 x30 : BitVec 64) (hsp : s.sp + 192#64 = sp0)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229f20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = sp0 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 → KeepRegs KP s s' →
      post s' (Saved7 sp0 x19 x20 x21 x22 x23 x24 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved7 sp0 x19 x20 x21 x22 x23 x24 x30 ∗ F) post := by
  subst hsp
  exact kepi s x19 x20 x21 x22 x23 x24 x30 F post hpc hrun hal hnext

theorem saved7_mem (sp x19 x20 x21 x22 x23 x24 x30 : BitVec 64) :
    Saved7 sp x19 x20 x21 x22 x23 x24 x30 ⊢
      memRegion (sp - 64#64) 8 ∗ memRegion (sp - 48#64) 8 ∗ memRegion (sp - 40#64) 8 ∗
      memRegion (sp - 32#64) 8 ∗ memRegion (sp - 24#64) 8 ∗ memRegion (sp - 16#64) 8 ∗
      memRegion (sp - 8#64) 8 := by
  simp only [Saved7]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
        (pointsTo64_entails_memRegion _ _))))))

theorem cat4 (a : BitVec 64) (x y z w : List (BitVec 8)) (hx : x.length = 16) (hy : y.length = 16)
    (hz : z.length = 16) :
    (a ↦ₛ (x ++ y ++ z ++ w)) =
      (a ↦ₛ x) ∗ ((a + 16#64) ↦ₛ y) ∗ ((a + 32#64) ↦ₛ z) ∗ ((a + 48#64) ↦ₛ w) := by
  rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_append, hx, hy, hz, Nat.reduceAdd, sepConj_assoc]

theorem cat2 (a : BitVec 64) (x y : List (BitVec 8)) (hx : x.length = 16) :
    (a ↦ₛ (x ++ y)) = (a ↦ₛ x) ∗ ((a + 16#64) ↦ₛ y) := by
  rw [pointsToBytes_append, hx]

/-- The .rodata above SHA-256's `K`, kept folded through the reframing. -/
def RestX : SepProp :=
  Harness.Adrs.Tables ∗ ThashVals16.Tab2 ∗ Zeros ∗ Fifteens ∗ Ones ∗ TreeTyp ∗ PairLen

theorem rox_eq : RoX = KTab ∗ RestX := by
  simp only [RoX, RoW, RestX, sepConj_assoc]

theorem atom_weaken {target : BitVec 64} {s : State} {P P' R : SepProp}
    {post : State → SepProp → Prop} (h : P ⊢ P')
    (k : SepWP Harness.Text.textProg target s (P' ∗ R) post) :
    SepWP Harness.Text.textProg target s (P ∗ R) post :=
  SepWP.weaken_pre (sepConj_mono_left h) k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem kg_main (hmc : MemcpyOk)
    (hsc : subroutine_ok Harness.Text.textProg 0x216568#64 SeedCtx16.seedCtxSpec)
    (hx : ∀ z, subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z)) :
    subroutine_ok Harness.Text.textProg 0x229e64#64 kgSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨skp, sko, pko, skSeed, skPrf, pkSeed, d, hp⟩ R s0 hpc hrun hpre hal
  simp only [kgSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hss, hsp, hps, hhp⟩, hm⟩ := hpre
  refine ⟨_, hm, ?_⟩
  have hX : 368 ≤ xFrame hp := by simp only [xFrame, wotsFrame, skbFrame]; omega
  have hXb : xFrame hp < 2 ^ 40 := by simp only [xFrame, wotsFrame, skbFrame]; omega
  rw [rox_eq, stackFrameAt_split s0.sp 192 _ (by omega), stackFrameAt_eq_memRegion s0.sp 192,
    show s0.sp - BitVec.ofNat 64 192 = s0.sp - 192#64 from rfl]
  wp_reframe [memRegion (s0.sp - 64#64) 8, memRegion (s0.sp - 48#64) 8, memRegion (s0.sp - 40#64) 8,
    memRegion (s0.sp - 32#64) 8, memRegion (s0.sp - 24#64) 8, memRegion (s0.sp - 16#64) 8,
    memRegion (s0.sp - 8#64) 8]
  simp only [sepConj_assoc]
  refine kpro_m s0 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y19 y20 y21 y22 y23 y24 hk1
  have e := stackFrameAt_split (s0.sp - 192#64) 368 (xFrame hp - 368) (by omega)
  rw [Nat.add_sub_cancel' hX,
    show s0.sp - 192#64 - BitVec.ofNat 64 368 = s0.sp - 560#64 from by bv_omega] at e
  rw [e]
  wp_reframe [memRegion (s0.sp - 192#64) 112, (0x1244662#64 ↦ₛ pkSeed), KTab,
    stackFrameAt (s0.sp - 192#64) 368]
  simp only [sepConj_assoc]
  refine call_seed hsc s1 (s0.sp - 192#64) 0x1244662#64 (s0.sp - 192#64) pkSeed hps _ 0x229ea0#64 _ _
    hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have kc2 : KeepRegs KC s1 s2 := keep_cs hcs2
  rw [seedBytes_split]
  refine kmid s2 _ _ _ hpc2 hrun2 hal2 ?_
  intro s3 hpc3 hrun3 hal3 hsp3 hlr3 m0 m1 m2 m3 m4 m5 m6 kc3
  have kc := kc2.trans kc3
  wp_reframe [stackFrameAt (s0.sp - 192#64) 368, stackFrameAt (s0.sp - 560#64) (xFrame hp - 368)]
  rw [← sepConj_assoc, ← e]
  wp_reframe [memRegion (s0.sp - 80#64) 16, (s0.sp - 128#64) ↦ₛ enc32 (seedSt pkSeed),
    skp ↦ₛ skSeed, KTab, RestX, stackFrameAt (s0.sp - 192#64) (xFrame hp)]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc KTab RestX, ← rox_eq]
  refine call_x hp (hx hp) s3 (s0.sp - 80#64) skp (s0.sp - 192#64) (s0.sp - 128#64) (s0.sp - 192#64)
    skSeed pkSeed (d - 1#32) 0#64 0#32 hss hhp (by bv_omega) (by rw [hsp3, hsp2, hsp1]) _
    0x229ec0#64 _ _ hpc3 hrun3 hal3 hlr3 (by rw [m0, hsp2, hsp1]; bv_omega)
    (by rw [m1, kc2.1 21#5 (by decide), y21, hx2]) m2
    (by rw [m3, kc2.1 22#5 (by decide), y22, hx1]) (by rw [m4, hsp2, hsp1]) m5
    (by rw [m6, kc2.1 23#5 (by decide), y23, hx0]) ?_
  intro s4 hpc4 hrun4 hal4 hsp4 hcs4
  rw [rox_eq]
  have kc4 := kc.trans (keep_cs hcs4)
  have q4 : s4.sp = s0.sp - 192#64 := by rw [hsp4, hsp3, hsp2, hsp1]
  have r20 : ∀ s : State, KeepRegs KC s1 s → s.readReg64 (.gpr 20#5) = sko :=
    fun s k => (k.1 20#5 (by decide)).trans (y20.trans hx3)
  have r19 : ∀ s : State, KeepRegs KC s1 s → s.readReg64 (.gpr 19#5) = pko :=
    fun s k => (k.1 19#5 (by decide)).trans (y19.trans hx4)
  have r21 : ∀ s : State, KeepRegs KC s1 s → s.readReg64 (.gpr 21#5) = skp :=
    fun s k => (k.1 21#5 (by decide)).trans (y21.trans hx2)
  have r24 : ∀ s : State, KeepRegs KC s1 s → s.readReg64 (.gpr 24#5) = 0x1244652#64 :=
    fun s k => (k.1 24#5 (by decide)).trans y24
  -- SK.seed
  wp_reframe [memRegion sko 16, skp ↦ₛ skSeed]
  simp only [sepConj_assoc]
  refine cp1 hmc s4 skSeed hss sko skp _ _ _ hpc4 hrun4 hal4 (r20 s4 kc4) (r21 s4 kc4) ?_
  intro s5 hpc5 hrun5 hal5 hsp5 kc5
  replace kc5 := kc4.trans kc5
  -- SK.prf
  wp_reframe [memRegion (sko + 16#64) 16, 0x1244652#64 ↦ₛ skPrf]
  simp only [sepConj_assoc]
  refine cp2 hmc s5 skPrf hsp (sko + 16#64) 0x1244652#64 _ _ _ hpc5 hrun5 hal5
    (by rw [r20 s5 kc5]) (r24 s5 kc5) ?_
  intro s6 hpc6 hrun6 hal6 hsp6 kc6
  replace kc6 := kc5.trans kc6
  -- SK: PK.seed
  wp_reframe [memRegion (sko + 32#64) 16, 0x1244662#64 ↦ₛ pkSeed]
  simp only [sepConj_assoc]
  refine cp3 hmc s6 pkSeed hps (sko + 32#64) 0x1244662#64 _ _ _ hpc6 hrun6 hal6
    (by rw [r20 s6 kc6]) (by rw [r24 s6 kc6]; rfl) ?_
  intro s7 hpc7 hrun7 hal7 hsp7 kc7
  replace kc7 := kc6.trans kc7
  -- SK: PK.root
  wp_reframe [memRegion (sko + 48#64) 16, (s0.sp - 80#64) ↦ₛ xmssS pkSeed skSeed (d - 1#32) 0#64 hp 0#32]
  simp only [sepConj_assoc]
  refine cp4 hmc s7 _ (xmssS_length _ _ _ _ _ _) (sko + 48#64) (s0.sp - 80#64) _ _ _ hpc7 hrun7 hal7
    (by rw [r20 s7 kc7]) (by rw [hsp7, hsp6, hsp5, q4]; bv_omega) ?_
  intro s8 hpc8 hrun8 hal8 hsp8 kc8
  replace kc8 := kc7.trans kc8
  -- PK.seed
  wp_reframe [memRegion pko 16, 0x1244662#64 ↦ₛ pkSeed]
  simp only [sepConj_assoc]
  refine cp5 hmc s8 pkSeed hps pko 0x1244662#64 _ _ _ hpc8 hrun8 hal8
    (r19 s8 kc8) (by rw [r24 s8 kc8]; rfl) ?_
  intro s9 hpc9 hrun9 hal9 hsp9 kc9
  replace kc9 := kc8.trans kc9
  -- PK.root
  wp_reframe [memRegion (pko + 16#64) 16, (s0.sp - 80#64) ↦ₛ xmssS pkSeed skSeed (d - 1#32) 0#64 hp 0#32]
  simp only [sepConj_assoc]
  refine cp6 hmc s9 _ (xmssS_length _ _ _ _ _ _) (pko + 16#64) (s0.sp - 80#64) _ _ _ hpc9 hrun9 hal9
    (by rw [r19 s9 kc9]) (by rw [hsp9, hsp8, hsp7, hsp6, hsp5, q4]; bv_omega) ?_
  intro s10 hpc10 hrun10 hal10 hsp10 kc10
  replace kc10 := kc9.trans kc10
  have q10 : s10.sp = s0.sp - 192#64 := by rw [hsp10, hsp9, hsp8, hsp7, hsp6, hsp5, q4]
  -- the frame's bytes back to regions
  wp_reframe [(s0.sp - 80#64) ↦ₛ xmssS pkSeed skSeed (d - 1#32) 0#64 hp 0#32]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (xmssS_length _ _ _ _ _ _)) ?_
  wp_reframe [(s0.sp - 128#64) ↦ₛ enc32 (seedSt pkSeed)]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length
    (by rw [enc32_length, seedSt_length])) ?_
  wp_reframe [(s0.sp - 96#64) ↦ₛ pkSeed]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hps) ?_
  wp_reframe [(s0.sp - 192#64) ↦ₛ List.replicate 64 0#8]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (List.length_replicate ..)) ?_
  wp_reframe [Saved7 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
      (s0.readReg64 (.gpr 30#5))]
  refine kepi' s10 s0.sp _ _ _ _ _ _ _ (by rw [q10]; bv_omega) _ _ hpc10 hrun10 hal10 ?_
  intro sf hpcf hrunf hspf f19 f20 f21 f22 f23 f24 hkf
  have k : KeepRegs KP s0 sf := (hk1.trans (KeepRegs.mono (by decide) kc10)).trans hkf
  refine ⟨fun hmf => ?_, hspf, f19, f20, f21, f22, f23, f24, k.1 25#5 (by decide),
    k.1 26#5 (by decide), k.1 27#5 (by decide), k.1 28#5 (by decide), k.2.1, k.2.2⟩
  simp only [kgSpec]
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  refine Entails.trans (sepConj_mono_left (saved7_mem _ _ _ _ _ _ _ _)) ?_
  rw [cat4 sko _ _ _ _ hss hsp hps, cat2 pko _ _ hps, rox_eq,
    stackFrameAt_split s0.sp 192 _ (by omega), stackFrameAt_eq_memRegion s0.sp 192,
    show s0.sp - BitVec.ofNat 64 192 = s0.sp - 192#64 from rfl]
  sep_entail

end Harness.Sha2.Kg16
