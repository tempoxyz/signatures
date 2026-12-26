/-
`wots_ok`: `wots_pk_gen` (0x219e98) writes `wotsS`: `sk_blocks` into the 67 blocks on its stack,
`chain_blocks_portable` over the first 35 from 0 to 15, then `thash_values` under the
`WOTS_PK` address it builds at `sp + 0x10c0`.
-/
import Harness.Sha2.Wots16Frame
import Harness.Sha2.Kg16Ref
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Wots16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Adrs

arm64_proof_prelude

set_option linter.unusedSimpArgs false

/-- `Ad`, kept folded through the reframing. -/
def AdW (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) : SepProp :=
  Ad a layer tree typ kp w2 w3

/-- The address tables, kept folded through the reframing. -/
def TabD : SepProp := Harness.Adrs.Tables

/-- thash_values' table, kept folded through the reframing. -/
def Tab2D : SepProp := ThashVals16.Tab2

theorem atom_weaken {target : BitVec 64} {s : State} {P P' R : SepProp}
    {post : State → SepProp → Prop} (h : P ⊢ P')
    (k : SepWP Harness.Text.textProg target s (P' ∗ R) post) :
    SepWP Harness.Text.textProg target s (P ∗ R) post :=
  SepWP.weaken_pre (sepConj_mono_left h) k

theorem chainOut_skRes_length (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sk : List (BitVec 8)) :
    (chainOut st (skRes st layer tree typ kp sk) zerosL fifteensL 35).length = 2240 := by
  have hblk : ∀ i, i < 35 → citer st (Spec.SHA256.blockAt (skRes st layer tree typ kp sk) i)
      ((zerosL.getD i 0#32).toNat) ((fifteensL.getD i 0#32).toNat) =
      chBlk st layer tree typ kp sk i := by
    intro i hi
    rw [skRes, blockAt_flatMap (fun i => shortBlk (adc layer tree typ kp (BitVec.ofNat 32 i) 0#32)
      (prfV st layer tree kp sk i)) (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ (prfV_length _ _ _ _ _ _))
      35 i hi, zerosL, fifteensL, getD_rep _ _ (by omega), getD_rep _ _ (by omega),
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (15#32 : BitVec 32).toNat = 15 from rfl]
    exact citer_skRes st layer tree typ kp sk i
  have hc : chainOut st (skRes st layer tree typ kp sk) zerosL fifteensL 35 =
      (List.range 35).flatMap (chBlk st layer tree typ kp sk) := by
    unfold chainOut
    exact flatMap_range_congr 35 hblk
  rw [hc]
  exact flatMap_length64 _ (fun _ => shortBlk_length _ _ (adrs_compress_length _)
    (chV_length _ _ _ _ _ _ _)) 35

theorem call_skbW (h : subroutine_ok Harness.Text.textProg 0x217f2c#64 skbSpec)
    (s : State) (out skp seed a fsp : BitVec 64) (sk : List (BitVec 8)) (st : List (BitVec 32))
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (hsk : sk.length = 16) (hst : st.length = 8) (hfsp : s.sp = fsp)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217f2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : s.readReg64 (.gpr 2#5) = seed)
    (hx3 : s.readReg64 (.gpr 3#5) = a)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ (skRes st layer tree typ kp sk ++ List.replicate 2048 0#8)) ∗ (skp ↦ₛ sk) ∗
          ((seed + 64#64) ↦ₛ enc32 st) ∗ AdW a layer tree typ kp w2 w3 ∗ KTab ∗
          TabD ∗ Zeros ∗ Ones ∗ stackFrameAt fsp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 4288 ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗
        AdW a layer tree typ kp w2 w3 ∗ KTab ∗ TabD ∗ Zeros ∗ Ones ∗
        stackFrameAt fsp skbFrame ∗ F) post := by
  subst hfsp
  exact call_skb h s out skp seed a sk st layer tree typ kp w2 w3 hsk hst F ret target post hpc hrun
    hal hlr hx0 hx1 hx2 hx3 hnext

theorem call_chainW (h : subroutine_ok Harness.Text.textProg 0x2185f0#64 Chain16.chainSpec)
    (s : State) (stp bp fsp : BitVec 64) (st : List (BitVec 32)) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240) (hfsp : s.sp = fsp)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp) (hx2 : s.readReg64 (.gpr 2#5) = 35#64)
    (hx3 : s.readReg64 (.gpr 3#5) = 0x2002f0#64) (hx4 : s.readReg64 (.gpr 4#5) = 67#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 0x2003fc#64) (hx6 : s.readReg64 (.gpr 6#5) = 67#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs zerosL fifteensL 35) ∗ Zeros ∗ Fifteens ∗ KTab ∗
          stackFrameAt fsp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ Zeros ∗ Fifteens ∗ KTab ∗ stackFrameAt fsp skbFrame ∗ F)
      post := by
  subst hfsp
  exact call_chain h s stp bp st bs hst hbs F ret target post hpc hrun hal hlr hx0 hx1 hx2 hx3 hx4
    hx5 hx6 hnext

theorem call_tvW (h : subroutine_ok Harness.Text.textProg 0x2190c0#64 ThashVals16.thashValsSpec)
    (s : State) (out seed a bp fsp : BitVec 64) (st : List (BitVec 32)) (layer : BitVec 32)
    (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240) (hfsp : s.sp = fsp)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2190c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = seed) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = bp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ (sha256From st 64 (valsMsg (adc layer tree typ kp w2 w3) bs)).take 16) ∗
          ((seed + 64#64) ↦ₛ enc32 st) ∗ AdW a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
          KTab ∗ TabD ∗ Tab2D ∗ stackFrameAt fsp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ AdW a layer tree typ kp w2 w3 ∗
        (bp ↦ₛ bs) ∗ KTab ∗ TabD ∗ Tab2D ∗ stackFrameAt fsp skbFrame ∗ F)
      post := by
  subst hfsp
  exact call_tv h s out seed a bp st layer tree typ kp w2 w3 bs hst hbs F ret target post hpc hrun
    hal hlr hx0 hx1 hx2 hx3 hnext

/-- `wmid2` over regions, with the cells' addresses named. -/
theorem wmid2W (s : State) (a c0 c1 c2 c3 c4 c5 : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219ee8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (ha : s.readReg64 (.gpr 19#5) = a)
    (h0 : s.sp + 4288#64 = c0) (h1 : s.sp + 4296#64 = c1) (h2 : s.sp + 4300#64 = c2)
    (h3 : s.sp + 4304#64 = c3) (h4 : s.sp + 4308#64 = c4) (h5 : s.sp + 4312#64 = c5)
    (hnext : ∀ s1 : State, s1.pc = 0x2190c0#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x219f28#64 →
      s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 21#5) →
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 20#5) →
      s1.readReg64 (.gpr 2#5) = c0 → s1.readReg64 (.gpr 3#5) = s.sp →
      KeepRegs KC s s1 →
      SepWP Harness.Text.textProg target s1
        (AdW a layer tree typ kp w2 w3 ∗ AdW c0 layer tree 1#32 kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (AdW a layer tree typ kp w2 w3 ∗ memRegion c0 8 ∗ memRegion c1 4 ∗ memRegion c2 4 ∗
        memRegion c3 4 ∗ memRegion c4 4 ∗ memRegion c5 4 ∗ F) post := by
  subst ha h0 h1 h2 h3 h4 h5
  rw [memRegion_eight, memRegion_four, memRegion_four, memRegion_four, memRegion_four, memRegion_four]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => ?_
  refine wmid2 s layer tree typ kp w2 w3 _ _ _ _ _ _ F target post hpc hrun hal ?_
  intro s1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine sepWP_of_pre_eq ?_ (hnext s1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
  simp only [AdW, Ad, sepConj_assoc]
  rw [show s.sp + 4288#64 + 8#64 = s.sp + 4296#64 from by bv_omega,
    show s.sp + 4288#64 + 12#64 = s.sp + 4300#64 from by bv_omega,
    show s.sp + 4288#64 + 16#64 = s.sp + 4304#64 from by bv_omega,
    show s.sp + 4288#64 + 20#64 = s.sp + 4308#64 from by bv_omega,
    show s.sp + 4288#64 + 24#64 = s.sp + 4312#64 from by bv_omega]

theorem wepi' (s : State) (sp0 x29 x30 x21 x20 x19 : BitVec 64) (hsp : s.sp + 4368#64 = sp0)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219f28#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = sp0 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 Reg.fp = x29 → KeepRegsV KW s s' →
      post s' (Saved5 sp0 x29 x30 x21 x20 x19 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved5 sp0 x29 x30 x21 x20 x19 ∗ F) post := by
  subst hsp
  exact wepi s x29 x30 x21 x20 x19 F post hpc hrun hal hnext

theorem saved5_mem (sp x29 x30 x21 x20 x19 : BitVec 64) :
    Saved5 sp x29 x30 x21 x20 x19 ⊢
      memRegion (sp - 48#64) 8 ∗ memRegion (sp - 32#64) 8 ∗ memRegion (sp - 24#64) 8 ∗
      memRegion (sp - 16#64) 8 ∗ memRegion (sp - 8#64) 8 := by
  simp only [Saved5]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (pointsTo64_entails_memRegion _ _))))

theorem adw_mem (c : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    AdW c layer tree typ kp w2 w3 ⊢
      memRegion c 8 ∗ memRegion (c + 8#64) 4 ∗ memRegion (c + 12#64) 4 ∗ memRegion (c + 16#64) 4 ∗
      memRegion (c + 20#64) 4 ∗ memRegion (c + 24#64) 4 := by
  simp only [AdW, Ad]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _)
      (sepConj_mono (pointsTo32_entails_memRegion _ _) (pointsTo32_entails_memRegion _ _)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem wots_main (hskb : subroutine_ok Harness.Text.textProg 0x217f2c#64 skbSpec)
    (hch : subroutine_ok Harness.Text.textProg 0x2185f0#64 Chain16.chainSpec)
    (hv : subroutine_ok Harness.Text.textProg 0x2190c0#64 ThashVals16.thashValsSpec) :
    subroutine_ok Harness.Text.textProg 0x219e98#64 wotsSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seed, a, sk, pk, layer, tree, typ, kp, w2, w3⟩ R s0 hpc hrun hpre hal
  simp only [wotsSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hsk⟩, hm⟩ := hpre
  refine ⟨_, hm, ?_⟩
  simp only [RoW]
  rw [show Ad a layer tree typ kp w2 w3 = AdW a layer tree typ kp w2 w3 from rfl,
    show Harness.Adrs.Tables = TabD from rfl, show ThashVals16.Tab2 = Tab2D from rfl,
    show wotsFrame = 4368 + skbFrame from rfl, stackFrameAt_split s0.sp 4368 skbFrame,
    stackFrameAt_eq_memRegion s0.sp 4368,
    show s0.sp - BitVec.ofNat 64 4368 = s0.sp - 4368#64 from rfl]
  wp_reframe [memRegion (s0.sp - 48#64) 8, memRegion (s0.sp - 32#64) 8, memRegion (s0.sp - 24#64) 8,
    memRegion (s0.sp - 16#64) 8, memRegion (s0.sp - 8#64) 8, memRegion (s0.sp - 4144#64) 8]
  simp only [sepConj_assoc]
  refine wpro_m s0 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y19 y20 y21 hk1
  wp_reframe [memRegion (s0.sp - 4368#64) 4288, skp ↦ₛ sk, (seed + 64#64) ↦ₛ enc32 (seedSt pk),
    AdW a layer tree typ kp w2 w3, KTab, TabD, Zeros, Ones,
    stackFrameAt (s0.sp - 4368#64) skbFrame]
  simp only [sepConj_assoc]
  refine call_skbW hskb s1 (s0.sp - 4368#64) skp seed a (s0.sp - 4368#64) sk (seedSt pk) layer tree
    typ kp w2 w3 hsk (seedSt_length pk) hsp1 _ _ _ _ hpc1 hrun1 hal1 hlr1 y0 (y1.trans hx1)
    (y2.trans hx2) (y3.trans hx3) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have kc2 : KeepRegs KC s1 s2 := keep_cs hcs2
  rw [pointsToBytes_append, skRes_length,
    show s0.sp - 4368#64 + BitVec.ofNat 64 2240 = s0.sp - 2128#64 from by bv_omega]
  refine wmid1 s2 _ _ _ hpc2 hrun2 hal2 ?_
  intro s3 hpc3 hrun3 hal3 hsp3 hlr3 m0 m1 m2 m3 m4 m5 m6 kc3
  have kc3' := kc2.trans kc3
  wp_reframe [(seed + 64#64) ↦ₛ enc32 (seedSt pk),
    (s0.sp - 4368#64) ↦ₛ skRes (seedSt pk) layer tree typ kp sk, Zeros, Fifteens, KTab,
    stackFrameAt (s0.sp - 4368#64) skbFrame]
  simp only [sepConj_assoc]
  refine call_chainW hch s3 (seed + 64#64) (s0.sp - 4368#64) (s0.sp - 4368#64) (seedSt pk)
    (skRes (seedSt pk) layer tree typ kp sk) (seedSt_length pk) (skRes_length _ _ _ _ _ _)
    (by rw [hsp3, hsp2, hsp1]) _ _ _ _ hpc3 hrun3 hal3 hlr3
    (by rw [m0, kc2.1 20#5 (by decide), y20, hx2]) (by rw [m1, hsp2, hsp1]) m2 m3 m4 m5 m6 ?_
  intro s4 hpc4 hrun4 hal4 hsp4 hcs4
  have kc4 := kc3'.trans (keep_cs hcs4)
  have q4 : s4.sp = s0.sp - 4368#64 := by rw [hsp4, hsp3, hsp2, hsp1]
  wp_reframe [AdW a layer tree typ kp w2 w3, memRegion (s0.sp - 80#64) 8, memRegion (s0.sp - 72#64) 4,
    memRegion (s0.sp - 68#64) 4, memRegion (s0.sp - 64#64) 4, memRegion (s0.sp - 60#64) 4,
    memRegion (s0.sp - 56#64) 4]
  simp only [sepConj_assoc]
  refine wmid2W s4 a (s0.sp - 80#64) (s0.sp - 72#64) (s0.sp - 68#64) (s0.sp - 64#64) (s0.sp - 60#64)
    (s0.sp - 56#64) layer tree typ kp w2 w3 _ _ _ hpc4 hrun4 hal4
    ((kc4.1 19#5 (by decide)).trans (y19.trans hx3))
    (by rw [q4]; bv_omega) (by rw [q4]; bv_omega) (by rw [q4]; bv_omega) (by rw [q4]; bv_omega)
    (by rw [q4]; bv_omega) (by rw [q4]; bv_omega) ?_
  intro s5 hpc5 hrun5 hal5 hsp5 hlr5 n0 n1 n2 n3 kc5
  have kc5' := kc4.trans kc5
  wp_reframe [memRegion out 16, (seed + 64#64) ↦ₛ enc32 (seedSt pk),
    AdW (s0.sp - 80#64) layer tree 1#32 kp 0#32 0#32,
    (s0.sp - 4368#64) ↦ₛ chainOut (seedSt pk) (skRes (seedSt pk) layer tree typ kp sk) zerosL fifteensL 35,
    KTab, TabD, Tab2D, stackFrameAt (s0.sp - 4368#64) skbFrame]
  simp only [sepConj_assoc]
  refine call_tvW hv s5 out seed (s0.sp - 80#64) (s0.sp - 4368#64) (s0.sp - 4368#64) (seedSt pk)
    layer tree 1#32 kp 0#32 0#32 _ (seedSt_length pk) (chainOut_skRes_length _ _ _ _ _ _)
    (by rw [hsp5, q4]) _ _ _ _ hpc5 hrun5 hal5 hlr5
    (by rw [n0, kc4.1 21#5 (by decide), y21, hx0]) (by rw [n1, kc4.1 20#5 (by decide), y20, hx2])
    n2 (by rw [n3, q4]) ?_
  intro s6 hpc6 hrun6 hal6 hsp6 hcs6
  have kc6 := kc5'.trans (keep_cs hcs6)
  have q6 : s6.sp = s0.sp - 4368#64 := by rw [hsp6, hsp5, q4]
  -- the frame's bytes back to regions
  wp_reframe [(s0.sp - 4368#64) ↦ₛ chainOut (seedSt pk) (skRes (seedSt pk) layer tree typ kp sk)
    zerosL fifteensL 35]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (chainOut_skRes_length _ _ _ _ _ _)) ?_
  wp_reframe [(s0.sp - 2128#64) ↦ₛ List.replicate 2048 0#8]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (List.length_replicate ..)) ?_
  wp_reframe [AdW (s0.sp - 80#64) layer tree 1#32 kp 0#32 0#32]
  refine atom_weaken (adw_mem _ _ _ _ _ _ _) ?_
  wp_reframe [Saved5 s0.sp (s0.readReg64 (Reg.gpr 29#5)) (s0.readReg64 (Reg.gpr 30#5))
    (s0.readReg64 (Reg.gpr 21#5)) (s0.readReg64 (Reg.gpr 20#5)) (s0.readReg64 (Reg.gpr 19#5))]
  refine wepi' s6 s0.sp _ _ _ _ _ (by rw [q6]; bv_omega) _ _ hpc6 hrun6 hal6 ?_
  intro sf hpcf hrunf hspf f19 f20 f21 f29 hkf
  have k : KeepRegsV KW s0 sf := (hk1.trans (KeepRegs.mono (by decide) kc6)).toV.trans hkf
  refine ⟨fun hmf => ?_, hspf, f19, f20, f21, k.1 22#5 (by decide), k.1 23#5 (by decide),
    k.1 24#5 (by decide), k.1 25#5 (by decide), k.1 26#5 (by decide), k.1 27#5 (by decide),
    k.1 28#5 (by decide), f29, k.2.2⟩
  simp only [wotsSpec]
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  refine Entails.trans (sepConj_mono_left (saved5_mem _ _ _ _ _ _)) ?_
  simp only [AdW, TabD, Tab2D, RoW, wotsS]
  rw [show wotsFrame = 4368 + skbFrame from rfl, stackFrameAt_split s0.sp 4368 skbFrame,
    stackFrameAt_eq_memRegion s0.sp 4368,
    show s0.sp - BitVec.ofNat 64 4368 = s0.sp - 4368#64 from rfl]
  sep_entail

end Harness.Sha2.Wots16
