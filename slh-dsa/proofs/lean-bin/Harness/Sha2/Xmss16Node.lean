/-
`xmss_ok`: `xmss_node_with::<Sha2, 16>` (0x218c14) at height `z` writes `xmssS … z i` to
`out`, by induction on `z` (the recursive case calls the contract one level down).
-/
import Harness.Sha2.Xmss16Leaf
import Harness.Sha2.Xmss16Rec
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Xmss16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option linter.unusedSimpArgs false

theorem ad_mem28 (a : BitVec 64) :
    memRegion a 28 = ∃∗ o5 : BitVec 32, ∃∗ o4 : BitVec 32, ∃∗ o3 : BitVec 32, ∃∗ o2 : BitVec 32,
      ∃∗ o1 : BitVec 32, ∃∗ o0 : BitVec 64, Ad a o1 o0 o2 o3 o4 o5 := by
  rw [show memRegion a 28 = memRegion a (8 + (4 + (4 + (4 + (4 + 4))))) from rfl,
    memRegion_split a 8 (4 + (4 + (4 + (4 + 4)))) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8) 4 (4 + (4 + (4 + 4))) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4) 4 (4 + (4 + 4)) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 4 (4 + 4)
      (by decide),
    memRegion_split (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 +
      BitVec.ofNat 64 4) 4 4 (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right,
    Ad, BitVec.add_assoc, BitVec.reduceAdd]

theorem ad_mem (a tree : BitVec 64) (layer typ kp w2 w3 : BitVec 32) :
    Ad a layer tree typ kp w2 w3 ⊢ memRegion a 28 := by
  rw [ad_mem28]
  exact Entails.trans (Entails.trans (Entails.trans (Entails.trans (Entails.trans
    (Entails.sepExists_intro (P := fun o0 => Ad a layer o0 typ kp w2 w3) tree)
    (Entails.sepExists_intro (P := fun o1 => ∃∗ o0, Ad a o1 o0 typ kp w2 w3) layer))
    (Entails.sepExists_intro (P := fun o2 => ∃∗ o1, ∃∗ o0, Ad a o1 o0 o2 kp w2 w3) typ))
    (Entails.sepExists_intro (P := fun o3 => ∃∗ o2, ∃∗ o1, ∃∗ o0, Ad a o1 o0 o2 o3 w2 w3) kp))
    (Entails.sepExists_intro (P := fun o4 => ∃∗ o3, ∃∗ o2, ∃∗ o1, ∃∗ o0, Ad a o1 o0 o2 o3 o4 w3)
      w2))
    (Entails.sepExists_intro
      (P := fun o5 => ∃∗ o4, ∃∗ o3, ∃∗ o2, ∃∗ o1, ∃∗ o0, Ad a o1 o0 o2 o3 o4 o5) w3)

theorem sepWP_ad28 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32),
      SepWP Harness.Text.textProg target s (Ad a o1 o0 o2 o3 o4 o5 ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 28 ∗ R) post := by
  rw [ad_mem28]
  simp only [sepExists_sepConj_left]
  exact SepWP.exists_elim fun o5 => SepWP.exists_elim fun o4 => SepWP.exists_elim fun o3 =>
    SepWP.exists_elim fun o2 => SepWP.exists_elim fun o1 => SepWP.exists_elim fun o0 =>
      h o0 o1 o2 o3 o4 o5

theorem atom_weaken {target : BitVec 64} {s : State} {P P' R : SepProp}
    {post : State → SepProp → Prop} (h : P ⊢ P')
    (k : SepWP Harness.Text.textProg target s (P' ∗ R) post) :
    SepWP Harness.Text.textProg target s (P ∗ R) post :=
  SepWP.weaken_pre (sepConj_mono_left h) k

theorem saved_words (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) :
    ((sp - 64#64) ↦₆₄* [x30, x25, x24, x23, x22, x21, x20, x19]) =
      Saved8 sp x19 x20 x21 x22 x23 x24 x25 x30 := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd, Saved8]
  rw [show sp - 64#64 + 8#64 = sp - 56#64 from by bv_omega, show sp - 64#64 + 16#64 = sp - 48#64 from by bv_omega, show sp - 64#64 + 24#64 = sp - 40#64 from by bv_omega, show sp - 64#64 + 32#64 = sp - 32#64 from by bv_omega, show sp - 64#64 + 40#64 = sp - 24#64 from by bv_omega, show sp - 64#64 + 48#64 = sp - 16#64 from by bv_omega, show sp - 64#64 + 56#64 = sp - 8#64 from by bv_omega]

theorem saved_frame (sp x19 x20 x21 x22 x23 x24 x25 x30 : BitVec 64) :
    Saved8 sp x19 x20 x21 x22 x23 x24 x25 x30 ⊢ stackFrameAt sp 64 := by
  rw [show stackFrameAt sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 sp 8]
  refine Entails.trans ?_ (Entails.sepExists_intro
    (P := fun ws => ⌜ws.length = 8⌝ ∗ ((sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws))
    [x30, x25, x24, x23, x22, x21, x20, x19])
  refine Entails.pure_right rfl (Entails.of_eq ?_)
  rw [show sp - BitVec.ofNat 64 (8 * 8) = sp - 64#64 from rfl, saved_words]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem node_ok (hw : subroutine_ok Harness.Text.textProg 0x219e98#64 wotsSpec)
    (hp : subroutine_ok Harness.Text.textProg 0x219664#64 ThashPair16.thashPairSpec) (z : Nat)
    (ih : ∀ z', z = z' + 1 → subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z')) :
    subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seed, sk, pk, layer, tree, i⟩ R s0 hpc hrun hpre hal
  simp only [xmssSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsk, hz⟩, hm⟩ := hpre
  rw [show xFrame z = 64 + (64 + (xFrame z - 128)) by simp only [xFrame, wotsFrame, skbFrame]; omega,
    stackFrameAt_split s0.sp 64 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega),
    stackFrameAt_split _ 64 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega),
    show stackFrameAt s0.sp 64 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 8,
    stackFrameAt_eq_memRegion _ 64] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 8⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 8)) ↦₆₄* ws) ∗ memRegion out 16 ∗
      ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗
      memRegion (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 64) 64 ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 64) (xFrame z - 128) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  have e128 : s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 64 = s0.sp - 128#64 := by bv_omega
  rw [show s0.sp - BitVec.ofNat 64 (8 * 8) = s0.sp - 64#64 from rfl, e128] at hm
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  rw [show s0.sp - 64#64 + 8#64 = s0.sp - 56#64 from by bv_omega, show s0.sp - 64#64 + 16#64 = s0.sp - 48#64 from by bv_omega, show s0.sp - 64#64 + 24#64 = s0.sp - 40#64 from by bv_omega, show s0.sp - 64#64 + 32#64 = s0.sp - 32#64 from by bv_omega, show s0.sp - 64#64 + 40#64 = s0.sp - 24#64 from by bv_omega, show s0.sp - 64#64 + 48#64 = s0.sp - 16#64 from by bv_omega, show s0.sp - 64#64 + 56#64 = s0.sp - 8#64 from by bv_omega] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 64#64) ↦₆₄ w0) ∗ ((s0.sp - 56#64) ↦₆₄ w1) ∗ ((s0.sp - 48#64) ↦₆₄ w2) ∗ ((s0.sp - 40#64) ↦₆₄ w3) ∗ ((s0.sp - 32#64) ↦₆₄ w4) ∗ ((s0.sp - 24#64) ↦₆₄ w5) ∗ ((s0.sp - 16#64) ↦₆₄ w6) ∗ ((s0.sp - 8#64) ↦₆₄ w7) ∗
    (memRegion (s0.sp - 128#64) 64 ∗ memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
      (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt (s0.sp - 128#64) (xFrame z - 128))) ∗ R))) hm, ?_⟩
  clear hm
  simp only [sepConj_assoc]
  refine xpro s0 w0 w1 w2 w3 w4 w5 w6 w7 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  have y0 : s1.readReg64 (.gpr 0#5) = out := (hk1.1 0#5 (by decide)).trans hx0
  have y1 : s1.readReg64 (.gpr 1#5) = skp := (hk1.1 1#5 (by decide)).trans hx1
  have y2 : (s1.readReg64 (.gpr 2#5)).truncate 32 = i := by rw [hk1.1 2#5 (by decide)]; exact hx2
  have y3 : (s1.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z := by
    rw [hk1.1 3#5 (by decide)]; exact hx3
  have y4 : s1.readReg64 (.gpr 4#5) = seed := (hk1.1 4#5 (by decide)).trans hx4
  have y5 : s1.readReg64 (.gpr 5#5) = tree := (hk1.1 5#5 (by decide)).trans hx5
  have y6 : (s1.readReg64 (.gpr 6#5)).truncate 32 = layer := by rw [hk1.1 6#5 (by decide)]; exact hx6
  rw [← hsp1]
  have kx1 : KeepRegs KX s0 s1 := KeepRegs.mono (by decide) hk1
  cases z with
  | zero =>
    have hpc1' : s1.pc = 0x218ccc#64 := by rw [hpc1, hx3]; simp
    wp_reframe [memRegion (s1.sp + 32#64) 28, memRegion out 16, memRegion s1.sp 32,
      memRegion (s1.sp + 60#64) 4]
    simp only [sepConj_assoc]
    refine sepWP_ad28 fun o0 o1 o2 o3 o4 o5 => ?_
    refine SepWP.weaken_pre ?_ (leaf hw s1 sk pk hsk o0 o1 o2 o3 o4 o5
      (Saved8 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5)) ∗ memRegion s1.sp 32 ∗
        memRegion (s1.sp + 60#64) 4) _ _ hpc1' hrun1 hal1 ?_)
    · rw [y0, y1, y4]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e : s2.sp + 128#64 = s0.sp := by rw [hsp2, hsp1]; bv_omega
    refine SepWP.weaken_pre ?_ (xepiL s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5))
      ((out ↦ₛ xmssS pk sk layer tree 0 i) ∗ memRegion (s1.sp + 32#64) 28 ∗
        ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗
        stackFrameAt s1.sp wotsFrame ∗ memRegion s1.sp 32 ∗ memRegion (s1.sp + 60#64) 4)
      _ hpc2 hrun2 hal2 ?_)
    · rw [e, y0, y1, y4, y5, y6, y2]
      refine Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ad_mem _ _ _ _ _ _ _))))
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 hk3
    have k := kx1.trans (hk2.trans hk3)
    refine ⟨fun hmf => ?_, by rw [hsp3, e], r19, r20, r21, r22, r23, r24, r25,
      k.1 26#5 (by decide), k.1 27#5 (by decide), k.1 28#5 (by decide), k.2.1, k.2.2⟩
    simp only [xmssSpec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e]
    refine Entails.trans (sepConj_mono_left (saved_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show xFrame 0 = 64 + (64 + wotsFrame) from by simp only [xFrame]; omega,
      stackFrameAt_split s0.sp 64 _ (by simp only [wotsFrame, skbFrame]; omega),
      stackFrameAt_split _ 64 _ (by simp only [wotsFrame, skbFrame]; omega),
      stackFrameAt_eq_memRegion _ 64,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 64 = s1.sp from by rw [hsp1]; bv_omega]
    simp only [RoX, RoW, TreeTyp, PairLen]
    sep_entail
  | succ z' =>
    have hne : BitVec.ofNat 32 (z' + 1) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hpc1' : s1.pc = 0x218c2c#64 := by rw [hpc1, hx3]; simp [hne]
    rw [show xFrame (z' + 1) - 128 = xFrame z' from by simp only [xFrame]; omega]
    wp_reframe [memRegion (s1.sp + 32#64) 28, memRegion out 16, memRegion s1.sp 16,
      memRegion (s1.sp + 16#64) 16, memRegion (s1.sp + 60#64) 4]
    simp only [sepConj_assoc]
    refine sepWP_ad28 fun o0 o1 o2 o3 o4 o5 => ?_
    refine SepWP.weaken_pre ?_ (xrec z' (by omega) (ih z' rfl) hp s1 sk pk hsk o0 o1 o2 o3 o4 o5
      (Saved8 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
        (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5)) ∗
        memRegion (s1.sp + 60#64) 4) _ _ hpc1' hrun1 hal1 y3 ?_)
    · rw [y0, y1, y4]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have e : s2.sp + 128#64 = s0.sp := by rw [hsp2, hsp1]; bv_omega
    rw [y0, y1, y2, y4, y5, y6]
    wp_reframe [s1.sp ↦ₛ xmssS pk sk layer tree z' (i <<< 1)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length (xmssS_length _ _ _ _ _ _)) ?_
    wp_reframe [(s1.sp + 16#64) ↦ₛ xmssS pk sk layer tree z' ((i <<< 1) ||| 1#32)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length (xmssS_length _ _ _ _ _ _)) ?_
    wp_reframe [Ad (s1.sp + 32#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (z' + 1)) i]
    refine atom_weaken (ad_mem _ _ _ _ _ _ _) ?_
    refine SepWP.weaken_pre ?_ (xepiR s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
      (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 30#5))
      ((out ↦ₛ xmssS pk sk layer tree (z' + 1) i) ∗ memRegion s1.sp 16 ∗
        memRegion (s1.sp + 16#64) 16 ∗ memRegion (s1.sp + 32#64) 28 ∗
        ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗
        stackFrameAt s1.sp (xFrame z') ∗ memRegion (s1.sp + 60#64) 4)
      _ hpc2 hrun2 hal2 ?_)
    · rw [e]; sep_entail
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 hk3
    have k := kx1.trans (hk2.trans hk3)
    refine ⟨fun hmf => ?_, by rw [hsp3, e], r19, r20, r21, r22, r23, r24, r25,
      k.1 26#5 (by decide), k.1 27#5 (by decide), k.1 28#5 (by decide), k.2.1, k.2.2⟩
    simp only [xmssSpec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e]
    refine Entails.trans (sepConj_mono_left (saved_frame _ _ _ _ _ _ _ _ _)) ?_
    rw [show xFrame (z' + 1) = 64 + (64 + xFrame z') from by simp only [xFrame]; omega,
      stackFrameAt_split s0.sp 64 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega),
      stackFrameAt_split _ 64 _ (by simp only [xFrame, wotsFrame, skbFrame]; omega),
      stackFrameAt_eq_memRegion _ 64,
      show s0.sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 64 = s1.sp from by rw [hsp1]; bv_omega]
    simp only [RoX, RoW, TreeTyp, PairLen]
    sep_entail

/-- `xmss_node_with::<Sha2, 16>` meets `xmssSpec z` at every height, given the `wots_pk_gen`
and `thash_pair` contracts. -/
theorem xmss_ok (hw : subroutine_ok Harness.Text.textProg 0x219e98#64 wotsSpec)
    (hp : subroutine_ok Harness.Text.textProg 0x219664#64 ThashPair16.thashPairSpec) :
    ∀ z, subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z) := by
  intro z
  induction z with
  | zero => exact node_ok hw hp 0 (fun _ h => absurd h (by omega))
  | succ n ih =>
    exact node_ok hw hp (n + 1) (fun z' h => by
      have : n = z' := Nat.succ.inj h
      subst this; exact ih)

end Harness.Sha2.Xmss16
