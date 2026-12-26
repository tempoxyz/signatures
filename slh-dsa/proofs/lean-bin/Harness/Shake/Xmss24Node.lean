/-
`xmss24_ok`: `xmss_node::<24>` at height `z` writes `xmssH … z i` to `out`, by induction on `z`.
-/
import Harness.Shake.Xmss24Frame
import Harness.Shake.Xmss16Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  Saved TreeTyp saved_frame)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem node_ok (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (ht24 : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hp : subroutine_ok Harness.Text.textProg 0x22f4a4#64 ThashPair24.thashPair24Spec) (z : Nat)
    (ih : ∀ z', z = z' + 1 → subroutine_ok Harness.Text.textProg 0x22eb08#64 (xmss24Spec z')) :
    subroutine_ok Harness.Text.textProg 0x22eb08#64 (xmss24Spec z) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seedp, sk, seed, layer, tree, i⟩ R s0 hpc hrun hpre hal
  simp only [xmss24Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hseed, hsk, hz⟩, hm⟩ := hpre
  rw [show frameN z = 96 + (736 + (832 * z + 1024)) by simp only [frameN]; omega,
    stackFrameAt_split s0.sp 96 _ (by omega), stackFrameAt_split _ 736 _ (by omega),
    show stackFrameAt s0.sp 96 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 12,
    stackFrameAt_eq_memRegion _ 736] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 12⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 12)) ↦₆₄* ws) ∗ memRegion out 24 ∗ (seedp ↦ₛ seed) ∗
      (skp ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗ rc ∗
      memRegion (s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 736) 736 ∗
      stackFrameAt (s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 736) (832 * z + 1024) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11, ws = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] := by
    match ws, hws with
    | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, rfl⟩
  have e832 : s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 736 = s0.sp - 832#64 := by bv_omega
  rw [show s0.sp - BitVec.ofNat 64 (8 * 12) = s0.sp - 96#64 from rfl, e832] at hm
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  rw [show s0.sp - 96#64 + 8#64 = s0.sp - 88#64 from by bv_omega, show s0.sp - 96#64 + 16#64 = s0.sp - 80#64 from by bv_omega, show s0.sp - 96#64 + 24#64 = s0.sp - 72#64 from by bv_omega, show s0.sp - 96#64 + 32#64 = s0.sp - 64#64 from by bv_omega, show s0.sp - 96#64 + 40#64 = s0.sp - 56#64 from by bv_omega, show s0.sp - 96#64 + 48#64 = s0.sp - 48#64 from by bv_omega, show s0.sp - 96#64 + 56#64 = s0.sp - 40#64 from by bv_omega, show s0.sp - 96#64 + 64#64 = s0.sp - 32#64 from by bv_omega, show s0.sp - 96#64 + 72#64 = s0.sp - 24#64 from by bv_omega, show s0.sp - 96#64 + 80#64 = s0.sp - 16#64 from by bv_omega, show s0.sp - 96#64 + 88#64 = s0.sp - 8#64 from by bv_omega] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 96#64) ↦₆₄ w0) ∗ ((s0.sp - 88#64) ↦₆₄ w1) ∗ ((s0.sp - 80#64) ↦₆₄ w2) ∗ ((s0.sp - 72#64) ↦₆₄ w3) ∗ ((s0.sp - 64#64) ↦₆₄ w4) ∗ ((s0.sp - 56#64) ↦₆₄ w5) ∗ ((s0.sp - 48#64) ↦₆₄ w6) ∗ ((s0.sp - 40#64) ↦₆₄ w7) ∗ ((s0.sp - 32#64) ↦₆₄ w8) ∗ ((s0.sp - 24#64) ↦₆₄ w9) ∗ ((s0.sp - 16#64) ↦₆₄ w10) ∗ ((s0.sp - 8#64) ↦₆₄ w11) ∗
    (memRegion (s0.sp - 832#64) 736 ∗ memRegion out 24 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
      TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 832#64) (832 * z + 1024))) ∗ R))) hm, ?_⟩
  clear hm
  simp only [sepConj_assoc]
  refine xpro s0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h24 h25 h21 h3 h20 h23 h22 hv1
  rw [← hsp1]
  subst hx0 hx1 hx2 hx4 hx5 hx6
  rw [← h24, ← h25, ← h20]
  cases z with
  | zero =>
    have hsplit : ∀ b : BitVec 64, memRegion b 736 = memRegion b 16 ∗ memRegion (b + 16#64) 720 :=
      fun b => ProofLib.memRegion_split' (b := b) (n := 16) (k := 720) (b' := b + 16#64) rfl
        (by bv_omega) (by decide)
    have hpc1' : s1.pc = 0x22ebe4#64 := by rw [hpc1, hx3]; simp
    rw [show 832 * 0 + 1024 = 1008 + 16 from rfl, stackFrameAt_split s1.sp 1008 16]
    refine SepWP.weaken_pre ?_ (leaf hmc hs24 ht24 s1 seed sk hseed hsk
      (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ memRegion s1.sp 16 ∗ TreeTyp ∗ stackFrameAt (s1.sp - BitVec.ofNat 64 1008) 16)
      _ _ hpc1' hrun1 hal1 ?_)
    · simp only [Tables, Saved, TreeTyp, hsplit]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hv2
    have e : s2.sp + 832#64 = s0.sp := by rw [hsp2, hsp1]; bv_omega
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      ((s1.readReg64 (.gpr 24#5) ↦ₛ wotsH seed sk ((s1.readReg64 (.gpr 22#5)).truncate 32) (s1.readReg64 (.gpr 23#5)) ((s1.readReg64 (.gpr 21#5)).truncate 32)) ∗ memRegion (s1.sp + 16#64) 720 ∗ (s1.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s1.readReg64 (.gpr 25#5) ↦ₛ sk) ∗ Tables ∗ rc ∗ stackFrameAt s1.sp 1008 ∗ memRegion s1.sp 16 ∗ TreeTyp ∗ stackFrameAt (s1.sp - BitVec.ofNat 64 1008) 16) _ hpc2 hrun2 hal2 ?_)
    · rw [e]; first | exact Entails.of_eq (by ac_rfl) | sep_entail
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv3
    refine ⟨fun hmf => ?_, by rw [hsp3, e], r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
      by rw [hv3, hv2, hv1]⟩
    simp only [xmss24Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e]
    refine Entails.trans (sepConj_mono_left (saved_frame _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [h22, h23, h21, show frameN 0 = 96 + (736 + (1008 + 16)) from rfl,
      stackFrameAt_split s0.sp 96 _ (by omega), stackFrameAt_split _ 736 _ (by omega),
      stackFrameAt_split _ 1008 16, stackFrameAt_eq_memRegion _ 736, hsplit,
      show s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 736 = s1.sp from by rw [hsp1]; bv_omega,
      show xmssH seed sk ((s0.readReg64 (.gpr 6#5)).truncate 32) (s0.readReg64 (.gpr 5#5)) 0
        ((s0.readReg64 (.gpr 2#5)).truncate 32) = wotsH seed sk ((s0.readReg64 (.gpr 6#5)).truncate 32)
        (s0.readReg64 (.gpr 5#5)) ((s0.readReg64 (.gpr 2#5)).truncate 32) from rfl]
    sep_entail
  | succ z' =>
    have hne : BitVec.ofNat 32 (z' + 1) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hpc1' : s1.pc = 0x22eb40#64 := by rw [hpc1, hx3, if_neg hne]
    wp_reframe [memRegion (s1.sp + 504#64) 28, memRegion (s1.sp + 32#64) 24,
      memRegion (s1.sp + 296#64) 24]
    simp only [sepConj_assoc]
    refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
    refine SepWP.weaken_pre ?_ (xrec z' (by omega) (ih z' rfl) hp s1 seed sk hseed hsk
      o0 o1 o2 o3 o4 o5
      (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ memRegion s1.sp 32 ∗ memRegion (s1.sp + 56#64) 240 ∗
        memRegion (s1.sp + 320#64) 184 ∗ memRegion (s1.sp + 532#64) 204)
      _ _ hpc1' hrun1 hal1 (by rw [h3, hx3]) ?_)
    · simp only [Tables, Saved, TreeTyp]; sep_entail
    intro s2 hpc2 hrun2 hal2 hsp2 hv2
    have e : s2.sp + 832#64 = s0.sp := by rw [hsp2, hsp1]; bv_omega
    wp_reframe [(s1.sp + 32#64) ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 22#5)).truncate 32)
      (s1.readReg64 (.gpr 23#5)) z' ((s1.readReg64 (.gpr 21#5)).truncate 32 <<< 1)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length (xmssH_length _ _ _ _ _ _)) ?_
    wp_reframe [(s1.sp + 296#64) ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 22#5)).truncate 32)
      (s1.readReg64 (.gpr 23#5)) z' (((s1.readReg64 (.gpr 21#5)).truncate 32 <<< 1) ||| 1#32)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length (xmssH_length _ _ _ _ _ _)) ?_
    wp_reframe [At (s1.sp + 504#64) ((s1.readReg64 (.gpr 22#5)).truncate 32) (s1.readReg64 (.gpr 23#5))
      2#32 0#32 (BitVec.ofNat 32 (z' + 1)) ((s1.readReg64 (.gpr 21#5)).truncate 32)]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    refine SepWP.weaken_pre ?_ (xepi s2 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      ((s1.readReg64 (.gpr 24#5) ↦ₛ xmssH seed sk ((s1.readReg64 (.gpr 22#5)).truncate 32) (s1.readReg64 (.gpr 23#5)) (z' + 1) ((s1.readReg64 (.gpr 21#5)).truncate 32)) ∗ memRegion (s1.sp + 32#64) 24 ∗ memRegion (s1.sp + 296#64) 24 ∗ memRegion (s1.sp + 504#64) 28 ∗ (s1.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s1.readReg64 (.gpr 25#5) ↦ₛ sk) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt s1.sp (frameN z') ∗ memRegion s1.sp 32 ∗ memRegion (s1.sp + 56#64) 240 ∗ memRegion (s1.sp + 320#64) 184 ∗ memRegion (s1.sp + 532#64) 204) _ hpc2 hrun2 hal2 ?_)
    · rw [e]; simp only [Tables, Saved, TreeTyp]; sep_entail
    intro s3 hpc3 hrun3 hsp3 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv3
    refine ⟨fun hmf => ?_, by rw [hsp3, e], r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
      by rw [hv3, hv2, hv1]⟩
    simp only [xmss24Spec]
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [e]
    refine Entails.trans (sepConj_mono_left (saved_frame _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [h22, h23, h21, show frameN (z' + 1) = 96 + (736 + (832 * (z' + 1) + 1024)) from by
        simp only [frameN]; omega,
      stackFrameAt_split s0.sp 96 _ (by omega), stackFrameAt_split _ 736 _ (by omega),
      stackFrameAt_eq_memRegion _ 736,
      show s0.sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 736 = s1.sp from by rw [hsp1]; bv_omega]
    simp only [frameN, Tables, TreeTyp]
    sep_entail

/-- `xmss_node::<24>` meets `xmss24Spec z` at every height, given the `memset` and `memcpy`
contracts. -/
def Xmss24Ok : Prop :=
  MemsetOk → MemcpyOk → ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (xmss24Spec z)

theorem xmss24_ok : Xmss24Ok := by
  intro hms hmc z
  have hs24 := start24_ok hms hmc
  have ht24 := Thash24.thash24_ok hms hmc
  have hp := ThashPair24.thashPair24_ok hms hmc
  induction z with
  | zero => exact node_ok hmc hs24 ht24 hp 0 (fun _ h => absurd h (by omega))
  | succ n ih =>
    exact node_ok hmc hs24 ht24 hp (n + 1) (fun z' h => by
      have : n = z' := Nat.succ.inj h
      subst this; exact ih)

end Harness.Shake.Xmss24
