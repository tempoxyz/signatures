/-
Call wrappers for `xmss_node_with::<Sha2, 16>`'s callees.
-/
import Harness.Sha2.Xmss16Frame
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Xmss16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem call_wots (h : subroutine_ok Harness.Text.textProg 0x219e98#64 wotsSpec)
    (s : State) (out skp seed a : BitVec 64) (sk pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (hsk : sk.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219e98#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = skp)
    (hx2 : s.readReg64 (.gpr 2#5) = seed) (hx3 : s.readReg64 (.gpr 3#5) = a)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((out ↦ₛ wotsS pk sk layer tree typ kp) ∗ (skp ↦ₛ sk) ∗
        ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ Ad a layer tree typ kp w2 w3 ∗ RoW ∗
        stackFrameAt s.sp wotsFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion out 16 ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
        Ad a layer tree typ kp w2 w3 ∗ RoW ∗ stackFrameAt s.sp wotsFrame ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seed, a, sk, pk, layer, tree, typ, kp, w2, w3)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [wotsSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hsk⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [wotsSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [wotsSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [wotsSpec, sepConj_assoc]

theorem call_pair (h : subroutine_ok Harness.Text.textProg 0x219664#64 ThashPair16.thashPairSpec)
    (s : State) (out seed ad lp rp : BitVec 64) (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (l r : List (BitVec 8)) (hst : st.length = 8) (hl : l.length = 16)
    (hr : r.length = 16)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219664#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = seed)
    (hx2 : s.readReg64 (.gpr 2#5) = ad) (hx3 : s.readReg64 (.gpr 3#5) = lp)
    (hx4 : s.readReg64 (.gpr 4#5) = rp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((out ↦ₛ trunc16 (Spec.SHA256.compress st (pairBlk (adc layer tree typ kp w2 w3) l r))) ∗
        ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad ad layer tree typ kp w2 w3 ∗
        (lp ↦ₛ l) ∗ (rp ↦ₛ r) ∗ KTab ∗ PairLen ∗ stackFrameAt s.sp 416 ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad ad layer tree typ kp w2 w3 ∗
        (lp ↦ₛ l) ∗ (rp ↦ₛ r) ∗ KTab ∗ PairLen ∗ stackFrameAt s.sp 416 ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, seed, ad, lp, rp, st, layer, tree, typ, kp, w2, w3, l, r)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [ThashPair16.thashPairSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hl, hr⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [ThashPair16.thashPairSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [ThashPair16.thashPairSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [ThashPair16.thashPairSpec, sepConj_assoc]

theorem call_xmss (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x218c14#64 (xmssSpec z))
    (s : State) (out skp seed : BitVec 64) (sk pk : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (hsk : sk.length = 16) (hz : z < 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218c14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seed) (hx5 : s.readReg64 (.gpr 5#5) = tree)
    (hx6 : (s.readReg64 (.gpr 6#5)).truncate 32 = layer)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((out ↦ₛ xmssS pk sk layer tree z i) ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
        (skp ↦ₛ sk) ∗ RoX ∗ stackFrameAt s.sp (xFrame z) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (skp ↦ₛ sk) ∗ RoX ∗
        stackFrameAt s.sp (xFrame z) ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seed, sk, pk, layer, tree, i)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [xmssSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsk, hz⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [xmssSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [xmssSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [xmssSpec, sepConj_assoc]

end Harness.Sha2.Xmss16
