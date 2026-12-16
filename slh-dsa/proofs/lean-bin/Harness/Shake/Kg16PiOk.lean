/-
Position-independent pilot: `slh_keygen_internal::<16>` for any program holding `kg16Words` at any
`base`, with `xmss_node::<16>` at `base + xmssOff` and `memcpy` at `base + memcpyOff` (the `bl`
immediates) and the globals at `q` / `q + 16`, `q` being what the `adrp`/`add` pair at `base + 0x10`
computes. `kg16_ok'` re-derives `Kg16.kg16_ok` from it at `base = 0x224f80`.
-/
import Harness.Shake.Kg16PiFrame
import Harness.Shake.Kg16Ok
open Arm64 ProofLib ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs
  Harness.MemOps Harness.Shake.Xmss16 Harness.Shake.Start16 Harness.Shake.Kg16

namespace Harness.Shake.Kg16Pi

arm64_proof_prelude

/-- `Kg16.kg16Spec` with `SK.prf` at `q` and `PK.seed` at `q + 16`. -/
def kg16SpecG (q : BitVec 64) : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × Nat) where
  pre := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 =>
    ⌜(s0.readReg64 (.gpr 0#5)).truncate 32 = d ∧
      (s0.readReg64 (.gpr 1#5)).truncate 32 = BitVec.ofNat 32 hp ∧
      s0.readReg64 (.gpr 2#5) = skp ∧ s0.readReg64 (.gpr 3#5) = sko ∧
      s0.readReg64 (.gpr 4#5) = pko ∧ skSeed.length = 16 ∧ skPrf.length = 16 ∧
      pkSeed.length = 16 ∧ hp < 32⌝ ∗
    memRegion sko 64 ∗ memRegion pko 32 ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗
    ((q + 16#64) ↦ₛ pkSeed) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗
    stackFrameAt s0.sp (80 + frameN hp)
  post := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 _ =>
    (sko ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot16 skSeed pkSeed d hp)) ∗
    (pko ↦ₛ (pkSeed ++ kgRoot16 skSeed pkSeed d hp)) ∗ (skp ↦ₛ skSeed) ∗
    (q ↦ₛ skPrf) ∗ ((q + 16#64) ↦ₛ pkSeed) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗
    stackFrameAt s0.sp (80 + frameN hp)

theorem call_xmss16G {prog : Program} {xa : BitVec 64} (z : Nat) (h : subroutine_ok prog xa (xmss16Spec z))
    (s : State) (out skp seedp : BitVec 64) (sk seed : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (i : BitVec 32) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (hz : z < 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = xa) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : (s.readReg64 (.gpr 2#5)).truncate 32 = i)
    (hx3 : (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 z)
    (hx4 : s.readReg64 (.gpr 4#5) = seedp) (hx5 : s.readReg64 (.gpr 5#5) = tree)
    (hx6 : (s.readReg64 (.gpr 6#5)).truncate 32 = layer)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf
        ((out ↦ₛ xmssH seed sk layer tree z i) ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗
         Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post) :
    SepWP prog target s
      (memRegion out 16 ∗ (seedp ↦ₛ seed) ∗ (skp ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗
        rc ∗ stackFrameAt s.sp (frameN z) ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seedp, sk, seed, layer, tree, i)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [xmss16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hseed, hsk, hz⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [xmss16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [xmss16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [xmss16Spec, sepConj_assoc]

-- `m80a`, `m80b`, `m64`, `m32`, `cat4`, `cat2`, `saved_mem` are `Kg16`'s (address-free).

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem kg_main {prog : Program} {base : BitVec 64} (hcode : prog.hasCode base kg16Words)
    (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) pageOff + globLo = q)
    (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec)
    (hx : ∀ z, subroutine_ok prog (base + xmssOff) (xmss16Spec z)) :
    subroutine_ok prog base (kg16SpecG q) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨skp, sko, pko, skSeed, skPrf, pkSeed, d, hp⟩ R s0 hpc hrun hpre hal
  simp only [kg16SpecG] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hss, hsp, hps, hhp⟩, hm⟩ := hpre
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    Fpk16.len16 pkSeed hps
  refine ⟨_, hm, ?_⟩
  have hN : frameN hp < 2 ^ 32 := by simp only [frameN]; omega
  rw [stackFrameAt_split s0.sp 80 _ (by omega), stackFrameAt_eq_memRegion s0.sp 80, m80a, seedG_eq q,
    m64, m32]
  refine sepWP_of_pre_eq ?_ (kpro_m hcode q hq s0 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8)
    (b11 ++ b10) (b13 ++ b12) (b15 ++ b14)
    (memRegion (s0.sp - 64#64) 16 ∗ memRegion sko 16 ∗ memRegion (sko + 16#64) 16 ∗ memRegion (sko + 32#64) 16 ∗ memRegion (sko + 48#64) 16 ∗ memRegion pko 16 ∗
      memRegion (pko + 16#64) 16 ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc hrun hal ?_)
  · rw [show s0.sp - BitVec.ofNat 64 80 = s0.sp - 80#64 from rfl]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 y5 y6 y19 y20 y21 y22 y23 hk1
  rw [pointsTo64_eq_pointsToBytes (s0.sp - 80#64), gather_hw, pointsTo64_eq_pointsToBytes (s0.sp - 72#64),
    gather_hw, show s0.sp - 72#64 = s0.sp - 80#64 + 8#64 from by bv_omega,
    ← sepConj_assoc ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7]), ← Fpk16.split16, ← seedG_eq q]
  refine sepWP_of_pre_eq ?_ (call_xmss16G hp (hx hp) s1 (s0.sp - 64#64) skp (s0.sp - 80#64) skSeed
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] (d - 1#32) 0#64 0#32 rfl hss hhp
    (Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ (q ↦ₛ skPrf) ∗ memRegion sko 16 ∗ memRegion (sko + 16#64) 16 ∗ memRegion (sko + 32#64) 16 ∗ memRegion (sko + 48#64) 16 ∗ memRegion pko 16 ∗ memRegion (pko + 16#64) 16)
    (base + 0x88#64) _ _ hpc1 hrun1 hal1 hlr1 y0 (y1.trans hx2) y2 (y3.trans hx1) y4 y5
    (by rw [y6, hx0]) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have hk2 := hk1.trans (keep_cs hcs2)
  obtain ⟨c19, c20, c21, c22, c23, -⟩ := hcs2
  have r19 : s2.readReg64 (.gpr 19#5) = pko := c19.trans (y19.trans hx4)
  have r20 : s2.readReg64 (.gpr 20#5) = sko := c20.trans (y20.trans hx3)
  have r21 : s2.readReg64 (.gpr 21#5) = (q + 16#64) := c21.trans y21
  have r22 : s2.readReg64 (.gpr 22#5) = skp := c22.trans (y22.trans hx2)
  have r23 : s2.readReg64 (.gpr 23#5) = q := c23.trans y23
  rw [hsp1] at hsp2 ⊢
  refine sepWP_of_pre_eq ?_ (cp1 hcode hmc s2 skSeed hss sko skp
    (((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ (q ↦ₛ skPrf) ∗ memRegion (sko + 16#64) 16 ∗ memRegion (sko + 32#64) 16 ∗ memRegion (sko + 48#64) 16 ∗ memRegion pko 16 ∗ memRegion (pko + 16#64) 16 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc2 hrun2 hal2 r20 r22 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  have hk3 := hk2.trans (keep_cs hcs3)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs3
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp3.trans hsp2
  refine sepWP_of_pre_eq ?_ (cp2 hcode hmc s3 skPrf hsp (sko + 16#64) q
    ((sko ↦ₛ skSeed) ∗ (skp ↦ₛ skSeed) ∗ ((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ memRegion (sko + 32#64) 16 ∗ memRegion (sko + 48#64) 16 ∗ memRegion pko 16 ∗ memRegion (pko + 16#64) 16 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc3 hrun3 hal3 (by rw [r20]) r23 ?_)
  · ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hcs4
  have hk4 := hk3.trans (keep_cs hcs4)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs4
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp4.trans hsp2
  refine sepWP_of_pre_eq ?_ (cp3 hcode hmc s4 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] rfl (sko + 32#64) (q + 16#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ memRegion (sko + 48#64) 16 ∗ memRegion pko 16 ∗ memRegion (pko + 16#64) 16 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc4 hrun4 hal4 (by rw [r20]) r21 ?_)
  · ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hcs5
  have hk5 := hk4.trans (keep_cs hcs5)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs5
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp5.trans hsp2
  refine sepWP_of_pre_eq ?_ (cp4 hcode hmc s5 (xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) (xmssH_length _ _ _ _ _ _) (sko + 48#64) (s0.sp - 64#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ ((sko + 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ memRegion pko 16 ∗ memRegion (pko + 16#64) 16 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc5 hrun5 hal5 (by rw [r20]) (by rw [hsp2]; bv_omega) ?_)
  · ac_rfl
  intro s6 hpc6 hrun6 hal6 hsp6 hcs6
  have hk6 := hk5.trans (keep_cs hcs6)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs6
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp6.trans hsp2
  refine sepWP_of_pre_eq ?_ (cp5 hcode hmc s6 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] rfl pko (q + 16#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ ((sko + 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((sko + 48#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ memRegion (pko + 16#64) 16 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc6 hrun6 hal6 r19 r21 ?_)
  · ac_rfl
  intro s7 hpc7 hrun7 hal7 hsp7 hcs7
  have hk7 := hk6.trans (keep_cs hcs7)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs7
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp7.trans hsp2
  refine sepWP_of_pre_eq ?_ (cp6 hcode hmc s7 (xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) (xmssH_length _ _ _ _ _ _) (pko + 16#64) (s0.sp - 64#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ ((sko + 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((sko + 48#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))
    _ _ hpc7 hrun7 hal7 (by rw [r19]) (by rw [hsp2]; bv_omega) ?_)
  · ac_rfl
  intro s8 hpc8 hrun8 hal8 hsp8 hcs8
  have hk8 := hk7.trans (keep_cs hcs8)
  obtain ⟨e19, e20, e21, e22, e23, -⟩ := hcs8
  replace r19 := e19.trans r19
  replace r20 := e20.trans r20
  replace r21 := e21.trans r21
  replace r22 := e22.trans r22
  replace r23 := e23.trans r23
  replace hsp2 := hsp8.trans hsp2
  have e : s8.sp + 80#64 = s0.sp := by rw [hsp2]; bv_omega
  refine sepWP_of_pre_eq ?_ (kepi hcode s8 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 30#5)) (((pko + 16#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ ((sko + 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((sko + 48#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp)) _ hpc8 hrun8 hal8 ?_)
  · rw [e]; ac_rfl
  intro sf hpcf hrunf hspf q19 q20 q21 q22 q23 hkf
  have k := hk8.trans hkf
  refine ⟨fun hmf => ?_, by rw [hspf, e], q19, q20, q21, q22, q23, k.1 24#5 (by simp [KP]),
    k.1 25#5 (by simp [KP]), k.1 26#5 (by simp [KP]), k.1 27#5 (by simp [KP]),
    k.1 28#5 (by simp [KP]), k.1 29#5 (by simp [KP]), k.2.2⟩
  simp only [kg16SpecG]
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  rw [e]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 64#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((sko ↦ₛ skSeed) ∗ ((sko + 16#64) ↦ₛ skPrf) ∗ ((sko + 32#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((sko + 48#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ ((pko + 16#64) ↦ₛ xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (skp ↦ₛ skSeed) ∗ (q ↦ₛ skPrf) ∗ ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗ Tables ∗ Thash16.Tables2 ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 80#64) (frameN hp))))) ?_
  refine Entails.trans (sepConj_mono (saved_mem _ _ _ _ _ _ _) (sepConj_mono
    (pointsToBytes_entails_memRegion_of_length (xmssH_length _ _ _ _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length rfl)))) ?_
  rw [cat4 sko _ _ _ _ hss hsp rfl, cat2 pko _ _ rfl, stackFrameAt_split s0.sp 80 _ (by omega),
    stackFrameAt_eq_memRegion s0.sp 80, m80b]
  exact Entails.of_eq (by ac_rfl)


/-- At `q = 0x123001a` the generic spec is `Kg16.kg16Spec`. -/
theorem kg16SpecG_eq : kg16SpecG 0x123001a#64 = kg16Spec := rfl

/-- `Kg16.kg16_ok`, as the instance of `kg_main` at `0x224f80`. -/
theorem kg16_ok' : Kg16Ok := fun hms hmc =>
  kg16SpecG_eq ▸ kg_main kg16_hasCode 0x123001a#64 (by decide) hmc (xmss16_ok hms hmc)

end Harness.Shake.Kg16Pi
