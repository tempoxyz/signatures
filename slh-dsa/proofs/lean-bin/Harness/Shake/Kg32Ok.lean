/-
`kg32_ok`: `slh_keygen_internal::<32>` (`0x23230c`) writes `SK = SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root`
and `PK = PK.seed ‖ PK.root`, with `PK.root = xmss_node(SK.seed, 0, h', PK.seed, layer d - 1, tree 0)`;
`kg32_eq_spec` identifies that pair with FIPS 205's `slh_keygen_internal` (Algorithm 18).
-/
import Harness.Shake.Kg32Frame
import Harness.Shake.Xmss32Spec
import Harness.Shake.Kg16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Kg16 (lo4 gather_hw Saved6 KP keep_cs saved_mem)
open Harness.Shake.Xmss16 (TreeTyp)

namespace Harness.Shake.Kg32

arm64_proof_prelude

/-- `PK.root` as `slh_keygen_internal::<32>` computes it, for `w0 = d` and `w1 = h'`. -/
abbrev kgRoot32 (skSeed pkSeed : List (BitVec 8)) (d : BitVec 32) (hp : Nat) : List (BitVec 8) :=
  Xmss32.xmssH pkSeed skSeed (d - 1#32) 0#64 hp 0#32

/-- `slh_keygen_internal::<32>(d, h', sk_seed, sk, pk)`: `SK.prf` and `PK.seed` are the globals at
`0x1244662` and `0x1244682` (where `api::keygen` puts them); the stack is the 112-byte frame and
`xmss_node`'s. -/
def kg32Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) ×
    List (BitVec 8) × BitVec 32 × Nat) where
  pre := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 =>
    ⌜(s0.readReg64 (.gpr 0#5)).truncate 32 = d ∧
      (s0.readReg64 (.gpr 1#5)).truncate 32 = BitVec.ofNat 32 hp ∧
      s0.readReg64 (.gpr 2#5) = skp ∧ s0.readReg64 (.gpr 3#5) = sko ∧
      s0.readReg64 (.gpr 4#5) = pko ∧ skSeed.length = 32 ∧ skPrf.length = 32 ∧
      pkSeed.length = 32 ∧ hp < 32⌝ ∗
    memRegion sko 128 ∗ memRegion pko 64 ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗
    (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt s0.sp (112 + Xmss32.frameN hp)
  post := fun (skp, sko, pko, skSeed, skPrf, pkSeed, d, hp) s0 _ =>
    (sko ↦ₛ (skSeed ++ skPrf ++ pkSeed ++ kgRoot32 skSeed pkSeed d hp)) ∗
    (pko ↦ₛ (pkSeed ++ kgRoot32 skSeed pkSeed d hp)) ∗ (skp ↦ₛ skSeed) ∗
    (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ pkSeed) ∗ Tables ∗ TreeTyp ∗ rc ∗
    stackFrameAt s0.sp (112 + Xmss32.frameN hp)

theorem mFa (x : BitVec 64) :
    memRegion (x - BitVec.ofNat 64 112) 112 =
      memRegion (x - 48#64) 8 ∗ memRegion (x - 40#64) 8 ∗ memRegion (x - 32#64) 8 ∗ memRegion (x - 24#64) 8 ∗ memRegion (x - 16#64) 8 ∗ memRegion (x - 8#64) 8 ∗
      memRegion (x - 112#64) 8 ∗ memRegion (x - 104#64) 8 ∗ memRegion (x - 96#64) 8 ∗ memRegion (x - 88#64) 8 ∗ memRegion (x - 80#64) 32 := by
  rw [memRegion_split' (b := x - BitVec.ofNat 64 112) (b' := x - 104#64) (n := 8) (k := 104) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 104#64) (b' := x - 96#64) (n := 8) (k := 96) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 96#64) (b' := x - 88#64) (n := 8) (k := 88) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 88#64) (b' := x - 80#64) (n := 8) (k := 80) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 80#64) (b' := x - 48#64) (n := 32) (k := 48) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 48#64) (b' := x - 40#64) (n := 8) (k := 40) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 40#64) (b' := x - 32#64) (n := 8) (k := 32) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 32#64) (b' := x - 24#64) (n := 8) (k := 24) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 24#64) (b' := x - 16#64) (n := 8) (k := 16) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 16#64) (b' := x - 8#64) (n := 8) (k := 8) rfl
      (by bv_omega) (by decide),
    show x - BitVec.ofNat 64 112 = x - 112#64 from rfl]
  ac_rfl

theorem mFb (x : BitVec 64) :
    memRegion (x - BitVec.ofNat 64 112) 112 =
      memRegion (x - 48#64) 8 ∗ memRegion (x - 40#64) 8 ∗ memRegion (x - 32#64) 8 ∗ memRegion (x - 24#64) 8 ∗ memRegion (x - 16#64) 8 ∗ memRegion (x - 8#64) 8 ∗
      memRegion (x - 80#64) 32 ∗ memRegion (x - 112#64) 32 := by
  rw [memRegion_split' (b := x - BitVec.ofNat 64 112) (b' := x - 80#64) (n := 32) (k := 80) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 80#64) (b' := x - 48#64) (n := 32) (k := 48) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 48#64) (b' := x - 40#64) (n := 8) (k := 40) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 40#64) (b' := x - 32#64) (n := 8) (k := 32) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 32#64) (b' := x - 24#64) (n := 8) (k := 24) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 24#64) (b' := x - 16#64) (n := 8) (k := 16) rfl
      (by bv_omega) (by decide),
    memRegion_split' (b := x - 16#64) (b' := x - 8#64) (n := 8) (k := 8) rfl
      (by bv_omega) (by decide),
    show x - BitVec.ofNat 64 112 = x - 112#64 from rfl]
  ac_rfl

theorem mSK (a : BitVec 64) :
    memRegion a 128 = memRegion a 32 ∗ memRegion (a + 32#64) 32 ∗ memRegion (a + 64#64) 32 ∗
      memRegion (a + 96#64) 32 := by
  rw [memRegion_split' (b := a) (b' := a + 32#64) (n := 32) (k := 96) rfl rfl (by decide),
    memRegion_split' (b := a + 32#64) (b' := a + 64#64) (n := 32) (k := 64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := a + 64#64) (b' := a + 96#64) (n := 32) (k := 32) rfl (by bv_omega) (by decide)]

theorem mPK (a : BitVec 64) : memRegion a 64 = memRegion a 32 ∗ memRegion (a + 32#64) 32 :=
  memRegion_split' (b := a) (b' := a + 32#64) (n := 32) (k := 32) rfl rfl (by decide)

theorem cat4 (a : BitVec 64) (x y z w : List (BitVec 8)) (hx : x.length = 32) (hy : y.length = 32)
    (hz : z.length = 32) :
    (a ↦ₛ (x ++ y ++ z ++ w)) =
      (a ↦ₛ x) ∗ ((a + 32#64) ↦ₛ y) ∗ ((a + 64#64) ↦ₛ z) ∗ ((a + 96#64) ↦ₛ w) := by
  rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_append, hx, hy, hz, Nat.reduceAdd, sepConj_assoc]

theorem cat2 (a : BitVec 64) (x y : List (BitVec 8)) (hx : x.length = 32) :
    (a ↦ₛ (x ++ y)) = (a ↦ₛ x) ∗ ((a + 32#64) ↦ₛ y) := by
  rw [pointsToBytes_append, hx]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem kg_main (hmc : MemcpyOk)
    (hx : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z)) :
    subroutine_ok Harness.Text.textProg 0x23230c#64 kg32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨skp, sko, pko, skSeed, skPrf, pkSeed, d, hp⟩ R s0 hpc hrun hpre hal
  simp only [kg32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hss, hsp, hps, hhp⟩, hm⟩ := hpre
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ :=
    len32 pkSeed hps
  refine ⟨_, hm, ?_⟩
  have hN : Xmss32.frameN hp < 2 ^ 32 := by simp only [Xmss32.frameN]; omega
  rw [stackFrameAt_split s0.sp 112 _ (by omega), stackFrameAt_eq_memRegion s0.sp 112, mFa, seed_eq,
    mSK, mPK]
  refine sepWP_of_pre_eq ?_ (kpro_m s0 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) (b25 ++ b24) (b27 ++ b26) (b29 ++ b28) (b31 ++ b30)
    (memRegion (s0.sp - 80#64) 32 ∗ memRegion sko 32 ∗ memRegion (sko + 32#64) 32 ∗ memRegion (sko + 64#64) 32 ∗ memRegion (sko + 96#64) 32 ∗ memRegion pko 32 ∗
      memRegion (pko + 32#64) 32 ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
    _ _ hpc hrun hal ?_)
  · rw [show s0.sp - BitVec.ofNat 64 112 = s0.sp - 112#64 from rfl]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 y0 y1 y2 y3 y4 y5 y6 y19 y20 y21 y22 y23 hk1
  rw [pointsTo64_eq_pointsToBytes (s0.sp - 112#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s0.sp - 104#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s0.sp - 96#64), gather_hw,
    pointsTo64_eq_pointsToBytes (s0.sp - 88#64), gather_hw,
    show s0.sp - 104#64 = s0.sp - 112#64 + 8#64 from by bv_omega,
    show s0.sp - 96#64 = s0.sp - 112#64 + 16#64 from by bv_omega,
    show s0.sp - 88#64 = s0.sp - 112#64 + 24#64 from by bv_omega,
    ← sepConj_assoc ((s0.sp - 112#64 + 16#64) ↦ₛ [b16, b17, b18, b19, b20, b21, b22, b23]),
    ← sepConj_assoc ((s0.sp - 112#64 + 8#64) ↦ₛ [b8, b9, b10, b11, b12, b13, b14, b15]),
    ← sepConj_assoc ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7]),
    ← split32, ← seed_eq]
  refine sepWP_of_pre_eq ?_ (Xmss32.call_xmss32 hp (hx hp) s1 (s0.sp - 80#64) skp (s0.sp - 112#64) skSeed
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] (d - 1#32) 0#64 0#32 rfl hss hhp
    (Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ memRegion sko 32 ∗ memRegion (sko + 32#64) 32 ∗ memRegion (sko + 64#64) 32 ∗ memRegion (sko + 96#64) 32 ∗ memRegion pko 32 ∗ memRegion (pko + 32#64) 32)
    0x2323d8#64 _ _ hpc1 hrun1 hal1 hlr1 y0 (y1.trans hx2) y2 (y3.trans hx1) y4 y5
    (by rw [y6, hx0]) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  have hk2 := hk1.trans (keep_cs hcs2)
  obtain ⟨c19, c20, c21, c22, c23, -⟩ := hcs2
  have r19 : s2.readReg64 (.gpr 19#5) = pko := c19.trans (y19.trans hx4)
  have r20 : s2.readReg64 (.gpr 20#5) = sko := c20.trans (y20.trans hx3)
  have r21 : s2.readReg64 (.gpr 21#5) = 0x1244682#64 := c21.trans y21
  have r22 : s2.readReg64 (.gpr 22#5) = 0x1244662#64 := c22.trans y22
  have r23 : s2.readReg64 (.gpr 23#5) = skp := c23.trans (y23.trans hx2)
  rw [hsp1] at hsp2 ⊢
  refine sepWP_of_pre_eq ?_ (cp1 hmc s2 skSeed hss sko skp
    (((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ memRegion (sko + 32#64) 32 ∗ memRegion (sko + 64#64) 32 ∗ memRegion (sko + 96#64) 32 ∗ memRegion pko 32 ∗ memRegion (pko + 32#64) 32 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
    _ _ hpc2 hrun2 hal2 r20 r23 ?_)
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
  refine sepWP_of_pre_eq ?_ (cp2 hmc s3 skPrf hsp (sko + 32#64) 0x1244662#64
    ((sko ↦ₛ skSeed) ∗ (skp ↦ₛ skSeed) ∗ ((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ memRegion (sko + 64#64) 32 ∗ memRegion (sko + 96#64) 32 ∗ memRegion pko 32 ∗ memRegion (pko + 32#64) 32 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
    _ _ hpc3 hrun3 hal3 (by rw [r20]) r22 ?_)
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
  refine sepWP_of_pre_eq ?_ (cp3 hmc s4 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] rfl (sko + 64#64) 0x1244682#64
    ((sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ ((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ memRegion (sko + 96#64) 32 ∗ memRegion pko 32 ∗ memRegion (pko + 32#64) 32 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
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
  refine sepWP_of_pre_eq ?_ (cp4 hmc s5 (Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) (Xmss32.xmssH_length _ _ _ _ _ _) (sko + 96#64) (s0.sp - 80#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ ((sko + 64#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ memRegion pko 32 ∗ memRegion (pko + 32#64) 32 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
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
  refine sepWP_of_pre_eq ?_ (cp5 hmc s6 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] rfl pko 0x1244682#64
    ((sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ ((sko + 64#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((sko + 96#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ ((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ memRegion (pko + 32#64) 32 ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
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
  refine sepWP_of_pre_eq ?_ (cp6 hmc s7 (Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) (Xmss32.xmssH_length _ _ _ _ _ _) (pko + 32#64) (s0.sp - 80#64)
    ((sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ ((sko + 64#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((sko + 96#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))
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
  have e : s8.sp + 112#64 = s0.sp := by rw [hsp2]; bv_omega
  refine sepWP_of_pre_eq ?_ (kepi s8 (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 30#5)) (((pko + 32#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ ((sko + 64#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((sko + 96#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp)) _ hpc8 hrun8 hal8 ?_)
  · rw [e]; ac_rfl
  intro sf hpcf hrunf hspf q19 q20 q21 q22 q23 hkf
  have k := hk8.trans hkf
  refine ⟨fun hmf => ?_, by rw [hspf, e], q19, q20, q21, q22, q23, k.1 24#5 (by simp [KP]),
    k.1 25#5 (by simp [KP]), k.1 26#5 (by simp [KP]), k.1 27#5 (by simp [KP]),
    k.1 28#5 (by simp [KP]), k.1 29#5 (by simp [KP]), k.2.2⟩
  simp only [kg32Spec]
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  rw [e]
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (Saved6 s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 80#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ ((s0.sp - 112#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((sko ↦ₛ skSeed) ∗ ((sko + 32#64) ↦ₛ skPrf) ∗ ((sko + 64#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((sko + 96#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (pko ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ ((pko + 32#64) ↦ₛ Xmss32.xmssH [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] skSeed (d - 1#32) 0#64 hp 0#32) ∗ (skp ↦ₛ skSeed) ∗ (0x1244662#64 ↦ₛ skPrf) ∗ (0x1244682#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗ Tables ∗ TreeTyp ∗ rc ∗ stackFrameAt (s0.sp - 112#64) (Xmss32.frameN hp))))) ?_
  refine Entails.trans (sepConj_mono (saved_mem _ _ _ _ _ _ _) (sepConj_mono
    (pointsToBytes_entails_memRegion_of_length (Xmss32.xmssH_length _ _ _ _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length rfl)))) ?_
  rw [cat4 sko _ _ _ _ hss hsp rfl, cat2 pko _ _ rfl, stackFrameAt_split s0.sp 112 _ (by omega),
    stackFrameAt_eq_memRegion s0.sp 112, mFb]
  exact Entails.of_eq (by ac_rfl)

/-- `slh_keygen_internal::<32>` meets `kg32Spec`, given the `memset` and `memcpy` contracts. -/
def Kg32Ok : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x23230c#64 kg32Spec

theorem kg32_ok : Kg32Ok := fun hms hmc => kg_main hmc (Xmss32.xmss32_ok hms hmc)

/-- With `w0 = d` and `w1 = h'` of a SHAKE parameter set with `n = 32`, the `(SK, PK)` that
`kg32Spec` writes is FIPS 205's `slh_keygen_internal(SK.seed, SK.prf, PK.seed)`. -/
theorem kg32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hl : p.lgw = 4)
    (skSeed skPrf pkSeed : List (BitVec 8)) (hd1 : 1 ≤ p.d) (hd : p.d < 2 ^ 32) (hhp : p.hp ≤ 32) :
    (skSeed ++ skPrf ++ pkSeed ++ kgRoot32 skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp,
      pkSeed ++ kgRoot32 skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp) =
      Spec.slhKeygenInternal p skSeed skPrf pkSeed := by
  have hl' : (BitVec.ofNat 32 p.d - 1#32).toNat = p.d - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hi : ((0#32 : BitVec 32).toNat + 1) * 2 ^ p.hp ≤ 2 ^ 32 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hhp
  simp only [Spec.slhKeygenInternal, kgRoot32]
  rw [Xmss32.xmss32_eq_spec p hf hn hl _ _ _ _ _ _ hi, hl']
  rfl

end Harness.Shake.Kg32
