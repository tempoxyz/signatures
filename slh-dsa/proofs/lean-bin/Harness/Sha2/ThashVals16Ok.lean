/-
`thash_vals_ok`: SHA2 `thash_values::<16>` (0x2190c0) meets `thashValsSpec`, given the
`sha256_compress` schedule contract and the `memset` / `memcpy` contracts.
-/
import Harness.Sha2.ThashVals16OkL
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem frameClose (sp : BitVec 64) :
    stackFrameAt sp 1312 = stackFrameAt (sp - 1008#64) 304 ∗ memRegion (sp - 1008#64) 8 ∗
      memRegion (sp - 1008#64 + 8#64) 8 ∗ memRegion (sp - 1008#64 + 16#64) 640 ∗
      memRegion (sp - 1008#64 + 656#64) 256 ∗ memRegion (sp - 1008#64 + 912#64) 96 := by
  rw [frame1312, split640]
  simp only [sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem thash_vals_ok (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2190c0#64 thashValsSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs⟩ R s0 hpc hrun hpre hal
  simp only [thashValsSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hst, hbs⟩, hm⟩ := hpre
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list8 st hst
  have hac : (adc layer tree typ kp w2 w3).length = 22 := adc_length _ _ _ _ _ _
  obtain ⟨W, hW⟩ : ∃ W, W = foldB [h0, h1, h2, h3, h4, h5, h6, h7] (buf (adc layer tree typ kp w2 w3) bs) 10 := ⟨_, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hWl⟩ := list8 W (by rw [hW]; exact foldB_length _ _ rfl 10)
  rw [ThashPair16.cells16, enc32_cells8] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨o0, o1, hm⟩ := hm
  rw [frame1312, memRegion_eight (s0.sp - 1008#64 + 8#64)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨q, hm⟩ := hm
  rw [mem22] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, hm⟩ := hm
  rw [ThashPair16.cells96] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, hm⟩ := hm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq ?_) hm, pro hms s0 out seed a bp q d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ (((s0.sp - 1008#64) + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]) ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (bp ↦ₛ bs) ∗ KTab ∗ stackFrameAt (s0.sp - 1008#64) 304 ∗ memRegion (s0.sp - 1008#64) 8 ∗ memRegion ((s0.sp - 1008#64) + 656#64) 256)
    _ _ hpc hrun hal hx0 hx1 hx2 hx3 ?_⟩
  · ac_rfl
  intro s1 h1pc h1run h1al h1sp h1x20 h1x21 h1x22 h1x23 hcv1
  refine Harness.Sha2.Sched.pre_eq ?_ (neon s1 (s0.sp - 1008#64) a bp layer tree typ kp w2 w3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
    ((((s0.sp - 1008#64) + 38#64) ↦ₛ List.replicate 618 0#8) ∗ (((s0.sp - 1008#64) + 8#64) ↦₆₄ out) ∗
      (((s0.sp - 1008#64) + 912#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 1008#64) + 920#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 1008#64) + 928#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 1008#64) + 936#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 1008#64) + 944#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 1008#64) + 952#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 1008#64) + 960#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 1008#64) + 968#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 1008#64) + 976#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 1008#64) + 984#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 1008#64) + 992#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 1008#64) + 1000#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (bp ↦ₛ bs) ∗ KTab ∗ stackFrameAt (s0.sp - 1008#64) 304 ∗ memRegion (s0.sp - 1008#64) 8 ∗ memRegion ((s0.sp - 1008#64) + 656#64) 256)
    _ _ h1pc h1run h1al h1sp h1x22 h1x23 h1x21 ?_)
  · ac_rfl
  intro s2 h2pc h2run h2al h2sp h2x0 h2x1 h2x2 hk2
  refine Harness.Sha2.Sched.pre_eq ?_ (mc_all hmc (adc layer tree typ kp w2 w3) bs hac hbs s2 (s0.sp - 1008#64) bp
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ (((s0.sp - 1008#64) + 8#64) ↦₆₄ out) ∗
      (((s0.sp - 1008#64) + 912#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 1008#64) + 920#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 1008#64) + 928#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 1008#64) + 936#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 1008#64) + 944#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 1008#64) + 952#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 1008#64) + 960#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 1008#64) + 968#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 1008#64) + 976#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 1008#64) + 984#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 1008#64) + 992#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 1008#64) + 1000#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      KTab ∗ stackFrameAt (s0.sp - 1008#64) 304 ∗ memRegion (s0.sp - 1008#64) 8 ∗ memRegion ((s0.sp - 1008#64) + 656#64) 256)
    _ _ h2pc h2run h2al h2sp ((hk2.1 23#5 (by decide)).trans h1x23) ((hk2.1 21#5 (by decide)).trans h1x21)
    h2x0 h2x1 h2x2 ?_)
  · ac_rfl
  intro s3 h3pc h3run h3al h3sp hk3
  rw [rep58]
  refine Harness.Sha2.Sched.pre_eq ?_ (pad s3 (s0.sp - 1008#64) seed h0 h1 h2 h3 h4 h5 h6 h7 0#8 0#16
    ((((s0.sp - 1008#64) + 16#64) ↦ₛ (adc layer tree typ kp w2 w3 ++ vpre bs 35)) ∗ (((s0.sp - 1008#64) + 599#64) ↦ₛ List.replicate 55 0#8) ∗ (bp ↦ₛ bs) ∗
      Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ (((s0.sp - 1008#64) + 8#64) ↦₆₄ out) ∗
      (((s0.sp - 1008#64) + 912#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 1008#64) + 920#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 1008#64) + 928#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 1008#64) + 936#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 1008#64) + 944#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 1008#64) + 952#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 1008#64) + 960#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 1008#64) + 968#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 1008#64) + 976#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 1008#64) + 984#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 1008#64) + 992#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 1008#64) + 1000#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ KTab ∗ stackFrameAt (s0.sp - 1008#64) 304 ∗ memRegion (s0.sp - 1008#64) 8 ∗ memRegion ((s0.sp - 1008#64) + 656#64) 256)
    _ _ h3pc h3run h3al h3sp ((hk3.1 20#5 (by decide)).trans ((hk2.1 20#5 (by decide)).trans h1x20)) ?_)
  · ac_rfl
  intro s4 h4pc h4run h4al h4sp h4x21 h4x19 h4x28 h4st hcv4
  refine Harness.Sha2.Sched.pre_eq ?_ (blk_loop hs (s0.sp - 1008#64) (buf (adc layer tree typ kp w2 w3) bs) [h0, h1, h2, h3, h4, h5, h6, h7]
    (buf_length _ _ hac hbs) rfl
    (((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (bp ↦ₛ bs) ∗ Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ (((s0.sp - 1008#64) + 8#64) ↦₆₄ out) ∗
      (((s0.sp - 1008#64) + 912#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 1008#64) + 920#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 1008#64) + 928#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 1008#64) + 936#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 1008#64) + 944#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 1008#64) + 952#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 1008#64) + 960#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 1008#64) + 968#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 1008#64) + 976#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 1008#64) + 984#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 1008#64) + 992#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 1008#64) + 1000#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ memRegion (s0.sp - 1008#64) 8)
    _ _ 9 0 s4 (by decide) h4pc h4run h4al h4sp h4x21 h4x19 h4x28 (by rw [foldB_zero]; exact h4st) ?_)
  · rw [← buf_cells (s0.sp - 1008#64) _ bs hac hbs]
    ac_rfl
  intro s5 h5pc h5run h5al h5sp h5st hk5
  rw [← hW, hWl, StV_lit] at h5st
  obtain ⟨r25, r24, r23, r22, -, -, -, -⟩ := h5st
  refine Harness.Sha2.Sched.pre_eq ?_ (fin s5 (s0.sp - 1008#64) out t0 t1 t2 t3 o0 o1 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (memRegion ((s0.sp - 1008#64) + 656#64) 256 ∗ (((s0.sp - 1008#64) + 16#64) ↦ₛ buf (adc layer tree typ kp w2 w3) bs) ∗ KTab ∗ stackFrameAt (s0.sp - 1008#64) 304 ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (bp ↦ₛ bs) ∗ Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ memRegion (s0.sp - 1008#64) 8)
    _ _ h5pc h5run h5al h5sp r25 r24 r23 r22 ?_)
  · ac_rfl
  intro s6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 h6pc h6run h6al h6sp hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr27 hr28 hr29 hcv6
  subst hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  refine SepWP.done h6pc h6run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [thashValsSpec]
    rw [frameClose]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ out)
      (sepConj_mono (pointsToBytes_entails_memRegion_of_length (buf_length _ _ hac hbs))
      (sepConj_mono_right (save96 (s0.sp - 1008#64) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))))))))))))))
    rw [result_eq _ _ _ hac hbs, ← hW, hWl, take16, ThashPair16.bytes16, enc32_cells8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · rw [h6sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29,
      hcv6.trans (hk5.2.2.trans (hcv4.trans (hk3.2.2.trans (hk2.2.2.trans hcv1))))⟩

end Harness.Sha2.ThashVals16
