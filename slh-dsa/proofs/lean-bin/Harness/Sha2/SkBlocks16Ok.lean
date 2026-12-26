/-
`skb_ok`: `sk_blocks::<16>` (0x217f2c) meets `skbSpec`, given the `memset`, `memcpy` and
`chain` contracts.
-/
import Harness.Sha2.SkBlocks16Frame
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16 Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 100000 in
theorem skb_ok (hms : MemsetOk) (hmc : MemcpyOk)
    (hch : subroutine_ok Harness.Text.textProg 0x2185f0#64 Harness.Sha2.Chain16.chainSpec) :
    subroutine_ok Harness.Text.textProg 0x217f2c#64 Harness.Sha2.Kg16.skbSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, skp, seed, a, sk, st, layer, tree, typ, kp, w2, w3⟩ R s0 hpc hrun hpre hal
  simp only [skbSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hsk, hst⟩, hm⟩ := hpre
  rw [frame_eq, buf_eq] at hm
  simp (config := {maxSteps := 20000000}) only [memRegion_eight, memRegion_four, sepExists_sepConj_left,
    sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, p, b7, b6, b5, b4, b3, b2, b1, b0, c104, c100, u96, q7, q6, q5, q4, q3, q2, q1, q0, c24, c16, c8, u0, hm⟩ := hm
  -- prologue: save registers, open the frame, zero blocks 0 and 1.
  refine ⟨_, ?_, proA hms s0 out skp seed a tree layer kp e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 p c8 c16 c24 c104
    b0 b1 b2 b3 b4 b5 b6 b7 c100
    (stackFrameAt (s0.sp - 4496#64) 816 ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ ((s0.sp - 4496#64 + 32#64) ↦₆₄ q0) ∗ ((s0.sp - 4496#64 + 40#64) ↦₆₄ q1) ∗ ((s0.sp - 4496#64 + 48#64) ↦₆₄ q2) ∗ ((s0.sp - 4496#64 + 56#64) ↦₆₄ q3) ∗ ((s0.sp - 4496#64 + 64#64) ↦₆₄ q4) ∗ ((s0.sp - 4496#64 + 72#64) ↦₆₄ q5) ∗ ((s0.sp - 4496#64 + 80#64) ↦₆₄ q6) ∗ ((s0.sp - 4496#64 + 88#64) ↦₆₄ q7) ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ KTab ∗ Harness.Adrs.Tables ∗ Zeros ∗ Ones ∗ memRegion out 4288) _ _ hpc hrun hal hx0 hx1 hx2 hx3 ?_⟩
  · exact Satisfies.mono (Entails.of_eq (by simp only [Ad]; ac_rfl)) hm
  intro s1 h1pc h1run h1al h1sp h1x19 h1x26 h1x25 h1v
  -- zero blocks 2..66.
  refine msAll hms s1 (s0.sp - 4496#64 + 112#64) _ _ _ h1pc h1run h1al h1x19 ?_
  intro s2 h2pc h2run h2al h2sp hk2
  have h2sp' : s2.sp = (s0.sp - 4496#64) := h2sp.trans h1sp
  -- tree and key-pair bytes.
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (prep s2 tree kp q0 q1 q2 q3 q4 q5 q6 q7
    (Z (s0.sp - 4496#64 + 112#64) 67 ∗ SvS s0 ∗ Loc (s0.sp - 4496#64) seed a out skp layer ∗ (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗ stackFrameAt (s0.sp - 4496#64) 816 ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ KTab ∗ Zeros ∗ Ones ∗ memRegion out 4288) _ _ h2pc h2run h2al ((hk2.1 26#5 (by decide)).trans h1x26) ((hk2.1 25#5 (by decide)).trans h1x25) ?_)
  · rw [h2sp']; ac_rfl
  intro s3 c32 c40 c48 c56 c64 c72 c80 c88 h3pc h3run h3al h3sp h3x27 h3x28 b25 b21 b19 b29 b20 b26 b23 b22
    e80 e32 e48 e64 h3v
  have h3sp' : s3.sp = (s0.sp - 4496#64) := h3sp.trans h2sp'
  -- the 35 PRF input blocks.
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (loop hmc hms (s0.sp - 4496#64) tree skp layer kp sk hsk c32 c40 c48 c56 c64 c72 c80 c88
    e80 e32 e48 e64 35 0 s3 (Harness.Adrs.Tables ∗ ((s0.sp - 4496#64 + 112#64 + 2240#64) ↦ₛ List.replicate 2048 0#8) ∗ SvS s0 ∗ ((s0.sp - 4496#64 + 8#64) ↦₆₄ seed) ∗ ((s0.sp - 4496#64 + 16#64) ↦₆₄ a) ∗ ((s0.sp - 4496#64 + 24#64) ↦₆₄ out) ∗ (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗ stackFrameAt (s0.sp - 4496#64) 816 ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ KTab ∗ Zeros ∗ Ones ∗ memRegion out 4288) _ _ rfl (by decide) h3pc h3run h3al h3sp' (by rw [h3x27]) (by rw [h3x28])
    b25 b21 b19 b29 b20 b26 b23 b22 ?_)
  · rw [h2sp', z67 (s0.sp - 4496#64 + 112#64) (skBlk layer tree kp sk)]; simp only [QC, Loc]; ac_rfl
  intro s4 h4pc h4run h4al h4sp hk4
  -- the 35 chains.
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (tailA hch s4 (s0.sp - 4496#64) seed st hst (skIn layer tree kp sk) (skIn_length layer tree kp sk hsk)
    (QC (s0.sp - 4496#64) c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗ Harness.Adrs.Tables ∗ ((s0.sp - 4496#64 + 112#64 + 2240#64) ↦ₛ List.replicate 2048 0#8) ∗ SvS s0 ∗ ((s0.sp - 4496#64 + 16#64) ↦₆₄ a) ∗ ((s0.sp - 4496#64 + 24#64) ↦₆₄ out) ∗ (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ memRegion out 4288) _ _ h4pc h4run h4al h4sp ?_)
  · ac_rfl
  intro s5 h5pc h5run h5al h5sp h5v
  -- the caller's type byte.
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (tailB1 s5 (s0.sp - 4496#64) h5sp a out (typ.extractLsb' 0 8) ((5#32 : BitVec 32).extractLsb' 0 8)
    (((s0.sp - 4496#64 + 8#64) ↦₆₄ seed) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ TBr (s0.sp - 4496#64 + 112#64) (preA layer tree) (fun i => postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i)) 35 ∗ Zeros ∗ Ones ∗ KTab ∗ stackFrameAt (s0.sp - 4496#64) 816 ∗ QC (s0.sp - 4496#64) c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗ Harness.Adrs.Tables ∗ ((s0.sp - 4496#64 + 112#64 + 2240#64) ↦ₛ List.replicate 2048 0#8) ∗ SvS s0 ∗ (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ ((a + 12#64 + 1#64) ↦₈ typ.extractLsb' 8 8) ∗ ((a + 12#64 + 2#64) ↦₈ typ.extractLsb' 16 8) ∗ ((a + 12#64 + 3#64) ↦₈ typ.extractLsb' 24 8) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ memRegion out 4288) _ _ h5pc h5run h5al ?_)
  · rw [chain_eq st layer tree kp sk hsk, blocks_cells, tbb_by, pointsTo32_split8 (a + 12#64) typ]; ac_rfl
  intro s6 h6pc h6run h6al h6sp h6x0 h6x1 h6x2 hk6
  -- copy to out, restore, return.
  have hbs : (skRes st layer tree typ kp sk ++ List.replicate 2048 0#8).length = 4288 := by
    rw [List.length_append, skRes_length, List.length_replicate]
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (tailB2 hmc s6 (s0.sp - 4496#64) h6sp out (skRes st layer tree typ kp sk ++ List.replicate 2048 0#8) hbs
    (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (((s0.sp - 4496#64 + 16#64) ↦₆₄ a) ∗ ((s0.sp - 4496#64 + 24#64) ↦₆₄ out) ∗ ((a + 12#64) ↦₈ typ.extractLsb' 0 8) ∗ ((s0.sp - 4496#64 + 8#64) ↦₆₄ seed) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ Zeros ∗ Ones ∗ KTab ∗ stackFrameAt (s0.sp - 4496#64) 816 ∗ QC (s0.sp - 4496#64) c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗ Harness.Adrs.Tables ∗ (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗ ((s0.sp - 4496#64) ↦₆₄ u0) ∗ ((s0.sp - 4496#64 + 96#64) ↦₃₂ u96) ∗ ((a + 12#64 + 1#64) ↦₈ typ.extractLsb' 8 8) ∗ ((a + 12#64 + 2#64) ↦₈ typ.extractLsb' 16 8) ∗ ((a + 12#64 + 3#64) ↦₈ typ.extractLsb' 24 8) ∗ ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3)) _ _ h6pc h6run h6al h6x0 h6x1 h6x2 ?_)
  · rw [pointsToBytes_append, skRes_length, skres_eq, blocks_cells, tbb_by, svt_eq]; simp only [SvS]; ac_rfl
  intro s7 h7pc h7run h7al h7sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 rfp h7v
  refine SepWP.done h7pc h7run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [skbSpec]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (frame_close s0.sp u0 seed a out c32 c40 c48 c56 c64 c72 c80 c88 skp u96 layer _ hbs
        (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))))))))))
    rw [svt_eq]
    simp only [Ad, QC, Sv]
    rw [pointsTo32_split8 (a + 12#64) typ]
    ac_rfl
  · rw [h7sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, rfp, h7v.trans (hk6.2.2.trans (h5v.trans (hk4.2.2.trans (h3v.trans (hk2.2.2.trans h1v)))))⟩

end Harness.Sha2.SkBlocks16
