/-
`xmss_node::<16>`'s leaf (`z = 0`): `wots_pk_gen` inlined, from `0x22513c` to the epilogue.
-/
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Xmss16

arm64_proof_prelude

theorem sepWP_bytes16 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8,
      SepWP Harness.Text.textProg target s ((a ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 16 ∗ R) post := by
  rw [memRegion_eq_exists_bytes a 16 (by decide), sepExists_sepConj_left]
  refine SepWP.exists_elim fun bs => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hbs => ?_
  match bs, hbs with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], _ => exact h c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15


/-- The twelve words at `sp + 16 .. sp + 112` are a 96-byte region. -/
theorem words12_mem (sp w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64) :
    (((sp + 16#64) ↦₆₄ w0) ∗ ((sp + 24#64) ↦₆₄ w1) ∗ ((sp + 32#64) ↦₆₄ w2) ∗ ((sp + 40#64) ↦₆₄ w3) ∗ ((sp + 48#64) ↦₆₄ w4) ∗ ((sp + 56#64) ↦₆₄ w5) ∗ ((sp + 64#64) ↦₆₄ w6) ∗ ((sp + 72#64) ↦₆₄ w7) ∗ ((sp + 80#64) ↦₆₄ w8) ∗ ((sp + 88#64) ↦₆₄ w9) ∗ ((sp + 96#64) ↦₆₄ w10) ∗ ((sp + 104#64) ↦₆₄ w11)) ⊢ memRegion (sp + 16#64) 96 := by
  have h : (((sp + 16#64) ↦₆₄ w0) ∗ ((sp + 24#64) ↦₆₄ w1) ∗ ((sp + 32#64) ↦₆₄ w2) ∗ ((sp + 40#64) ↦₆₄ w3) ∗ ((sp + 48#64) ↦₆₄ w4) ∗ ((sp + 56#64) ↦₆₄ w5) ∗ ((sp + 64#64) ↦₆₄ w6) ∗ ((sp + 72#64) ↦₆₄ w7) ∗ ((sp + 80#64) ↦₆₄ w8) ∗ ((sp + 88#64) ↦₆₄ w9) ∗ ((sp + 96#64) ↦₆₄ w10) ∗ ((sp + 104#64) ↦₆₄ w11)) = ((sp + 16#64) ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
  rw [h, pointsToWords64_eq_pointsToBytes]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length])

theorem sepWP_words12 {target : BitVec 64} {s : State} {R : SepProp}
    {post : State → SepProp → Prop} (sp w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (k : SepWP Harness.Text.textProg target s (memRegion (sp + 16#64) 96 ∗ R) post) :
    SepWP Harness.Text.textProg target s (((sp + 16#64) ↦₆₄ w0) ∗ ((sp + 24#64) ↦₆₄ w1) ∗ ((sp + 32#64) ↦₆₄ w2) ∗ ((sp + 40#64) ↦₆₄ w3) ∗ ((sp + 48#64) ↦₆₄ w4) ∗ ((sp + 56#64) ↦₆₄ w5) ∗ ((sp + 64#64) ↦₆₄ w6) ∗ ((sp + 72#64) ↦₆₄ w7) ∗ ((sp + 80#64) ↦₆₄ w8) ∗ ((sp + 88#64) ↦₆₄ w9) ∗ ((sp + 96#64) ↦₆₄ w10) ∗ ((sp + 104#64) ↦₆₄ w11) ∗ R) post :=
  SepWP.weaken_pre (Entails.trans (Entails.of_eq (by simp only [sepConj_assoc]))
    (sepConj_mono_left (words12_mem sp w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11))) k

/-- The frame's pieces between `sp + 16` and `sp + 784`, coalesced. -/
theorem mem768 (sp : BitVec 64) :
    (memRegion (sp + 16#64) 96 ∗ memRegion (sp + 112#64) 208 ∗ memRegion (sp + 320#64) 16 ∗
      memRegion (sp + 336#64) 28 ∗ memRegion (sp + 364#64) 4 ∗ memRegion (sp + 368#64) 208 ∗
      memRegion (sp + 576#64) 208) = memRegion (sp + 16#64) 768 := by
  rw [show (768 : Nat) = 96 + (208 + (16 + (28 + (4 + (208 + 208))))) from rfl,
    memRegion_split _ 96 _ (by decide), memRegion_split _ 208 (16 + (28 + (4 + (208 + 208)))) (by decide),
    memRegion_split _ 16 _ (by decide), memRegion_split _ 28 _ (by decide),
    memRegion_split _ 4 _ (by decide), memRegion_split _ 208 208 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem leaf (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (ht16 : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c2b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22c290#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 24#5) ↦ₛ wotsH seed sk ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) ((s.readReg64 (.gpr 21#5)).truncate 32)) ∗
         memRegion (s.sp + 16#64) 768 ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
         (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp 992 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ memRegion (s.sp + 16#64) 768 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗
       Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 992 ∗ F) post := by
  wp_reframe [memRegion (s.sp + 576#64) 28, memRegion (s.sp + 16#64) 16, memRegion (s.sp + 32#64) 16,
    memRegion (s.sp + 48#64) 16, memRegion (s.sp + 64#64) 16, memRegion (s.sp + 80#64) 16,
    memRegion (s.sp + 112#64) 208]
  simp only [sepConj_assoc]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [memRegion (s.sp + 16#64) 16]
  refine sepWP_mem16 fun u0 u1 => ?_
  wp_reframe [memRegion (s.sp + 32#64) 16]
  refine sepWP_mem16 fun t0 t1 => ?_
  wp_reframe [memRegion (s.sp + 48#64) 16]
  refine sepWP_mem16 fun t2 t3 => ?_
  wp_reframe [memRegion (s.sp + 64#64) 16]
  refine sepWP_mem16 fun t4 t5 => ?_
  wp_reframe [memRegion (s.sp + 80#64) 16]
  refine sepWP_mem16 fun t6 t7 => ?_
  rw [f992]
  refine SepWP.weaken_pre ?_ (lset h16 s seed hseed o0 o1 o2 o3 o4 o5 u0 u1 t0 t1 t2 t3 t4 t5 t6 t7
    (memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
     stackFrameAt (s.sp - 512#64) 480 ∗ memRegion (s.sp + 604#64) 180 ∗
     memRegion (s.sp + 96#64) 16 ∗ memRegion (s.sp + 320#64) 256 ∗ F)
    target post hpc hrun hal ?_)
  · sep_entail
  intro s1 hpc1 hrun1 hal1 hsp1 hR1 h271 hv1
  wp_reframe [At (s.sp + 576#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
    1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre ?_ (cloop hmc h16 ht16 seed sk hseed hsk (s.readReg64 (.gpr 20#5))
    (s.readReg64 (.gpr 1#5)) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
    ((s.readReg64 (.gpr 21#5)).truncate 32) 34 s1 0
    (((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ memRegion (s.sp + 96#64) 16 ∗
     memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ memRegion (s.sp + 364#64) 4 ∗ F)
    target post (by decide) hpc1 hrun1 hal1 hR1 (by rw [h271]) ?_)
  · rw [hsp1]; simp only [InvC]
    rw [f992, show pkSt seed sk ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5))
      ((s.readReg64 (.gpr 21#5)).truncate 32) 0 = result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
      (s.readReg64 (.gpr 23#5)) 1#32 ((s.readReg64 (.gpr 21#5)).truncate 32) 0#32 0#32 from rfl]
    sep_entail
  intro s2 hpc2 hrun2 hal2 hsp2 hR2 hv2
  simp only [InvC]
  generalize hL : (s.readReg64 (.gpr 22#5)).truncate 32 = L at *
  generalize hI : (s.readReg64 (.gpr 21#5)).truncate 32 = I at *
  have hA35 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1.length = 25 :=
    Sponge.absorbL_length _ _ (result_length _ _ _ _ _ _ _)
  have hk35 : (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2 < 136 :=
    Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))
  have hkk : (BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2).toNat =
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs2 : s2.sp = s.sp := by rw [hsp2, hsp1]
  rw [hsp1]
  refine SepWP.weaken_pre ?_ (lfin hmc s2 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1 hA35
    (BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2) (by rw [hkk]; exact hk35)
    (memRegion (s.sp + 320#64) 16 ∗ memRegion (s.sp + 336#64) 28 ∗ memRegion (s.sp + 368#64) 208 ∗
     ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5)) ∗ TabS s.sp ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
     (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ stackFrameAt (s.sp - 512#64) 480 ∗
     ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ memRegion (s.sp + 96#64) 16 ∗
     memRegion (s.readReg64 (.gpr 24#5)) 16 ∗ memRegion (s.sp + 364#64) 4 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · rw [hs2, ← sponge_bytes _ _ hA35, f992, f512,
      show s.sp + 112#64 + 200#64 = s.sp + 312#64 from by rw [BitVec.add_assoc]; rfl]
    sep_entail
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hs2]
  have hA2 : (Ref.keccakF (Sponge.pad (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA35])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  wp_reframe [memRegion (s.readReg64 (.gpr 24#5)) 16]
  refine sepWP_bytes16 fun c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => ?_
  rw [Thash16.bytes16]
  wp_reframe [memRegion (s.sp + 96#64) 16]
  refine sepWP_mem16 fun z0 z1 => ?_
  refine SepWP.weaken_pre ?_ (lout s3 (s.readReg64 (.gpr 24#5)) l0 l1 z0 z1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    (((s.sp + 592#64) ↦₆₄* t) ∗
     ((s.sp + 776#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2) ∗
     ((s.sp + 112#64) ↦ₛ unpackL ((pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1 ++
        [BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2])) ∗
     rc ∗ stackFrameAt s.sp 176 ∗
     memRegion (s.sp + 320#64) 16 ∗ memRegion (s.sp + 336#64) 28 ∗ memRegion (s.sp + 368#64) 208 ∗
     ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5)) ∗ (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
     (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗ Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ stackFrameAt (s.sp - 512#64) 480 ∗
     memRegion (s.sp + 364#64) 4 ∗ F)
    target post hpc3 hrun3 hal3 ?_)
  · rw [hsp3, hs2]; sep_entail
  intro s4 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 z0' z1' hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hpc4 hrun4 hal4 hsp4 hk4
  subst hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  have hbytes : wotsH seed sk L (s.readReg64 (.gpr 23#5)) I = [l0.extractLsb' 0 8, l0.extractLsb' 8 8, l0.extractLsb' 16 8, l0.extractLsb' 24 8, l0.extractLsb' 32 8, l0.extractLsb' 40 8, l0.extractLsb' 48 8, l0.extractLsb' 56 8, l1.extractLsb' 0 8, l1.extractLsb' 8 8, l1.extractLsb' 16 8, l1.extractLsb' 24 8, l1.extractLsb' 32 8, l1.extractLsb' 40 8, l1.extractLsb' 48 8, l1.extractLsb' 56 8] := by
    rw [wotsH, Sponge.shake256_eq, Sponge.absorbL_append]
    show Sponge.finishRef (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1
      (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2 16 = _
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, byte0, shift_ext]
  have hs3 : s3.sp = s.sp := by rw [hsp3, hs2]
  rw [hs3]
  wp_reframe [(s.sp + 576#64) ↦₆₄ l0, (s.sp + 584#64) ↦₆₄ l1, (s.sp + 592#64) ↦₆₄* t,
    (s.sp + 776#64) ↦₆₄ BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2]
  rw [sponge576 _ _ _ _ _ ht23]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht23])) ?_
  wp_reframe [(s.sp + 112#64) ↦ₛ unpackL ((pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).1 ++
        [BitVec.ofNat 64 (pkSt seed sk L (s.readReg64 (.gpr 23#5)) I 35).2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA35])) ?_
  try simp only [TabS]
  wp_reframe [(s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 24#5), (s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 1#5),
    (s.sp + 32#64) ↦₆₄ 0#64, (s.sp + 40#64) ↦₆₄ 0xfffffffffffffff8#64,
    (s.sp + 48#64) ↦₆₄ 0xffffffffffffffe0#64, (s.sp + 56#64) ↦₆₄ 0xffffffffffffffd8#64,
    (s.sp + 64#64) ↦₆₄ 0xffffffffffffffd0#64, (s.sp + 72#64) ↦₆₄ 0xffffffffffffffc8#64,
    (s.sp + 80#64) ↦₆₄ 0xfffffffffffffff0#64, (s.sp + 88#64) ↦₆₄ 0xffffffffffffffe8#64,
    (s.sp + 96#64) ↦₆₄ z0', (s.sp + 104#64) ↦₆₄ z1']
  refine atom_weaken (words12_mem s.sp _ _ _ _ _ _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s.sp + 16#64) 96, memRegion (s.sp + 112#64) 208,
    memRegion (s.sp + 320#64) 16, memRegion (s.sp + 336#64) 28, memRegion (s.sp + 364#64) 4,
    memRegion (s.sp + 368#64) 208, memRegion (s.sp + 576#64) 208]
  rw [mem768]
  refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (by rw [hsp4, hs3])
    (by rw [hk4.2.2, hk3.2.2, hv2, hv1]))
  rw [hbytes, Thash16.bytes16, f992, f512]
  simp only [Tables, Thash16.Tables2]
  ac_rfl

end Harness.Shake.Xmss16
