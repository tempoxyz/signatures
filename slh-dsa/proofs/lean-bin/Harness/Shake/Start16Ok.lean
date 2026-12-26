/-
`start16_ok`: `hash::start::<16>` meets `start16Spec`, given the `memset` and `memcpy` contracts.
-/
import Harness.Shake.Start16Top
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps

namespace Harness.Shake.Start16

arm64_proof_prelude

theorem addrs (x : BitVec 64) :
    (x - 64#64 - 32#64 + 8#64 + 8#64 + 8#64 = x - 336#64 + 264#64) ∧
    (x - 64#64 - 32#64 + 8#64 + 8#64 = x - 336#64 + 256#64) ∧
    (x - 64#64 - 32#64 + 8#64 = x - 336#64 + 248#64) ∧
    (x - 64#64 - 32#64 = x - 336#64 + 240#64) ∧
    (x - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = x - 8#64) ∧
    (x - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = x - 16#64) ∧
    (x - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = x - 24#64) ∧
    (x - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 = x - 32#64) ∧
    (x - 64#64 + 8#64 + 8#64 + 8#64 = x - 40#64) ∧
    (x - 64#64 + 8#64 + 8#64 = x - 48#64) ∧
    (x - 64#64 + 8#64 = x - 56#64) ∧
    (x - 304#64 - 32#64 + 8#64 + 8#64 + 8#64 = x - 336#64 + 24#64) ∧
    (x - 304#64 - 32#64 + 8#64 + 8#64 = x - 336#64 + 16#64) ∧
    (x - 304#64 - 32#64 + 8#64 = x - 336#64 + 8#64) ∧
    (x - 304#64 - 32#64 = x - 336#64) ∧
    (x - 304#64 = x - 336#64 + 32#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;> bv_omega


theorem addrs2 (x : BitVec 64) :
    x - 64#64 = x - 336#64 + 272#64 ∧ x - 56#64 = x - 336#64 + 280#64 ∧
    x - 48#64 = x - 336#64 + 288#64 ∧ x - 40#64 = x - 336#64 + 296#64 ∧
    x - 32#64 = x - 336#64 + 304#64 ∧ x - 24#64 = x - 336#64 + 312#64 ∧
    x - 16#64 = x - 336#64 + 320#64 ∧ x - 8#64 = x - 336#64 + 328#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem zero_bytes' (x : BitVec 64) :
    ((x + 32#64) ↦ₛ List.replicate 208 0#8) =
      ((x + 32#64) ↦₆₄* Sponge.zeroLanes) ∗ ((x + 232#64) ↦₆₄ 0#64) := by
  rw [zero_bytes, BitVec.add_assoc]; rfl

theorem sponge_bytes' (x : BitVec 64) (L : Sponge.Lanes) (hL : L.length = 25) (v : BitVec 64) :
    ((x + 32#64) ↦₆₄* L) ∗ ((x + 232#64) ↦₆₄ v) = ((x + 32#64) ↦ₛ unpackL (L ++ [v])) := by
  rw [← sponge_bytes _ L hL v, BitVec.add_assoc]; rfl

theorem bytesOf_length (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    (bytesOf layer tree typ kp w2 w3).length = 32 := by
  simp [bytesOf, unpack32]

theorem result_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) : (result seed layer tree typ kp w2 w3).1.length = 25 :=
  Sponge.absorbL_length _ _ rfl

/-- The frame `start` returns: saved registers, address buffer, sponge, scratch, `permute`'s. -/
theorem frame_close (x : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 u0 u1 u2 u3 : BitVec 64)
    (cs bs : List (BitVec 8)) (hcs : cs.length = 32) (hbs : bs.length = 208) :
    (((x + 272#64) ↦₆₄ v0) ∗ ((x + 280#64) ↦₆₄ v1) ∗ ((x + 288#64) ↦₆₄ v2) ∗
      ((x + 296#64) ↦₆₄ v3) ∗ ((x + 304#64) ↦₆₄ v4) ∗ ((x + 312#64) ↦₆₄ v5) ∗
      ((x + 320#64) ↦₆₄ v6) ∗ ((x + 328#64) ↦₆₄ v7)) ∗ ((x + 240#64) ↦ₛ cs) ∗
    ((x + 32#64) ↦ₛ bs) ∗
    ((x ↦₆₄ u0) ∗ ((x + 8#64) ↦₆₄ u1) ∗ ((x + 16#64) ↦₆₄ u2) ∗ ((x + 24#64) ↦₆₄ u3)) ∗
    stackFrameAt x 176 ⊢ stackFrameAt (x + 336#64) 512 := by
  have h8 : ((x + 272#64) ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7]) =
      (((x + 272#64) ↦₆₄ v0) ∗ ((x + 280#64) ↦₆₄ v1) ∗ ((x + 288#64) ↦₆₄ v2) ∗
      ((x + 296#64) ↦₆₄ v3) ∗ ((x + 304#64) ↦₆₄ v4) ∗ ((x + 312#64) ↦₆₄ v5) ∗
      ((x + 320#64) ↦₆₄ v6) ∗ ((x + 328#64) ↦₆₄ v7)) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
  have h4 : (x ↦₆₄* [u0, u1, u2, u3]) =
      ((x ↦₆₄ u0) ∗ ((x + 8#64) ↦₆₄ u1) ∗ ((x + 16#64) ↦₆₄ u2) ∗ ((x + 24#64) ↦₆₄ u3)) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
  have e1 : stackFrameAt (x + 336#64) 64 = memRegion (x + 272#64) 64 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]; congr 1; bv_omega
  have e2 : stackFrameAt (x + 336#64 - 64#64) 32 = memRegion (x + 240#64) 32 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]; congr 1; bv_omega
  have e3 : x + 336#64 - 304#64 = x + 32#64 := by bv_omega
  have e4 : stackFrameAt (x + 32#64) 32 = memRegion x 32 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]; congr 1; bv_omega
  have e5 : x + 336#64 - 336#64 = x := by bv_omega
  rw [frame_split, e1, e2, e3, e4, e5, ← h8, ← h4]
  refine sepConj_mono (pointsToWords64_entails_memRegion _ _ (by simp)) ?_
  refine sepConj_mono (pointsToBytes_entails_memRegion_of_length hcs) ?_
  refine sepConj_mono (pointsToBytes_entails_memRegion_of_length hbs) ?_
  refine sepConj_mono (pointsToWords64_entails_memRegion _ _ (by simp)) ?_
  exact Entails.refl _

set_option maxHeartbeats 16000000 in
theorem start16_ok : Start16Ok := by
  unfold Start16Ok
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, src, a, seed, layer, tree, typ, kp, w2, w3⟩ R s0 hpc hrun hpre hal
  simp only [start16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hseed⟩, hm⟩ := hpre
  rw [frame_split, frame64, frame32, frame32] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨sc, ab, top, hm⟩ := hm
  have hm2 : s0.mem ⊨ ⌜top.length = 8⌝ ∗ ⌜ab.length = 4⌝ ∗ ⌜sc.length = 4⌝ ∗
      (((s0.sp - 64#64) ↦₆₄* top) ∗ ((s0.sp - 64#64 - 32#64) ↦₆₄* ab) ∗
       memRegion (s0.sp - 304#64) 208 ∗ ((s0.sp - 304#64 - 32#64) ↦₆₄* sc) ∗
       stackFrameAt (s0.sp - 336#64) 176 ∗ memRegion out 208 ∗ (src ↦ₛ seed) ∗
       At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ R) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  rw [satisfies_pure_sepConj, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm2
  obtain ⟨htop, hab, hsc, hm⟩ := hm2
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ : ∃ a b c d e f g h, top = [a, b, c, d, e, f, g, h] := by
    match top, htop with
    | [a, b, c, d, e, f, g, h], _ => exact ⟨a, b, c, d, e, f, g, h, rfl⟩
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ a b c d, ab = [a, b, c, d] := by
    match ab, hab with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ a b c d, sc = [a, b, c, d] := by
    match sc, hsc with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp] at hm
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := addrs s0.sp
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] at hm
  rw [pointsTo64_split32_at (s0.sp - 336#64) 240#64] at hm
  rw [pointsTo64_split32_at (s0.sp - 336#64) 248#64] at hm
  rw [pointsTo64_split32_at (s0.sp - 336#64) 256#64] at hm
  rw [pointsTo64_split32_at (s0.sp - 336#64) 264#64] at hm
  simp only [BitVec.reduceAdd] at hm
  -- `pro`: open the frame, save registers, zero the sponge.
  refine ⟨memRegion (s0.sp - 336#64 + 32#64) 208 ∗
      ((s0.sp - 64#64) ↦₆₄ t0) ∗ ((s0.sp - 56#64) ↦₆₄ t1) ∗ ((s0.sp - 48#64) ↦₆₄ t2) ∗
      ((s0.sp - 40#64) ↦₆₄ t3) ∗ ((s0.sp - 32#64) ↦₆₄ t4) ∗ ((s0.sp - 24#64) ↦₆₄ t5) ∗
      ((s0.sp - 16#64) ↦₆₄ t6) ∗ ((s0.sp - 8#64) ↦₆₄ t7) ∗
      (((s0.sp - 336#64 + 240#64) ↦₃₂ BitVec.truncate 32 b0) ∗
       ((s0.sp - 336#64 + 244#64) ↦₃₂ BitVec.extractLsb' 32 32 b0) ∗
       ((s0.sp - 336#64 + 248#64) ↦₃₂ BitVec.truncate 32 b1) ∗
       ((s0.sp - 336#64 + 252#64) ↦₃₂ BitVec.extractLsb' 32 32 b1) ∗
       ((s0.sp - 336#64 + 256#64) ↦₃₂ BitVec.truncate 32 b2) ∗
       ((s0.sp - 336#64 + 260#64) ↦₃₂ BitVec.extractLsb' 32 32 b2) ∗
       ((s0.sp - 336#64 + 264#64) ↦₃₂ BitVec.truncate 32 b3) ∗
       ((s0.sp - 336#64 + 268#64) ↦₃₂ BitVec.extractLsb' 32 32 b3) ∗
       rc ∗ stackFrameAt (s0.sp - 336#64) 176 ∗
       (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗
       ((s0.sp - 336#64) ↦₆₄ u0) ∗ ((s0.sp - 336#64 + 8#64) ↦₆₄ u1) ∗
       ((s0.sp - 336#64 + 16#64) ↦₆₄ u2) ∗ ((s0.sp - 336#64 + 24#64) ↦₆₄ u3) ∗
       memRegion out 208),
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm, ?_⟩
  clear hm
  refine pro hms s0 out src a t0 t1 t2 t3 t4 t5 t6 t7 _ _ _ hpc hrun hal hx0 hx1 hx2 ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 h22 hk1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := addrs2 s0.sp
  rw [c0, c1, c2, c3, c4, c5, c6, c7, ← h1sp, zero_bytes']
  have hs0 : s0.sp = s1.sp + 336#64 := by rw [h1sp, BitVec.sub_add_cancel]
  -- `mid`: absorb `PK.seed ‖ ADRS`.
  refine sepWP_of_pre_eq ?_ (mid s1 seed hseed src a layer tree typ kp w2 w3 u0 u1 u2 u3
    (BitVec.truncate 32 b0) (BitVec.extractLsb' 32 32 b0) (BitVec.truncate 32 b1)
    (BitVec.extractLsb' 32 32 b1) (BitVec.truncate 32 b2) (BitVec.extractLsb' 32 32 b2)
    (BitVec.truncate 32 b3) (BitVec.extractLsb' 32 32 b3)
    ((((s1.sp + 272#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s1.sp + 280#64) ↦₆₄ t1) ∗
      ((s1.sp + 288#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      ((s1.sp + 296#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      ((s1.sp + 304#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      ((s1.sp + 312#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      ((s1.sp + 320#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      ((s1.sp + 328#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) ∗ memRegion out 208)
    _ _ h1pc h1run h1al h20 h21 (by rw [h22, h1sp]) ?_)
  · simp only [Rest]; ac_rfl
  intro sf u0' u1' u2' u3' hpcf hrunf half hspf hkm
  have hL := result_length seed layer tree typ kp w2 w3
  have hx19 : sf.readReg64 (.gpr 19#5) = out := (hkm.1 19#5 (by decide)).trans h19
  -- `epi`: copy the sponge out, restore registers, return.
  refine sepWP_of_pre_eq ?_ (epi hmc sf s1.sp out
    (unpackL ((result seed layer tree typ kp w2 w3).1 ++
      [BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2]))
    (by rw [unpackL_length, List.length_append, hL]; rfl)
    (s0.readReg64 (.gpr 29#5)) t1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 23#5))
    (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 19#5))
    (((s1.sp + 240#64) ↦ₛ bytesOf layer tree typ kp w2 w3) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
      (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗
      ((s1.sp ↦₆₄ u0') ∗ ((s1.sp + 8#64) ↦₆₄ u1') ∗ ((s1.sp + 16#64) ↦₆₄ u2') ∗
        ((s1.sp + 24#64) ↦₆₄ u3')))
    _ _ hpcf hrunf half hspf hx19 ?_)
  · rw [← sponge_bytes' _ _ hL]; simp only [Rest]; ac_rfl
  intro s' hpc' hrun' hsp' r19 r20 r21 r22 r23 rfp rk rv
  refine SepWP.done hpc' hrun' ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · show _ ⊢ (out ↦₆₄* (result seed layer tree typ kp w2 w3).1) ∗
      ((out + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2) ∗
      (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt s0.sp 512
    rw [hs0]
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _))
    rw [sponge_bytes _ _ hL]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (frame_close s1.sp
        (s0.readReg64 (.gpr 29#5)) t1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 23#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)) u0' u1' u2' u3' (bytesOf layer tree typ kp w2 w3)
        (unpackL ((result seed layer tree typ kp w2 w3).1 ++
          [BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2]))
        (bytesOf_length layer tree typ kp w2 w3) (by simp [unpackL_length, hL])))))))
    ac_rfl
  · rw [hsp', hs0]
  · have k24 := (rk 24#5 (by decide)).trans ((hkm.1 24#5 (by decide)).trans (hk1.1 24#5 (by decide)))
    have k25 := (rk 25#5 (by decide)).trans ((hkm.1 25#5 (by decide)).trans (hk1.1 25#5 (by decide)))
    have k26 := (rk 26#5 (by decide)).trans ((hkm.1 26#5 (by decide)).trans (hk1.1 26#5 (by decide)))
    have k27 := (rk 27#5 (by decide)).trans ((hkm.1 27#5 (by decide)).trans (hk1.1 27#5 (by decide)))
    have k28 := (rk 28#5 (by decide)).trans ((hkm.1 28#5 (by decide)).trans (hk1.1 28#5 (by decide)))
    exact ⟨r19, r20, r21, r22, r23, k24, k25, k26, k27, k28, rfp,
      rv.trans (hkm.2.2.trans hk1.2.2)⟩

end Harness.Shake.Start16
