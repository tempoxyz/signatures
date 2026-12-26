/-
`thash16_ok`: `hash::thash::<16>` writes `SHAKE256(PK.seed ‖ ADRS ‖ M, 128)` to its output,
given the `memset` and `memcpy` contracts.
-/
import Harness.Shake.Thash16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Thash16

arm64_proof_prelude

/-- `thash::<16>`: `x0` points to the 16-byte output, `x1` to `PK.seed`, `x2` to the address,
`x3` to the 16-byte input. -/
def thash16Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8)) where
  pre := fun (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = src ∧
      s0.readReg64 (.gpr 2#5) = a ∧ s0.readReg64 (.gpr 3#5) = vp ∧ seed.length = 16 ∧
      v.length = 16⌝ ∗
    memRegion out 16 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗
    Tables2 ∗ rc ∗ stackFrameAt s0.sp 992
  post := fun (out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v) s0 _ =>
    (out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16) ∗
    (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ Tables2 ∗ rc ∗
    stackFrameAt s0.sp 992

/-- Given the `memset` and `memcpy` contracts. -/
def Thash16Ok : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x22b568#64 thash16Spec

/-- `thash`'s 480 bytes (saved registers, the copy, the sponge, scratch) over `start`'s 512. -/
theorem frame992 (sp : BitVec 64) :
    stackFrameAt sp 992 =
      stackFrameAt sp 48 ∗ memRegion (sp - 480#64 + 224#64) 208 ∗
        memRegion (sp - 480#64 + 16#64) 208 ∗ stackFrameAt (sp - 480#64 + 16#64) 16 ∗
        stackFrameAt (sp - 480#64) 512 := by
  rw [show (992 : Nat) = 48 + 944 from rfl, stackFrameAt_split sp 48 944,
    show (944 : Nat) = 208 + 736 from rfl, stackFrameAt_split _ 208 736,
    stackFrameAt_eq_memRegion _ 208,
    show (736 : Nat) = 208 + 528 from rfl, stackFrameAt_split _ 208 528,
    stackFrameAt_eq_memRegion (sp - BitVec.ofNat 64 48 - BitVec.ofNat 64 208) 208,
    show (528 : Nat) = 16 + 512 from rfl, stackFrameAt_split _ 16 512]
  have h1 : sp - BitVec.ofNat 64 48 - BitVec.ofNat 64 208 = sp - 480#64 + 224#64 := by bv_omega
  have h2 : sp - 480#64 + 224#64 - BitVec.ofNat 64 208 = sp - 480#64 + 16#64 := by bv_omega
  have h3 : sp - 480#64 + 16#64 - BitVec.ofNat 64 16 = sp - 480#64 := by bv_omega
  rw [h1, h2, h3]

theorem frame48 (a : BitVec 64) :
    stackFrameAt a 48 = ∃∗ ws : List (BitVec 64), ⌜ws.length = 6⌝ ∗ ((a - 48#64) ↦₆₄* ws) :=
  stackFrameAt_eq_exists_pointsToWords64 a 6

theorem frame16 (a : BitVec 64) :
    stackFrameAt a 16 = ∃∗ ws : List (BitVec 64), ⌜ws.length = 2⌝ ∗ ((a - 16#64) ↦₆₄* ws) :=
  stackFrameAt_eq_exists_pointsToWords64 a 2


theorem addrs (x : BitVec 64) :
    x - 48#64 + 8#64 = x - 40#64 ∧ x - 48#64 + 16#64 = x - 32#64 ∧
    x - 48#64 + 24#64 = x - 24#64 ∧ x - 48#64 + 32#64 = x - 16#64 ∧
    x - 48#64 + 40#64 = x - 8#64 ∧ x - 480#64 + 16#64 - 16#64 = x - 480#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem addrs2 (x : BitVec 64) :
    x - 48#64 = x - 480#64 + 432#64 ∧ x - 40#64 = x - 480#64 + 440#64 ∧
    x - 32#64 = x - 480#64 + 448#64 ∧ x - 24#64 = x - 480#64 + 456#64 ∧
    x - 16#64 = x - 480#64 + 464#64 ∧ x - 8#64 = x - 480#64 + 472#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem bytes16 (x : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8) :
    (x ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) =
     ((x ↦₈ d0) ∗
      ((x + 1#64) ↦₈ d1) ∗
      ((x + 2#64) ↦₈ d2) ∗
      ((x + 3#64) ↦₈ d3) ∗
      ((x + 4#64) ↦₈ d4) ∗
      ((x + 5#64) ↦₈ d5) ∗
      ((x + 6#64) ↦₈ d6) ∗
      ((x + 7#64) ↦₈ d7) ∗
      ((x + 8#64) ↦₈ d8) ∗
      ((x + 9#64) ↦₈ d9) ∗
      ((x + 10#64) ↦₈ d10) ∗
      ((x + 11#64) ↦₈ d11) ∗
      ((x + 12#64) ↦₈ d12) ∗
      ((x + 13#64) ↦₈ d13) ∗
      ((x + 14#64) ↦₈ d14) ∗
      ((x + 15#64) ↦₈ d15)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem sponge16 (x : BitVec 64) (L : Sponge.Lanes) (hL : L.length = 25) (v : BitVec 64) :
    ((x + 16#64) ↦₆₄* L) ∗ ((x + 216#64) ↦₆₄ v) = ((x + 16#64) ↦ₛ unpackL (L ++ [v])) := by
  rw [← sponge_bytes _ L hL v, BitVec.add_assoc]; rfl

theorem byte0 (y : BitVec 64) : y.setWidth 8 = y.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

theorem shift_ext (y : BitVec 64) (n : Nat) : (y >>> n).extractLsb' 0 8 = y.extractLsb' n 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, Nat.add_comm]

theorem byte_ext (y : BitVec 64) (n : Nat) : (y >>> n).setWidth 8 = y.extractLsb' n 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi]

theorem sub464 (x : BitVec 64) : x - 464#64 = x - 480#64 + 16#64 := by bv_omega

theorem words_mem (a : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (h : 8 * ws.length = n)
    (hn : n ≤ 2 ^ 64) : (a ↦₆₄* ws) ⊢ memRegion a n := by
  subst h; exact pointsToWords64_entails_memRegion ws a hn

/-- `thash`'s frame back from its pieces. -/
theorem close992 (x : BitVec 64) (v0 v1 v2 v3 v4 v5 l0 l1 z0 z1 p : BitVec 64)
    (t : List (BitVec 64)) (ht : t.length = 23) (bs : List (BitVec 8)) (hbs : bs.length = 208) :
    (((x + 432#64) ↦₆₄ v0) ∗ ((x + 440#64) ↦₆₄ v1) ∗ ((x + 448#64) ↦₆₄ v2) ∗
      ((x + 456#64) ↦₆₄ v3) ∗ ((x + 464#64) ↦₆₄ v4) ∗ ((x + 472#64) ↦₆₄ v5)) ∗
    (((x + 224#64) ↦₆₄ l0) ∗ ((x + 232#64) ↦₆₄ l1) ∗ ((x + 240#64) ↦₆₄* t) ∗
      ((x + 424#64) ↦₆₄ p)) ∗
    ((x + 16#64) ↦ₛ bs) ∗ ((x ↦₆₄ z0) ∗ ((x + 8#64) ↦₆₄ z1)) ∗
    (stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336) ⊢ stackFrameAt (x + 480#64) 992 := by
  have h6 : ((x + 432#64) ↦₆₄* [v0, v1, v2, v3, v4, v5]) =
      (((x + 432#64) ↦₆₄ v0) ∗ ((x + 440#64) ↦₆₄ v1) ∗ ((x + 448#64) ↦₆₄ v2) ∗
      ((x + 456#64) ↦₆₄ v3) ∗ ((x + 464#64) ↦₆₄ v4) ∗ ((x + 472#64) ↦₆₄ v5)) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
  have hc : ((x + 224#64) ↦₆₄* (l0 :: l1 :: t ++ [p])) =
      (((x + 224#64) ↦₆₄ l0) ∗ ((x + 232#64) ↦₆₄ l1) ∗ ((x + 240#64) ↦₆₄* t) ∗
        ((x + 424#64) ↦₆₄ p)) := by
    rw [List.cons_append, List.cons_append, pointsToWords64_cons, pointsToWords64_cons,
      pointsToWords64_append, ht]
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd, Nat.reduceMul]
  have h2 : (x ↦₆₄* [z0, z1]) = ((x ↦₆₄ z0) ∗ ((x + 8#64) ↦₆₄ z1)) := by
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have hx : x + 480#64 - 480#64 = x := by bv_omega
  have e1 : stackFrameAt (x + 480#64) 48 = memRegion (x + 432#64) 48 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]
    rw [show x + 480#64 - BitVec.ofNat 64 48 = x + 432#64 by bv_omega]
  have e2 : stackFrameAt (x + 16#64) 16 = memRegion x 16 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]
    rw [show x + 16#64 - BitVec.ofNat 64 16 = x by bv_omega]
  have e3 : stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
    rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]
  have e4 : x + 480#64 - 480#64 + 224#64 = x + 224#64 := by rw [hx]
  have e5 : x + 480#64 - 480#64 + 16#64 = x + 16#64 := by rw [hx]
  rw [frame992, e4, e5, hx, e1, e2, e3, ← h6, ← hc, ← h2]
  refine sepConj_mono (words_mem _ _ 48 (by simp) (by decide)) ?_
  refine sepConj_mono (words_mem _ _ 208 (by simp [ht]) (by decide)) ?_
  refine sepConj_mono (pointsToBytes_entails_memRegion_of_length hbs) ?_
  refine sepConj_mono (words_mem _ _ 16 (by simp) (by decide)) ?_
  exact Entails.refl _

set_option maxHeartbeats 16000000 in
theorem thash16_ok : Thash16Ok := by
  unfold Thash16Ok
  intro hms hmc
  have h16 := start16_ok hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, src, a, vp, seed, layer, tree, typ, kp, w2, w3, v⟩ R s0 hpc hrun hpre hal
  simp only [thash16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hseed, hv⟩, hm⟩ := hpre
  rw [frame992, frame48, frame16, memRegion_eq_exists_bytes out 16 (by decide)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨sc, sv, ob, hm⟩ := hm
  have hm2 : s0.mem ⊨ ⌜ob.length = 16⌝ ∗ ⌜sv.length = 6⌝ ∗ ⌜sc.length = 2⌝ ∗
      ((out ↦ₛ ob) ∗ ((s0.sp - 48#64) ↦₆₄* sv) ∗ ((s0.sp - 480#64 + 16#64 - 16#64) ↦₆₄* sc) ∗
       (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ Tables2 ∗ rc ∗
       memRegion (s0.sp - 480#64 + 224#64) 208 ∗ memRegion (s0.sp - 480#64 + 16#64) 208 ∗
       stackFrameAt (s0.sp - 480#64) 512 ∗ R) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  rw [satisfies_pure_sepConj, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm2
  obtain ⟨hob, hsv, hsc, hm⟩ := hm2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
        ob = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
    match ob, hob with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5, sv = [a0, a1, a2, a3, a4, a5] := by
    match sv, hsv with
    | [a0, a1, a2, a3, a4, a5], _ => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩
  obtain ⟨z0, z1, rfl⟩ : ∃ a0 a1, sc = [a0, a1] := by
    match sc, hsc with
    | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  rw [bytes16] at hm
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := addrs s0.sp
  rw [e1, e2, e3, e4, e5, e6] at hm
  -- `pro`: open the frame, call `start::<16>`.
  refine ⟨memRegion (s0.sp - 480#64 + 16#64) 208 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗
      Tables ∗ rc ∗ stackFrameAt (s0.sp - 480#64) 512 ∗
      ((s0.sp - 48#64) ↦₆₄ c0) ∗ ((s0.sp - 40#64) ↦₆₄ c1) ∗ ((s0.sp - 32#64) ↦₆₄ c2) ∗
      ((s0.sp - 24#64) ↦₆₄ c3) ∗ ((s0.sp - 16#64) ↦₆₄ c4) ∗ ((s0.sp - 8#64) ↦₆₄ c5) ∗
      (((out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15)) ∗ (vp ↦ₛ v) ∗ Tables2 ∗ memRegion (s0.sp - 480#64 + 224#64) 208 ∗
       ((s0.sp - 480#64) ↦₆₄ z0) ∗ ((s0.sp - 480#64 + 8#64) ↦₆₄ z1)),
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm, ?_⟩
  clear hm
  refine pro h16 s0 out src a vp seed hseed layer tree typ kp w2 w3 c0 c1 c2 c3 c4 c5 _ _ _
    hpc hrun hal hx0 hx1 hx2 hx3 ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 hk1
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := addrs2 s0.sp
  rw [f0, f1, f2, f3, f4, f5, ← h1sp]
  rw [show s1.sp + 16#64 + 200#64 = s1.sp + 216#64 from by rw [BitVec.add_assoc]; rfl,
    show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s1.sp 176 336]
  have hcode := thash16_hasCode
  wp_sym_steps 3
  have hA0 := result_length seed layer tree typ kp w2 w3
  have hk0 : (result seed layer tree typ kp w2 w3).2 < 136 :=
    Sponge.absorbL_pos _ _ (by decide)
  -- the value loop
  refine sepWP_of_pre_eq ?_ (val_loop v hv 15 _ (s1.sp + 16#64) vp
    (result seed layer tree typ kp w2 w3).1 (result seed layer tree typ kp w2 w3).2 0
    ((src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗
      stackFrameAt (s1.sp - BitVec.ofNat 64 176) 336 ∗
      (((s1.sp + 432#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s1.sp + 440#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s1.sp + 448#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s1.sp + 456#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s1.sp + 464#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s1.sp + 472#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) ∗ ((out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15)) ∗ Tables2 ∗ memRegion (s1.sp + 224#64) 208 ∗
      (s1.sp ↦₆₄ z0) ∗ ((s1.sp + 8#64) ↦₆₄ z1))
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_val, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm] using h1al
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, h20]
  · simp only [wp_norm, h21, h1sp]
  intro sf hpcf hrunf half hspf hx8f hx20f hx21f hkf
  have hspf' := hspf
  simp only [wp_norm, List.drop_zero] at hspf hx8f
  have hst := hspf'.symm.trans hspf
  simp only [List.drop_zero]
  generalize hres : result seed layer tree typ kp w2 w3 = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) v = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the inlined `finish`: copy, pad, permute
  refine sepWP_of_pre_eq ?_ (fin hmc sf fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    ((vp ↦ₛ v) ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗
      stackFrameAt (s1.sp - BitVec.ofNat 64 176) 336 ∗
      (((s1.sp + 432#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s1.sp + 440#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s1.sp + 448#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s1.sp + 456#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s1.sp + 464#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s1.sp + 472#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) ∗ ((out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15)) ∗ Tables2 ∗
      (s1.sp ↦₆₄ z0) ∗ ((s1.sp + 8#64) ↦₆₄ z1))
    _ _ hpcf hrunf half ?_)
  · rw [hspf]; simp only [Inv_val]; rw [hst, ← sponge16 s1.sp fs.1 hA1]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 h2x19 h2regs h2fp h2v
  rw [hkk, hspf]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  have hs2 : s2.sp = s1.sp := by rw [hsp2, hspf]
  have hx19 : s2.readReg64 (.gpr 19#5) = out := by
    rw [h2x19, hkf.1 19#5 (by decide)]; simp only [wp_norm]; exact h19
  -- the squeeze: 16 bytes out
  refine sepWP_of_pre_eq ?_ (out_raw s2 out l0 l1 z0 z1 (s0.readReg64 (.gpr 29#5))
    (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5))
    (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    (((s1.sp + 240#64) ↦₆₄* t) ∗ ((s1.sp + 424#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((s1.sp + 16#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
      (vp ↦ₛ v) ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗
      stackFrameAt (s1.sp - BitVec.ofNat 64 176) 336)
    _ _ hpc2 hrun2 hal2 hx19 ?_)
  · rw [hs2]; ac_rfl
  intro s3 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 z0' z1'
    he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15
    hpc3 hrun3 hsp3 r19 r20 r21 r22 rfp rregs rv
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15
  rw [hs2]
  have hs0 : s0.sp = s1.sp + 480#64 := by rw [h1sp, BitVec.sub_add_cancel]
  refine SepWP.done hpc3 hrun3 ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16 =
        [l0.extractLsb' 0 8, l0.extractLsb' 8 8, l0.extractLsb' 16 8, l0.extractLsb' 24 8, l0.extractLsb' 32 8, l0.extractLsb' 40 8, l0.extractLsb' 48 8, l0.extractLsb' 56 8, l1.extractLsb' 0 8, l1.extractLsb' 8 8, l1.extractLsb' 16 8, l1.extractLsb' 24 8, l1.extractLsb' 32 8, l1.extractLsb' 40 8, l1.extractLsb' 48 8, l1.extractLsb' 56 8] := by
      rw [Sponge.shake256_eq, Sponge.absorbL_append]
      have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) = res :=
        hres
      rw [hr, show (res.1, res.2) = res from rfl] at *
      rw [hfin]
      unfold Sponge.finishRef
      rw [hlt]
      simp [Sponge.sqz, Sponge.byteAt, byte0, shift_ext]
    show _ ⊢ (out ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ v) 16) ∗
      (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ (vp ↦ₛ v) ∗ Tables ∗ Tables2 ∗ rc ∗
      stackFrameAt s0.sp 992
    rw [hs0, hbytes, bytes16]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (close992 s1.sp (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
          (s0.readReg64 (.gpr 19#5)) l0 l1 z0' z1' (BitVec.ofNat 64 fs.2) t ht
          (unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) (by simp [unpackL_length, hA1])))))))))
    ac_rfl
  · rw [hsp3, hs2, hs0]
  · have kk : ∀ r ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5],
        s3.readReg64 (.gpr r) = s0.readReg64 (.gpr r) := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hm : ∀ l : List (BitVec 5), (∀ q ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5], q ∈ l) →
          r ∈ l := fun l hl => hl r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr)
      have h3 := hkf.1 r (hm _ (by decide))
      have h4 := hk1.1 r (hm _ (by decide))
      try simp only [wp_norm] at h3
      rw [rregs r (hm _ (by decide)), h2regs r (hm _ (by decide)), h3, ← h4]
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    have v3 : calleeSavedVRegs s3 = calleeSavedVRegs s0 := by
      have := hkf.2.2
      simp only [wp_norm] at this
      rw [rv, h2v, this, hk1.2.2]
    exact ⟨r19, r20, r21, r22, kk 23#5 (by decide), kk 24#5 (by decide), kk 25#5 (by decide),
      kk 26#5 (by decide), kk 27#5 (by decide), kk 28#5 (by decide), rfp, v3⟩

end Harness.Shake.Thash16
