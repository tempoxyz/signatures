/-
`thash_pair_ok`: SHA2 `thash_pair::<16>` (0x219664) meets `thashPairSpec`, given the `memset`
contract: `out ← Trunc_16 (compress st (pair_block (ADRSc ‖ left ‖ right)))`.
-/
import Harness.Sha2.ThashPair16Spec
import Harness.Sha2.ThashPair16Pro1
import Harness.Sha2.ThashPair16Pro2
import Harness.Sha2.ThashPair16Sched
import Harness.Sha2.ThashPair16Fin
import Harness.Sha2.SchedOk
import Harness.Sha2.SchedLoads
import Harness.Sha2.Sha256FromOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashPair16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-! ## Frame, output and inputs as cells -/

theorem frame416 (sp : BitVec 64) :
    stackFrameAt sp 416 = memRegion (sp - 416#64) 8 ∗ memRegion (sp - 416#64 + 8#64) 120 ∗
      memRegion (sp - 416#64 + 128#64) 192 ∗ memRegion (sp - 416#64 + 320#64) 96 := by
  rw [stackFrameAt_eq_memRegion sp 416 (by decide),
    memRegion_split_le _ 8 416 (by decide) (by decide),
    memRegion_split_le (_ + _) 120 (416 - 8) (by decide) (by decide),
    memRegion_split_le (_ + _) 192 (416 - 8 - 120) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells120 (a : BitVec 64) :
    memRegion a 120 = ∃∗ y0, ∃∗ y1, ∃∗ y2, ∃∗ y3, ∃∗ y4, ∃∗ y5, ∃∗ y6, ∃∗ y7, ∃∗ y8, ∃∗ y9, ∃∗ y10, ∃∗ y11, ∃∗ y12, ∃∗ y13, ∃∗ y14, 
      (a ↦₆₄ y0) ∗ ((a + 8#64) ↦₆₄ y1) ∗ ((a + 16#64) ↦₆₄ y2) ∗ ((a + 24#64) ↦₆₄ y3) ∗ ((a + 32#64) ↦₆₄ y4) ∗ ((a + 40#64) ↦₆₄ y5) ∗ ((a + 48#64) ↦₆₄ y6) ∗ ((a + 56#64) ↦₆₄ y7) ∗ ((a + 64#64) ↦₆₄ y8) ∗ ((a + 72#64) ↦₆₄ y9) ∗ ((a + 80#64) ↦₆₄ y10) ∗ ((a + 88#64) ↦₆₄ y11) ∗ ((a + 96#64) ↦₆₄ y12) ∗ ((a + 104#64) ↦₆₄ y13) ∗ ((a + 112#64) ↦₆₄ y14) := by
  rw [memRegion_uncons _ (n := 120) (by decide) (by decide), show (120 : Nat) - 8 = 112 from rfl,
    memRegion_uncons _ (n := 112) (by decide) (by decide), show (112 : Nat) - 8 = 104 from rfl,
    memRegion_uncons _ (n := 104) (by decide) (by decide), show (104 : Nat) - 8 = 96 from rfl,
    memRegion_uncons _ (n := 96) (by decide) (by decide), show (96 : Nat) - 8 = 88 from rfl,
    memRegion_uncons _ (n := 88) (by decide) (by decide), show (88 : Nat) - 8 = 80 from rfl,
    memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells96 (a : BitVec 64) :
    memRegion a 96 = ∃∗ d0, ∃∗ d1, ∃∗ d2, ∃∗ d3, ∃∗ d4, ∃∗ d5, ∃∗ d6, ∃∗ d7, ∃∗ d8, ∃∗ d9, ∃∗ d10, ∃∗ d11, 
      (a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ ((a + 16#64) ↦₆₄ d2) ∗ ((a + 24#64) ↦₆₄ d3) ∗ ((a + 32#64) ↦₆₄ d4) ∗ ((a + 40#64) ↦₆₄ d5) ∗ ((a + 48#64) ↦₆₄ d6) ∗ ((a + 56#64) ↦₆₄ d7) ∗ ((a + 64#64) ↦₆₄ d8) ∗ ((a + 72#64) ↦₆₄ d9) ∗ ((a + 80#64) ↦₆₄ d10) ∗ ((a + 88#64) ↦₆₄ d11) := by
  rw [memRegion_uncons _ (n := 96) (by decide) (by decide), show (96 : Nat) - 8 = 88 from rfl,
    memRegion_uncons _ (n := 88) (by decide) (by decide), show (88 : Nat) - 8 = 80 from rfl,
    memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells16 (a : BitVec 64) :
    memRegion a 16 = ∃∗ o0, ∃∗ o1, 
      (a ↦₆₄ o0) ∗ ((a + 8#64) ↦₆₄ o1) := by
  rw [memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem list16 {α : Type} (l : List α) (h : l.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | (simp at h)

theorem bytes16 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) := by
  conv => lhs; rw [show a = a + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

/-- The layer word: the code reads only its low byte. -/
theorem layer_split (ad : BitVec 64) (layer : BitVec 32) :
    ((ad + 8#64) ↦₃₂ layer) = (((ad + 8#64) ↦₈ layer.extractLsb' 0 8) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8])) := by
  rw [pointsTo32_eq_pointsToBytes, unpack32, pointsToBytes_cons, BitVec.add_assoc]
  rfl

/-- ADRSc of the Rust fields, one byte at a time. -/
theorem adc_eq (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    Kg16.adc layer tree typ kp w2 w3 =
      [layer.extractLsb' 0 8,
       tree.extractLsb' 56 8, tree.extractLsb' 48 8, tree.extractLsb' 40 8, tree.extractLsb' 32 8,
       tree.extractLsb' 24 8, tree.extractLsb' 16 8, tree.extractLsb' 8 8, tree.extractLsb' 0 8,
       typ.extractLsb' 0 8,
       kp.extractLsb' 24 8, kp.extractLsb' 16 8, kp.extractLsb' 8 8, kp.extractLsb' 0 8,
       w2.extractLsb' 24 8, w2.extractLsb' 16 8, w2.extractLsb' 8 8, w2.extractLsb' 0 8,
       w3.extractLsb' 24 8, w3.extractLsb' 16 8, w3.extractLsb' 8 8, w3.extractLsb' 0 8] := by
  simp only [Kg16.adc, Harness.Adrs.toSpec, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append]
  rfl

/-- `Trunc_16` of the compression: the big-endian bytes of the first four added-back words. -/
theorem trunc_eq (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32) (b : List (BitVec 8)) (r : Spec.SHA256.State)
    (hr : rounds (Spec.SHA256.schedule b) (h0, h1, h2, h3, h4, h5, h6, h7) 64 = r) :
    Kg16.trunc16 (Spec.SHA256.compress [h0, h1, h2, h3, h4, h5, h6, h7] b) =
      [(r.1 + h0).extractLsb' 24 8, (r.1 + h0).extractLsb' 16 8, (r.1 + h0).extractLsb' 8 8, (r.1 + h0).extractLsb' 0 8,
       (r.2.1 + h1).extractLsb' 24 8, (r.2.1 + h1).extractLsb' 16 8, (r.2.1 + h1).extractLsb' 8 8, (r.2.1 + h1).extractLsb' 0 8,
       (r.2.2.1 + h2).extractLsb' 24 8, (r.2.2.1 + h2).extractLsb' 16 8, (r.2.2.1 + h2).extractLsb' 8 8, (r.2.2.1 + h2).extractLsb' 0 8,
       (r.2.2.2.1 + h3).extractLsb' 24 8, (r.2.2.2.1 + h3).extractLsb' 16 8, (r.2.2.2.1 + h3).extractLsb' 8 8, (r.2.2.2.1 + h3).extractLsb' 0 8] := by
  rw [Kg16.trunc16, compress_eq _ _ _ _ _ _ _ _ b r hr, digest8]
  rfl

/-- The frame `thash_pair` returns. -/
theorem close416 (sp : BitVec 64) (zs : List (BitVec 8)) (hz : zs.length = 256)
    (a0 a1 a2 a3 a4 a5 : BitVec 32) (b0 b1 b2 b3 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : BitVec 64) :
    memRegion (sp - 416#64) 8 ∗
      ((sp - 416#64 + 8#64) ↦₃₂ a0) ∗
      ((sp - 416#64 + 12#64) ↦₃₂ a1) ∗
      ((sp - 416#64 + 16#64) ↦₃₂ a2) ∗
      ((sp - 416#64 + 20#64) ↦₃₂ a3) ∗
      ((sp - 416#64 + 24#64) ↦₃₂ a4) ∗
      ((sp - 416#64 + 28#64) ↦₃₂ a5) ∗
      ((sp - 416#64 + 32#64) ↦₆₄ b0) ∗
      ((sp - 416#64 + 40#64) ↦₆₄ b1) ∗
      ((sp - 416#64 + 48#64) ↦₆₄ b2) ∗
      ((sp - 416#64 + 56#64) ↦₆₄ b3) ∗
      ((sp - 416#64 + 64#64) ↦ₛ zs) ∗
      ((sp - 416#64 + 320#64) ↦₆₄ e0) ∗
      ((sp - 416#64 + 328#64) ↦₆₄ e1) ∗
      ((sp - 416#64 + 336#64) ↦₆₄ e2) ∗
      ((sp - 416#64 + 344#64) ↦₆₄ e3) ∗
      ((sp - 416#64 + 352#64) ↦₆₄ e4) ∗
      ((sp - 416#64 + 360#64) ↦₆₄ e5) ∗
      ((sp - 416#64 + 368#64) ↦₆₄ e6) ∗
      ((sp - 416#64 + 376#64) ↦₆₄ e7) ∗
      ((sp - 416#64 + 384#64) ↦₆₄ e8) ∗
      ((sp - 416#64 + 392#64) ↦₆₄ e9) ∗
      ((sp - 416#64 + 400#64) ↦₆₄ e10) ∗
      ((sp - 416#64 + 408#64) ↦₆₄ e11) ⊢
    stackFrameAt sp 416 := by
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (p32 _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsToBytes_entails_memRegion_of_length hz) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)))))))))))))))))))))))) ?_
  rw [memRegion_merge (sp - 416#64 + 400#64) (sp - 416#64 + 408#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 392#64) (sp - 416#64 + 400#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 384#64) (sp - 416#64 + 392#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 376#64) (sp - 416#64 + 384#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 368#64) (sp - 416#64 + 376#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 360#64) (sp - 416#64 + 368#64) 8 48 56 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 352#64) (sp - 416#64 + 360#64) 8 56 64 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 344#64) (sp - 416#64 + 352#64) 8 64 72 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 336#64) (sp - 416#64 + 344#64) 8 72 80 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 328#64) (sp - 416#64 + 336#64) 8 80 88 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 320#64) (sp - 416#64 + 328#64) 8 88 96 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 64#64) (sp - 416#64 + 320#64) 256 96 352 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 56#64) (sp - 416#64 + 64#64) 8 352 360 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 48#64) (sp - 416#64 + 56#64) 8 360 368 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 40#64) (sp - 416#64 + 48#64) 8 368 376 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 32#64) (sp - 416#64 + 40#64) 8 376 384 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 28#64) (sp - 416#64 + 32#64) 4 384 388 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 24#64) (sp - 416#64 + 28#64) 4 388 392 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 20#64) (sp - 416#64 + 24#64) 4 392 396 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 16#64) (sp - 416#64 + 20#64) 4 396 400 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 12#64) (sp - 416#64 + 16#64) 4 400 404 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64 + 8#64) (sp - 416#64 + 12#64) 4 404 408 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 416#64) (sp - 416#64 + 8#64) 8 408 416 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion sp 416 (by decide)]
  exact Entails.refl _

/-! ## The proof -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem thash_pair_ok (hms : MemsetOk) :
    subroutine_ok Harness.Text.textProg 0x219664#64 thashPairSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, seed, ad, lp, rp, st, layer, tree, typ, kp, w2, w3, l, r⟩ R s0 hpc hrun hpre hal
  simp only [thashPairSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hl, hr⟩, hm⟩ := hpre
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list8 st hst
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, rfl⟩ := list16 l hl
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, rfl⟩ := list16 r hr
  obtain ⟨B, hB⟩ : ∃ B, B = Kg16.pairBlk (Kg16.adc layer tree typ kp w2 w3) [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15] := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ St, St = rounds (Spec.SHA256.schedule B) (h0, h1, h2, h3, h4, h5, h6, h7) 64 := ⟨_, rfl⟩
  simp only [Kg16.Ad] at hm
  rw [cells16, layer_split, enc32_cells8, bytes16, bytes16] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨o0, o1, hm⟩ := hm
  rw [frame416, cells120] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, hm⟩ := hm
  rw [cells96] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, hm⟩ := hm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hm
  rw [pointsTo64_split32 ((s0.sp - 416#64) + 8#64) y1, pointsTo64_split32 ((s0.sp - 416#64) + 16#64) y2, pointsTo64_split32 ((s0.sp - 416#64) + 24#64) y3, pointsTo64_split32 ((s0.sp - 416#64) + 64#64) y8, pointsTo64_split32 ((s0.sp - 416#64) + 72#64) y9, pointsTo64_split32 ((s0.sp - 416#64) + 80#64) y10, pointsTo64_split32 ((s0.sp - 416#64) + 88#64) y11, pointsTo64_split32 ((s0.sp - 416#64) + 96#64) y12, pointsTo64_split32 ((s0.sp - 416#64) + 104#64) y13, pointsTo64_split32 ((s0.sp - 416#64) + 112#64) y14, pointsTo64_split32 ((s0.sp - 416#64) + 120#64) y15] at hm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  generalize y1.extractLsb' 0 32 = c08 at hm
  generalize y1.extractLsb' 32 32 = c0c at hm
  generalize y2.extractLsb' 0 32 = c10 at hm
  generalize y2.extractLsb' 32 32 = c14 at hm
  generalize y3.extractLsb' 0 32 = c18 at hm
  generalize y3.extractLsb' 32 32 = c1c at hm
  generalize y8.extractLsb' 0 32 = e0 at hm
  generalize y8.extractLsb' 32 32 = e1 at hm
  generalize y9.extractLsb' 0 32 = e2 at hm
  generalize y9.extractLsb' 32 32 = e3 at hm
  generalize y10.extractLsb' 0 32 = e4 at hm
  generalize y10.extractLsb' 32 32 = e5 at hm
  generalize y11.extractLsb' 0 32 = e6 at hm
  generalize y11.extractLsb' 32 32 = e7 at hm
  generalize y12.extractLsb' 0 32 = e8 at hm
  generalize y12.extractLsb' 32 32 = e9 at hm
  generalize y13.extractLsb' 0 32 = e10 at hm
  generalize y13.extractLsb' 32 32 = e11 at hm
  generalize y14.extractLsb' 0 32 = e12 at hm
  generalize y14.extractLsb' 32 32 = e13 at hm
  generalize y15.extractLsb' 0 32 = e14 at hm
  generalize y15.extractLsb' 32 32 = e15 at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq ?_) hm, pro1 hms s0 out seed ad lp rp tree (layer.extractLsb' 0 8) typ kp w2 w3
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
    c08 c0c c10 c14 c18 c1c d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    ((out ↦₆₄ o0) ∗
      ((out + 8#64) ↦₆₄ o1) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      KTab ∗
      (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
      memRegion (s0.sp - 416#64) 8 ∗
      (((s0.sp - 416#64) + 32#64) ↦₆₄ y4) ∗
      (((s0.sp - 416#64) + 40#64) ↦₆₄ y5) ∗
      (((s0.sp - 416#64) + 48#64) ↦₆₄ y6) ∗
      (((s0.sp - 416#64) + 56#64) ↦₆₄ y7) ∗
      (((s0.sp - 416#64) + 64#64) ↦₃₂ e0) ∗
      (((s0.sp - 416#64) + 68#64) ↦₃₂ e1) ∗
      (((s0.sp - 416#64) + 72#64) ↦₃₂ e2) ∗
      (((s0.sp - 416#64) + 76#64) ↦₃₂ e3) ∗
      (((s0.sp - 416#64) + 80#64) ↦₃₂ e4) ∗
      (((s0.sp - 416#64) + 84#64) ↦₃₂ e5) ∗
      (((s0.sp - 416#64) + 88#64) ↦₃₂ e6) ∗
      (((s0.sp - 416#64) + 92#64) ↦₃₂ e7) ∗
      (((s0.sp - 416#64) + 96#64) ↦₃₂ e8) ∗
      (((s0.sp - 416#64) + 100#64) ↦₃₂ e9) ∗
      (((s0.sp - 416#64) + 104#64) ↦₃₂ e10) ∗
      (((s0.sp - 416#64) + 108#64) ↦₃₂ e11) ∗
      (((s0.sp - 416#64) + 112#64) ↦₃₂ e12) ∗
      (((s0.sp - 416#64) + 116#64) ↦₃₂ e13) ∗
      (((s0.sp - 416#64) + 120#64) ↦₃₂ e14) ∗
      (((s0.sp - 416#64) + 124#64) ↦₃₂ e15))
    _ _ hpc hrun hal hx0 hx1 hx2 hx3 hx4 ?_⟩
  · ac_rfl
  intro s1 t08 t0c t10 t14 t18 t1c ht08 ht0c ht10 ht14 ht18 ht1c h1pc h1run h1al h1sp h1x19 h1x20 h1x21 h1x22 h1x23 h1x24 h1x25 h1x26 h1x27 h1x28 h1x29 hcv1
  refine Harness.Sha2.Sched.pre_eq ?_ (pro2 s1 lp rp tree (layer.extractLsb' 0 8) typ kp w2 w3 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 y4 y5 y6 y7 _ _ _ _ t08 t0c t10 t14 t18 t1c rfl rfl rfl rfl ht08 ht0c ht10 ht14 ht18 ht1c
    e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    ((((s0.sp - 416#64) + 128#64) ↦ₛ List.replicate 192 0#8) ∗
      (((s0.sp - 416#64) + 320#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 416#64) + 328#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 416#64) + 336#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 416#64) + 344#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 416#64) + 352#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 416#64) + 360#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 416#64) + 368#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 416#64) + 376#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 416#64) + 384#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 416#64) + 392#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 416#64) + 400#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 416#64) + 408#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (ad ↦₆₄ tree) ∗
      ((ad + 8#64) ↦₈ (layer.extractLsb' 0 8)) ∗
      ((ad + 12#64) ↦₃₂ typ) ∗
      ((ad + 16#64) ↦₃₂ kp) ∗
      ((ad + 20#64) ↦₃₂ w2) ∗
      ((ad + 24#64) ↦₃₂ w3) ∗
      (lp ↦₈ l0) ∗
      ((lp + 1#64) ↦₈ l1) ∗
      ((lp + 10#64) ↦₈ l10) ∗
      ((lp + 11#64) ↦₈ l11) ∗
      ((lp + 12#64) ↦₈ l12) ∗
      ((lp + 13#64) ↦₈ l13) ∗
      ((lp + 14#64) ↦₈ l14) ∗
      ((lp + 15#64) ↦₈ l15) ∗
      (rp ↦₈ r0) ∗
      ((rp + 1#64) ↦₈ r1) ∗
      ((rp + 10#64) ↦₈ r10) ∗
      ((rp + 11#64) ↦₈ r11) ∗
      ((rp + 12#64) ↦₈ r12) ∗
      ((rp + 13#64) ↦₈ r13) ∗
      ((rp + 14#64) ↦₈ r14) ∗
      ((rp + 15#64) ↦₈ r15) ∗
      (out ↦₆₄ o0) ∗
      ((out + 8#64) ↦₆₄ o1) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      KTab ∗
      memRegion (s0.sp - 416#64) 8)
    _ _ h1pc h1run h1al h1x22 h1x23 h1x24 h1x25 h1x26 h1x27 h1x28 h1x29 ?_)
  · rw [h1sp]; ac_rfl
  intro s2 z0 z1 z2 z3 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 h2pc h2run h2al h2sp h2x19 h2x20 h2x21 h2x8 hcv2
  rw [h1sp]
  have hblk : Spec.SHA256.blockWords B = [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] := by
    rw [hB, adc_eq]
    simp only [Kg16.pairBlk, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero]
    rw [blockWords64, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15]
    rfl
  have harr : arr [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] 48 = (Spec.SHA256.schedule B).map some := by
    rw [← hblk]
    show ((Spec.SHA256.schedule B ++ List.replicate 0 0#32).map some) = _
    simp
  refine Harness.Sha2.Sched.pre_eq ?_ (sched_loop ((s0.sp - 416#64) + 64#64) [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] rfl 48 0 s2
    ((((s0.sp - 416#64) + 8#64) ↦₃₂ t08) ∗
      (((s0.sp - 416#64) + 12#64) ↦₃₂ t0c) ∗
      (((s0.sp - 416#64) + 16#64) ↦₃₂ t10) ∗
      (((s0.sp - 416#64) + 20#64) ↦₃₂ t14) ∗
      (((s0.sp - 416#64) + 24#64) ↦₃₂ t18) ∗
      (((s0.sp - 416#64) + 28#64) ↦₃₂ t1c) ∗
      (((s0.sp - 416#64) + 32#64) ↦₆₄ z0) ∗
      (((s0.sp - 416#64) + 40#64) ↦₆₄ z1) ∗
      (((s0.sp - 416#64) + 48#64) ↦₆₄ z2) ∗
      (((s0.sp - 416#64) + 56#64) ↦₆₄ z3) ∗
      (lp ↦₈ l0) ∗
      ((lp + 1#64) ↦₈ l1) ∗
      ((lp + 2#64) ↦₈ l2) ∗
      ((lp + 3#64) ↦₈ l3) ∗
      ((lp + 4#64) ↦₈ l4) ∗
      ((lp + 5#64) ↦₈ l5) ∗
      ((lp + 6#64) ↦₈ l6) ∗
      ((lp + 7#64) ↦₈ l7) ∗
      ((lp + 8#64) ↦₈ l8) ∗
      ((lp + 9#64) ↦₈ l9) ∗
      ((lp + 10#64) ↦₈ l10) ∗
      ((lp + 11#64) ↦₈ l11) ∗
      ((lp + 12#64) ↦₈ l12) ∗
      ((lp + 13#64) ↦₈ l13) ∗
      ((lp + 14#64) ↦₈ l14) ∗
      ((lp + 15#64) ↦₈ l15) ∗
      (rp ↦₈ r0) ∗
      ((rp + 1#64) ↦₈ r1) ∗
      ((rp + 2#64) ↦₈ r2) ∗
      ((rp + 3#64) ↦₈ r3) ∗
      ((rp + 4#64) ↦₈ r4) ∗
      ((rp + 5#64) ↦₈ r5) ∗
      ((rp + 6#64) ↦₈ r6) ∗
      ((rp + 7#64) ↦₈ r7) ∗
      ((rp + 8#64) ↦₈ r8) ∗
      ((rp + 9#64) ↦₈ r9) ∗
      ((rp + 10#64) ↦₈ r10) ∗
      ((rp + 11#64) ↦₈ r11) ∗
      ((rp + 12#64) ↦₈ r12) ∗
      ((rp + 13#64) ↦₈ r13) ∗
      ((rp + 14#64) ↦₈ r14) ∗
      ((rp + 15#64) ↦₈ r15) ∗
      (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
      (((s0.sp - 416#64) + 320#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 416#64) + 328#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 416#64) + 336#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 416#64) + 344#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 416#64) + 352#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 416#64) + 360#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 416#64) + 368#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 416#64) + 376#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 416#64) + 384#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 416#64) + 392#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 416#64) + 400#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 416#64) + 408#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (ad ↦₆₄ tree) ∗
      ((ad + 8#64) ↦₈ (layer.extractLsb' 0 8)) ∗
      ((ad + 12#64) ↦₃₂ typ) ∗
      ((ad + 16#64) ↦₃₂ kp) ∗
      ((ad + 20#64) ↦₃₂ w2) ∗
      ((ad + 24#64) ↦₃₂ w3) ∗
      (out ↦₆₄ o0) ∗
      ((out + 8#64) ↦₆₄ o1) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      KTab ∗
      memRegion (s0.sp - 416#64) 8 ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7))
    _ _ rfl (by decide) h2pc h2run h2al ?_ (by rw [h2x8]) ?_)
  · rw [arr0_eq _ _ rfl, words16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · rw [h2x21, h1x21]; bv_omega
  intro s3 h3pc h3run h3al h3sp hk3
  rw [harr]
  refine Harness.Sha2.Sched.pre_eq ?_ (init s3 seed h0 h1 h2 h3 h4 h5 h6 h7
    (cellsO ((s0.sp - 416#64) + 64#64) 0 ((Spec.SHA256.schedule B).map some) ∗
      (((s0.sp - 416#64) + 8#64) ↦₃₂ t08) ∗
      (((s0.sp - 416#64) + 12#64) ↦₃₂ t0c) ∗
      (((s0.sp - 416#64) + 16#64) ↦₃₂ t10) ∗
      (((s0.sp - 416#64) + 20#64) ↦₃₂ t14) ∗
      (((s0.sp - 416#64) + 24#64) ↦₃₂ t18) ∗
      (((s0.sp - 416#64) + 28#64) ↦₃₂ t1c) ∗
      (((s0.sp - 416#64) + 32#64) ↦₆₄ z0) ∗
      (((s0.sp - 416#64) + 40#64) ↦₆₄ z1) ∗
      (((s0.sp - 416#64) + 48#64) ↦₆₄ z2) ∗
      (((s0.sp - 416#64) + 56#64) ↦₆₄ z3) ∗
      (lp ↦₈ l0) ∗
      ((lp + 1#64) ↦₈ l1) ∗
      ((lp + 2#64) ↦₈ l2) ∗
      ((lp + 3#64) ↦₈ l3) ∗
      ((lp + 4#64) ↦₈ l4) ∗
      ((lp + 5#64) ↦₈ l5) ∗
      ((lp + 6#64) ↦₈ l6) ∗
      ((lp + 7#64) ↦₈ l7) ∗
      ((lp + 8#64) ↦₈ l8) ∗
      ((lp + 9#64) ↦₈ l9) ∗
      ((lp + 10#64) ↦₈ l10) ∗
      ((lp + 11#64) ↦₈ l11) ∗
      ((lp + 12#64) ↦₈ l12) ∗
      ((lp + 13#64) ↦₈ l13) ∗
      ((lp + 14#64) ↦₈ l14) ∗
      ((lp + 15#64) ↦₈ l15) ∗
      (rp ↦₈ r0) ∗
      ((rp + 1#64) ↦₈ r1) ∗
      ((rp + 2#64) ↦₈ r2) ∗
      ((rp + 3#64) ↦₈ r3) ∗
      ((rp + 4#64) ↦₈ r4) ∗
      ((rp + 5#64) ↦₈ r5) ∗
      ((rp + 6#64) ↦₈ r6) ∗
      ((rp + 7#64) ↦₈ r7) ∗
      ((rp + 8#64) ↦₈ r8) ∗
      ((rp + 9#64) ↦₈ r9) ∗
      ((rp + 10#64) ↦₈ r10) ∗
      ((rp + 11#64) ↦₈ r11) ∗
      ((rp + 12#64) ↦₈ r12) ∗
      ((rp + 13#64) ↦₈ r13) ∗
      ((rp + 14#64) ↦₈ r14) ∗
      ((rp + 15#64) ↦₈ r15) ∗
      (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
      (((s0.sp - 416#64) + 320#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 416#64) + 328#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 416#64) + 336#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 416#64) + 344#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 416#64) + 352#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 416#64) + 360#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 416#64) + 368#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 416#64) + 376#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 416#64) + 384#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 416#64) + 392#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 416#64) + 400#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 416#64) + 408#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (ad ↦₆₄ tree) ∗
      ((ad + 8#64) ↦₈ (layer.extractLsb' 0 8)) ∗
      ((ad + 12#64) ↦₃₂ typ) ∗
      ((ad + 16#64) ↦₃₂ kp) ∗
      ((ad + 20#64) ↦₃₂ w2) ∗
      ((ad + 24#64) ↦₃₂ w3) ∗
      (out ↦₆₄ o0) ∗
      ((out + 8#64) ↦₆₄ o1) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      KTab ∗
      memRegion (s0.sp - 416#64) 8)
    _ _ h3pc h3run h3al ((hk3.1 20#5 (by decide)).trans (h2x20.trans h1x20)) ?_)
  · generalize cellsO ((s0.sp - 416#64) + 64#64) 0 ((Spec.SHA256.schedule B).map some) = W
    ac_rfl
  intro s4 h4pc h4run h4al h4sp h4x16 h4x18 h4x14 h4r h4ht hk4
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop ((s0.sp - 416#64) + 64#64) (Spec.SHA256.schedule B) (schedule_length B) (h0, h1, h2, h3, h4, h5, h6, h7) 64 0 s4
    (((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (((s0.sp - 416#64) + 8#64) ↦₃₂ t08) ∗
      (((s0.sp - 416#64) + 12#64) ↦₃₂ t0c) ∗
      (((s0.sp - 416#64) + 16#64) ↦₃₂ t10) ∗
      (((s0.sp - 416#64) + 20#64) ↦₃₂ t14) ∗
      (((s0.sp - 416#64) + 24#64) ↦₃₂ t18) ∗
      (((s0.sp - 416#64) + 28#64) ↦₃₂ t1c) ∗
      (((s0.sp - 416#64) + 32#64) ↦₆₄ z0) ∗
      (((s0.sp - 416#64) + 40#64) ↦₆₄ z1) ∗
      (((s0.sp - 416#64) + 48#64) ↦₆₄ z2) ∗
      (((s0.sp - 416#64) + 56#64) ↦₆₄ z3) ∗
      (lp ↦₈ l0) ∗
      ((lp + 1#64) ↦₈ l1) ∗
      ((lp + 2#64) ↦₈ l2) ∗
      ((lp + 3#64) ↦₈ l3) ∗
      ((lp + 4#64) ↦₈ l4) ∗
      ((lp + 5#64) ↦₈ l5) ∗
      ((lp + 6#64) ↦₈ l6) ∗
      ((lp + 7#64) ↦₈ l7) ∗
      ((lp + 8#64) ↦₈ l8) ∗
      ((lp + 9#64) ↦₈ l9) ∗
      ((lp + 10#64) ↦₈ l10) ∗
      ((lp + 11#64) ↦₈ l11) ∗
      ((lp + 12#64) ↦₈ l12) ∗
      ((lp + 13#64) ↦₈ l13) ∗
      ((lp + 14#64) ↦₈ l14) ∗
      ((lp + 15#64) ↦₈ l15) ∗
      (rp ↦₈ r0) ∗
      ((rp + 1#64) ↦₈ r1) ∗
      ((rp + 2#64) ↦₈ r2) ∗
      ((rp + 3#64) ↦₈ r3) ∗
      ((rp + 4#64) ↦₈ r4) ∗
      ((rp + 5#64) ↦₈ r5) ∗
      ((rp + 6#64) ↦₈ r6) ∗
      ((rp + 7#64) ↦₈ r7) ∗
      ((rp + 8#64) ↦₈ r8) ∗
      ((rp + 9#64) ↦₈ r9) ∗
      ((rp + 10#64) ↦₈ r10) ∗
      ((rp + 11#64) ↦₈ r11) ∗
      ((rp + 12#64) ↦₈ r12) ∗
      ((rp + 13#64) ↦₈ r13) ∗
      ((rp + 14#64) ↦₈ r14) ∗
      ((rp + 15#64) ↦₈ r15) ∗
      (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
      (((s0.sp - 416#64) + 320#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
      (((s0.sp - 416#64) + 328#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
      (((s0.sp - 416#64) + 336#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
      (((s0.sp - 416#64) + 344#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
      (((s0.sp - 416#64) + 352#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
      (((s0.sp - 416#64) + 360#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
      (((s0.sp - 416#64) + 368#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
      (((s0.sp - 416#64) + 376#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
      (((s0.sp - 416#64) + 384#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
      (((s0.sp - 416#64) + 392#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
      (((s0.sp - 416#64) + 400#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
      (((s0.sp - 416#64) + 408#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (ad ↦₆₄ tree) ∗
      ((ad + 8#64) ↦₈ (layer.extractLsb' 0 8)) ∗
      ((ad + 12#64) ↦₃₂ typ) ∗
      ((ad + 16#64) ↦₃₂ kp) ∗
      ((ad + 20#64) ↦₃₂ w2) ∗
      ((ad + 24#64) ↦₃₂ w3) ∗
      (out ↦₆₄ o0) ∗
      ((out + 8#64) ↦₆₄ o1) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      memRegion (s0.sp - 416#64) 8)
    _ _ rfl (by decide) h4pc h4run h4al h4x16 (by rw [h4x18, h3sp, h2sp, h1sp]) h4x14 h4r ?_)
  · generalize cellsO ((s0.sp - 416#64) + 64#64) 0 ((Spec.SHA256.schedule B).map some) = W
    ac_rfl
  intro s5 h5pc h5run h5al h5sp h5r h5x1 hk5
  rw [← hSt] at h5r h5x1
  refine Harness.Sha2.Sched.pre_eq ?_ (fin s5 (s0.sp - 416#64) out St.1 St.2.1 St.2.2.1 St.2.2.2.1 h0 h1 h2 h3 o0 o1 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (KTab ∗
      cellsO ((s0.sp - 416#64) + 64#64) 0 ((Spec.SHA256.schedule B).map some) ∗
      ((seed + 64#64) ↦₃₂ h0) ∗
      ((seed + 68#64) ↦₃₂ h1) ∗
      ((seed + 72#64) ↦₃₂ h2) ∗
      ((seed + 76#64) ↦₃₂ h3) ∗
      ((seed + 80#64) ↦₃₂ h4) ∗
      ((seed + 84#64) ↦₃₂ h5) ∗
      ((seed + 88#64) ↦₃₂ h6) ∗
      ((seed + 92#64) ↦₃₂ h7) ∗
      (((s0.sp - 416#64) + 8#64) ↦₃₂ t08) ∗
      (((s0.sp - 416#64) + 12#64) ↦₃₂ t0c) ∗
      (((s0.sp - 416#64) + 16#64) ↦₃₂ t10) ∗
      (((s0.sp - 416#64) + 20#64) ↦₃₂ t14) ∗
      (((s0.sp - 416#64) + 24#64) ↦₃₂ t18) ∗
      (((s0.sp - 416#64) + 28#64) ↦₃₂ t1c) ∗
      (((s0.sp - 416#64) + 32#64) ↦₆₄ z0) ∗
      (((s0.sp - 416#64) + 40#64) ↦₆₄ z1) ∗
      (((s0.sp - 416#64) + 48#64) ↦₆₄ z2) ∗
      (((s0.sp - 416#64) + 56#64) ↦₆₄ z3) ∗
      (lp ↦₈ l0) ∗
      ((lp + 1#64) ↦₈ l1) ∗
      ((lp + 2#64) ↦₈ l2) ∗
      ((lp + 3#64) ↦₈ l3) ∗
      ((lp + 4#64) ↦₈ l4) ∗
      ((lp + 5#64) ↦₈ l5) ∗
      ((lp + 6#64) ↦₈ l6) ∗
      ((lp + 7#64) ↦₈ l7) ∗
      ((lp + 8#64) ↦₈ l8) ∗
      ((lp + 9#64) ↦₈ l9) ∗
      ((lp + 10#64) ↦₈ l10) ∗
      ((lp + 11#64) ↦₈ l11) ∗
      ((lp + 12#64) ↦₈ l12) ∗
      ((lp + 13#64) ↦₈ l13) ∗
      ((lp + 14#64) ↦₈ l14) ∗
      ((lp + 15#64) ↦₈ l15) ∗
      (rp ↦₈ r0) ∗
      ((rp + 1#64) ↦₈ r1) ∗
      ((rp + 2#64) ↦₈ r2) ∗
      ((rp + 3#64) ↦₈ r3) ∗
      ((rp + 4#64) ↦₈ r4) ∗
      ((rp + 5#64) ↦₈ r5) ∗
      ((rp + 6#64) ↦₈ r6) ∗
      ((rp + 7#64) ↦₈ r7) ∗
      ((rp + 8#64) ↦₈ r8) ∗
      ((rp + 9#64) ↦₈ r9) ∗
      ((rp + 10#64) ↦₈ r10) ∗
      ((rp + 11#64) ↦₈ r11) ∗
      ((rp + 12#64) ↦₈ r12) ∗
      ((rp + 13#64) ↦₈ r13) ∗
      ((rp + 14#64) ↦₈ r14) ∗
      ((rp + 15#64) ↦₈ r15) ∗
      (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
      (ad ↦₆₄ tree) ∗
      ((ad + 8#64) ↦₈ (layer.extractLsb' 0 8)) ∗
      ((ad + 12#64) ↦₃₂ typ) ∗
      ((ad + 16#64) ↦₃₂ kp) ∗
      ((ad + 20#64) ↦₃₂ w2) ∗
      ((ad + 24#64) ↦₃₂ w3) ∗
      ((ad + 9#64) ↦ₛ [layer.extractLsb' 8 8, layer.extractLsb' 16 8, layer.extractLsb' 24 8]) ∗
      memRegion (s0.sp - 416#64) 8)
    _ _ h5pc h5run h5al (h5sp.trans (h4sp.trans (h3sp.trans (h2sp.trans h1sp))))
    (((hk5.1 19#5 (by decide)).trans ((hk4.1 19#5 (by decide)).trans (hk3.1 19#5 (by decide)))).trans (h2x19.trans h1x19)) h5r.1 h5x1 h5r.2.2.1 h5r.2.2.2.1 (HT.of_keep h4ht hk5) ?_)
  · generalize cellsO ((s0.sp - 416#64) + 64#64) 0 ((Spec.SHA256.schedule B).map some) = W
    ac_rfl
  intro s6 t0 t1 t2 t3 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 ht0 ht1 ht2 ht3 hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13 hq14 hq15 h6pc h6run h6al h6sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hcv6
  subst hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 hq12 hq13 hq14 hq15
  subst ht0 ht1 ht2 ht3
  refine SepWP.done h6pc h6run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [thashPairSpec]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (close416 s0.sp (enc32 (Spec.SHA256.schedule B)) (by rw [enc32_length, schedule_length]) t08 t0c t10 t14 t18 t1c z0 z1 z2 z3 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))))))))))
    rw [← hB, trunc_eq h0 h1 h2 h3 h4 h5 h6 h7 B St hSt.symm, bytes16, enc32_cells8, bytes16, bytes16]
    simp only [Kg16.Ad]
    rw [layer_split ad layer, cellsO_enc32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_zero, BitVec.add_zero]
    generalize (s0.sp - 416#64 + 64#64) ↦ₛ enc32 (Spec.SHA256.schedule B) = W
    ac_rfl
  · rw [h6sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
      hcv6.trans (hk5.2.2.trans (hk4.2.2.trans (hk3.2.2.trans (hcv2.trans hcv1))))⟩

end Harness.Sha2.ThashPair16
