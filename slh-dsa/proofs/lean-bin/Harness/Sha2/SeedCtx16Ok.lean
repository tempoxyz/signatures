/-
`seed_ctx_ok`: `seed_ctx` (0x216568, `<Sha2 as Family<16>>::seed_ctx`) meets `seedCtxSpec`, given the
`memset` and `memcpy` contracts: it writes `Seed<16>` = zero `state512`, the SHA-256 state after
`PK.seed ‖ toByte(0, 48)`, and `PK.seed`.
-/
import Harness.Sha2.SeedCtx16Spec
import Harness.Sha2.SeedCtx16Pro
import Harness.Sha2.SeedCtx16Sched
import Harness.Sha2.SeedCtx16Epi
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SeedCtx16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-! ## Frame, output and input as cells -/

/-- The 368-byte frame: `W[0..16]` with 16 scratch bytes below, `W[16..64]`, the saved registers. -/
theorem frame368 (sp : BitVec 64) :
    stackFrameAt sp 368 = memRegion (sp - 368#64) 80 ∗ memRegion (sp - 368#64 + 80#64) 192 ∗
      memRegion (sp - 368#64 + 272#64) 96 := by
  rw [stackFrameAt_eq_memRegion sp 368 (by decide),
    memRegion_split_le _ 80 368 (by decide) (by decide),
    memRegion_split_le (_ + _) 192 (368 - 80) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells80 (a : BitVec 64) :
    memRegion a 80 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7, ∃∗ c8, ∃∗ c9, 
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) ∗ ((a + 64#64) ↦₆₄ c8) ∗ ((a + 72#64) ↦₆₄ c9) := by
  rw [memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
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
    memRegion (a + 272#64) 96 = ∃∗ d0, ∃∗ d1, ∃∗ d2, ∃∗ d3, ∃∗ d4, ∃∗ d5, ∃∗ d6, ∃∗ d7, ∃∗ d8, ∃∗ d9, ∃∗ d10, ∃∗ d11, 
      ((a + 272#64) ↦₆₄ d0) ∗ ((a + 280#64) ↦₆₄ d1) ∗ ((a + 288#64) ↦₆₄ d2) ∗ ((a + 296#64) ↦₆₄ d3) ∗ ((a + 304#64) ↦₆₄ d4) ∗ ((a + 312#64) ↦₆₄ d5) ∗ ((a + 320#64) ↦₆₄ d6) ∗ ((a + 328#64) ↦₆₄ d7) ∗ ((a + 336#64) ↦₆₄ d8) ∗ ((a + 344#64) ↦₆₄ d9) ∗ ((a + 352#64) ↦₆₄ d10) ∗ ((a + 360#64) ↦₆₄ d11) := by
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

theorem out112 (out : BitVec 64) :
    memRegion out 112 = ∃∗ z0, ∃∗ z1, ∃∗ z2, ∃∗ z3, ∃∗ z4, ∃∗ z5, ∃∗ z6, ∃∗ z7, ∃∗ z8, ∃∗ z9, ∃∗ z10, ∃∗ z11, 
      (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₆₄ z8) ∗ ((out + 72#64) ↦₆₄ z9) ∗ ((out + 80#64) ↦₆₄ z10) ∗ ((out + 88#64) ↦₆₄ z11) ∗ memRegion (out + 96#64) 16 := by
  rw [memRegion_uncons _ (n := 112) (by decide) (by decide), show (112 : Nat) - 8 = 104 from rfl,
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
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl]
  simp only [sepExists_sepConj_right, BitVec.add_assoc, BitVec.reduceAdd]

theorem seed16 {α : Type} (l : List α) (h : l.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | (simp at h)

theorem pk16 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      (a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) := by
  conv => lhs; rw [show a = a + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

/-! ## Arrays and output -/

theorem pair_r {a b : BitVec 64} {lo hi : BitVec 32} {R : SepProp} (hab : a + 4#64 = b) :
    ((a ↦₃₂ lo) ∗ (b ↦₃₂ hi) ∗ R) = ((a ↦₆₄ (hi ++ lo)) ∗ R) := by
  rw [← sepConj_assoc, ← hab, pointsTo32_pair]

/-- `W[0..16]` as `seed_ctx` loads it: the 16 seed bytes, then zeros. -/
theorem arr0_16 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    cellsO p 0 (arr (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8)) 0) =
      ((p ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗ ((p + 8#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
       ((p + 16#64) ↦₆₄ 0#64) ∗ ((p + 24#64) ↦₆₄ 0#64) ∗ ((p + 32#64) ↦₆₄ 0#64) ∗ ((p + 40#64) ↦₆₄ 0#64) ∗ ((p + 48#64) ↦₆₄ 0#64) ∗ ((p + 56#64) ↦₆₄ 0#64) ∗
       ((p + 64#64) ↦ₛ List.replicate 192 0#8)) := by
  rw [arr0_eq _ _ (blockWords_length _),
    show [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl, blockWords64, words16]
  simp only [sepConj_assoc]
  rw [pair_r (a := p) (b := p + 4#64) rfl,
    pair_r (a := p + 8#64) (b := p + 12#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 16#64) (b := p + 20#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 24#64) (b := p + 28#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 32#64) (b := p + 36#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 40#64) (b := p + 44#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 48#64) (b := p + 52#64) (by rw [BitVec.add_assoc]; rfl),
    pair_r (a := p + 56#64) (b := p + 60#64) (by rw [BitVec.add_assoc]; rfl)]
  rfl

theorem zeros64 (a : BitVec 64) :
    (a ↦ₛ List.replicate 64 0#8) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗ ((a + 32#64) ↦₆₄ 0#64) ∗ ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64) := by
  rw [show List.replicate 64 0#8 = unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64))))))) from rfl]
  simp only [pointsToBytes_append, unpack64_length, BitVec.add_assoc, BitVec.reduceAdd, ← pointsTo64_eq_pointsToBytes]

/-- `Seed<16>` as cells: zero `state512`, the compressed state, `PK.seed`. -/
theorem out_close (out : BitVec 64) (seed : List (BitVec 8)) :
    (out ↦ₛ Harness.Sha2.Kg16.seedBytes seed) =
      ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ 0#64) ∗ ((out + 16#64) ↦₆₄ 0#64) ∗ ((out + 24#64) ↦₆₄ 0#64) ∗ ((out + 32#64) ↦₆₄ 0#64) ∗ ((out + 40#64) ↦₆₄ 0#64) ∗ ((out + 48#64) ↦₆₄ 0#64) ∗ ((out + 56#64) ↦₆₄ 0#64) ∗
      ((out + 64#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).1 + 0x6a09e667#32)) ∗
      ((out + 68#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.1 + 0xbb67ae85#32)) ∗
      ((out + 72#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.1 + 0x3c6ef372#32)) ∗
      ((out + 76#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.2.1 + 0xa54ff53a#32)) ∗
      ((out + 80#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.2.2.1 + 0x510e527f#32)) ∗
      ((out + 84#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.2.2.2.1 + 0x9b05688c#32)) ∗
      ((out + 88#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.2.2.2.2.1 + 0x1f83d9ab#32)) ∗
      ((out + 92#64) ↦₃₂ ((rounds (Spec.SHA256.schedule (seed ++ List.replicate 48 0#8)) st0 64).2.2.2.2.2.2.2 + 0x5be0cd19#32)) ∗
      ((out + 96#64) ↦ₛ seed)) := by
  unfold Harness.Sha2.Kg16.seedBytes Harness.Sha2.Kg16.seedSt
  rw [show Spec.SHA256.H0 = [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32] from rfl,
    Harness.Sha2.SF256.compress_eq _ _ _ _ _ _ _ _ _ _ rfl,
    pointsToBytes_append, pointsToBytes_append, enc32_cells8, zeros64]
  simp only [List.length_append, List.length_replicate, enc32_length, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- The frame `seed_ctx` returns. -/
theorem frame_close368 (sp : BitVec 64) (zs : List (BitVec 8)) (hz : zs.length = 256)
    (v0 v1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : BitVec 64) :
    ((sp - 368#64) ↦₆₄ v0) ∗ ((sp - 368#64 + 8#64) ↦₆₄ v1) ∗ ((sp - 368#64 + 16#64) ↦ₛ zs) ∗
      ((sp - 368#64 + 272#64) ↦₆₄ e0) ∗
      ((sp - 368#64 + 280#64) ↦₆₄ e1) ∗
      ((sp - 368#64 + 288#64) ↦₆₄ e2) ∗
      ((sp - 368#64 + 296#64) ↦₆₄ e3) ∗
      ((sp - 368#64 + 304#64) ↦₆₄ e4) ∗
      ((sp - 368#64 + 312#64) ↦₆₄ e5) ∗
      ((sp - 368#64 + 320#64) ↦₆₄ e6) ∗
      ((sp - 368#64 + 328#64) ↦₆₄ e7) ∗
      ((sp - 368#64 + 336#64) ↦₆₄ e8) ∗
      ((sp - 368#64 + 344#64) ↦₆₄ e9) ∗
      ((sp - 368#64 + 352#64) ↦₆₄ e10) ∗
      ((sp - 368#64 + 360#64) ↦₆₄ e11) ⊢
    stackFrameAt sp 368 := by
  refine Entails.trans (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsToBytes_entails_memRegion_of_length hz) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))))))))))))))) ?_
  rw [memRegion_merge (sp - 368#64 + 352#64) (sp - 368#64 + 360#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 344#64) (sp - 368#64 + 352#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 336#64) (sp - 368#64 + 344#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 328#64) (sp - 368#64 + 336#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 320#64) (sp - 368#64 + 328#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 312#64) (sp - 368#64 + 320#64) 8 48 56 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 304#64) (sp - 368#64 + 312#64) 8 56 64 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 296#64) (sp - 368#64 + 304#64) 8 64 72 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 288#64) (sp - 368#64 + 296#64) 8 72 80 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 280#64) (sp - 368#64 + 288#64) 8 80 88 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 272#64) (sp - 368#64 + 280#64) 8 88 96 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 16#64) (sp - 368#64 + 272#64) 256 96 352 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64 + 8#64) (sp - 368#64 + 16#64) 8 352 360 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 368#64) (sp - 368#64 + 8#64) 8 360 368 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion sp 368 (by decide)]
  exact Entails.refl _

/-! ## The proof -/

set_option maxHeartbeats 64000000 in
theorem seed_ctx_ok : SeedCtxOk := by
  unfold SeedCtxOk
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, pk, seed⟩ R s0 hpc hrun hpre hal
  simp only [seedCtxSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hlen⟩, hm⟩ := hpre
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ := seed16 seed hlen
  obtain ⟨wl, hwl⟩ : ∃ wl, wl = Spec.SHA256.schedule ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8) := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ St, St = rounds wl st0 64 := ⟨_, rfl⟩
  have harr : arr (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8)) 48 = wl.map some := by
    rw [hwl]
    show ((Spec.SHA256.schedule ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8) ++ List.replicate 0 0#32).map some) = _
    simp
  rw [out112, frame368, cells80, cells96, pk16] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, hm⟩ := hm
  rw [pointsTo64_split32 (out + 64#64) z8, pointsTo64_split32 (out + 72#64) z9, pointsTo64_split32 (out + 80#64) z10, pointsTo64_split32 (out + 88#64) z11] at hm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  have hm2 : s0.mem ⊨ (memRegion (s0.sp - 368#64 + 80#64) 192 ∗ ((s0.sp - 368#64 + 272#64) ↦₆₄ d0) ∗ ((s0.sp - 368#64 + 288#64) ↦₆₄ d2) ∗ ((s0.sp - 368#64 + 296#64) ↦₆₄ d3) ∗ ((s0.sp - 368#64 + 304#64) ↦₆₄ d4) ∗ ((s0.sp - 368#64 + 312#64) ↦₆₄ d5) ∗ ((s0.sp - 368#64 + 320#64) ↦₆₄ d6) ∗ ((s0.sp - 368#64 + 328#64) ↦₆₄ d7) ∗ ((s0.sp - 368#64 + 336#64) ↦₆₄ d8) ∗ ((s0.sp - 368#64 + 344#64) ↦₆₄ d9) ∗ ((s0.sp - 368#64 + 352#64) ↦₆₄ d10) ∗ ((s0.sp - 368#64 + 360#64) ↦₆₄ d11) ∗ (((s0.sp - 368#64) ↦₆₄ c0) ∗ ((s0.sp - 368#64 + 8#64) ↦₆₄ c1) ∗ ((s0.sp - 368#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 368#64 + 24#64) ↦₆₄ c3) ∗ ((s0.sp - 368#64 + 32#64) ↦₆₄ c4) ∗ ((s0.sp - 368#64 + 40#64) ↦₆₄ c5) ∗ ((s0.sp - 368#64 + 48#64) ↦₆₄ c6) ∗ ((s0.sp - 368#64 + 56#64) ↦₆₄ c7) ∗ ((s0.sp - 368#64 + 64#64) ↦₆₄ c8) ∗ ((s0.sp - 368#64 + 72#64) ↦₆₄ c9) ∗ (pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗ ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗ ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗ ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗ (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₃₂ (z8.extractLsb' 0 32)) ∗ ((out + 68#64) ↦₃₂ (z8.extractLsb' 32 32)) ∗ ((out + 72#64) ↦₃₂ (z9.extractLsb' 0 32)) ∗ ((out + 76#64) ↦₃₂ (z9.extractLsb' 32 32)) ∗ ((out + 80#64) ↦₃₂ (z10.extractLsb' 0 32)) ∗ ((out + 84#64) ↦₃₂ (z10.extractLsb' 32 32)) ∗ ((out + 88#64) ↦₃₂ (z11.extractLsb' 0 32)) ∗ ((out + 92#64) ↦₃₂ (z11.extractLsb' 32 32)) ∗ memRegion (out + 96#64) 16 ∗ KTab ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1))) ∗ R :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  refine ⟨_, hm2, ?_⟩
  clear hm2
  -- `pro`: save registers, open the frame, zero `W[16..64]`.
  refine pro hms s0 d0 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 (((s0.sp - 368#64) ↦₆₄ c0) ∗ ((s0.sp - 368#64 + 8#64) ↦₆₄ c1) ∗ ((s0.sp - 368#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 368#64 + 24#64) ↦₆₄ c3) ∗ ((s0.sp - 368#64 + 32#64) ↦₆₄ c4) ∗ ((s0.sp - 368#64 + 40#64) ↦₆₄ c5) ∗ ((s0.sp - 368#64 + 48#64) ↦₆₄ c6) ∗ ((s0.sp - 368#64 + 56#64) ↦₆₄ c7) ∗ ((s0.sp - 368#64 + 64#64) ↦₆₄ c8) ∗ ((s0.sp - 368#64 + 72#64) ↦₆₄ c9) ∗ (pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗ ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗ ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗ ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗ (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₃₂ (z8.extractLsb' 0 32)) ∗ ((out + 68#64) ↦₃₂ (z8.extractLsb' 32 32)) ∗ ((out + 72#64) ↦₃₂ (z9.extractLsb' 0 32)) ∗ ((out + 76#64) ↦₃₂ (z9.extractLsb' 32 32)) ∗ ((out + 80#64) ↦₃₂ (z10.extractLsb' 0 32)) ∗ ((out + 84#64) ↦₃₂ (z10.extractLsb' 32 32)) ∗ ((out + 88#64) ↦₃₂ (z11.extractLsb' 0 32)) ∗ ((out + 92#64) ↦₃₂ (z11.extractLsb' 32 32)) ∗ memRegion (out + 96#64) 16 ∗ KTab ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1)) _ _ hpc hrun hal ?_
  intro s1 h1pc h1run h1al h1sp h19 h21 h20 hk1
  -- `loads`: `W[0..4]` from `PK.seed`, `W[4..16]` zero.
  refine Harness.Sha2.Sched.pre_eq ?_ (loads s1 (s0.sp - 368#64) pk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    (((s0.sp - 368#64 + 80#64) ↦ₛ List.replicate 192 0#8) ∗ ((s0.sp - 368#64 + 272#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s0.sp - 368#64 + 288#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s0.sp - 368#64 + 296#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s0.sp - 368#64 + 304#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s0.sp - 368#64 + 312#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s0.sp - 368#64 + 320#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s0.sp - 368#64 + 328#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s0.sp - 368#64 + 336#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s0.sp - 368#64 + 344#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s0.sp - 368#64 + 352#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s0.sp - 368#64 + 360#64) ↦₆₄ (s0.readReg64 (.gpr 19#5))) ∗ (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₃₂ (z8.extractLsb' 0 32)) ∗ ((out + 68#64) ↦₃₂ (z8.extractLsb' 32 32)) ∗ ((out + 72#64) ↦₃₂ (z9.extractLsb' 0 32)) ∗ ((out + 76#64) ↦₃₂ (z9.extractLsb' 32 32)) ∗ ((out + 80#64) ↦₃₂ (z10.extractLsb' 0 32)) ∗ ((out + 84#64) ↦₃₂ (z10.extractLsb' 32 32)) ∗ ((out + 88#64) ↦₃₂ (z11.extractLsb' 0 32)) ∗ ((out + 92#64) ↦₃₂ (z11.extractLsb' 32 32)) ∗ memRegion (out + 96#64) 16 ∗ KTab ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1)) _ _ h1pc h1run h1al h1sp (h21.trans hx1) ?_)
  · ac_rfl
  intro s2 h2pc h2run h2al h2sp h2x8 h2x1 hk2 v0 v1 w2 w3 hw2 hw3
  subst hw2 hw3
  -- schedule loop: `W[16..64]`.
  refine Harness.Sha2.Sched.pre_eq ?_ (sched_loop (s0.sp - 368#64 + 16#64) (Spec.SHA256.blockWords ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++ List.replicate 48 0#8)) (blockWords_length _) 48 0 s2
    ((pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗ ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗ ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗ ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗ ((s0.sp - 368#64) ↦₆₄ v0) ∗ ((s0.sp - 368#64 + 8#64) ↦₆₄ v1) ∗ ((s0.sp - 368#64 + 272#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s0.sp - 368#64 + 288#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s0.sp - 368#64 + 296#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s0.sp - 368#64 + 304#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s0.sp - 368#64 + 312#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s0.sp - 368#64 + 320#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s0.sp - 368#64 + 328#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s0.sp - 368#64 + 336#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s0.sp - 368#64 + 344#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s0.sp - 368#64 + 352#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s0.sp - 368#64 + 360#64) ↦₆₄ (s0.readReg64 (.gpr 19#5))) ∗ (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₃₂ (z8.extractLsb' 0 32)) ∗ ((out + 68#64) ↦₃₂ (z8.extractLsb' 32 32)) ∗ ((out + 72#64) ↦₃₂ (z9.extractLsb' 0 32)) ∗ ((out + 76#64) ↦₃₂ (z9.extractLsb' 32 32)) ∗ ((out + 80#64) ↦₃₂ (z10.extractLsb' 0 32)) ∗ ((out + 84#64) ↦₃₂ (z10.extractLsb' 32 32)) ∗ ((out + 88#64) ↦₃₂ (z11.extractLsb' 0 32)) ∗ ((out + 92#64) ↦₃₂ (z11.extractLsb' 32 32)) ∗ memRegion (out + 96#64) 16 ∗ KTab ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1)) _ _ rfl (by decide) h2pc h2run h2al ?_ ?_ ?_)
  · rw [arr0_16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · rw [hk2.1 20#5 (by decide), h20]; bv_omega
  · rw [h2x8]
  intro s3 h3pc h3run h3al h3sp hk3
  -- working variables from `H0`.
  refine init s3 _ _ _ h3pc h3run h3al ?_
  intro s4 h4pc h4run h4al h4sp h4x4 h4x5 h4x16 h4r h4hc hk4
  -- the 64 rounds.
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s0.sp - 368#64 + 16#64) wl (by rw [hwl]; exact schedule_length _) st0 64 0 s4
    ((pk ↦₈ b0) ∗ ((pk + 1#64) ↦₈ b1) ∗ ((pk + 2#64) ↦₈ b2) ∗ ((pk + 3#64) ↦₈ b3) ∗ ((pk + 4#64) ↦₈ b4) ∗ ((pk + 5#64) ↦₈ b5) ∗ ((pk + 6#64) ↦₈ b6) ∗ ((pk + 7#64) ↦₈ b7) ∗ ((pk + 8#64) ↦₈ b8) ∗ ((pk + 9#64) ↦₈ b9) ∗ ((pk + 10#64) ↦₈ b10) ∗ ((pk + 11#64) ↦₈ b11) ∗ ((pk + 12#64) ↦₈ b12) ∗ ((pk + 13#64) ↦₈ b13) ∗ ((pk + 14#64) ↦₈ b14) ∗ ((pk + 15#64) ↦₈ b15) ∗ ((s0.sp - 368#64) ↦₆₄ v0) ∗ ((s0.sp - 368#64 + 8#64) ↦₆₄ v1) ∗ ((s0.sp - 368#64 + 272#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s0.sp - 368#64 + 288#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s0.sp - 368#64 + 296#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s0.sp - 368#64 + 304#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s0.sp - 368#64 + 312#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s0.sp - 368#64 + 320#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s0.sp - 368#64 + 328#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s0.sp - 368#64 + 336#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s0.sp - 368#64 + 344#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s0.sp - 368#64 + 352#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s0.sp - 368#64 + 360#64) ↦₆₄ (s0.readReg64 (.gpr 19#5))) ∗ (out ↦₆₄ z0) ∗ ((out + 8#64) ↦₆₄ z1) ∗ ((out + 16#64) ↦₆₄ z2) ∗ ((out + 24#64) ↦₆₄ z3) ∗ ((out + 32#64) ↦₆₄ z4) ∗ ((out + 40#64) ↦₆₄ z5) ∗ ((out + 48#64) ↦₆₄ z6) ∗ ((out + 56#64) ↦₆₄ z7) ∗ ((out + 64#64) ↦₃₂ (z8.extractLsb' 0 32)) ∗ ((out + 68#64) ↦₃₂ (z8.extractLsb' 32 32)) ∗ ((out + 72#64) ↦₃₂ (z9.extractLsb' 0 32)) ∗ ((out + 76#64) ↦₃₂ (z9.extractLsb' 32 32)) ∗ ((out + 80#64) ↦₃₂ (z10.extractLsb' 0 32)) ∗ ((out + 84#64) ↦₃₂ (z10.extractLsb' 32 32)) ∗ ((out + 88#64) ↦₃₂ (z11.extractLsb' 0 32)) ∗ ((out + 92#64) ↦₃₂ (z11.extractLsb' 32 32)) ∗ memRegion (out + 96#64) 16 ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1)) _ _ rfl (by decide) h4pc h4run h4al h4x4 (h4x5.trans (by rw [h3sp, h2sp])) h4x16 h4r ?_)
  · rw [harr]; ac_rfl
  intro s5 h5pc h5run h5al h5sp h5r h5x6 h5x3 hk5
  rw [← hSt] at h5r h5x6 h5x3
  -- feed-forward, copy `PK.seed`, restore, return.
  refine Harness.Sha2.Sched.pre_eq ?_ (epi hmc s5 (s0.sp - 368#64) out pk [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] rfl
    St.1 St.2.1 St.2.2.1 St.2.2.2.1 St.2.2.2.2.1 St.2.2.2.2.2.1 St.2.2.2.2.2.2.1 St.2.2.2.2.2.2.2 z0 z1 z2 z3 z4 z5 z6 z7 (z8.extractLsb' 0 32) (z8.extractLsb' 32 32) (z9.extractLsb' 0 32) (z9.extractLsb' 32 32) (z10.extractLsb' 0 32) (z10.extractLsb' 32 32) (z11.extractLsb' 0 32) (z11.extractLsb' 32 32)
    (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (KTab ∗ cellsO (s0.sp - 368#64 + 16#64) 0 (wl.map some) ∗ ((s0.sp - 368#64) ↦₆₄ v0) ∗ ((s0.sp - 368#64 + 8#64) ↦₆₄ v1) ∗ ((s0.sp - 368#64 + 280#64) ↦₆₄ d1)) _ _ h5pc h5run h5al (h5sp.trans (h4sp.trans (h3sp.trans h2sp)))
    ((hk5.1 19#5 (by decide)).trans ((hk4.1 19#5 (by decide)).trans ((hk3.1 19#5 (by decide)).trans ((hk2.1 19#5 (by decide)).trans (h19.trans hx0))))) ((hk5.1 1#5 (by decide)).trans ((hk4.1 1#5 (by decide)).trans ((hk3.1 1#5 (by decide)).trans h2x1))) h5r h5x6 h5x3 (HC.of_keep h4hc hk5) ?_)
  · rw [pk16]; ac_rfl
  intro s6 h6pc h6run h6sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 rfp hcv
  refine SepWP.done h6pc h6run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [seedCtxSpec]
    rw [out_close, ← hwl, ← hSt, pk16]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (frame_close368 s0.sp (enc32 wl) (by rw [enc32_length, hwl, schedule_length]) v0 v1
        (s0.readReg64 (.gpr 29#5)) d1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))))))
    rw [cellsO_enc32]
    simp only [Nat.mul_zero, BitVec.add_zero]
    ac_rfl
  · rw [h6sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28.trans ((hk5.1 28#5 (by decide)).trans ((hk4.1 28#5 (by decide)).trans ((hk3.1 28#5 (by decide)).trans ((hk2.1 28#5 (by decide)).trans (hk1.1 28#5 (by decide)))))), rfp,
      hcv.trans (hk5.2.2.trans (hk4.2.2.trans (hk3.2.2.trans (hk2.2.2.trans hk1.2.2))))⟩

end Harness.Sha2.SeedCtx16






