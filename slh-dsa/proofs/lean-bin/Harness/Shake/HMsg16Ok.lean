/-
`hMsg16_ok`: `hash::h_msg::<16>` meets `hMsg16Spec`, given the `memset` and `memcpy` contracts.
-/
import Harness.Shake.HMsg16Top
import Harness.Shake.HMsg16Mid
import Spec.SlhDsa
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps

namespace Harness.Shake.HMsg16

arm64_proof_prelude

/-! ## The contract -/

/-- The harness's bump arena (`HEAP`, `0x230000`, 16 MiB): the offset cell just past it and the
free tail. -/
abbrev HeapAt (off : Nat) : SepProp :=
  (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off)

/-- The sponge `h_msg` squeezes: `R ‖ PK.seed ‖ PK.root ‖ M` absorbed from zero. -/
abbrev result (r seed root msg : List (BitVec 8)) : Sponge.Lanes × Nat :=
  Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)

/-- `hash::h_msg::<16>(r, pk_seed, pk_root, msg, m) -> Vec<u8>`: `x0` is the `Vec` return slot
(capacity, pointer, length), `x1` the output length `m`, `x2..x4` the three 16-byte values,
`x5`/`x6` the message slice. The buffer comes from the bump arena at offset `off`, which must
have room for it. -/
def hMsg16Spec : Spec (BitVec 64 × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vec ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m ∧
      s0.readReg64 (.gpr 2#5) = pr ∧ s0.readReg64 (.gpr 3#5) = ps ∧
      s0.readReg64 (.gpr 4#5) = pk ∧ s0.readReg64 (.gpr 5#5) = pm ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length ∧
      r.length = 16 ∧ seed.length = 16 ∧ root.length = 16 ∧ msg.length < 2 ^ 64 ∧
      0 < m ∧ off + m ≤ 0x1000000⌝ ∗
    memRegion vec 24 ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ HeapAt off ∗
    rc ∗ stackFrameAt s0.sp 720
  post := fun (vec, m, pr, ps, pk, pm, r, seed, root, msg, off) s0 _ =>
    (vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
    ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
    ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ
      Sponge.finishRef (result r seed root msg).1 (result r seed root msg).2 m) ∗
    HeapAt (off + m) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ rc ∗
    stackFrameAt s0.sp 720

/-- Given the `memset` and `memcpy` contracts. -/
def HMsg16Ok : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x22b2dc#64 hMsg16Spec

/-! ## Frame and heap -/

/-- `finish`'s frame is `permute`'s 176 bytes and 32 more. -/
theorem frame208 (b : BitVec 64) :
    stackFrameAt b 208 = stackFrameAt b 176 ∗ stackFrameAt (b - 176#64) 32 := by
  rw [show (208 : Nat) = 176 + 32 from rfl, stackFrameAt_split b 176 32]

/-- `h_msg`'s 720 bytes: saved registers, sponge copy, sponge, then `finish`'s 32 and
`permute`'s 176. -/
theorem frame_split (sp : BitVec 64) :
    stackFrameAt sp 720 =
      stackFrameAt sp 96 ∗ memRegion (sp - 304#64) 208 ∗ memRegion (sp - 512#64) 208 ∗
        stackFrameAt (sp - 512#64) 176 ∗ stackFrameAt (sp - 688#64) 32 := by
  rw [show (720 : Nat) = 96 + 624 from rfl, stackFrameAt_split sp 96 624,
    show (624 : Nat) = 208 + 416 from rfl, stackFrameAt_split _ 208 416,
    stackFrameAt_eq_memRegion _ 208,
    show (416 : Nat) = 208 + 208 from rfl, stackFrameAt_split _ 208 208,
    stackFrameAt_eq_memRegion (_ - _) 208]
  have h1 : sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 208 = sp - 304#64 := by bv_omega
  have h2 : sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 208 - BitVec.ofNat 64 208 =
      sp - 512#64 := by bv_omega
  rw [h2, h1, frame208, show sp - 512#64 - 176#64 = sp - 688#64 by bv_omega]

/-- The three words of the `Vec`. -/
theorem vec_cells (v : BitVec 64) :
    memRegion v 24 = ∃∗ w0, ∃∗ w1, ∃∗ w2,
      (v ↦₆₄ w0) ∗ ((v + 8#64) ↦₆₄ w1) ∗ ((v + 16#64) ↦₆₄ w2) := by
  rw [memRegion_uncons v (n := 24) (by decide) (by decide),
    show (24 : Nat) - 8 = 16 from rfl, memRegion_uncons (v + 8#64) (n := 16) (by decide) (by decide),
    show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons (v + 8#64 + 8#64) (n := 8) (by decide) (by decide),
    show (8 : Nat) - 8 = 0 from rfl, memRegion_zero]
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

/-- The arena tail, as the `m` bytes allocated and the rest. -/
theorem heap_split (off m : Nat) (h : off + m ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) =
      memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)) := by
  rw [memRegion_split_le _ m (0x1000000 - off) (by omega) (by omega), BitVec.add_assoc,
    show BitVec.ofNat 64 off + BitVec.ofNat 64 m = BitVec.ofNat 64 (off + m) from
      (BitVec.ofNat_add _ _).symm, Nat.sub_sub]

/-- The zeroed sponge, as lanes and rate position. -/
theorem zero_bytes (p : BitVec 64) :
    (p ↦ₛ List.replicate 208 0#8) = (p ↦₆₄* Sponge.zeroLanes) ∗ ((p + 200#64) ↦₆₄ 0#64) := by
  have h : List.replicate 208 0#8 = unpackL (Sponge.zeroLanes ++ [0#64]) := by decide
  rw [h, ← pointsToWords64_eq_pointsToBytes, pointsToWords64_append]
  simp [Sponge.zeroLanes, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

/-- Saved-register offsets: the stepper's `s0.sp - 96 + 8k` and the frame's `s0.sp - (96 - 8k)`. -/
theorem addrs (x : BitVec 64) :
    x - 96#64 + 8#64 = x - 88#64 ∧ x - 96#64 + 16#64 = x - 80#64 ∧
    x - 96#64 + 24#64 = x - 72#64 ∧ x - 96#64 + 32#64 = x - 64#64 ∧
    x - 96#64 + 40#64 = x - 56#64 ∧ x - 96#64 + 48#64 = x - 48#64 ∧
    x - 96#64 + 56#64 = x - 40#64 ∧ x - 96#64 + 64#64 = x - 32#64 ∧
    x - 96#64 + 72#64 = x - 24#64 ∧ x - 96#64 + 80#64 = x - 16#64 ∧
    x - 96#64 + 88#64 = x - 8#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The same addresses from the new `sp` (`x = s0.sp - 512`). -/
theorem addrs2 (x : BitVec 64) :
    x + 512#64 - 96#64 = x + 416#64 ∧ x + 512#64 - 88#64 = x + 424#64 ∧
    x + 512#64 - 80#64 = x + 432#64 ∧ x + 512#64 - 72#64 = x + 440#64 ∧
    x + 512#64 - 64#64 = x + 448#64 ∧ x + 512#64 - 56#64 = x + 456#64 ∧
    x + 512#64 - 48#64 = x + 464#64 ∧ x + 512#64 - 40#64 = x + 472#64 ∧
    x + 512#64 - 32#64 = x + 480#64 ∧ x + 512#64 - 24#64 = x + 488#64 ∧
    x + 512#64 - 16#64 = x + 496#64 ∧ x + 512#64 - 8#64 = x + 504#64 ∧
    x + 512#64 - 304#64 = x + 208#64 ∧ x + 512#64 - 512#64 = x ∧
    x + 512#64 - 688#64 = x - 176#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The frame `h_msg` returns. -/
theorem frame_close (x : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64)
    (L' : Sponge.Lanes) (hL' : L'.length = 25) (u : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 208) :
    Saved x v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ∗
      (((x + 208#64) ↦₆₄* L') ∗ ((x + 208#64 + 200#64) ↦₆₄ u)) ∗ (x ↦ₛ bs) ∗
      stackFrameAt x 208 ⊢
    stackFrameAt (x + 512#64) 720 := by
  have h12 : ((x + 416#64) ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]) =
      Saved x v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 := by
    simp only [Saved, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
      BitVec.reduceAdd]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, a13, a14, a15⟩ := addrs2 x
  have e1 : stackFrameAt (x + 512#64) 96 = memRegion (x + 416#64) 96 := by
    rw [stackFrameAt_eq_memRegion _ 96 (by decide), show x + 512#64 - BitVec.ofNat 64 96 = x + 416#64 by bv_omega]
  rw [frame_split, e1, a13, a14, a15, ← frame208, ← h12, sponge_bytes _ _ hL']
  refine sepConj_mono (pointsToWords64_entails_memRegion _ _ (by simp)) ?_
  refine sepConj_mono (pointsToBytes_entails_memRegion_of_length
    (by rw [unpackL_length, List.length_append, hL']; rfl)) ?_
  refine sepConj_mono (pointsToBytes_entails_memRegion_of_length hbs) ?_
  exact Entails.refl _

/-! ## The proof -/

set_option maxHeartbeats 64000000 in
theorem hMsg16_ok : HMsg16Ok := by
  unfold HMsg16Ok
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vec, m, pr, ps, pk, pm, r, seed, root, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [hMsg16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hr, hs, hk, hml, hm0, hoff⟩, hm⟩ := hpre
  simp only [HeapAt] at hm
  rw [frame_split, show (96 : Nat) = 8 * 12 from rfl,
    stackFrameAt_eq_exists_pointsToWords64 s0.sp 12, vec_cells, heap_split off m hoff] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨sv, w0, w1, w2, hm⟩ := hm
  simp only [Nat.reduceMul] at hm
  have hm2 : s0.mem ⊨ ⌜sv.length = 12⌝ ∗ (((s0.sp - 96#64) ↦₆₄* sv) ∗
      memRegion (s0.sp - 512#64) 208 ∗ (memRegion (s0.sp - 304#64) 208 ∗ stackFrameAt (s0.sp - 512#64) 176 ∗
      stackFrameAt (s0.sp - 688#64) 32 ∗ (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗
      ((vec + 16#64) ↦₆₄ w2) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
      (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)) ∗ rc) ∗ R) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hsv, hm⟩ := hm2
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11, sv = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] := by
    match sv, hsv with
    | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11], _ => exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := addrs s0.sp
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] at hm
  -- `pro`: save registers, open the frame, zero the sponge.
  refine ⟨memRegion (s0.sp - 512#64) 208 ∗ ((s0.sp - 96#64) ↦₆₄ c0) ∗
      ((s0.sp - 88#64) ↦₆₄ c1) ∗
      ((s0.sp - 80#64) ↦₆₄ c2) ∗
      ((s0.sp - 72#64) ↦₆₄ c3) ∗
      ((s0.sp - 64#64) ↦₆₄ c4) ∗
      ((s0.sp - 56#64) ↦₆₄ c5) ∗
      ((s0.sp - 48#64) ↦₆₄ c6) ∗
      ((s0.sp - 40#64) ↦₆₄ c7) ∗
      ((s0.sp - 32#64) ↦₆₄ c8) ∗
      ((s0.sp - 24#64) ↦₆₄ c9) ∗
      ((s0.sp - 16#64) ↦₆₄ c10) ∗
      ((s0.sp - 8#64) ↦₆₄ c11) ∗
      (memRegion (s0.sp - 304#64) 208 ∗ stackFrameAt (s0.sp - 512#64) 176 ∗
      stackFrameAt (s0.sp - 688#64) 32 ∗ (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗
      ((vec + 16#64) ↦₆₄ w2) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
      (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)) ∗ rc),
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm, ?_⟩
  clear hm
  refine pro hms s0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 _ _ _ hpc hrun hal ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 h22 h23 h24 h25 h26 hk1
  have hs0 : s0.sp = s1.sp + 512#64 := by rw [h1sp]; exact (BitVec.sub_add_cancel _ _).symm
  have h26' : s1.readReg64 (.gpr 26#5) = s1.sp := h26.trans h1sp.symm
  rw [hs0]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := addrs2 s1.sp
  simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
  rw [zero_bytes]
  -- `mid`: absorb `R ‖ PK.seed ‖ PK.root ‖ M`.
  refine sepWP_of_pre_eq ?_ (mid s1 pr ps pk pm r seed root msg hr hs hk hml
    ((((s1.sp + 416#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s1.sp + 424#64) ↦₆₄ c1) ∗ ((s1.sp + 432#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s1.sp + 440#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s1.sp + 448#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s1.sp + 456#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s1.sp + 464#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s1.sp + 472#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s1.sp + 480#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s1.sp + 488#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s1.sp + 496#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s1.sp + 504#64) ↦₆₄ (s0.readReg64 (.gpr 19#5)))) ∗ memRegion (s1.sp + 208#64) 208 ∗ stackFrameAt (s1.sp - 176#64) 32 ∗
      (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗ ((vec + 16#64) ↦₆₄ w2) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗ memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)))
    _ _ h1pc h1run h1al (by rw [h21, hx6]) (by rw [h22, hx5]) (by rw [h23, hx4])
    (by rw [h24, hx3]) (by rw [h25, hx2]) h26' ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hkm
  have hresL : (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1.length = 25 := Sponge.absorbL_length _ _ rfl
  have hresK : (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  have f19 : sf.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m :=
    (hkm.1 19#5 (by decide)).trans (h19.trans hx1)
  have f20 : sf.readReg64 (.gpr 20#5) = vec := (hkm.1 20#5 (by decide)).trans (h20.trans hx0)
  -- the allocation
  refine sepWP_of_pre_eq ?_ (alloc hms sf m off hm0 hoff
    ((s1.sp ↦₆₄* (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1) ∗ ((s1.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2) ∗
      (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
      (((s1.sp + 416#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s1.sp + 424#64) ↦₆₄ c1) ∗ ((s1.sp + 432#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s1.sp + 440#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s1.sp + 448#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s1.sp + 456#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s1.sp + 464#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s1.sp + 472#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s1.sp + 480#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s1.sp + 488#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s1.sp + 496#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s1.sp + 504#64) ↦₆₄ (s0.readReg64 (.gpr 19#5)))) ∗ memRegion (s1.sp + 208#64) 208 ∗ stackFrameAt (s1.sp - 176#64) 32 ∗
      (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗ ((vec + 16#64) ↦₆₄ w2) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)))
    _ _ hpcf hrunf half f19 ?_)
  · ac_rfl
  intro s2 h2pc h2run h2al h2sp h2x21 h2x19 h2x20 hk2
  -- `epi`: the `Vec`, the copy, `finish`, the return.
  refine SepWP.weaken_pre (P' := memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + m)) ∗ ((s1.sp ↦₆₄* (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1) ∗ ((s1.sp + 200#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2) ∗
      (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s1.sp 176 ∗
      (((s1.sp + 416#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s1.sp + 424#64) ↦₆₄ c1) ∗ ((s1.sp + 432#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s1.sp + 440#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s1.sp + 448#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s1.sp + 456#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s1.sp + 464#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s1.sp + 472#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s1.sp + 480#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s1.sp + 488#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s1.sp + 496#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ ((s1.sp + 504#64) ↦₆₄ (s0.readReg64 (.gpr 19#5)))) ∗ memRegion (s1.sp + 208#64) 208 ∗ stackFrameAt (s1.sp - 176#64) 32 ∗
      (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗ ((vec + 16#64) ↦₆₄ w2) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m))))) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
      (bs := List.replicate m 0#8) (by simp)))
    exact Entails.of_eq (by ac_rfl)
  refine sepWP_of_pre_eq ?_ (epi hmc s2 s1.sp vec (0x244638#64 + BitVec.ofNat 64 off) m (by omega)
    (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1 hresL (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2 hresK w0 w1 w2 (s0.readReg64 (.gpr 29#5)) c1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    ((pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + m)) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)))
    _ _ h2pc h2run h2al (h2sp.trans hspf) (h2x19.trans f19) (h2x20.trans f20) h2x21 ?_)
  · rw [frame208, ← sponge_bytes _ _ hresL]; unfold Saved; ac_rfl
  intro s3 h3pc h3run h3sp r19 r20 r21 r22 r23 r24 r25 r26 r27 rfp r28 rv
  refine sepWP_of_pre_eq (P' := (∃∗ L' : Sponge.Lanes, ⌜L'.length = 25⌝ ∗
    ((s1.sp + 208#64) ↦₆₄* L')) ∗ ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
      ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ Sponge.finishRef (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2 m) ∗
      ((s1.sp + 208#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2) ∗ (s1.sp ↦ₛ unpackL ((Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1 ++ [BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2])) ∗ rc ∗
      stackFrameAt s1.sp 208 ∗ Saved s1.sp (s0.readReg64 (.gpr 29#5)) c1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
      (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + m)) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 (off + m)) (0x1000000 - (off + m)))) (by ac_rfl) ?_
  refine SepWP.of_sepExists_left (fun L' => ?_)
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun hL' => ?_
  refine SepWP.done h3pc h3run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, h3sp, ?_⟩
  · simp only [hMsg16Spec, HeapAt, result]
    rw [hs0]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (frame_close s1.sp (s0.readReg64 (.gpr 29#5)) c1 (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) L' hL' (BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2) (unpackL ((Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).1 ++ [BitVec.ofNat 64 (Sponge.absorbL (Sponge.zeroLanes, 0) (r ++ seed ++ root ++ msg)).2])) (sponge_bytes_length _ hresL _))))))))))))
    ac_rfl
  · have k28 := (r28.trans (hk2.1 28#5 (by decide))).trans
      ((hkm.1 28#5 (by decide)).trans (hk1.1 28#5 (by decide)))
    exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, k28, rfp,
      rv.trans (hk2.2.2.trans (hkm.2.2.trans hk1.2.2))⟩

/-- The buffer `h_msg` fills is FIPS 205's `H_msg` for any SHAKE parameter set with this `m`. -/
theorem hMsg16_eq_spec (p : Spec.Params) (hfam : p.family = .shake)
    (r seed root msg : List (BitVec 8)) :
    Sponge.finishRef (result r seed root msg).1 (result r seed root msg).2 p.m =
      Spec.Hmsg p r seed root msg := by
  simp only [Spec.Hmsg, hfam, result]
  rw [Sponge.shake256_eq]

end Harness.Shake.HMsg16
