/-
`xpk32_ok`: `xmss_pk_from_sig::<32>(out, h', idx, sig, msg, PK.seed, tree, layer)` writes the
XMSS root the signature `sig` of `msg` implies (FIPS 205 Algorithm 11).
-/
import Harness.Shake.Xpk32Pro
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32 Harness.Alloc Harness.Shake.WDig
open Harness.Shake.Xmss16 (Saved TreeTyp at_mem atom_weaken)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

/-- `xmss_pk_from_sig::<32>`: `x0 = out`, `x1 = h'`, `w2 = idx`, `x3, x4` the signature,
`x5` the 32-byte message, `x6` `PK.seed`, `x7` the tree, the layer the stack argument. The
digit vector `wots_digits` returns stays on the bump arena. -/
def xpk32Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × Nat × Nat) where
  pre := fun (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp ∧
      (s0.readReg64 (.gpr 2#5)).truncate 32 = kp ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = msgp ∧
      s0.readReg64 (.gpr 6#5) = seedp ∧ s0.readReg64 (.gpr 7#5) = tree ∧
      seed.length = 32 ∧ msg.length = 32 ∧ 2144 + 32 * hp ≤ sig.length ∧ sig.length < 2 ^ 32 ∧
      0 < hp ∧ hp < 2 ^ 20 ∧ off0 + 1800 ≤ 0x1000000⌝ ∗
    memRegion out 32 ∗ (msgp ↦ₛ msg) ∗ (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s0.sp ↦₃₂ layer) ∗
    Tables ∗ TreeTyp ∗ rc ∗ HeapAt off0 ∗ stackFrameAt s0.sp 1936
  post := fun (out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0) s0 _ =>
    (out ↦ₛ rootP seed layer tree kp sig (WDig32.wdig msg) hp) ∗ (msgp ↦ₛ msg) ∗
    (seedp ↦ₛ seed) ∗ (sigp ↦ₛ sig) ∗ (s0.sp ↦₃₂ layer) ∗
    Tables ∗ TreeTyp ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1800⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1936

/-- The 912-byte frame below the entry `sp`, in the pieces the body uses (the saves at the top). -/
theorem frame912 (sp : BitVec 64) : memRegion (sp - 912#64) 912 =
    (memRegion (sp - 912#64) 8 ∗
      memRegion (sp - 912#64 + 8#64) 8 ∗
      memRegion (sp - 912#64 + 16#64) 4 ∗
      memRegion (sp - 912#64 + 20#64) 4 ∗
      memRegion (sp - 912#64 + 24#64) 8 ∗
      memRegion (sp - 912#64 + 32#64) 8 ∗
      memRegion (sp - 912#64 + 40#64) 8 ∗
      memRegion (sp - 912#64 + 48#64) 8 ∗
      memRegion (sp - 912#64 + 56#64) 8 ∗
      memRegion (sp - 912#64 + 64#64) 8 ∗
      memRegion (sp - 912#64 + 72#64) 24 ∗
      memRegion (sp - 912#64 + 96#64) 208 ∗
      memRegion (sp - 912#64 + 304#64) 32 ∗
      memRegion (sp - 912#64 + 336#64) 28 ∗
      memRegion (sp - 912#64 + 364#64) 4 ∗
      memRegion (sp - 912#64 + 368#64) 208 ∗
      memRegion (sp - 912#64 + 576#64) 28 ∗
      memRegion (sp - 912#64 + 604#64) 180 ∗
      memRegion (sp - 912#64 + 784#64) 32 ∗
      memRegion (sp - 96#64) 8 ∗
      memRegion (sp - 88#64) 8 ∗
      memRegion (sp - 80#64) 8 ∗
      memRegion (sp - 72#64) 8 ∗
      memRegion (sp - 64#64) 8 ∗
      memRegion (sp - 56#64) 8 ∗
      memRegion (sp - 48#64) 8 ∗
      memRegion (sp - 40#64) 8 ∗
      memRegion (sp - 32#64) 8 ∗
      memRegion (sp - 24#64) 8 ∗
      memRegion (sp - 16#64) 8 ∗
      memRegion (sp - 8#64) 8) := by
  rw [memRegion_split (sp - 912#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 8#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 16#64) 4 892 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 20#64) 4 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 24#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 32#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 40#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 48#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 56#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 64#64) 8 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 72#64) 24 816 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 96#64) 208 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 304#64) 32 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 336#64) 28 548 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 364#64) 4 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 368#64) 208 336 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 576#64) 28 308 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 604#64) 180 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 784#64) 32 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 816#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 824#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 832#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 840#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 848#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 856#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 864#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 872#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 880#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 888#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 912#64 + 896#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show sp - 912#64 + 816#64 = sp - 96#64 from by bv_omega,
    show sp - 912#64 + 824#64 = sp - 88#64 from by bv_omega,
    show sp - 912#64 + 832#64 = sp - 80#64 from by bv_omega,
    show sp - 912#64 + 840#64 = sp - 72#64 from by bv_omega,
    show sp - 912#64 + 848#64 = sp - 64#64 from by bv_omega,
    show sp - 912#64 + 856#64 = sp - 56#64 from by bv_omega,
    show sp - 912#64 + 864#64 = sp - 48#64 from by bv_omega,
    show sp - 912#64 + 872#64 = sp - 40#64 from by bv_omega,
    show sp - 912#64 + 880#64 = sp - 32#64 from by bv_omega,
    show sp - 912#64 + 888#64 = sp - 24#64 from by bv_omega,
    show sp - 912#64 + 896#64 = sp - 16#64 from by bv_omega,
    show sp - 912#64 + 904#64 = sp - 8#64 from by bv_omega]

theorem f1024b (x : BitVec 64) :
    stackFrameAt x 1024 = stackFrameAt x 224 ∗ stackFrameAt (x - 224#64) 288 ∗
      stackFrameAt (x - 512#64) 512 := by
  rw [show (1024 : Nat) = 224 + (288 + 512) from rfl, stackFrameAt_split x 224 (288 + 512),
    stackFrameAt_split (x - BitVec.ofNat 64 224) 288 512,
    show x - BitVec.ofNat 64 224 - BitVec.ofNat 64 288 = x - 512#64 from by bv_omega]

theorem f512b (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 224 ∗ stackFrameAt (x - 224#64) 288 := by
  rw [show (512 : Nat) = 224 + 288 from rfl, stackFrameAt_split x 224 288]

/-- The digits and the garbage around them are the heap from `off0` to `off`. -/
theorem heap_merge (ds : List Nat) (hl : ds.length = 67) (off0 pOff off : Nat)
    (h1 : off0 ≤ pOff) (h2 : pOff + 268 ≤ off) (h3 : off ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc ds) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) := by
  refine Entails.trans (sepConj_mono_right (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (n := 268) (by simp [hl])))) ?_
  rw [← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 pOff)
      (b' := 0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (n := 268) (k := off - (pOff + 268))
      (N := off - pOff) (by omega) (by rw [WDig.heap_add]) (by omega),
    ← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 off0)
      (b' := 0x244638#64 + BitVec.ofNat 64 pOff) (n := pOff - off0) (k := off - pOff)
      (N := off - off0) (by omega) (by rw [← WDig.heap_add]; congr 2; omega) (by omega)]
  exact Entails.refl _

/-- The arena after the call, as the contract states it. -/
theorem heap_post (ds : List Nat) (hl : ds.length = 67) (off0 pOff off : Nat)
    (h1 : off0 ≤ pOff) (h2 : pOff + 268 ≤ off) (h3 : off ≤ 0x1000000) (h4 : off ≤ off0 + 1800) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc ds) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗ HeapAt off ⊢
    ∃∗ off' : Nat, ⌜off0 ≤ off' ∧ off' ≤ 0x1000000 ∧ off' ≤ off0 + 1800⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off' - off0) ∗ HeapAt off' := by
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000 ∧ o ≤ off0 + 1800⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off)
  refine Entails.trans ?_ (Entails.pure_right ⟨by omega, h3, h4⟩ (Entails.refl _))
  rw [← sepConj_assoc _ _ (HeapAt off), ← sepConj_assoc _ _ (HeapAt off)]
  exact sepConj_mono_left (heap_merge ds hl off0 pOff off h1 h2 h3)

theorem heap_fold (off : Nat) (R : SepProp) :
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) ∗ R) = (HeapAt off ∗ R) := by
  simp only [HeapAt, sepConj_assoc]

theorem tables_fold (R : SepProp) :
    ((0x2001e0#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗ (0x2001e8#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗
      (0x2001f0#64 ↦₆₄ᵣ 0x0#64) ∗ (0x2001f8#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗
      (0x200200#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗ (0x200208#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗
      (0x200230#64 ↦₆₄ᵣ 0xfffffff800000000#64) ∗ (0x200238#64 ↦₆₄ᵣ 0xffffffe8fffffff0#64) ∗
      (0x200280#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗ (0x200288#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ R) =
    (Tables ∗ R) := by
  simp only [Tables, sepConj_assoc]

theorem saved_fold (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) (R : SepProp) :
    (((sp + 816#64) ↦₆₄ x29) ∗ ((sp + 824#64) ↦₆₄ x30) ∗ ((sp + 832#64) ↦₆₄ x28) ∗ ((sp + 840#64) ↦₆₄ x27) ∗ ((sp + 848#64) ↦₆₄ x26) ∗ ((sp + 856#64) ↦₆₄ x25) ∗ ((sp + 864#64) ↦₆₄ x24) ∗ ((sp + 872#64) ↦₆₄ x23) ∗ ((sp + 880#64) ↦₆₄ x22) ∗ ((sp + 888#64) ↦₆₄ x21) ∗ ((sp + 896#64) ↦₆₄ x20) ∗ ((sp + 904#64) ↦₆₄ x19) ∗ R) =
    (Saved (sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ R) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 912#64 - 96#64 = sp + 816#64 from by bv_omega,
    show sp + 912#64 - 88#64 = sp + 824#64 from by bv_omega,
    show sp + 912#64 - 80#64 = sp + 832#64 from by bv_omega,
    show sp + 912#64 - 72#64 = sp + 840#64 from by bv_omega,
    show sp + 912#64 - 64#64 = sp + 848#64 from by bv_omega,
    show sp + 912#64 - 56#64 = sp + 856#64 from by bv_omega,
    show sp + 912#64 - 48#64 = sp + 864#64 from by bv_omega,
    show sp + 912#64 - 40#64 = sp + 872#64 from by bv_omega,
    show sp + 912#64 - 32#64 = sp + 880#64 from by bv_omega,
    show sp + 912#64 - 24#64 = sp + 888#64 from by bv_omega,
    show sp + 912#64 - 16#64 = sp + 896#64 from by bv_omega,
    show sp + 912#64 - 8#64 = sp + 904#64 from by bv_omega]

theorem m576d (x : BitVec 64) (R : SepProp) :
    (memRegion (x + 576#64) 28 ∗ memRegion (x + 604#64) 180 ∗ R) =
      (memRegion (x + 576#64) 32 ∗ memRegion (x + 608#64) 176 ∗ R) := by
  rw [← sepConj_assoc, ← m576c, m576b, sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `xmss_pk_from_sig::<32>` meets `xpk32Spec`, given `grow_one`, `reserve`, `start`,
`thash_pair` and `memcpy`. -/
theorem xpk32_ok (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 Harness.Alloc.growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 Harness.Alloc.doReserveSpec)
    (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x231500#64 xpk32Spec := by
  have hwd := WDig32.wdig32_ok hgo hdr
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, sigp, msgp, seedp, sig, msg, seed, layer, tree, kp, hp, off0⟩ R s0 hpc hrun hpre hal
  simp only [xpk32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hseed, hmsg, hsig, hsl, hp0, hhp, hoff⟩, hm⟩ := hpre
  rw [show stackFrameAt s0.sp 1936 = (stackFrameAt s0.sp 912 ∗ stackFrameAt (s0.sp - 912#64) 1024)
      from stackFrameAt_split s0.sp 912 1024,
    show stackFrameAt s0.sp 912 = memRegion (s0.sp - 912#64) 912 from stackFrameAt_eq_memRegion s0.sp 912,
    frame912, f1024b] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  wp_reframe [((s0.sp - 96#64) ↦₆₄ y11), ((s0.sp - 88#64) ↦₆₄ y10), ((s0.sp - 80#64) ↦₆₄ y9), ((s0.sp - 72#64) ↦₆₄ y8), ((s0.sp - 64#64) ↦₆₄ y7), ((s0.sp - 56#64) ↦₆₄ y6), ((s0.sp - 48#64) ↦₆₄ y5), ((s0.sp - 40#64) ↦₆₄ y4), ((s0.sp - 32#64) ↦₆₄ y3), ((s0.sp - 24#64) ↦₆₄ y2), ((s0.sp - 16#64) ↦₆₄ y1), ((s0.sp - 8#64) ↦₆₄ y0),
    ((s0.sp - 912#64 + 8#64) ↦₆₄ y21), ((s0.sp - 912#64 + 20#64) ↦₃₂ y19),
    ((s0.sp - 912#64 + 24#64) ↦₆₄ y18),
    ((s0.sp - 912#64 + 56#64) ↦₆₄ y14), (s0.sp ↦₃₂ layer)]
  simp only [sepConj_assoc]
  refine ppro s0 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 y21 y18 y14 y19 layer _ _ _ hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 e0 e1 e19 e21 e22 e26 e27 hv1
  rw [← hsp1]
  wp_reframe [memRegion (s1.sp + 72#64) 24, msgp ↦ₛ msg, HeapAt off0, stackFrameAt s1.sp 224]
  simp only [sepConj_assoc]
  rw [heap_fold]
  refine call_wdig32 hwd s1 (s1.sp + 72#64) msgp msg off0 hmsg hoff _ _ _ _ hpc1 hrun1 hal1 hlr1
    (by rw [e0, hsp1]; bv_omega) (by rw [e1, hx5]) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 capF pOff off hq1 hq2 hq3 hq4
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs2
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hsp2]
  simp only [hx0, hx1, hx3, hx4]
  rw [Climb16.trunc_ofNat hp (by omega)]
  wp_reframe [stackFrameAt s2.sp 224, stackFrameAt (s2.sp - 224#64) 288]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← f512b]
  wp_reframe [memRegion (s2.sp + 96#64) 208, memRegion (s2.sp + 576#64) 28,
    (s2.sp + 72#64) ↦₆₄ BitVec.ofNat 64 capF,
    (s2.sp + 80#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff), (s2.sp + 88#64) ↦₆₄ 67#64,
    (s2.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length, (s2.sp + 32#64) ↦₆₄ y17,
    (s2.sp + 40#64) ↦₆₄ y16, (s2.sp + 48#64) ↦₆₄ y15, (s2.sp + 64#64) ↦₆₄ y13,
    seedp ↦ₛ seed, Tables, rc, stackFrameAt s2.sp 512]
  simp only [sepConj_assoc]
  rw [tables_fold]
  refine pset hs32 s2 seedp tree _ _ sig.length hsl seed hseed layer kp y13 y17 y16 y15
    _ _ _ hpc2 hrun2 hal2 ?_ ?_ ?_ ?_ ?_ ?_
  · first | rw [c19, e19, hx7] | rw [← c19, e19, hx7]
  · first | rw [c21, e21, hx6] | rw [← c21, e21, hx6]
  · first | rw [c22, e22, hx2] | rw [← c22, e22, hx2]
  · first | rw [c26, e26] | rw [← c26, e26]
  · first | (rw [c27, e27, hsp2, hsp1]; bv_omega) | (rw [← c27, e27, hsp2, hsp1]; bv_omega)
  intro s3 hpc3 hrun3 hal3 hsp3 hR3 h24' hv3
  rw [← hsp3]
  wp_reframe [At (s3.sp + 576#64) layer tree 1#32 kp 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s3.sp + 576#64) 28, memRegion (s3.sp + 604#64) 180]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← m576c]
  wp_reframe [(s3.sp + 96#64) ↦₆₄* (result seed layer tree 1#32 kp 0#32 0#32).1,
    (s3.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree 1#32 kp 0#32 0#32).2,
    memRegion (s3.sp + 304#64) 32, memRegion (s3.sp + 336#64) 28, memRegion (s3.sp + 368#64) 208,
    memRegion (s3.sp + 576#64) 208, memRegion (s3.sp + 784#64) 32, (s3.sp + 64#64) ↦₆₄ tree,
    (s3.sp + 24#64) ↦₆₄ BitVec.ofNat 64 sig.length, (s3.sp + 32#64) ↦₆₄ 67#64,
    (s3.sp + 40#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff),
    (s3.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (sig.length / 32),
    (s3.sp + 56#64) ↦₆₄ sigp, seedp ↦ₛ seed,
    (0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig32.wdig msg), sigp ↦ₛ sig, Tables, rc,
    stackFrameAt s3.sp 512, (s3.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp, TreeTyp,
    stackFrameAt (s3.sp - 512#64) 512]
  simp only [sepConj_assoc]
  rw [tables_fold]
  refine pcore hmc hs32 hpair s3 seedp sigp _ seed sig (WDig32.wdig msg) layer tree kp
    (sig.length / 32) hp hseed (wdig_length msg hmsg) (wdig_lt msg) hsig hsl (by omega) (by omega)
    hp0 hhp _ _ _ hpc3 hrun3 hal3 hR3 h24' ?_
  intro s4 hpc4 hrun4 hal4 hsp4 hv4
  wp_reframe [memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0),
    (0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig32.wdig msg),
    memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)), HeapAt off]
  refine atom_weaken (heap_post _ (wdig_length msg hmsg) off0 pOff off hq1 hq2 hq3 hq4) ?_
  rw [show s0.sp - 96#64 = s4.sp + 816#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 88#64 = s4.sp + 824#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 80#64 = s4.sp + 832#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 72#64 = s4.sp + 840#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 64#64 = s4.sp + 848#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 56#64 = s4.sp + 856#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 48#64 = s4.sp + 864#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 40#64 = s4.sp + 872#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 32#64 = s4.sp + 880#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 24#64 = s4.sp + 888#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 16#64 = s4.sp + 896#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega,
    show s0.sp - 8#64 = s4.sp + 904#64 from by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega]
  rw [← hsp4]
  wp_reframe [memRegion out 32, (s4.sp + 784#64) ↦ₛ rootP seed layer tree kp sig (WDig32.wdig msg) hp,
    (s4.sp + 8#64) ↦₆₄ out, (s4.sp + 816#64) ↦₆₄ s0.readReg64 (.gpr 29#5),
    (s4.sp + 824#64) ↦₆₄ s0.readReg64 (.gpr 30#5),
    (s4.sp + 832#64) ↦₆₄ s0.readReg64 (.gpr 28#5),
    (s4.sp + 840#64) ↦₆₄ s0.readReg64 (.gpr 27#5),
    (s4.sp + 848#64) ↦₆₄ s0.readReg64 (.gpr 26#5),
    (s4.sp + 856#64) ↦₆₄ s0.readReg64 (.gpr 25#5),
    (s4.sp + 864#64) ↦₆₄ s0.readReg64 (.gpr 24#5),
    (s4.sp + 872#64) ↦₆₄ s0.readReg64 (.gpr 23#5),
    (s4.sp + 880#64) ↦₆₄ s0.readReg64 (.gpr 22#5),
    (s4.sp + 888#64) ↦₆₄ s0.readReg64 (.gpr 21#5),
    (s4.sp + 896#64) ↦₆₄ s0.readReg64 (.gpr 20#5),
    (s4.sp + 904#64) ↦₆₄ s0.readReg64 (.gpr 19#5)]
  simp only [sepConj_assoc]
  rw [saved_fold]
  refine xexit hmc s4 out _ (rootP_length seed layer tree kp sig (WDig32.wdig msg) hp) _ _ _ _ _ _ _ _
    _ _ _ _ _ _ hpc4 hrun4 hal4 ?_
  intro s5 hpc5 hrun5 hsp5 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv5
  have hs0 : s0.sp = s4.sp + 912#64 := by rw [hsp4, hsp3, hsp2, hsp1]; bv_omega
  refine ⟨fun hmf => ?_, by rw [hsp5, hs0], r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    hv5.trans (hv4.trans (hv3.trans (cv.trans hv1)))⟩
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  clear hmf hm
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (rootP_length seed layer tree kp sig (WDig32.wdig msg) hp))))) ?_
  simp only [xpk32Spec]
  rw [show stackFrameAt s0.sp 1936 = (stackFrameAt s0.sp 912 ∗ stackFrameAt (s0.sp - 912#64) 1024)
      from stackFrameAt_split s0.sp 912 1024,
    show stackFrameAt s0.sp 912 = memRegion (s0.sp - 912#64) 912 from stackFrameAt_eq_memRegion s0.sp 912,
    frame912]
  rw [hs0, show s4.sp + 912#64 - 912#64 = s4.sp from by bv_omega, m368b, m576d]
  sep_entail

end Harness.Shake.Xpk32
