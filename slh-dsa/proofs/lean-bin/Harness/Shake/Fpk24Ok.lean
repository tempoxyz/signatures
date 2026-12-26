/-
`fors_pk_from_sig::<24>`'s contract, `fpk24Spec`, and `fpk24_ok`: from the caller's 1936 bytes
(the saves, the 832-byte frame, the callees) to `out = finishRef …`.
-/
import Harness.Shake.Fpk24Spec
import Harness.Shake.Fpk16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24 Harness.Alloc
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28 atom_weaken Saved)

namespace Harness.Shake.Fpk24

arm64_proof_prelude

/-- `fors_pk_from_sig::<24>(out, a, K, sig, md, PK.seed, adrs)`: `x1 = a`, `x2 = K`, the
signature `sig` at `x3` (length `x4`), the digest at `x5` (length `x6`), `PK.seed` at `x7`,
the address pointer on the stack. The digit vector stays on the bump arena. -/
def fpk24Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 × Nat × Nat × Nat) where
  pre := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = md ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length ∧ s0.readReg64 (.gpr 7#5) = seedp ∧
      0 < a ∧ a < 24 ∧ 0 < K ∧ K < 2 ^ 20 ∧ off0 + 20 * K + 20 ≤ 0x1000000 ∧
      (a * K + 7) / 8 ≤ bytes.length ∧ bytes.length < 2 ^ 32 ∧ K * 2 ^ a ≤ 2 ^ 32 ∧
      24 * (K * (a + 1)) ≤ sig.length ∧ sig.length < 2 ^ 32 ∧ seed.length = 24⌝ ∗
    memRegion out 24 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 1936
  post := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 _ =>
    (out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1
      (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 24) ∗
    (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1936

/-- The caller's 1936 bytes: the 928-byte frame (saves at the top) in the pieces the prologue and
the body use, then the 1008 bytes the callees use. -/
theorem fpre (sp : BitVec 64) : stackFrameAt sp 1936 =
    (memRegion (sp - 928#64) 8 ∗
      memRegion (sp - 928#64 + 8#64) 8 ∗
      memRegion (sp - 928#64 + 16#64) 8 ∗
      memRegion (sp - 928#64 + 24#64) 8 ∗
      memRegion (sp - 928#64 + 32#64) 8 ∗
      memRegion (sp - 928#64 + 40#64) 8 ∗
      memRegion (sp - 928#64 + 48#64) 8 ∗
      memRegion (sp - 928#64 + 56#64) 4 ∗
      memRegion (sp - 928#64 + 60#64) 4 ∗
      memRegion (sp - 928#64 + 64#64) 4 ∗
      memRegion (sp - 928#64 + 68#64) 4 ∗
      memRegion (sp - 928#64 + 72#64) 8 ∗
      memRegion (sp - 928#64 + 80#64) 8 ∗
      memRegion (sp - 928#64 + 88#64) 8 ∗
      memRegion (sp - 928#64 + 96#64) 8 ∗
      memRegion (sp - 928#64 + 104#64) 208 ∗
      memRegion (sp - 928#64 + 312#64) 24 ∗
      memRegion (sp - 928#64 + 336#64) 24 ∗
      memRegion (sp - 928#64 + 360#64) 28 ∗
      memRegion (sp - 928#64 + 388#64) 4 ∗
      memRegion (sp - 928#64 + 392#64) 208 ∗
      memRegion (sp - 928#64 + 600#64) 8 ∗
      memRegion (sp - 928#64 + 608#64) 8 ∗
      memRegion (sp - 928#64 + 616#64) 8 ∗
      memRegion (sp - 928#64 + 624#64) 4 ∗
      memRegion (sp - 928#64 + 628#64) 180 ∗
      memRegion (sp - 928#64 + 808#64) 24 ∗
      memRegion (sp - 928#64 + 832#64) 8 ∗
      memRegion (sp - 928#64 + 840#64) 8 ∗
      memRegion (sp - 928#64 + 848#64) 8 ∗
      memRegion (sp - 928#64 + 856#64) 8 ∗
      memRegion (sp - 928#64 + 864#64) 8 ∗
      memRegion (sp - 928#64 + 872#64) 8 ∗
      memRegion (sp - 928#64 + 880#64) 8 ∗
      memRegion (sp - 928#64 + 888#64) 8 ∗
      memRegion (sp - 928#64 + 896#64) 8 ∗
      memRegion (sp - 928#64 + 904#64) 8 ∗
      memRegion (sp - 928#64 + 912#64) 8 ∗
      memRegion (sp - 928#64 + 920#64) 8 ∗
      stackFrameAt (sp - 928#64) 512 ∗ stackFrameAt (sp - 928#64 - 512#64) 496) := by
  rw [show stackFrameAt sp 1936 = (stackFrameAt sp 928 ∗ stackFrameAt (sp - 928#64) 1008)
      from stackFrameAt_split sp 928 1008,
    show stackFrameAt sp 928 = memRegion (sp - 928#64) 928 from stackFrameAt_eq_memRegion sp 928,
    show stackFrameAt (sp - 928#64) 1008 = (stackFrameAt (sp - 928#64) 512 ∗
      stackFrameAt (sp - 928#64 - 512#64) 496) from stackFrameAt_split _ 512 496]
  rw [memRegion_split (sp - 928#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 8#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 16#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 24#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 32#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 40#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 48#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 56#64) 4 868 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 60#64) 4 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 64#64) 4 860 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 68#64) 4 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 72#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 80#64) 8 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 88#64) 8 832 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 96#64) 8 824 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 104#64) 208 616 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 312#64) 24 592 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 336#64) 24 568 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 360#64) 28 540 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 388#64) 4 536 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 392#64) 208 328 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 600#64) 8 320 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 608#64) 8 312 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 616#64) 8 304 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 624#64) 4 300 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 628#64) 180 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 808#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 832#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 840#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 848#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 856#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 864#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 872#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 880#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 888#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 896#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 904#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 928#64 + 912#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

/-- The same bytes after the body, the frame below `x`. -/
theorem fpost (x : BitVec 64) : stackFrameAt (x + 928#64) 1936 =
    (memRegion (x) 8 ∗
      memRegion (x + 8#64) 8 ∗
      memRegion (x + 16#64) 8 ∗
      memRegion (x + 24#64) 8 ∗
      memRegion (x + 32#64) 8 ∗
      memRegion (x + 40#64) 8 ∗
      memRegion (x + 48#64) 8 ∗
      memRegion (x + 56#64) 4 ∗
      memRegion (x + 60#64) 4 ∗
      memRegion (x + 64#64) 4 ∗
      memRegion (x + 68#64) 4 ∗
      memRegion (x + 72#64) 8 ∗
      memRegion (x + 80#64) 8 ∗
      memRegion (x + 88#64) 8 ∗
      memRegion (x + 96#64) 8 ∗
      memRegion (x + 104#64) 208 ∗
      memRegion (x + 312#64) 24 ∗
      memRegion (x + 336#64) 24 ∗
      memRegion (x + 360#64) 28 ∗
      memRegion (x + 388#64) 4 ∗
      memRegion (x + 392#64) 208 ∗
      memRegion (x + 600#64) 8 ∗
      memRegion (x + 608#64) 8 ∗
      memRegion (x + 616#64) 8 ∗
      memRegion (x + 624#64) 4 ∗
      memRegion (x + 628#64) 180 ∗
      memRegion (x + 808#64) 24 ∗
      memRegion (x + 832#64) 8 ∗
      memRegion (x + 840#64) 8 ∗
      memRegion (x + 848#64) 8 ∗
      memRegion (x + 856#64) 8 ∗
      memRegion (x + 864#64) 8 ∗
      memRegion (x + 872#64) 8 ∗
      memRegion (x + 880#64) 8 ∗
      memRegion (x + 888#64) 8 ∗
      memRegion (x + 896#64) 8 ∗
      memRegion (x + 904#64) 8 ∗
      memRegion (x + 912#64) 8 ∗
      memRegion (x + 920#64) 8 ∗
      stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗ stackFrameAt (x - 512#64) 496) := by
  rw [show stackFrameAt (x + 928#64) 1936 = (stackFrameAt (x + 928#64) 928 ∗
      stackFrameAt (x + 928#64 - 928#64) 1008) from stackFrameAt_split _ 928 1008,
    show stackFrameAt (x + 928#64) 928 = memRegion (x + 928#64 - 928#64) 928 from
      stackFrameAt_eq_memRegion _ 928,
    show x + 928#64 - 928#64 = x from by bv_omega,
    show stackFrameAt x 1008 = (stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 832)
      from stackFrameAt_split x 176 832,
    show stackFrameAt (x - 176#64) 832 = (stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 176#64 - 336#64) 496) from stackFrameAt_split _ 336 496,
    show x - 176#64 - 336#64 = x - 512#64 from by bv_omega]
  rw [memRegion_split (x) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 8#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 16#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 24#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 32#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 40#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 48#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 56#64) 4 868 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 60#64) 4 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 64#64) 4 860 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 68#64) 4 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 72#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 80#64) 8 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 88#64) 8 832 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 96#64) 8 824 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 104#64) 208 616 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 312#64) 24 592 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 336#64) 24 568 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 360#64) 28 540 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 388#64) 4 536 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 392#64) 208 328 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 600#64) 8 320 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 608#64) 8 312 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 616#64) 8 304 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 624#64) 4 300 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 628#64) 180 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 808#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 832#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 840#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 848#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 856#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 864#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 872#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 880#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 888#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 896#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 904#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 912#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

theorem m600 (x : BitVec 64) :
    memRegion (x + 600#64) 208 = memRegion (x + 600#64) 28 ∗ memRegion (x + 628#64) 180 := by
  rw [show memRegion (x + 600#64) 208 = memRegion (x + 600#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem m600p (x : BitVec 64) (R : SepProp) :
    (memRegion (x + 600#64) 208 ∗ R) = (memRegion (x + 600#64) 8 ∗ memRegion (x + 608#64) 8 ∗
      memRegion (x + 616#64) 8 ∗ memRegion (x + 624#64) 4 ∗ memRegion (x + 628#64) 180 ∗ R) := by
  rw [show memRegion (x + 600#64) 208 = memRegion (x + 600#64) (8 + (8 + (8 + (4 + 180)))) from rfl,
    memRegion_split (x + 600#64) 8 _ (by decide),
    memRegion_split (x + 600#64 + 8#64) 8 _ (by decide),
    memRegion_split (x + 600#64 + 8#64 + 8#64) 8 _ (by decide),
    memRegion_split (x + 600#64 + 8#64 + 8#64 + 8#64) 4 180 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem m392 (x : BitVec 64) :
    memRegion (x + 392#64) 208 = memRegion (x + 392#64) 24 ∗ memRegion (x + 416#64) 184 := by
  rw [show memRegion (x + 392#64) 208 = memRegion (x + 392#64) (24 + 184) from rfl,
    memRegion_split _ 24 184 (by decide), BitVec.add_assoc]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `fors_pk_from_sig::<24>` meets `fpk24Spec`, given `grow_one`, `start`, `thash` and
`memcpy`. -/
theorem fpk24_ok (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 Harness.Alloc.growOneSpec)
    (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x22e134#64 fpk24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0⟩
    R s0 hpc hrun hpre hal
  simp only [fpk24Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, ha0, ha, hK0, hk20, hheap, hL, hbl, hKa, hsig,
    hsl, hseed⟩, hm⟩ := hpre
  have hK32 : K < 2 ^ 32 := by omega
  rw [fpre] at hm
  rw [show s0.sp - 928#64 + 8#64 = s0.sp - 920#64 from by bv_omega,
    show s0.sp - 928#64 + 80#64 = s0.sp - 848#64 from by bv_omega,
    show s0.sp - 928#64 + 88#64 = s0.sp - 840#64 from by bv_omega,
    show s0.sp - 928#64 + 96#64 = s0.sp - 832#64 from by bv_omega,
    show s0.sp - 928#64 + 600#64 = s0.sp - 328#64 from by bv_omega,
    show s0.sp - 928#64 + 608#64 = s0.sp - 320#64 from by bv_omega,
    show s0.sp - 928#64 + 616#64 = s0.sp - 312#64 from by bv_omega,
    show s0.sp - 928#64 + 832#64 = s0.sp - 96#64 from by bv_omega,
    show s0.sp - 928#64 + 840#64 = s0.sp - 88#64 from by bv_omega,
    show s0.sp - 928#64 + 848#64 = s0.sp - 80#64 from by bv_omega,
    show s0.sp - 928#64 + 856#64 = s0.sp - 72#64 from by bv_omega,
    show s0.sp - 928#64 + 864#64 = s0.sp - 64#64 from by bv_omega,
    show s0.sp - 928#64 + 872#64 = s0.sp - 56#64 from by bv_omega,
    show s0.sp - 928#64 + 880#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 928#64 + 888#64 = s0.sp - 40#64 from by bv_omega,
    show s0.sp - 928#64 + 896#64 = s0.sp - 32#64 from by bv_omega,
    show s0.sp - 928#64 + 904#64 = s0.sp - 24#64 from by bv_omega,
    show s0.sp - 928#64 + 912#64 = s0.sp - 16#64 from by bv_omega,
    show s0.sp - 928#64 + 920#64 = s0.sp - 8#64 from by bv_omega] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨c920, c912, c904, c896, c888, c880, c872, c864, c856, c848, c840, c832, c624, c616, c608, c600, c388, c96, c88, c80, c72, c68, c64, c60, c56, c48, c40, c32, c24, c16, c8, c0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  wp_reframe [(s0.sp - 96#64) ↦₆₄ c832, (s0.sp - 88#64) ↦₆₄ c840, (s0.sp - 80#64) ↦₆₄ c848, (s0.sp - 72#64) ↦₆₄ c856, (s0.sp - 64#64) ↦₆₄ c864, (s0.sp - 56#64) ↦₆₄ c872, (s0.sp - 48#64) ↦₆₄ c880, (s0.sp - 40#64) ↦₆₄ c888, (s0.sp - 32#64) ↦₆₄ c896, (s0.sp - 24#64) ↦₆₄ c904, (s0.sp - 16#64) ↦₆₄ c912, (s0.sp - 8#64) ↦₆₄ c920, (s0.sp - 920#64) ↦₆₄ c8, (s0.sp - 848#64) ↦₆₄ c80, (s0.sp - 840#64) ↦₆₄ c88, (s0.sp - 832#64) ↦₆₄ c96, (s0.sp - 328#64) ↦₆₄ c600, (s0.sp - 320#64) ↦₆₄ c608, (s0.sp - 312#64) ↦₆₄ c616]
  simp only [sepConj_assoc]
  refine fpro s0 c832 c840 c848 c856 c864 c872 c880 c888 c896 c904 c912 c920 c8 c80 c88 c96 c600 c608 c616 a K ha hK0 hK32
    _ _ _ hpc hrun hal hx1 hx2 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 e8 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev1
  rw [← hsp1, show s0.sp = s1.sp + 928#64 from by rw [hsp1]; bv_omega, hx0, hx3, hx4, hx7]
  -- the digits
  rw [Fpk16.sf512 s1.sp]
  wp_reframe [(s1.sp + 600#64) ↦₆₄ BitVec.ofNat 64 0, (s1.sp + 608#64) ↦₆₄ 4#64, HeapAt off0,
    (s1.sp + 616#64) ↦₆₄ BitVec.ofNat 64 0, stackFrameAt s1.sp 112, md ↦ₛ bytes]
  simp only [sepConj_assoc]
  rw [heap_fold, vec0]
  refine b2b_loop hgo md bytes a K off0 ha ha0 hbl hk20 hheap hL K [] 0 0 0 s1 4#64 _ 0 0 off0 _ _ _
    (by simp) hK0 ⟨by simp, by simp, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩ (by omega)
    (by simp) hpc1 hrun1 hal1 e8 (by rw [e20]; rfl) e21 e22 e23 (e25.trans hx6) (e26.trans hx5)
    e28 e29 e27 ?_
  intro s2 ptr cap g off hok hpc2 hrun2 hal2 hsp2 h8 hk2
  simp only [List.nil_append]
  rw [← hsp2]
  wp_reframe [(s2.sp + 600#64) ↦₆₄ BitVec.ofNat 64 cap, (s2.sp + 608#64) ↦₆₄ ptr,
    (s2.sp + 616#64) ↦₆₄ BitVec.ofNat 64 K, (s2.sp + 624#64) ↦₃₂ c624,
    (s2.sp + 16#64) ↦₆₄ c16, (s2.sp + 24#64) ↦₆₄ c24, (s2.sp + 40#64) ↦₆₄ c40,
    (s2.sp + 60#64) ↦₃₂ c60, (s2.sp + 64#64) ↦₃₂ c64, (s2.sp + 68#64) ↦₃₂ c68,
    (s2.sp + 72#64) ↦₆₄ c72, (s2.sp + 96#64) ↦₆₄ seedp,
    seedp ↦ₛ seed, memRegion (s2.sp + 104#64) 208, (s2.sp + 928#64) ↦₆₄ adrsp,
    At adrsp layer tree typ kp w2 w3, Tables, rc, stackFrameAt s2.sp 112,
    stackFrameAt (s2.sp - 112#64) 64, stackFrameAt (s2.sp - 176#64) 336]
  simp only [sepConj_assoc]
  rw [Fpk16.at_fold adrsp layer tree typ kp w2 w3, Fpk16.tables_fold, Fpk16.j512]
  refine fset hst s2 ptr seedp adrsp (BitVec.ofNat 64 cap) (BitVec.ofNat 64 K) c16 c24 c40 c72
    c624 c60 c64 c68 seed hseed layer typ kp w2 w3 tree a K ha hK0 hK32
    _ _ _ hpc2 hrun2 hal2 ((hk2.1 19#5 (by simp)).trans e19) ((hk2.1 23#5 (by simp)).trans e23)
    ((hk2.1 24#5 (by simp)).trans e24) ((hk2.1 27#5 (by simp)).trans e27) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 f8 f11 f29 f23 f27 f19 f20 f22 f24 f21 f28 fv3
  rw [← hsp3]
  wp_reframe [memRegion (s3.sp + 312#64) 24]
  refine sepWP_bytes 24 (by decide) fun node hn => ?_
  wp_reframe [memRegion (s3.sp + 336#64) 24]
  refine sepWP_bytes 24 (by decide) fun junk hj => ?_
  wp_reframe [memRegion (s3.sp + 360#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [cells_at]
  wp_reframe [At (s3.sp + 600#64) layer tree 4#32 kp 0#32 0#32]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s3.sp + 600#64) 28, memRegion (s3.sp + 628#64) 180]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← m600]
  rw [show c48 = BitVec.ofNat 64 c48.toNat from by simp]
  wp_reframe [(s3.sp + 16#64) ↦₆₄ ptr, (s3.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (a + 1),
    (s3.sp + 32#64) ↦₆₄ c32, ptr ↦ₛ enc (Spec.base2bGo bytes a K 0 0 0),
    (s3.sp + 104#64) ↦₆₄* (tStart seed layer tree kp).1,
    (s3.sp + 304#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2,
    stackFrameAt (s3.sp - 512#64) 496, (s3.sp + 48#64) ↦₆₄ BitVec.ofNat 64 c48.toNat,
    (s3.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length, (s3.sp + 80#64) ↦₆₄ sigp,
    (s3.sp + 72#64) ↦₆₄ tree, (s3.sp + 68#64) ↦₃₂ layer, (s3.sp + 60#64) ↦₃₂ typ,
    (s3.sp + 64#64) ↦₃₂ kp, (s3.sp + 40#64) ↦₆₄ BitVec.ofNat 64 a,
    (s3.sp + 312#64) ↦ₛ node, (s3.sp + 336#64) ↦ₛ junk, memRegion (s3.sp + 808#64) 24,
    sigp ↦ₛ sig, (s3.sp + 96#64) ↦₆₄ seedp, seedp ↦ₛ seed, At (s3.sp + 360#64) o1 o0 o2 o3 o4 o5,
    memRegion (s3.sp + 392#64) 208, memRegion (s3.sp + 600#64) 208, Tables, rc,
    stackFrameAt s3.sp 512]
  simp only [sepConj_assoc]
  rw [Fpk16.at_fold (s3.sp + 360#64) o1 o0 o2 o3 o4 o5, Fpk16.tables_fold]
  refine trees hmc hst hth s3 sigp seedp ptr tree c32 sig seed node junk (Fpk16.digits bytes a K)
    hseed hn hj (tStart seed layer tree kp).1 (Sponge.absorbL_length _ _ rfl) _
    (Sponge.absorbL_pos _ _ (by decide)) layer typ kp o1 o0 o2 o3 o4 o5 c48.toNat 0 a K ha0 ha
    (Fpk16.b2bGo_length bytes a K 0 0 0).symm hK0 hK32
    (fun j hj => Fpk16.b2bGo_lt bytes a K 0 0 0 _ (List.getElem_mem hj)) hKa hsig hsl _ _ _
    hpc3 hrun3 hal3 f8 f11 f29 f23 f27 (by rw [f19, hsp3]) (by rw [f20, hsp3]) (by rw [f22, hsp3])
    (by rw [f24, hsp3]) (by rw [f21, hsp3]) (by rw [f28, hsp3]) ?_
  intro s4 node' junk' l t ty kk v2 v3 z' b' hn' hj' hpc4 hrun4 hal4 hsp4 g29 hk4
  rw [← hsp4]
  simp only [TB, CInv, PairG]
  rw [show Sponge.absorbL ((tStart seed layer tree kp).1, (tStart seed layer tree kp).2)
      (rootsFrom seed layer tree typ kp sig (Fpk16.digits bytes a K) a 0 (K - 0)) =
      rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K from by rw [Nat.sub_zero]]
  rw [m392]
  wp_reframe [memRegion (s4.sp + 392#64) 24, memRegion out 24,
    (s4.sp + 104#64) ↦₆₄* (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1,
    (s4.sp + 304#64) ↦₆₄ BitVec.ofNat 64 (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2,
    memRegion (s4.sp + 600#64) 208, (s4.sp + 8#64) ↦₆₄ out, rc, stackFrameAt s4.sp 512]
  simp only [sepConj_assoc]
  rw [Fpk16.s176, show s4.sp + 304#64 = s4.sp + 104#64 + 200#64 from by bv_omega]
  refine fin_out hmc s4 out _ (Sponge.absorbL_length _ _ (Sponge.absorbL_length _ _ rfl)) _
    (Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))) _ _ _ hpc4 hrun4 hal4 ?_
  intro s5 hpc5 hrun5 hal5 hsp5 hk5
  rw [← hsp5]
  wp_reframe [19154488#64 ↦₆₄ BitVec.ofNat 64 off,
    memRegion (2377272#64 + BitVec.ofNat 64 off) (16777216 - off)]
  simp only [sepConj_assoc]
  rw [heap_fold]
  wp_reframe [ptr ↦ₛ enc (Fpk16.digits bytes a K),
    memRegion (ptr + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes a K 0 0 0).length))
      (4 * cap - 4 * (Spec.base2bGo bytes a K 0 0 0).length),
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) g, HeapAt off]
  refine atom_weaken (Fpk24.heap_post ptr (Fpk16.digits bytes a K) K cap off0 g off
    (Fpk16.b2bGo_length bytes a K 0 0 0) hok) ?_
  wp_reframe [(s5.sp + 312#64) ↦ₛ node']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hn') ?_
  wp_reframe [(s5.sp + 336#64) ↦ₛ junk']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hj') ?_
  wp_reframe [At (s5.sp + 360#64) l t ty kk v2 v3]
  refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [(s5.sp + 928#64 - 96#64) ↦₆₄ s0.readReg64 (.gpr 29#5),
    (s5.sp + 928#64 - 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5),
    (s5.sp + 928#64 - 80#64) ↦₆₄ s0.readReg64 (.gpr 28#5),
    (s5.sp + 928#64 - 72#64) ↦₆₄ s0.readReg64 (.gpr 27#5),
    (s5.sp + 928#64 - 64#64) ↦₆₄ s0.readReg64 (.gpr 26#5),
    (s5.sp + 928#64 - 56#64) ↦₆₄ s0.readReg64 (.gpr 25#5),
    (s5.sp + 928#64 - 48#64) ↦₆₄ s0.readReg64 (.gpr 24#5),
    (s5.sp + 928#64 - 40#64) ↦₆₄ s0.readReg64 (.gpr 23#5),
    (s5.sp + 928#64 - 32#64) ↦₆₄ s0.readReg64 (.gpr 22#5),
    (s5.sp + 928#64 - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5),
    (s5.sp + 928#64 - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5),
    (s5.sp + 928#64 - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)]
  simp only [sepConj_assoc]
  rw [Fpk16.saved_fold]
  refine fepi s5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc5 hrun5 hal5 ?_
  intro s6 hpc6 hrun6 hsp6 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv6
  have hs0 : s0.sp = s5.sp + 928#64 := by rw [hsp5, hsp4, hsp3, hsp2, hsp1]; bv_omega
  refine ⟨fun hmf => ?_, hsp6, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    hv6.trans (hk5.2.2.trans (hk4.2.2.trans (fv3.trans (hk2.2.2.trans ev1))))⟩
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  clear hmf hm
  simp only [fpk24Spec]
  rw [hs0, fpost]
  simp only [Saved]
  rw [show s5.sp + 928#64 - 96#64 = s5.sp + 832#64 from by bv_omega,
    show s5.sp + 928#64 - 88#64 = s5.sp + 840#64 from by bv_omega,
    show s5.sp + 928#64 - 80#64 = s5.sp + 848#64 from by bv_omega,
    show s5.sp + 928#64 - 72#64 = s5.sp + 856#64 from by bv_omega,
    show s5.sp + 928#64 - 64#64 = s5.sp + 864#64 from by bv_omega,
    show s5.sp + 928#64 - 56#64 = s5.sp + 872#64 from by bv_omega,
    show s5.sp + 928#64 - 48#64 = s5.sp + 880#64 from by bv_omega,
    show s5.sp + 928#64 - 40#64 = s5.sp + 888#64 from by bv_omega,
    show s5.sp + 928#64 - 32#64 = s5.sp + 896#64 from by bv_omega,
    show s5.sp + 928#64 - 24#64 = s5.sp + 904#64 from by bv_omega,
    show s5.sp + 928#64 - 16#64 = s5.sp + 912#64 from by bv_omega,
    show s5.sp + 928#64 - 8#64 = s5.sp + 920#64 from by bv_omega]
  simp only [At, Tables, sepConj_assoc]
  rw [m392 s5.sp, m600p s5.sp]
  sep_entail

end Harness.Shake.Fpk24
