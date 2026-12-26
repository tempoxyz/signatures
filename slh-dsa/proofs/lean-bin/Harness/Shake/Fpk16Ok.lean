/-
`fors_pk_from_sig::<16>`'s contract, `fpk16Spec`, and `fpk16_ok`: from the caller's 1968 bytes
(the saves, the 880-byte frame, the callees) to `out = finishRef …`.
-/
import Harness.Shake.Fpk16Spec
import Harness.Shake.Fpk16Body
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- `fors_pk_from_sig::<16>(out, a, K, sig, md, PK.seed, adrs)`: `x1 = a`, `x2 = K`, the
signature `sig` at `x3` (length `x4`), the digest at `x5` (length `x6`), `PK.seed` at `x7`,
the address pointer on the stack. The digit vector stays on the bump arena. -/
def fpk16Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 × Nat × Nat × Nat) where
  pre := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = md ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length ∧ s0.readReg64 (.gpr 7#5) = seedp ∧
      0 < a ∧ a < 24 ∧ 0 < K ∧ K < 2 ^ 20 ∧ off0 + 20 * K + 20 ≤ 0x1000000 ∧
      (a * K + 7) / 8 ≤ bytes.length ∧ bytes.length < 2 ^ 32 ∧ K * 2 ^ a ≤ 2 ^ 32 ∧
      16 * (K * (a + 1)) ≤ sig.length ∧ sig.length < 2 ^ 32 ∧ seed.length = 16⌝ ∗
    memRegion out 16 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 1968
  post := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 _ =>
    (out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1
      (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2 16) ∗
    (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1968

/-- The caller's 1968 bytes: the 976-byte frame (saves at the top) in the pieces the prologue and
the body use, then the 992 bytes the callees use. -/
theorem fpre (sp : BitVec 64) : stackFrameAt sp 1968 =
    (memRegion (sp - 976#64) 16 ∗
      memRegion (sp - 976#64 + 16#64) 8 ∗
      memRegion (sp - 976#64 + 24#64) 8 ∗
      memRegion (sp - 976#64 + 32#64) 8 ∗
      memRegion (sp - 976#64 + 40#64) 8 ∗
      memRegion (sp - 976#64 + 48#64) 8 ∗
      memRegion (sp - 976#64 + 56#64) 8 ∗
      memRegion (sp - 976#64 + 64#64) 8 ∗
      memRegion (sp - 976#64 + 72#64) 8 ∗
      memRegion (sp - 976#64 + 80#64) 8 ∗
      memRegion (sp - 976#64 + 88#64) 8 ∗
      memRegion (sp - 976#64 + 96#64) 8 ∗
      memRegion (sp - 976#64 + 104#64) 8 ∗
      memRegion (sp - 976#64 + 112#64) 8 ∗
      memRegion (sp - 976#64 + 120#64) 8 ∗
      memRegion (sp - 976#64 + 128#64) 4 ∗
      memRegion (sp - 976#64 + 132#64) 4 ∗
      memRegion (sp - 976#64 + 136#64) 8 ∗
      memRegion (sp - 976#64 + 144#64) 8 ∗
      memRegion (sp - 976#64 + 152#64) 8 ∗
      memRegion (sp - 976#64 + 160#64) 8 ∗
      memRegion (sp - 976#64 + 168#64) 8 ∗
      memRegion (sp - 976#64 + 176#64) 8 ∗
      memRegion (sp - 976#64 + 184#64) 8 ∗
      memRegion (sp - 976#64 + 192#64) 208 ∗
      memRegion (sp - 976#64 + 400#64) 16 ∗
      memRegion (sp - 976#64 + 416#64) 16 ∗
      memRegion (sp - 976#64 + 432#64) 28 ∗
      memRegion (sp - 976#64 + 460#64) 4 ∗
      memRegion (sp - 976#64 + 464#64) 208 ∗
      memRegion (sp - 976#64 + 672#64) 8 ∗
      memRegion (sp - 976#64 + 680#64) 8 ∗
      memRegion (sp - 976#64 + 688#64) 8 ∗
      memRegion (sp - 976#64 + 696#64) 4 ∗
      memRegion (sp - 976#64 + 700#64) 180 ∗
      memRegion (sp - 976#64 + 880#64) 8 ∗
      memRegion (sp - 976#64 + 888#64) 8 ∗
      memRegion (sp - 976#64 + 896#64) 8 ∗
      memRegion (sp - 976#64 + 904#64) 8 ∗
      memRegion (sp - 976#64 + 912#64) 8 ∗
      memRegion (sp - 976#64 + 920#64) 8 ∗
      memRegion (sp - 976#64 + 928#64) 8 ∗
      memRegion (sp - 976#64 + 936#64) 8 ∗
      memRegion (sp - 976#64 + 944#64) 8 ∗
      memRegion (sp - 976#64 + 952#64) 8 ∗
      memRegion (sp - 976#64 + 960#64) 8 ∗
      memRegion (sp - 976#64 + 968#64) 8 ∗
      stackFrameAt (sp - 976#64) 512 ∗ stackFrameAt (sp - 976#64 - 512#64) 480) := by
  rw [show stackFrameAt sp 1968 = (stackFrameAt sp 976 ∗ stackFrameAt (sp - 976#64) 992)
      from stackFrameAt_split sp 976 992,
    show stackFrameAt sp 976 = memRegion (sp - 976#64) 976 from stackFrameAt_eq_memRegion sp 976,
    show stackFrameAt (sp - 976#64) 992 = (stackFrameAt (sp - 976#64) 512 ∗
      stackFrameAt (sp - 976#64 - 512#64) 480) from stackFrameAt_split _ 512 480]
  rw [memRegion_split (sp - 976#64) 16 960 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 16#64) 8 952 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 24#64) 8 944 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 32#64) 8 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 40#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 48#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 56#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 64#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 72#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 80#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 88#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 96#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 104#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 112#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 120#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 128#64) 4 844 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 132#64) 4 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 136#64) 8 832 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 144#64) 8 824 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 152#64) 8 816 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 160#64) 8 808 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 168#64) 8 800 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 176#64) 8 792 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 184#64) 8 784 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 192#64) 208 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 400#64) 16 560 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 416#64) 16 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 432#64) 28 516 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 460#64) 4 512 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 464#64) 208 304 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 672#64) 8 296 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 680#64) 8 288 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 688#64) 8 280 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 696#64) 4 276 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 700#64) 180 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 880#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 888#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 896#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 904#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 912#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 920#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 928#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 936#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 944#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 952#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 976#64 + 960#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

/-- The same bytes after the body, the frame below `x`. -/
theorem fpost (x : BitVec 64) : stackFrameAt (x + 976#64) 1968 =
    (memRegion (x) 16 ∗
      memRegion (x + 16#64) 8 ∗
      memRegion (x + 24#64) 8 ∗
      memRegion (x + 32#64) 8 ∗
      memRegion (x + 40#64) 8 ∗
      memRegion (x + 48#64) 8 ∗
      memRegion (x + 56#64) 8 ∗
      memRegion (x + 64#64) 8 ∗
      memRegion (x + 72#64) 8 ∗
      memRegion (x + 80#64) 8 ∗
      memRegion (x + 88#64) 8 ∗
      memRegion (x + 96#64) 8 ∗
      memRegion (x + 104#64) 8 ∗
      memRegion (x + 112#64) 8 ∗
      memRegion (x + 120#64) 8 ∗
      memRegion (x + 128#64) 4 ∗
      memRegion (x + 132#64) 4 ∗
      memRegion (x + 136#64) 8 ∗
      memRegion (x + 144#64) 8 ∗
      memRegion (x + 152#64) 8 ∗
      memRegion (x + 160#64) 8 ∗
      memRegion (x + 168#64) 8 ∗
      memRegion (x + 176#64) 8 ∗
      memRegion (x + 184#64) 8 ∗
      memRegion (x + 192#64) 208 ∗
      memRegion (x + 400#64) 16 ∗
      memRegion (x + 416#64) 16 ∗
      memRegion (x + 432#64) 28 ∗
      memRegion (x + 460#64) 4 ∗
      memRegion (x + 464#64) 208 ∗
      memRegion (x + 672#64) 208 ∗
      memRegion (x + 880#64) 8 ∗
      memRegion (x + 888#64) 8 ∗
      memRegion (x + 896#64) 8 ∗
      memRegion (x + 904#64) 8 ∗
      memRegion (x + 912#64) 8 ∗
      memRegion (x + 920#64) 8 ∗
      memRegion (x + 928#64) 8 ∗
      memRegion (x + 936#64) 8 ∗
      memRegion (x + 944#64) 8 ∗
      memRegion (x + 952#64) 8 ∗
      memRegion (x + 960#64) 8 ∗
      memRegion (x + 968#64) 8 ∗
      stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗ stackFrameAt (x - 512#64) 480) := by
  rw [show stackFrameAt (x + 976#64) 1968 = (stackFrameAt (x + 976#64) 976 ∗
      stackFrameAt (x + 976#64 - 976#64) 992) from stackFrameAt_split _ 976 992,
    show stackFrameAt (x + 976#64) 976 = memRegion (x + 976#64 - 976#64) 976
      from stackFrameAt_eq_memRegion _ 976,
    show x + 976#64 - 976#64 = x from by bv_omega,
    show stackFrameAt x 992 = (stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 816)
      from stackFrameAt_split x 176 816,
    show stackFrameAt (x - 176#64) 816 = (stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 176#64 - 336#64) 480) from stackFrameAt_split _ 336 480,
    show x - 176#64 - 336#64 = x - 512#64 from by bv_omega]
  rw [memRegion_split (x) 16 960 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 16#64) 8 952 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 24#64) 8 944 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 32#64) 8 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 40#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 48#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 56#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 64#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 72#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 80#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 88#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 96#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 104#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 112#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 120#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 128#64) 4 844 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 132#64) 4 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 136#64) 8 832 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 144#64) 8 824 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 152#64) 8 816 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 160#64) 8 808 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 168#64) 8 800 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 176#64) 8 792 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 184#64) 8 784 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 192#64) 208 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 400#64) 16 560 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 416#64) 16 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 432#64) 28 516 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 460#64) 4 512 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 464#64) 208 304 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 672#64) 208 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 880#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 888#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 896#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 904#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 912#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 920#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 928#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 936#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 944#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 952#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 960#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

theorem m672b (x : BitVec 64) :
    memRegion (x + 672#64) 208 = memRegion (x + 672#64) 28 ∗ memRegion (x + 700#64) 180 := by
  rw [show memRegion (x + 672#64) 208 = memRegion (x + 672#64) (28 + 180) from rfl,
    memRegion_split _ 28 180 (by decide), BitVec.add_assoc]; rfl

theorem j512 (sp : BitVec 64) (R : SepProp) :
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64 ∗ stackFrameAt (sp - 176#64) 336 ∗ R) =
      (stackFrameAt sp 512 ∗ R) := by
  rw [sf512]; simp only [sepConj_assoc]

theorem s176 (sp : BitVec 64) (R : SepProp) :
    (stackFrameAt sp 512 ∗ R) = (stackFrameAt sp 176 ∗ stackFrameAt (sp - 176#64) 336 ∗ R) := by
  rw [show stackFrameAt sp 512 = (stackFrameAt sp 176 ∗ stackFrameAt (sp - 176#64) 336)
      from stackFrameAt_split sp 176 336]
  simp only [sepConj_assoc]

theorem heap_fold (off : Nat) (R : SepProp) :
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) ∗ R) = (HeapAt off ∗ R) := by
  simp only [HeapAt, sepConj_assoc]

/-- The empty digit vector the prologue sets up. -/
theorem vec0 (sp : BitVec 64) (off0 : Nat) (R : SepProp) :
    (((sp + 672#64) ↦₆₄ BitVec.ofNat 64 0) ∗ ((sp + 680#64) ↦₆₄ 4#64) ∗ HeapAt off0 ∗ R) =
      (VecMem sp 4#64 [] 0 off0 0 off0 ∗ R) := by
  simp only [VecMem, enc, List.flatMap_nil, pointsToBytes_nil, List.length_nil, Nat.mul_zero,
    Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_assoc]

/-- The digit vector, its spare capacity and the garbage before it are the heap from `off0` to
`off`. -/
theorem vec_free (ptr : BitVec 64) (ds : List Nat) (K cap off0 g off : Nat) (hl : ds.length = K)
    (hok : VecOk ptr K cap off0 g off) :
    (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) := by
  obtain ⟨hlc, _, _, hoff, ⟨hc, hp, ho, hg⟩ | ⟨hc, hp, ho⟩⟩ := hok
  · subst hp ho hg
    have hK : K = 0 := by omega
    subst hK
    have : ds = [] := List.eq_nil_of_length_eq_zero hl
    subst this hc
    simp only [enc, List.flatMap_nil, pointsToBytes_nil, Nat.mul_zero, Nat.sub_self, memRegion_zero,
      sepConj_emp]
    exact Entails.refl _
  · refine Entails.trans (sepConj_mono_left
      (pointsToBytes_entails_memRegion_of_length (a := ptr) (n := 4 * K) (by simp [hl]))) ?_
    rw [← sepConj_assoc, ← memRegion_split' (b := ptr) (b' := ptr + BitVec.ofNat 64 (4 * K))
      (n := 4 * K) (k := 4 * cap - 4 * K) (N := 4 * cap) (by omega) rfl (by omega), sepConj_comm,
      ← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 off0) (b' := ptr) (n := g) (k := 4 * cap)
        (N := off - off0) (by omega) (by rw [hp, heap_add]) (by omega)]
    exact Entails.refl _

/-- The arena after the call, as the contract states it. -/
theorem heap_post (ptr : BitVec 64) (ds : List Nat) (K cap off0 g off : Nat) (hl : ds.length = K)
    (hok : VecOk ptr K cap off0 g off) :
    (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ⊢
    ∃∗ off' : Nat, ⌜off0 ≤ off' ∧ off' ≤ 0x1000000 ∧ off' ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off' - off0) ∗ HeapAt off' := by
  have hoff : off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48 := by
    obtain ⟨h1, h2, h12, h3, ⟨_, _, h, _⟩ | ⟨_, _, h⟩⟩ := hok <;> omega
  refine Entails.trans ?_ (Entails.sepExists_intro (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000 ∧
    o ≤ off0 + 24 * K + 48⌝ ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off)
  refine Entails.trans ?_ (Entails.pure_right hoff (Entails.refl _))
  rw [hl, ← sepConj_assoc _ _ (HeapAt off), ← sepConj_assoc _ _ (HeapAt off)]
  exact sepConj_mono_left (vec_free ptr ds K cap off0 g off hl hok)

theorem tables_fold (R : SepProp) :
    ((0x2001e0#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗ (0x2001e8#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗
      (0x2001f0#64 ↦₆₄ᵣ 0x0#64) ∗ (0x2001f8#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗
      (0x200200#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗ (0x200208#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗
      (0x200230#64 ↦₆₄ᵣ 0xfffffff800000000#64) ∗ (0x200238#64 ↦₆₄ᵣ 0xffffffe8fffffff0#64) ∗
      (0x200280#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗ (0x200288#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ R) =
    (Tables ∗ R) := by
  simp only [Tables, sepConj_assoc]

theorem tables2_fold (R : SepProp) :
    ((0x2001f0#64 ↦₆₄ᵣ 0#64) ∗ (0x2001f8#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗
      (0x2001e0#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗ (0x2001e8#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗
      (0x200200#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗ (0x200208#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗
      (0x200280#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗ (0x200288#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ R) =
    (Thash16.Tables2 ∗ R) := by
  simp only [Thash16.Tables2, sepConj_assoc]

theorem tabF_fold (sp : BitVec 64) (R : SepProp) :
    (((sp + 48#64) ↦₆₄ 0xffffffffffffffe0#64) ∗ ((sp + 56#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
      ((sp + 64#64) ↦₆₄ 0xffffffffffffffd0#64) ∗ ((sp + 72#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
      ((sp + 80#64) ↦₆₄ 0#64) ∗ ((sp + 88#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
      ((sp + 96#64) ↦₆₄ 0xfffffffffffffff0#64) ∗ ((sp + 104#64) ↦₆₄ 0xffffffffffffffe8#64) ∗ R) =
    (TabF sp ∗ R) := by
  simp only [TabF, sepConj_assoc]

theorem at_fold (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (R : SepProp) :
    ((a ↦₆₄ tree) ∗ ((a + 8#64) ↦₆₄ (typ ++ layer)) ∗ ((a + 16#64) ↦₃₂ kp) ∗
      ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ R) = (At a layer tree typ kp w2 w3 ∗ R) := by
  simp only [At, sepConj_assoc]

theorem saved_fold (b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) (R : SepProp) :
    (((b - 96#64) ↦₆₄ x29) ∗ ((b - 88#64) ↦₆₄ x30) ∗ ((b - 80#64) ↦₆₄ x28) ∗
      ((b - 72#64) ↦₆₄ x27) ∗ ((b - 64#64) ↦₆₄ x26) ∗ ((b - 56#64) ↦₆₄ x25) ∗
      ((b - 48#64) ↦₆₄ x24) ∗ ((b - 40#64) ↦₆₄ x23) ∗ ((b - 32#64) ↦₆₄ x22) ∗
      ((b - 24#64) ↦₆₄ x21) ∗ ((b - 16#64) ↦₆₄ x20) ∗ ((b - 8#64) ↦₆₄ x19) ∗ R) =
    (Saved b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ R) := by
  simp only [Saved, sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `fors_pk_from_sig::<16>` meets `fpk16Spec`, given `grow_one`, `start`, `thash` and
`memcpy`. -/
theorem fpk16_ok (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 Harness.Alloc.growOneSpec)
    (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x22b864#64 fpk16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0⟩
    R s0 hpc hrun hpre hal
  simp only [fpk16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, ha0, ha, hK0, hk20, hheap, hL, hbl, hKa, hsig,
    hsl, hseed⟩, hm⟩ := hpre
  have hK32 : K < 2 ^ 32 := by omega
  rw [fpre] at hm
  rw [show s0.sp - 976#64 + 144#64 = s0.sp - 832#64 from by bv_omega,
    show s0.sp - 976#64 + 152#64 = s0.sp - 824#64 from by bv_omega,
    show s0.sp - 976#64 + 160#64 = s0.sp - 816#64 from by bv_omega,
    show s0.sp - 976#64 + 168#64 = s0.sp - 808#64 from by bv_omega,
    show s0.sp - 976#64 + 672#64 = s0.sp - 304#64 from by bv_omega,
    show s0.sp - 976#64 + 680#64 = s0.sp - 296#64 from by bv_omega,
    show s0.sp - 976#64 + 688#64 = s0.sp - 288#64 from by bv_omega,
    show s0.sp - 976#64 + 880#64 = s0.sp - 96#64 from by bv_omega,
    show s0.sp - 976#64 + 888#64 = s0.sp - 88#64 from by bv_omega,
    show s0.sp - 976#64 + 896#64 = s0.sp - 80#64 from by bv_omega,
    show s0.sp - 976#64 + 904#64 = s0.sp - 72#64 from by bv_omega,
    show s0.sp - 976#64 + 912#64 = s0.sp - 64#64 from by bv_omega,
    show s0.sp - 976#64 + 920#64 = s0.sp - 56#64 from by bv_omega,
    show s0.sp - 976#64 + 928#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 976#64 + 936#64 = s0.sp - 40#64 from by bv_omega,
    show s0.sp - 976#64 + 944#64 = s0.sp - 32#64 from by bv_omega,
    show s0.sp - 976#64 + 952#64 = s0.sp - 24#64 from by bv_omega,
    show s0.sp - 976#64 + 960#64 = s0.sp - 16#64 from by bv_omega,
    show s0.sp - 976#64 + 968#64 = s0.sp - 8#64 from by bv_omega] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨c968, c960, c952, c944, c936, c928, c920, c912, c904, c896, c888, c880, c696, c688, c680, c672, c460, c184, c176, c168, c160, c152, c144, c136, c132, c128, c120, c112, c104, c96, c88, c80, c72, c64, c56, c48, c40, c32, c24, c16, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  wp_reframe [(s0.sp - 96#64) ↦₆₄ c880, (s0.sp - 88#64) ↦₆₄ c888, (s0.sp - 80#64) ↦₆₄ c896, (s0.sp - 72#64) ↦₆₄ c904, (s0.sp - 64#64) ↦₆₄ c912, (s0.sp - 56#64) ↦₆₄ c920, (s0.sp - 48#64) ↦₆₄ c928, (s0.sp - 40#64) ↦₆₄ c936, (s0.sp - 32#64) ↦₆₄ c944, (s0.sp - 24#64) ↦₆₄ c952, (s0.sp - 16#64) ↦₆₄ c960, (s0.sp - 8#64) ↦₆₄ c968, (s0.sp - 832#64) ↦₆₄ c144, (s0.sp - 824#64) ↦₆₄ c152, (s0.sp - 816#64) ↦₆₄ c160, (s0.sp - 808#64) ↦₆₄ c168, (s0.sp - 304#64) ↦₆₄ c672, (s0.sp - 296#64) ↦₆₄ c680, (s0.sp - 288#64) ↦₆₄ c688]
  simp only [sepConj_assoc]
  refine fpro s0 c880 c888 c896 c904 c912 c920 c928 c936 c944 c952 c960 c968 c144 c152 c160 c168 c672 c680 c688 a K ha hK0 hK32
    _ _ _ hpc hrun hal hx1 hx2 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 e8 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev1
  rw [← hsp1, show s0.sp = s1.sp + 976#64 from by rw [hsp1]; bv_omega, hx3, hx4, hx7]
  -- the digits
  rw [sf512 s1.sp]
  wp_reframe [(s1.sp + 672#64) ↦₆₄ BitVec.ofNat 64 0, (s1.sp + 680#64) ↦₆₄ 4#64, HeapAt off0,
    (s1.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K, (s1.sp + 688#64) ↦₆₄ BitVec.ofNat 64 0,
    stackFrameAt s1.sp 112, md ↦ₛ bytes]
  simp only [sepConj_assoc]
  rw [heap_fold, vec0]
  refine b2b_loop hgo md bytes a K off0 ha ha0 hbl hk20 hheap hL K [] 0 0 0 s1 4#64 _ 0 0 off0 _ _ _
    (by simp) hK0 ⟨by simp, by simp, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩ (by omega)
    (by simp) hpc1 hrun1 hal1 e8 (by rw [e20]; rfl) e21 e22 e23 (e25.trans hx6) (e26.trans hx5) e27
    e28 ?_
  intro s2 ptr cap g off hok hpc2 hrun2 hal2 hsp2 h8 hk2
  simp only [List.nil_append]
  rw [← hsp2]
  wp_reframe [(s2.sp + 672#64) ↦₆₄ BitVec.ofNat 64 cap, (s2.sp + 680#64) ↦₆₄ ptr,
    (s2.sp + 688#64) ↦₆₄ BitVec.ofNat 64 K, (s2.sp + 696#64) ↦₃₂ c696,
    (s2.sp + 16#64) ↦₆₄ c16, (s2.sp + 24#64) ↦₆₄ c24, (s2.sp + 32#64) ↦₆₄ c32,
    (s2.sp + 48#64) ↦₆₄ c48, (s2.sp + 56#64) ↦₆₄ c56, (s2.sp + 64#64) ↦₆₄ c64,
    (s2.sp + 72#64) ↦₆₄ c72, (s2.sp + 80#64) ↦₆₄ c80, (s2.sp + 88#64) ↦₆₄ c88,
    (s2.sp + 96#64) ↦₆₄ c96, (s2.sp + 104#64) ↦₆₄ c104, (s2.sp + 120#64) ↦₆₄ c120,
    (s2.sp + 132#64) ↦₃₂ c132, (s2.sp + 136#64) ↦₆₄ c136, (s2.sp + 168#64) ↦₆₄ seedp,
    seedp ↦ₛ seed, memRegion (s2.sp + 192#64) 208, (s2.sp + 976#64) ↦₆₄ adrsp,
    At adrsp layer tree typ kp w2 w3, Tables, Thash16.Tables2, rc, stackFrameAt s2.sp 112,
    stackFrameAt (s2.sp - 112#64) 64, stackFrameAt (s2.sp - 176#64) 336]
  simp only [sepConj_assoc]
  rw [at_fold adrsp layer tree typ kp w2 w3, tables_fold, tables2_fold, j512]
  refine fset h16 s2 out ptr seedp adrsp (BitVec.ofNat 64 cap) (BitVec.ofNat 64 K) c16 c24 c32 c120
    c136 c48 c56 c64 c72 c80 c88 c96 c104 c696 c132 seed hseed layer typ kp w2 w3 tree a K ha hK0 hK32
    _ _ _ hpc2 hrun2 hal2 ((hk2.1 19#5 (by simp)).trans e19) ((hk2.1 23#5 (by simp)).trans e23)
    ((hk2.1 24#5 (by simp)).trans e24)
    (by rw [show s2.readReg64 (.gpr 29#5) = s1.readReg64 (.gpr 29#5) from by
          simpa [wp_norm] using hk2.2.1, e29, hx0]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 f9 f10 f21 f23 f25 f29 f20 f22 f27 f28 fv3
  rw [← hsp3]
  wp_reframe [memRegion (s3.sp + 400#64) 16]
  refine Xmss16.sepWP_bytes16 fun n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 => ?_
  wp_reframe [memRegion (s3.sp + 416#64) 16]
  refine Xmss16.sepWP_bytes16 fun j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 => ?_
  wp_reframe [memRegion (s3.sp + 432#64) 28]
  refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [Xmss16.cells_at]
  wp_reframe [At (s3.sp + 672#64) layer tree 4#32 kp 0#32 0#32]
  refine atom_weaken (Xmss16.at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s3.sp + 672#64) 28, memRegion (s3.sp + 700#64) 180]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← m672b]
  wp_reframe [(s3.sp + 24#64) ↦₆₄ ptr, (s3.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1),
    (s3.sp + 40#64) ↦₆₄ c40, ptr ↦ₛ enc (Spec.base2bGo bytes a K 0 0 0), Thash16.Tables2,
    (s3.sp + 192#64) ↦₆₄* (tStart seed layer tree kp).1,
    (s3.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2,
    stackFrameAt (s3.sp - 512#64) 480, (s3.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length,
    (s3.sp + 144#64) ↦₆₄ sigp, (s3.sp + 136#64) ↦₆₄ tree, (s3.sp + 132#64) ↦₃₂ typ,
    (s3.sp + 400#64) ↦ₛ [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15],
    (s3.sp + 416#64) ↦ₛ [j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15],
    sigp ↦ₛ sig, (s3.sp + 168#64) ↦₆₄ seedp, seedp ↦ₛ seed, At (s3.sp + 432#64) o1 o0 o2 o3 o4 o5,
    memRegion (s3.sp + 464#64) 208, memRegion (s3.sp + 672#64) 208, TabF s3.sp,
    (s3.sp + 120#64) ↦₆₄ BitVec.ofNat 64 a, Tables, rc, stackFrameAt s3.sp 512,
    (s3.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K]
  simp only [sepConj_assoc]
  rw [tables2_fold, at_fold (s3.sp + 432#64) o1 o0 o2 o3 o4 o5, tabF_fold, tables_fold]
  refine trees hmc h16 hth s3 sigp seedp ptr tree c40 sig seed
    [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15]
    [j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15] (digits bytes a K) hseed rfl rfl
    (tStart seed layer tree kp).1 (Sponge.absorbL_length _ _ rfl) _ (Sponge.absorbL_pos _ _ (by decide))
    layer typ kp o1 o0 o2 o3 o4 o5 0 a K ha0 ha (b2bGo_length bytes a K 0 0 0).symm hK0 hK32
    (fun j hj => b2bGo_lt bytes a K 0 0 0 _ (List.getElem_mem hj)) hKa hsig hsl _ _ _ hpc3 hrun3 hal3
    f9 f10 f21 f23 f25 f29 (by rw [f20, hsp3]) (by rw [f22, hsp3]) (by rw [f27, hsp3])
    (by rw [f28, hsp3]) ?_
  intro s4 node' junk' l t ty kk v2 v3 z' hn' hj' hpc4 hrun4 hal4 hsp4 hk4
  rw [← hsp4]
  rw [show Sponge.absorbL ((tStart seed layer tree kp).1, (tStart seed layer tree kp).2)
      (rootsFrom seed layer tree typ kp sig (digits bytes a K) a 0 (K - 0)) =
      rootsSt seed layer tree typ kp sig (digits bytes a K) a K from by rw [Nat.sub_zero]]
  wp_reframe [memRegion out 16,
    (s4.sp + 192#64) ↦₆₄* (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).1,
    (s4.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (rootsSt seed layer tree typ kp sig (digits bytes a K) a K).2,
    memRegion (s4.sp + 672#64) 208, Thash16.Tables2, (s4.sp + 176#64) ↦₆₄ c176,
    (s4.sp + 184#64) ↦₆₄ c184, (s4.sp + 16#64) ↦₆₄ out, rc, stackFrameAt s4.sp 512]
  simp only [sepConj_assoc]
  rw [tables2_fold, s176, show s4.sp + 392#64 = s4.sp + 192#64 + 200#64 from by bv_omega]
  refine fin_out hmc s4 out c176 c184 _ (Sponge.absorbL_length _ _ (Sponge.absorbL_length _ _ rfl)) _
    (Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))) _ _ _ hpc4 hrun4 hal4 ?_
  intro s5 z0' z1' hpc5 hrun5 hal5 hsp5 hk5
  rw [← hsp5]
  wp_reframe [ptr ↦ₛ enc (digits bytes a K),
    memRegion (ptr + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes a K 0 0 0).length))
      (4 * cap - 4 * (Spec.base2bGo bytes a K 0 0 0).length),
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) g, HeapAt off]
  refine atom_weaken (heap_post ptr (digits bytes a K) K cap off0 g off (b2bGo_length bytes a K 0 0 0)
    hok) ?_
  wp_reframe [(s5.sp + 400#64) ↦ₛ node']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hn') ?_
  wp_reframe [(s5.sp + 416#64) ↦ₛ junk']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hj') ?_
  wp_reframe [At (s5.sp + 432#64) l t ty kk v2 v3]
  refine atom_weaken (Xmss16.at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [(s5.sp + 976#64 - 96#64) ↦₆₄ s0.readReg64 (.gpr 29#5),
    (s5.sp + 976#64 - 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5),
    (s5.sp + 976#64 - 80#64) ↦₆₄ s0.readReg64 (.gpr 28#5),
    (s5.sp + 976#64 - 72#64) ↦₆₄ s0.readReg64 (.gpr 27#5),
    (s5.sp + 976#64 - 64#64) ↦₆₄ s0.readReg64 (.gpr 26#5),
    (s5.sp + 976#64 - 56#64) ↦₆₄ s0.readReg64 (.gpr 25#5),
    (s5.sp + 976#64 - 48#64) ↦₆₄ s0.readReg64 (.gpr 24#5),
    (s5.sp + 976#64 - 40#64) ↦₆₄ s0.readReg64 (.gpr 23#5),
    (s5.sp + 976#64 - 32#64) ↦₆₄ s0.readReg64 (.gpr 22#5),
    (s5.sp + 976#64 - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5),
    (s5.sp + 976#64 - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5),
    (s5.sp + 976#64 - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)]
  simp only [sepConj_assoc]
  rw [saved_fold]
  refine fepi s5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc5 hrun5 hal5 ?_
  intro s6 hpc6 hrun6 hsp6 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv6
  have hs0 : s0.sp = s5.sp + 976#64 := by rw [hsp5, hsp4, hsp3, hsp2, hsp1]; bv_omega
  refine ⟨fun hmf => ?_, hsp6, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    hv6.trans (hk5.2.2.trans (hk4.2.2.trans (fv3.trans (hk2.2.2.trans ev1))))⟩
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  clear hmf hm
  simp only [fpk16Spec]
  rw [hs0, fpost]
  simp only [Saved]
  rw [show s5.sp + 976#64 - 96#64 = s5.sp + 880#64 from by bv_omega,
    show s5.sp + 976#64 - 88#64 = s5.sp + 888#64 from by bv_omega,
    show s5.sp + 976#64 - 80#64 = s5.sp + 896#64 from by bv_omega,
    show s5.sp + 976#64 - 72#64 = s5.sp + 904#64 from by bv_omega,
    show s5.sp + 976#64 - 64#64 = s5.sp + 912#64 from by bv_omega,
    show s5.sp + 976#64 - 56#64 = s5.sp + 920#64 from by bv_omega,
    show s5.sp + 976#64 - 48#64 = s5.sp + 928#64 from by bv_omega,
    show s5.sp + 976#64 - 40#64 = s5.sp + 936#64 from by bv_omega,
    show s5.sp + 976#64 - 32#64 = s5.sp + 944#64 from by bv_omega,
    show s5.sp + 976#64 - 24#64 = s5.sp + 952#64 from by bv_omega,
    show s5.sp + 976#64 - 16#64 = s5.sp + 960#64 from by bv_omega,
    show s5.sp + 976#64 - 8#64 = s5.sp + 968#64 from by bv_omega]
  sep_entail

end Harness.Shake.Fpk16
