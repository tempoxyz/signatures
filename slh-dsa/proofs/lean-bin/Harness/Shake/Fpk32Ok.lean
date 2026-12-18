/-
`fors_pk_from_sig::<32>`'s contract, `fpk32Spec`, and `fpk32_ok`: from the caller's 1968 bytes
(the saves, the 864-byte frame, the callees) to `out = finishRef …`.
-/
import Harness.Shake.Fpk32Spec
import Harness.Shake.Fpk32Body
import Harness.Shake.Fpk16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start32 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- `fors_pk_from_sig::<32>(out, a, K, sig, md, PK.seed, adrs)`: `x1 = a`, `x2 = K`, the
signature `sig` at `x3` (length `x4`), the digest at `x5` (length `x6`), `PK.seed` at `x7`,
the address pointer on the stack. The digit vector stays on the bump arena. -/
def fpk32Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 × Nat × Nat × Nat) where
  pre := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = md ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length ∧ s0.readReg64 (.gpr 7#5) = seedp ∧
      0 < a ∧ a < 24 ∧ 0 < K ∧ K < 2 ^ 20 ∧ off0 + 20 * K + 20 ≤ 0x1000000 ∧
      (a * K + 7) / 8 ≤ bytes.length ∧ bytes.length < 2 ^ 32 ∧ K * 2 ^ a ≤ 2 ^ 32 ∧
      32 * (K * (a + 1)) ≤ sig.length ∧ sig.length < 2 ^ 32 ∧ seed.length = 32⌝ ∗
    memRegion out 32 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 1968
  post := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 _ =>
    (out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1
      (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 32) ∗
    (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1968

/-- The caller's 1968 bytes: the 960-byte frame (saves at the top) in the pieces the prologue and
the body use, then the 1008 bytes the callees use. -/
theorem fpre (sp : BitVec 64) : stackFrameAt sp 1968 =
    (memRegion (sp - 960#64) 16 ∗
      memRegion (sp - 960#64 + 16#64) 8 ∗
      memRegion (sp - 960#64 + 24#64) 8 ∗
      memRegion (sp - 960#64 + 32#64) 8 ∗
      memRegion (sp - 960#64 + 40#64) 8 ∗
      memRegion (sp - 960#64 + 48#64) 8 ∗
      memRegion (sp - 960#64 + 56#64) 8 ∗
      memRegion (sp - 960#64 + 64#64) 4 ∗
      memRegion (sp - 960#64 + 68#64) 4 ∗
      memRegion (sp - 960#64 + 72#64) 4 ∗
      memRegion (sp - 960#64 + 76#64) 4 ∗
      memRegion (sp - 960#64 + 80#64) 8 ∗
      memRegion (sp - 960#64 + 88#64) 8 ∗
      memRegion (sp - 960#64 + 96#64) 8 ∗
      memRegion (sp - 960#64 + 104#64) 8 ∗
      memRegion (sp - 960#64 + 112#64) 208 ∗
      memRegion (sp - 960#64 + 320#64) 32 ∗
      memRegion (sp - 960#64 + 352#64) 32 ∗
      memRegion (sp - 960#64 + 384#64) 28 ∗
      memRegion (sp - 960#64 + 412#64) 4 ∗
      memRegion (sp - 960#64 + 416#64) 208 ∗
      memRegion (sp - 960#64 + 624#64) 8 ∗
      memRegion (sp - 960#64 + 632#64) 8 ∗
      memRegion (sp - 960#64 + 640#64) 8 ∗
      memRegion (sp - 960#64 + 648#64) 4 ∗
      memRegion (sp - 960#64 + 652#64) 180 ∗
      memRegion (sp - 960#64 + 832#64) 32 ∗
      memRegion (sp - 960#64 + 864#64) 8 ∗
      memRegion (sp - 960#64 + 872#64) 8 ∗
      memRegion (sp - 960#64 + 880#64) 8 ∗
      memRegion (sp - 960#64 + 888#64) 8 ∗
      memRegion (sp - 960#64 + 896#64) 8 ∗
      memRegion (sp - 960#64 + 904#64) 8 ∗
      memRegion (sp - 960#64 + 912#64) 8 ∗
      memRegion (sp - 960#64 + 920#64) 8 ∗
      memRegion (sp - 960#64 + 928#64) 8 ∗
      memRegion (sp - 960#64 + 936#64) 8 ∗
      memRegion (sp - 960#64 + 944#64) 8 ∗
      memRegion (sp - 960#64 + 952#64) 8 ∗
      stackFrameAt (sp - 960#64) 512 ∗ stackFrameAt (sp - 960#64 - 512#64) 496) := by
  rw [show stackFrameAt sp 1968 = (stackFrameAt sp 960 ∗ stackFrameAt (sp - 960#64) 1008)
      from stackFrameAt_split sp 960 1008,
    show stackFrameAt sp 960 = memRegion (sp - 960#64) 960 from stackFrameAt_eq_memRegion sp 960,
    show stackFrameAt (sp - 960#64) 1008 = (stackFrameAt (sp - 960#64) 512 ∗
      stackFrameAt (sp - 960#64 - 512#64) 496) from stackFrameAt_split _ 512 496]
  rw [memRegion_split (sp - 960#64) 16 944 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 16#64) 8 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 24#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 32#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 40#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 48#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 56#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 64#64) 4 892 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 68#64) 4 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 72#64) 4 884 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 76#64) 4 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 80#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 88#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 96#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 104#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 112#64) 208 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 320#64) 32 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 352#64) 32 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 384#64) 28 548 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 412#64) 4 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 416#64) 208 336 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 624#64) 8 328 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 632#64) 8 320 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 640#64) 8 312 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 648#64) 4 308 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 652#64) 180 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 832#64) 32 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 864#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 872#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 880#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 888#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 896#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 904#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 912#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 920#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 928#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 936#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 960#64 + 944#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

/-- The same bytes after the body, the frame below `x`. -/
theorem fpost (x : BitVec 64) : stackFrameAt (x + 960#64) 1968 =
    (memRegion (x) 16 ∗
      memRegion (x + 16#64) 8 ∗
      memRegion (x + 24#64) 8 ∗
      memRegion (x + 32#64) 8 ∗
      memRegion (x + 40#64) 8 ∗
      memRegion (x + 48#64) 8 ∗
      memRegion (x + 56#64) 8 ∗
      memRegion (x + 64#64) 4 ∗
      memRegion (x + 68#64) 4 ∗
      memRegion (x + 72#64) 4 ∗
      memRegion (x + 76#64) 4 ∗
      memRegion (x + 80#64) 8 ∗
      memRegion (x + 88#64) 8 ∗
      memRegion (x + 96#64) 8 ∗
      memRegion (x + 104#64) 8 ∗
      memRegion (x + 112#64) 208 ∗
      memRegion (x + 320#64) 32 ∗
      memRegion (x + 352#64) 32 ∗
      memRegion (x + 384#64) 28 ∗
      memRegion (x + 412#64) 4 ∗
      memRegion (x + 416#64) 32 ∗
      memRegion (x + 448#64) 176 ∗
      memRegion (x + 624#64) 208 ∗
      memRegion (x + 832#64) 32 ∗
      memRegion (x + 864#64) 8 ∗
      memRegion (x + 872#64) 8 ∗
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
      stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 ∗ stackFrameAt (x - 512#64) 496) := by
  rw [show stackFrameAt (x + 960#64) 1968 = (stackFrameAt (x + 960#64) 960 ∗
      stackFrameAt (x + 960#64 - 960#64) 1008) from stackFrameAt_split _ 960 1008,
    show stackFrameAt (x + 960#64) 960 = memRegion (x + 960#64 - 960#64) 960
      from stackFrameAt_eq_memRegion _ 960,
    show x + 960#64 - 960#64 = x from by bv_omega,
    show stackFrameAt x 1008 = (stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 832)
      from stackFrameAt_split x 176 832,
    show stackFrameAt (x - 176#64) 832 = (stackFrameAt (x - 176#64) 336 ∗
      stackFrameAt (x - 176#64 - 336#64) 496) from stackFrameAt_split _ 336 496,
    show x - 176#64 - 336#64 = x - 512#64 from by bv_omega]
  rw [memRegion_split (x) 16 944 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 16#64) 8 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 24#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 32#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 40#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 48#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 56#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 64#64) 4 892 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 68#64) 4 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 72#64) 4 884 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 76#64) 4 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 80#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 88#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 96#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 104#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 112#64) 208 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 320#64) 32 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 352#64) 32 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 384#64) 28 548 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 412#64) 4 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 416#64) 32 512 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 448#64) 176 336 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 624#64) 208 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 832#64) 32 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 864#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 872#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 880#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 888#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 896#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 904#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 912#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 920#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 928#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 936#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (x + 944#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [sepConj_assoc]

theorem sqz_length (m : Nat) : ∀ (A : Sponge.Lanes) (k : Nat), (Sponge.sqz A k m).length = m := by
  induction m with
  | zero => intro A k; rfl
  | succ m ih => intro A k; unfold Sponge.sqz; split <;> simp [ih]

theorem finishRef_length (L : Sponge.Lanes) (pos n : Nat) : (Sponge.finishRef L pos n).length = n :=
  sqz_length n _ 0

theorem sepWP_bytes32 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ bs : List (BitVec 8), bs.length = 32 →
      SepWP Harness.Text.textProg target s ((a ↦ₛ bs) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 32 ∗ R) post := by
  rw [memRegion_eq_exists_bytes a 32 (by decide), sepExists_sepConj_left]
  refine SepWP.exists_elim fun bs => ?_
  rw [sepConj_assoc]
  exact SepWP.pure_elim fun hbs => h bs hbs

/-- The empty digit vector the prologue sets up. -/
theorem vec0 (sp : BitVec 64) (off0 : Nat) (R : SepProp) :
    (((sp + 624#64) ↦₆₄ BitVec.ofNat 64 0) ∗ ((sp + 632#64) ↦₆₄ 4#64) ∗ HeapAt off0 ∗ R) =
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


theorem slotsH_fold (sp : BitVec 64) (b siglen : Nat) (sigp tree : BitVec 64) (layer typ kp : BitVec 32)
    (R : SepProp) :
    (((sp + 56#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((sp + 96#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
      ((sp + 88#64) ↦₆₄ sigp) ∗ ((sp + 80#64) ↦₆₄ tree) ∗ ((sp + 76#64) ↦₃₂ layer) ∗
      ((sp + 68#64) ↦₃₂ typ) ∗ ((sp + 72#64) ↦₃₂ kp) ∗ R) =
    (SlotsH sp b siglen sigp tree layer typ kp ∗ R) := by
  simp only [SlotsH, sepConj_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `fors_pk_from_sig::<32>` meets `fpk32Spec`, given `grow_one`, `start`, `thash` and
`memcpy`. -/
theorem fpk32_ok (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 Harness.Alloc.growOneSpec)
    (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x230a14#64 fpk32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0⟩
    R s0 hpc hrun hpre hal
  simp only [fpk32Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, ha0, ha, hK0, hk20, hheap, hL, hbl, hKa, hsig,
    hsl, hseed⟩, hm⟩ := hpre
  have hK32 : K < 2 ^ 32 := by omega
  rw [fpre] at hm
  rw [
show s0.sp - 960#64 + 16#64 = s0.sp - 944#64 from by bv_omega,
    show s0.sp - 960#64 + 88#64 = s0.sp - 872#64 from by bv_omega,
    show s0.sp - 960#64 + 96#64 = s0.sp - 864#64 from by bv_omega,
    show s0.sp - 960#64 + 104#64 = s0.sp - 856#64 from by bv_omega,
    show s0.sp - 960#64 + 624#64 = s0.sp - 336#64 from by bv_omega,
    show s0.sp - 960#64 + 632#64 = s0.sp - 328#64 from by bv_omega,
    show s0.sp - 960#64 + 640#64 = s0.sp - 320#64 from by bv_omega,
    show s0.sp - 960#64 + 864#64 = s0.sp - 96#64 from by bv_omega,
    show s0.sp - 960#64 + 872#64 = s0.sp - 88#64 from by bv_omega,
    show s0.sp - 960#64 + 880#64 = s0.sp - 80#64 from by bv_omega,
    show s0.sp - 960#64 + 888#64 = s0.sp - 72#64 from by bv_omega,
    show s0.sp - 960#64 + 896#64 = s0.sp - 64#64 from by bv_omega,
    show s0.sp - 960#64 + 904#64 = s0.sp - 56#64 from by bv_omega,
    show s0.sp - 960#64 + 912#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 960#64 + 920#64 = s0.sp - 40#64 from by bv_omega,
    show s0.sp - 960#64 + 928#64 = s0.sp - 32#64 from by bv_omega,
    show s0.sp - 960#64 + 936#64 = s0.sp - 24#64 from by bv_omega,
    show s0.sp - 960#64 + 944#64 = s0.sp - 16#64 from by bv_omega,
    show s0.sp - 960#64 + 952#64 = s0.sp - 8#64 from by bv_omega] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨c952, c944, c936, c928, c920, c912, c904, c896, c888, c880, c872, c864, c648, c640, c632, c624, c412, c104, c96, c88, c80, c76, c72, c68, c64, c56, c48, c40, c32, c24, c16, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  wp_reframe [(s0.sp - 96#64) ↦₆₄ c864, (s0.sp - 88#64) ↦₆₄ c872, (s0.sp - 80#64) ↦₆₄ c880, (s0.sp - 72#64) ↦₆₄ c888, (s0.sp - 64#64) ↦₆₄ c896, (s0.sp - 56#64) ↦₆₄ c904, (s0.sp - 48#64) ↦₆₄ c912, (s0.sp - 40#64) ↦₆₄ c920, (s0.sp - 32#64) ↦₆₄ c928, (s0.sp - 24#64) ↦₆₄ c936, (s0.sp - 16#64) ↦₆₄ c944, (s0.sp - 8#64) ↦₆₄ c952, (s0.sp - 944#64) ↦₆₄ c16, (s0.sp - 872#64) ↦₆₄ c88, (s0.sp - 864#64) ↦₆₄ c96, (s0.sp - 856#64) ↦₆₄ c104, (s0.sp - 336#64) ↦₆₄ c624, (s0.sp - 328#64) ↦₆₄ c632, (s0.sp - 320#64) ↦₆₄ c640]
  simp only [sepConj_assoc]
  refine fpro s0 c864 c872 c880 c888 c896 c904 c912 c920 c928 c936 c944 c952 c16 c88 c96 c104 c624 c632 c640 a K ha hK0 hK32
    _ _ _ hpc hrun hal hx1 hx2 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 e8 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev1
  rw [← hsp1, show s0.sp = s1.sp + 960#64 from by rw [hsp1]; bv_omega, hx0, hx3, hx4, hx7]
  -- the digits
  rw [Fpk16.sf512 s1.sp]
  wp_reframe [(s1.sp + 624#64) ↦₆₄ BitVec.ofNat 64 0, (s1.sp + 632#64) ↦₆₄ 4#64, HeapAt off0,
    (s1.sp + 640#64) ↦₆₄ BitVec.ofNat 64 0, stackFrameAt s1.sp 112, md ↦ₛ bytes]
  simp only [sepConj_assoc]
  rw [Fpk16.heap_fold, vec0]
  refine b2b_loop hgo md bytes a K off0 ha ha0 hbl hk20 hheap hL K [] 0 0 0 s1 4#64 _ 0 0 off0 _ _ _
    (by simp) hK0 ⟨by simp, by simp, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩ (by omega)
    (by simp) hpc1 hrun1 hal1 e8 (by rw [e20]; rfl) e21 e22 e23 (e25.trans hx6) (e26.trans hx5) e27
    e28 e29 ?_
  intro s2 ptr cap g off hok hpc2 hrun2 hal2 hsp2 h8 hk2
  simp only [List.nil_append]
  rw [← hsp2]
  wp_reframe [(s2.sp + 624#64) ↦₆₄ BitVec.ofNat 64 cap, (s2.sp + 632#64) ↦₆₄ ptr,
    (s2.sp + 640#64) ↦₆₄ BitVec.ofNat 64 K, (s2.sp + 648#64) ↦₃₂ c648,
    (s2.sp + 24#64) ↦₆₄ c24, (s2.sp + 32#64) ↦₆₄ c32, (s2.sp + 48#64) ↦₆₄ c48,
    (s2.sp + 68#64) ↦₃₂ c68, (s2.sp + 72#64) ↦₃₂ c72, (s2.sp + 76#64) ↦₃₂ c76,
    (s2.sp + 80#64) ↦₆₄ c80, (s2.sp + 104#64) ↦₆₄ seedp,
    seedp ↦ₛ seed, memRegion (s2.sp + 112#64) 208, (s2.sp + 960#64) ↦₆₄ adrsp,
    At adrsp layer tree typ kp w2 w3, Tables, rc, stackFrameAt s2.sp 112,
    stackFrameAt (s2.sp - 112#64) 64, stackFrameAt (s2.sp - 176#64) 336]
  simp only [sepConj_assoc]
  rw [Fpk16.at_fold adrsp layer tree typ kp w2 w3, Fpk16.tables_fold, Fpk16.j512]
  refine setup h32 s2 ptr seedp adrsp (BitVec.ofNat 64 cap) (BitVec.ofNat 64 K) c24 c32 c48 c80
    c648 c68 c72 c76 seed hseed layer typ kp w2 w3 tree a K ha hK0 hK32
    _ _ _ hpc2 hrun2 hal2 ((hk2.1 19#5 (by simp)).trans e19) ((hk2.1 23#5 (by simp)).trans e23)
    ((hk2.1 24#5 (by simp)).trans e24) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 f9 f10 f29 f23 f27 f19 f20 f21 f22 f24 f28 fv3
  rw [← hsp3]
  wp_reframe [memRegion (s3.sp + 320#64) 32]
  refine sepWP_bytes32 fun node hnode => ?_
  wp_reframe [memRegion (s3.sp + 352#64) 32]
  refine sepWP_bytes32 fun junk hjunk => ?_
  wp_reframe [memRegion (s3.sp + 832#64) 32]
  refine sepWP_bytes32 fun ob hob => ?_
  wp_reframe [memRegion (s3.sp + 384#64) 28]
  refine Xmss16.sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  rw [Xmss16.cells_at]
  wp_reframe [At (s3.sp + 624#64) layer tree 4#32 kp 0#32 0#32]
  refine atom_weaken (Xmss16.at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (s3.sp + 624#64) 28, memRegion (s3.sp + 652#64) 180]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← m624]
  obtain ⟨b0, rfl⟩ : ∃ b0 : Nat, BitVec.ofNat 64 b0 = c56 := ⟨c56.toNat, by simp⟩
  wp_reframe [(s3.sp + 24#64) ↦₆₄ ptr, (s3.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1),
    (s3.sp + 40#64) ↦₆₄ c40, ptr ↦ₛ enc (Spec.base2bGo bytes a K 0 0 0),
    (s3.sp + 112#64) ↦₆₄* (tStart seed layer tree kp).1,
    (s3.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2,
    stackFrameAt (s3.sp - 512#64) 496, SlotsH s3.sp b0 sig.length sigp tree layer typ kp,
    (s3.sp + 320#64) ↦ₛ node, (s3.sp + 352#64) ↦ₛ junk, sigp ↦ₛ sig,
    (s3.sp + 104#64) ↦₆₄ seedp, seedp ↦ₛ seed, At (s3.sp + 384#64) o1 o0 o2 o3 o4 o5,
    memRegion (s3.sp + 416#64) 208, memRegion (s3.sp + 624#64) 208, (s3.sp + 832#64) ↦ₛ ob,
    (s3.sp + 48#64) ↦₆₄ BitVec.ofNat 64 a, Tables, rc, stackFrameAt s3.sp 512]
  simp only [sepConj_assoc]
  rw [slotsH_fold, Fpk16.at_fold (s3.sp + 384#64) o1 o0 o2 o3 o4 o5, Fpk16.tables_fold]
  refine trees hmc h32 hth s3 sigp seedp ptr tree c40 sig seed node junk ob
    (Spec.base2bGo bytes a K 0 0 0) hseed hnode hjunk hob
    (tStart seed layer tree kp).1 (Sponge.absorbL_length _ _ rfl) (tStart seed layer tree kp).2
    (Sponge.absorbL_pos (Sponge.zeroLanes, 0) _ (by decide))
    layer typ kp o1 o0 o2 o3 o4 o5 0 a b0 K ha0 (by omega) (Fpk16.b2bGo_length bytes a K 0 0 0).symm
    hK0 hK32 (fun j hj => Fpk16.b2bGo_lt bytes a K 0 0 0 _ (List.getElem_mem hj)) hKa hsig hsl
    _ _ _ hpc3 hrun3 hal3 f9 f10 f29 f23 (f27.trans ((hk2.1 27#5 (by simp)).trans e27))
    (by rw [f19, hsp3]) (by rw [f20, hsp3]) (by rw [f21, hsp3]) (by rw [f22, hsp3])
    (by rw [f24, hsp3]) (by rw [f28, hsp3]) ?_
  intro s4 w40 b' node' junk' ob' l t ty kk v2 v3 hn' hj' ho' hpc4 hrun4 hal4 hsp4 g29 hk4
  rw [← hsp4]
  rw [show Sponge.absorbL ((tStart seed layer tree kp).1, (tStart seed layer tree kp).2)
      (rootsFrom seed layer tree typ kp sig (Spec.base2bGo bytes a K 0 0 0) a 0 (K - 0)) =
      rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K from by rw [Nat.sub_zero]]
  wp_reframe [memRegion (s4.sp + 416#64) 16]
  refine Xmss16.sepWP_mem16 fun d0 d1 => ?_
  rw [← sepConj_assoc, ← Thash32.t128 (s4.sp + 416#64) _ d0 d1 rfl]
  wp_reframe [memRegion (s4.sp + 432#64) 16]
  refine Xmss16.sepWP_mem16 fun e0 e1 => ?_
  rw [← sepConj_assoc, ← Thash32.t128 (s4.sp + 432#64) _ e0 e1 rfl]
  wp_reframe [memRegion out 32, (s4.sp + 112#64) ↦₆₄* (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1,
    (s4.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2, memRegion (s4.sp + 624#64) 208,
    (s4.sp + 416#64) ↦₁₂₈ (d1 ++ d0), (s4.sp + 432#64) ↦₁₂₈ (e1 ++ e0), (s4.sp + 16#64) ↦₆₄ out, rc,
    stackFrameAt s4.sp 512]
  simp only [sepConj_assoc]
  rw [Fpk16.s176]
  refine fin_out hmc s4 out _ (Sponge.absorbL_length _ _ (Sponge.absorbL_length _ _ rfl)) _
    (Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))) _ _ _ _ _ hpc4 hrun4 hal4 ?_
  intro s5 hpc5 hrun5 hal5 hsp5 hv5
  rw [← hsp5]
  wp_reframe [ptr ↦ₛ enc (Spec.base2bGo bytes a K 0 0 0),
    memRegion (ptr + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes a K 0 0 0).length))
      (4 * cap - 4 * (Spec.base2bGo bytes a K 0 0 0).length),
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) g, HeapAt off]
  refine atom_weaken (heap_post ptr _ K cap off0 g off (Fpk16.b2bGo_length bytes a K 0 0 0) hok) ?_
  wp_reframe [(s5.sp + 320#64) ↦ₛ node']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hn') ?_
  wp_reframe [(s5.sp + 352#64) ↦ₛ junk']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hj') ?_
  wp_reframe [(s5.sp + 832#64) ↦ₛ ob']
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length ho') ?_
  wp_reframe [(s5.sp + 416#64) ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1 (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 32]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (finishRef_length _ _ _)) ?_
  wp_reframe [At (s5.sp + 384#64) l t ty kk v2 v3]
  refine atom_weaken (Xmss16.at_mem _ _ _ _ _ _ _) ?_
  wp_reframe [(s5.sp + 960#64 - 96#64) ↦₆₄ s0.readReg64 (.gpr 29#5),
    (s5.sp + 960#64 - 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5),
    (s5.sp + 960#64 - 80#64) ↦₆₄ s0.readReg64 (.gpr 28#5),
    (s5.sp + 960#64 - 72#64) ↦₆₄ s0.readReg64 (.gpr 27#5),
    (s5.sp + 960#64 - 64#64) ↦₆₄ s0.readReg64 (.gpr 26#5),
    (s5.sp + 960#64 - 56#64) ↦₆₄ s0.readReg64 (.gpr 25#5),
    (s5.sp + 960#64 - 48#64) ↦₆₄ s0.readReg64 (.gpr 24#5),
    (s5.sp + 960#64 - 40#64) ↦₆₄ s0.readReg64 (.gpr 23#5),
    (s5.sp + 960#64 - 32#64) ↦₆₄ s0.readReg64 (.gpr 22#5),
    (s5.sp + 960#64 - 24#64) ↦₆₄ s0.readReg64 (.gpr 21#5),
    (s5.sp + 960#64 - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5),
    (s5.sp + 960#64 - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)]
  simp only [sepConj_assoc]
  rw [Fpk16.saved_fold]
  refine fepi s5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc5 hrun5 hal5 ?_
  intro s6 hpc6 hrun6 hsp6 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv6
  have hs0 : s0.sp = s5.sp + 960#64 := by rw [hsp5, hsp4, hsp3, hsp2, hsp1]; bv_omega
  refine ⟨fun hmf => ?_, hsp6, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
    hv6.trans (hv5.trans (hk4.2.2.trans (fv3.trans (hk2.2.2.trans ev1))))⟩
  refine Satisfies.mono (sepConj_mono_left ?_) hmf
  clear hmf hm
  simp only [fpk32Spec]
  rw [hs0, fpost]
  simp only [Saved, At, Tables]
  rw [show s5.sp + 960#64 - 96#64 = s5.sp + 864#64 from by bv_omega,
    show s5.sp + 960#64 - 88#64 = s5.sp + 872#64 from by bv_omega,
    show s5.sp + 960#64 - 80#64 = s5.sp + 880#64 from by bv_omega,
    show s5.sp + 960#64 - 72#64 = s5.sp + 888#64 from by bv_omega,
    show s5.sp + 960#64 - 64#64 = s5.sp + 896#64 from by bv_omega,
    show s5.sp + 960#64 - 56#64 = s5.sp + 904#64 from by bv_omega,
    show s5.sp + 960#64 - 48#64 = s5.sp + 912#64 from by bv_omega,
    show s5.sp + 960#64 - 40#64 = s5.sp + 920#64 from by bv_omega,
    show s5.sp + 960#64 - 32#64 = s5.sp + 928#64 from by bv_omega,
    show s5.sp + 960#64 - 24#64 = s5.sp + 936#64 from by bv_omega,
    show s5.sp + 960#64 - 16#64 = s5.sp + 944#64 from by bv_omega,
    show s5.sp + 960#64 - 8#64 = s5.sp + 952#64 from by bv_omega]
  rw [show s5.sp + 960#64 - 512#64 = s5.sp + 448#64 from by bv_omega]
  sep_entail

end Harness.Shake.Fpk32
