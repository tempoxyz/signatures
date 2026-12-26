/-
The contract of `thash_pair::<16>` (SHA2, 0x219664): `H` with `n = 16` from the seeded state at
`seed + 64`, i.e. `out ← Trunc_16 (compress st (pair_block (ADRSc ‖ left ‖ right)))`.
-/
import Harness.Sha2.Kg16Base
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashPair16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- `thash_pair::<16>(out, seed, adrs, left, right)`: `seed + 64` holds the SHA-256 state after the
seed block (eight native-endian words), `adrs` a Rust `Adrs`. Uses a 416-byte frame, the round
constants and the 8-byte padding-length constant at 0x2001d0 (`0x3b0 << 32`), and calls `memset`. -/
def thashPairSpec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 32) × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 8) × List (BitVec 8)) where
  pre := fun (out, seed, ad, lp, rp, st, layer, tree, typ, kp, w2, w3, l, r) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = seed ∧
      s0.readReg64 (.gpr 2#5) = ad ∧ s0.readReg64 (.gpr 3#5) = lp ∧
      s0.readReg64 (.gpr 4#5) = rp ∧ st.length = 8 ∧ l.length = 16 ∧ r.length = 16⌝ ∗
    memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ Kg16.Ad ad layer tree typ kp w2 w3 ∗
    (lp ↦ₛ l) ∗ (rp ↦ₛ r) ∗ KTab ∗ (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
    stackFrameAt s0.sp 416
  post := fun (out, seed, ad, lp, rp, st, layer, tree, typ, kp, w2, w3, l, r) s0 _ =>
    (out ↦ₛ Kg16.trunc16 (Spec.SHA256.compress st
      (Kg16.pairBlk (Kg16.adc layer tree typ kp w2 w3) l r))) ∗
    ((seed + 64#64) ↦ₛ enc32 st) ∗ Kg16.Ad ad layer tree typ kp w2 w3 ∗
    (lp ↦ₛ l) ∗ (rp ↦ₛ r) ∗ KTab ∗ (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
    stackFrameAt s0.sp 416

end Harness.Sha2.ThashPair16
