import Harness.Sha2.ThashVals16Base

/-! # Contract of 'thash_values::<16>' at 0x2190c0 -/

open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

/-- 'thash_values::<16>(out, seed, adrs, vals)': writes the first 16 bytes of SHA-256, continued
from the seed state 'st' at 'seed + 64' after one 64-byte block, over the compressed address
followed by the 35 16-byte values 'bs[64i+22 .. 64i+38)'. -/
def thashValsSpec :
    Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) × BitVec 32 × BitVec 64 ×
          BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8)) where
  pre := fun (out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = seed ∧
      s0.readReg64 (.gpr 2#5) = a ∧ s0.readReg64 (.gpr 3#5) = bp ∧
      st.length = 8 ∧ bs.length = 2240⌝ ∗
    memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
    KTab ∗ Tables ∗ Tab2 ∗ stackFrameAt s0.sp 1312
  post := fun (out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs) s0 _ =>
    (out ↦ₛ (sha256From st 64 (valsMsg (adc layer tree typ kp w2 w3) bs)).take 16) ∗
    ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
    KTab ∗ Tables ∗ Tab2 ∗ stackFrameAt s0.sp 1312

end Harness.Sha2.ThashVals16
