/-
`fors_pk_from_sig::<32>` shared pieces: the `FORS_ROOTS` sponge state and stack splits.
-/
import Harness.Shake.Fpk32Mid
import Harness.Shake.Fpk16Body
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- The `FORS_ROOTS` sponge over the `K` roots. -/
abbrev rootsSt (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a K : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (tStart seed layer tree kp) (rootsFrom seed layer tree typ kp sig ds a 0 K)

end Harness.Shake.Fpk32
