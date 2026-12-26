/-
The contract of `seed_ctx` (0x216568, `<slhdsa::family::Sha2 as Family<16>>::seed_ctx`): it fills the
112-byte `Seed<16>` at `out` from the 16-byte `PK.seed` at `pk`.
-/
import Harness.Sha2.Kg16Base
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SeedCtx16
open Harness.Sha2.SF256

arm64_proof_prelude

/-- `seed_ctx(out, pk)`: `out` the 112-byte `Seed`, `pk` the 16-byte `PK.seed`; uses the round
constants `KTab` and a 368-byte frame. -/
def seedCtxSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) where
  pre := fun (out, pk, seed) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = pk ∧ seed.length = 16⌝ ∗
    memRegion out 112 ∗ (pk ↦ₛ seed) ∗ KTab ∗ stackFrameAt s0.sp 368
  post := fun (out, pk, seed) s0 _ =>
    (out ↦ₛ Harness.Sha2.Kg16.seedBytes seed) ∗ (pk ↦ₛ seed) ∗ KTab ∗ stackFrameAt s0.sp 368

/-- Given the `memset` and `memcpy` contracts. -/
def SeedCtxOk : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x216568#64 seedCtxSpec

end Harness.Sha2.SeedCtx16
