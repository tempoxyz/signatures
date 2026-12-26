/-
`fors_pk_from_sig::<16>` shared pieces: the `base_2b` digits, the `FORS_ROOTS` sponge state, and
stack splits.
-/
import Harness.Shake.Fpk16Frame
import Harness.Shake.Fpk16B2b
import Harness.Shake.Fpk16Mid
import Harness.Shake.Fpk16Fin
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

theorem b2bGo_length (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, (Spec.base2bGo x b out inp bits total).length = out := by
  intro out
  induction out with
  | zero => intros; rfl
  | succ o ih => intros; simp [Spec.base2bGo, ih]

theorem b2bGo_lt (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ Spec.base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [Spec.base2bGo] at hv
  | succ o ih =>
    intro inp bits total v hv
    simp only [Spec.base2bGo, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ hv

theorem sf512 (sp : BitVec 64) : stackFrameAt sp 512 =
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64 ∗ stackFrameAt (sp - 176#64) 336) := by
  rw [show stackFrameAt sp 512 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - BitVec.ofNat 64 112) 400)
      from stackFrameAt_split sp 112 400,
    show stackFrameAt (sp - BitVec.ofNat 64 112) 400 = (stackFrameAt (sp - BitVec.ofNat 64 112) 64 ∗
      stackFrameAt (sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64) 336) from stackFrameAt_split _ 64 336,
    show sp - BitVec.ofNat 64 112 - BitVec.ofNat 64 64 = sp - 176#64 from by bv_omega]

theorem sf176 (sp : BitVec 64) : stackFrameAt sp 176 =
    (stackFrameAt sp 112 ∗ stackFrameAt (sp - 112#64) 64) := by
  rw [show stackFrameAt sp 176 = (stackFrameAt sp 112 ∗ stackFrameAt (sp - BitVec.ofNat 64 112) 64)
      from stackFrameAt_split sp 112 64]

/-- The digits `base_2b` gives. -/
abbrev digits (bytes : List (BitVec 8)) (a K : Nat) : List Nat := Spec.base2bGo bytes a K 0 0 0

/-- The `FORS_ROOTS` sponge over the `K` roots. -/
abbrev rootsSt (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a K : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (tStart seed layer tree kp) (rootsFrom seed layer tree typ kp sig ds a 0 K)

end Harness.Shake.Fpk16
