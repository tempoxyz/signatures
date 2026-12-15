/-
sk_blocks::<16> (0x217f2c) shared pieces: the zeroed-buffer form the 66 memsets build, one
memset of a 64-byte block, the saved-register cells.
-/
import Harness.Sha2.SkBlocks16Code
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Chain16Spec
import Harness.MemOps
import Harness.Keep
import KeccakBin.Round
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16

arm64_proof_prelude

/-- The callee-saved general registers. -/
abbrev KR : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The buffer at buf with its first k blocks zeroed. -/
abbrev Z (buf : BitVec 64) (k : Nat) : SepProp :=
  (buf ↦ₛ List.replicate (64 * k) 0#8) ∗
    memRegion (buf + BitVec.ofNat 64 (64 * k)) (4288 - 64 * k)

/-- memset of block k. -/
theorem ms_gen (hms : MemsetOk) (s : State) (buf : BitVec 64) (k : Nat) (hk : k < 67)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * k))
    (hx1 : (s.readReg32 .x1).truncate 8 = 0#8) (hx2 : s.readReg64 .x2 = 64#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf (Z buf (k + 1) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Z buf k ∗ F) post := by
  simp only [Z]
  rw [memRegion_split' (n := 64) (k := 4288 - 64 * (k + 1))
    (b' := buf + BitVec.ofNat 64 (64 * (k + 1))) (by omega)
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]) (by omega)]
  refine KeccakBin.Round.sepWP_of_pre_eq (P' := memRegion (buf + BitVec.ofNat 64 (64 * k)) 64 ∗
    ((buf ↦ₛ List.replicate (64 * k) 0#8) ∗
      memRegion (buf + BitVec.ofNat 64 (64 * (k + 1))) (4288 - 64 * (k + 1)) ∗ F)) (by ac_rfl) ?_
  refine call_memset hms s _ 0#8 64 (by decide) _ ret target post hpc hrun hal hlr hx0 hx1 hx2 ?_
  intro sf h1 h2 h3 h4 h5 _
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf h1 h2 h3 h4 h5)
  simp only [Z]
  rw [show 64 * (k + 1) = 64 * k + 64 by omega, List.replicate_add, pointsToBytes_append,
    List.length_replicate]
  ac_rfl

end Harness.Sha2.SkBlocks16
