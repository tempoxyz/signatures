/-
The harness's `memcmp` (musl 1.2.5, at `0x234604`), by contract, as `slh_verify_internal`
uses it to compare the last node with `PK.root`.

`Harness.MemOpsProof.memcmp_ok` discharges `MemcmpOk` directly from `Harness.Text.textProg`.
-/
import Harness.MemOps
open Arm64 ProofLib

namespace Harness.MemOps

/-- `int memcmp(const void *a, const void *b, size_t n)` on two `n`-byte buffers. -/
def memcmpSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) where
  pre := fun (a, b, xs, ys) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = a ∧ s0.readReg64 (.gpr 1#5) = b ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 xs.length ∧ ys.length = xs.length ∧
      xs.length < 2 ^ 64⌝ ∗
    ((a ↦ₛ xs) ∗ (b ↦ₛ ys))
  post := fun (a, b, xs, ys) _ sf =>
    ⌜((sf.readReg64 (.gpr 0#5)).truncate 32 = 0#32 ↔ xs = ys)⌝ ∗ ((a ↦ₛ xs) ∗ (b ↦ₛ ys))

/-- `memcmp` is at `0x234604`. -/
abbrev MemcmpOk : Prop := subroutine_ok Harness.Text.textProg 0x234604#64 memcmpSpec

theorem call_memcmp (hmc : MemcmpOk) (s : State) (a b : BitVec 64) (xs ys : List (BitVec 8))
    (hlen : xs.length < 2 ^ 64) (hyl : ys.length = xs.length) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234604#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = a)
    (hx1 : s.readReg64 (.gpr 1#5) = b) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 xs.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      ((sf.readReg64 (.gpr 0#5)).truncate 32 = 0#32 ↔ xs = ys) →
      SepWP Harness.Text.textProg target sf ((a ↦ₛ xs) ∗ (b ↦ₛ ys) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((a ↦ₛ xs) ∗ (b ↦ₛ ys) ∗ F) post := by
  refine SepWP.call_subroutine_frame hmc (x := (a, b, xs, ys)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [memcmpSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hyl, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [memcmpSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [memcmpSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [memcmpSpec, sepConj_assoc]
    exact SepWP.pure_elim fun hr => hnext sf hpc' hrun' hal' hsp' hcs hr

end Harness.MemOps
