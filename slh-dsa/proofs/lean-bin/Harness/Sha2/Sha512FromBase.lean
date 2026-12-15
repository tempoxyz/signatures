/-
Shared pieces for `slhdsa::sha512::sha512_from` (0x221860): the reference it is proved against
(compressing the blocks of the message, then of its padded tail, then the big-endian digest), and
the call of compress_portable by its contract.
-/
import Harness.Sha2.Sha512FromCode
import Harness.Sha2.Sha512CompressOk
import Harness.Alloc.DoReserve1
import Harness.Alloc.GrowOneU8
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

/-! ## The reference -/

/-- Compress the first n 128-byte blocks of p into st. -/
def foldB (st : List (BitVec 64)) (p : List (BitVec 8)) (n : Nat) : List (BitVec 64) :=
  (List.range n).foldl (fun st k => Spec.SHA512.compress st (Spec.SHA512.blockAt p k)) st

/-- The big-endian bytes of the state words. -/
def digest (st : List (BitVec 64)) : List (BitVec 8) := st.flatMap fun w => Spec.toByte w.toNat 8

/-- The padding of a message pre bytes into the hash: as Spec.SHA512.pad, the bit length
counting the pre bytes already compressed. -/
def padFrom (pre : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  m ++ [0x80#8] ++ List.replicate ((239 - m.length % 128) % 128) 0#8 ++
    Spec.toByte (8 * (pre + m.length)) 16

/-- sha512_from(state, pre, msg): the digest after compressing the padded msg from state. -/
def sha512From (st : List (BitVec 64)) (pre : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  digest (foldB st (padFrom pre m) ((padFrom pre m).length / 128))

theorem sha512_eq (m : List (BitVec 8)) : Spec.sha512 m = sha512From Spec.SHA512.H0 0 m := by
  simp only [Spec.sha512, Spec.SHA512.sha512, sha512From, padFrom, Spec.SHA512.pad, foldB, digest,
    Nat.zero_add]

theorem foldB_succ (st : List (BitVec 64)) (p : List (BitVec 8)) (n : Nat) :
    foldB st p (n + 1) = Spec.SHA512.compress (foldB st p n) (Spec.SHA512.blockAt p n) := by
  simp only [foldB, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] theorem compress_length (st : List (BitVec 64)) (b : List (BitVec 8)) :
    (Spec.SHA512.compress st b).length = 8 := by
  simp only [Spec.SHA512.compress]; rfl

theorem foldB_length (st : List (BitVec 64)) (p : List (BitVec 8)) (hst : st.length = 8) :
    ∀ n, (foldB st p n).length = 8
  | 0 => hst
  | n + 1 => by rw [foldB_succ, compress_length]

/-! ## The call of compress_portable -/

/-- A call to compress_portable, by its contract. -/
theorem call_c512 (h : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (s : State)
    (out stp data : BitVec 64) (st : List (BitVec 64)) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off + 128 ≤ bs.length) (hlen : bs.length < 2 ^ 64) (hst : st.length = 8)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = stp) (hx2 : s.readReg64 (.gpr 2#5) = data)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bs.length)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 off)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ enc64 (Spec.SHA512.compress st ((bs.drop off).take 128))) ∗ (stp ↦ₛ enc64 st) ∗
         (data ↦ₛ bs) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 64 ∗ (stp ↦ₛ enc64 st) ∗ (data ↦ₛ bs) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
        stackFrameAt s.sp 1376 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, stp, st, data, bs, off)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [compressSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hoff, hlen, hst⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [compressSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [compressSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [compressSpec, sepConj_assoc]

theorem pre_eq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P' = P) (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [← hP]; exact h

theorem enc64_len8 (st : List (BitVec 64)) (h : st.length = 8) : (enc64 st).length = 64 := by
  rw [enc64_length, h]

end Harness.Sha2.SF
