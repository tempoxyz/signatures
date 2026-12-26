/-
Shared pieces for `slhdsa::sha256::sha256_from` (0x21a194): the reference it is proved against
(compressing the blocks of the message, then of its padded tail, then the big-endian digest), the
read-only round-constant table, the call of schedule by its contract, and the bit facts tying the
code's 32-bit ror/bic/eor terms to FIPS 180-4's Ch, Maj and Σ.
-/
import Harness.Sha2.Sha256FromCode
import Harness.Sha2.SchedOk
import Harness.Alloc.DoReserve1
import Harness.Alloc.GrowOneU8
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

/-! ## The reference -/

/-- Compress the first n 64-byte blocks of p into st. -/
def foldB (st : List (BitVec 32)) (p : List (BitVec 8)) (n : Nat) : List (BitVec 32) :=
  (List.range n).foldl (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt p k)) st

/-- The big-endian bytes of the state words. -/
def digest (st : List (BitVec 32)) : List (BitVec 8) := st.flatMap fun w => Spec.toByte w.toNat 4

/-- The padding of a message pre bytes into the hash: as Spec.SHA256.pad, the bit length
counting the pre bytes already compressed. -/
def padFrom (pre : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    Spec.toByte (8 * (pre + m.length)) 8

/-- sha256_from(state, pre, msg): the digest after compressing the padded msg from state. -/
def sha256From (st : List (BitVec 32)) (pre : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  digest (foldB st (padFrom pre m) ((padFrom pre m).length / 64))

theorem sha256_eq (m : List (BitVec 8)) : Spec.sha256 m = sha256From Spec.SHA256.H0 0 m := by
  simp only [Spec.sha256, Spec.SHA256.sha256, sha256From, padFrom, Spec.SHA256.pad, foldB, digest,
    Nat.zero_add]

theorem foldB_succ (st : List (BitVec 32)) (p : List (BitVec 8)) (n : Nat) :
    foldB st p (n + 1) = Spec.SHA256.compress (foldB st p n) (Spec.SHA256.blockAt p n) := by
  simp only [foldB, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] theorem compress_length (st : List (BitVec 32)) (b : List (BitVec 8)) :
    (Spec.SHA256.compress st b).length = 8 := by
  simp only [Spec.SHA256.compress]; rfl

theorem foldB_length (st : List (BitVec 32)) (p : List (BitVec 8)) (hst : st.length = 8) :
    ∀ n, (foldB st p n).length = 8
  | 0 => hst
  | n + 1 => by rw [foldB_succ, compress_length]

/-! ## The round-constant table -/

/-- K_0 … K_63, read-only at 0x200708. -/
abbrev KTab : SepProp := pointsToArray 4 (· ↦₃₂ᵣ ·) 0x200708#64 Spec.SHA256.K

theorem K_length : Spec.SHA256.K.length = 64 := by decide

theorem K_getD (t : Nat) (ht : t < 64) : Spec.SHA256.K[t]! = Spec.SHA256.K.getD t 0#32 := by
  rw [getElem!_pos Spec.SHA256.K t (by rw [K_length]; exact ht)]
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show t < Spec.SHA256.K.length by rw [K_length]; exact ht)]

/-! ## The call of schedule -/

/-- A call to schedule, by its contract. -/
theorem call_sched (h : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec) (s : State)
    (out data : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off + 64 ≤ bs.length) (hlen : bs.length < 2 ^ 64)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219a68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = data)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 bs.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 off)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ enc32 (Spec.SHA256.schedule ((bs.drop off).take 64))) ∗ (data ↦ₛ bs) ∗
         stackFrameAt s.sp 304 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 256 ∗ (data ↦ₛ bs) ∗ stackFrameAt s.sp 304 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, data, bs, off)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [schedSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hoff, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [schedSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [schedSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [schedSpec, sepConj_assoc]

theorem pre_eq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P' = P) (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [← hP]; exact h

/-! ## Bit facts -/

theorem ror32_eq (a : BitVec 32) (n : Nat) (hn : n < 32) :
    BitVec.setWidth 32 ((a ++ a) >>> n) = a.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hn]
  by_cases h1 : i < 32 - n
  · simp only [h1, ↓reduceIte]
    rw [ite_eq_left (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n + i < 32
    · omega
    · rw [ite_eq_right (by omega)]
      congr 1; omega

theorem ch32_eq (e f g : BitVec 32) : (e &&& f ||| g &&& ~~~e) = Spec.SHA256.ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Spec.SHA256.ch, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

theorem maj32_eq (a b c : BitVec 32) : (a &&& (c ^^^ b) ^^^ c &&& b) = Spec.SHA256.maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Spec.SHA256.maj, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

end Harness.Sha2.SF256
