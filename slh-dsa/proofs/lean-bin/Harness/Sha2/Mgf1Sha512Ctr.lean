/-
mgf1_sha512's counter block (0x22300c … 0x223048): the big-endian counter appended to the seed
and `sha512_from` called on it.
-/
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.Mgf
open Harness.Sha2.SF Harness.Sha2.C512

arm64_proof_prelude

theorem call_sf (h : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec) (s : State)
    (out stp : BitVec 64) (st : List (BitVec 64)) (pre : Nat) (mp : BitVec 64)
    (msg : List (BitVec 8)) (off : Nat)
    (hst : st.length = 8) (hlen : msg.length + pre < 2 ^ 60) (hoff : off + 2048 ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221860#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = stp) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 pre)
    (hx3 : s.readReg64 (.gpr 3#5) = mp)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ sha512From st pre msg) ∗ (stp ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗
          (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapPost off ∗ stackFrameAt s.sp 1648 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 64 ∗ (stp ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
        HeapAt off ∗ stackFrameAt s.sp 1648 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (out, stp, st, pre, mp, msg, off)) (F := F) hpc hrun
    hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [sha512FromSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hlen, hoff⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [sha512FromSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [sha512FromSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine SF.pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [sha512FromSpec, sepConj_assoc]

theorem mr4 (p : BitVec 64) :
    memRegion p 4 = ∃∗ b3, ∃∗ b2, ∃∗ b1, ∃∗ b0,
      (p ↦₈ b0) ∗ ((p + 1#64) ↦₈ b1) ∗ ((p + 2#64) ↦₈ b2) ∗ ((p + 3#64) ↦₈ b3) := by
  rw [show (4 : Nat) = 1 + 3 from rfl, memRegion_split p 1 3 (by decide),
    show (3 : Nat) = 1 + 2 from rfl, memRegion_split _ 1 2 (by decide),
    show (2 : Nat) = 1 + 1 from rfl, memRegion_split _ 1 1 (by decide),
    memRegion_one, memRegion_one, memRegion_one, memRegion_one]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, BitVec.add_assoc, Nat.reduceAdd,
    BitVec.reduceAdd]

theorem bytes4 (p : BitVec 64) (v0 v1 v2 v3 : BitVec 8) :
    ((p ↦₈ v0) ∗ ((p + 1#64) ↦₈ v1) ∗ ((p + 2#64) ↦₈ v2) ∗ ((p + 3#64) ↦₈ v3)) =
      (p ↦ₛ [v0, v1, v2, v3]) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 16000000 in
/-- The bytes the code stores are the big-endian 32-bit counter. -/
theorem ctr_bytes (i : Nat) (hi : i < 2 ^ 32) :
    [BitVec.zeroExtend 8 (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)))),
      BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))))) >>> 8),
      BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))))) >>> 16),
      BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))))) >>> 24)] =
      Spec.toByte i 4 := by
  have hz : ∀ j, 32 ≤ j → i.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hj))
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.map_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  (apply BitVec.eq_of_getLsbD_eq
   intro j hj
   iterate 8 (
     rcases j with _ | j
     · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, Harness.Adrs.rev32_64_getLsbD,
        BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, BitVec.getLsbD_zero]
       simp (config := { decide := true }) [hz])
   omega)

set_option maxHeartbeats 16000000 in
theorem ctr (hsf : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec)
    (s : State) (bp : BitVec 64) (seed : List (BitVec 8)) (i off : Nat) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22300c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx25 : s.readReg64 (.gpr 25#5) = bp) (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 seed.length)
    (hx24 : s.readReg64 (.gpr 24#5) = 0x2002b0#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (hi : i < 2 ^ 32) (hsl : seed.length < 2 ^ 24) (hoff : off + 2048 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (off' : Nat),
      s'.pc = 0x223048#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s' →
      off ≤ off' → off' ≤ off + 1024 →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦ₛ Spec.sha512 (seed ++ Spec.toByte i 4)) ∗
          (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
          HeapAt off' ∗ stackFrameAt s.sp 1648 ∗ anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((bp ↦ₛ seed) ∗ memRegion (bp + BitVec.ofNat 64 seed.length) 4 ∗
        memRegion (s.sp + 48#64) 64 ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗
        (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off ∗ stackFrameAt s.sp 1648 ∗ F) post := by
  have hcode := Mgf_hasCode
  rw [mr4]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun b3 => SepWP.exists_elim fun b2 => SepWP.exists_elim fun b1 =>
    SepWP.exists_elim fun b0 => ?_
  simp only [sepConj_assoc]
  wp_sym_steps 15
  have hlen4 : (seed ++ Spec.toByte i 4).length = seed.length + 4 := by
    simp [Spec.toByte]
  refine SF.pre_eq ?_ (call_sf hsf _ (s.sp + 48#64) 0x2002b0#64 Spec.SHA512.H0 0 bp
    (seed ++ Spec.toByte i 4) off (by decide) (by rw [hlen4]; omega) hoff F 0x223048#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append, ← ctr_bytes i hi, ← bytes4]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false,
      HeapAt, sepConj_assoc]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hlen4, BitVec.ofNat_add]
  intro s1 h1pc h1run h1al h1sp hcs1
  try simp only [wp_norm] at h1sp
  simp only [HeapPost, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun off' => ?_
  refine pf (P' := ⌜off ≤ off' ∧ off' ≤ off + 1024⌝ ∗ _) (by sep_focus)
    (SepWP.pure_elim fun hφ => ?_)
  refine SepWP.weaken_pre ?_ (hnext s1 off' h1pc h1run h1al ?_ ?_ hφ.1 hφ.2)
  · rw [sha512_eq]
    simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq, ite_false]
    refine ent2 (by sep_focus) (entails_anyHeap ((bp ↦ₛ (seed ++ Spec.toByte i 4)) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off))) ?_
    sep_entail
  · simpa [wp_norm] using h1sp
  · refine KeepRegsV.trans ?_ (KeepRegsV.of_calleeSaved (by decide) hcs1)
    refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.Mgf
