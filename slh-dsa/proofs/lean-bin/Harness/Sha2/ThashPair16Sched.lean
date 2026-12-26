/-
`thash_pair::<16>`'s schedule loop (`0x2198b4`): word `W_{i+16}` over the 64-word array at `p`, with
`x21 = p + 4i + 64` the store pointer and `x8 = 48 - i` the count.
-/
import Harness.Sha2.ThashPair16Code
import Harness.Sha2.SchedLoop
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.ThashPair16

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- One pass of the loop body. -/
theorem sched_body (s : State) (p : BitVec 64) (i : Nat) (hi : i < 48) (a b c d e : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2198b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = p + BitVec.ofNat 64 (4 * i) + 64#64)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (48 - i))
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = 48 then 0x2198f0#64 else 0x2198b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = p + BitVec.ofNat 64 (4 * (i + 1)) + 64#64 →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (48 - (i + 1)) →
      KeepRegs [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ a) ∗ ((p + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ b) ∗
         ((p + BitVec.ofNat 64 (4 * i) + 36#64) ↦₃₂ c) ∗ ((p + BitVec.ofNat 64 (4 * i) + 56#64) ↦₃₂ d) ∗
         ((p + BitVec.ofNat 64 (4 * i) + 64#64) ↦₃₂
            (Spec.SHA256.ssig1 d + c + Spec.SHA256.ssig0 b + a)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ a) ∗ ((p + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ b) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 36#64) ↦₃₂ c) ∗ ((p + BitVec.ofNat 64 (4 * i) + 56#64) ↦₃₂ d) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 64#64) ↦₃₂ e) ∗ F) post := by
  have hcode := tp_hasCode
  wp_sym_steps 15
  rw [sched_word]
  have h4 : p + BitVec.ofNat 64 (4 * i) + 68#64 = p + BitVec.ofNat 64 (4 * (i + 1)) + 64#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h8 : BitVec.ofNat 64 (48 - i) - 1#64 = BitVec.ofNat 64 (48 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, h4]) (by simp [wp_norm, h8]) ?_
  · simp only [wp_norm]
    by_cases h : i = 47
    · subst h; simp
    · have hne : BitVec.ofNat 64 (48 - i) ≠ 1#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

abbrev SKt : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5]

set_option maxHeartbeats 16000000 in
/-- The loop from its header with `r` passes to go. -/
theorem sched_loop (p : BitVec 64) (blk : List (BitVec 32)) (hb : blk.length = 16) (r : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + r = 48 → 0 < r →
    s.pc = 0x2198b4#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 21#5) = p + BitVec.ofNat 64 (4 * i) + 64#64 →
    s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (48 - i) →
    (∀ s' : State, s'.pc = 0x2198f0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs SKt s s' →
      SepWP Harness.Text.textProg target s' (cellsO p 0 (arr blk 48) ∗ F) post) →
    SepWP Harness.Text.textProg target s (cellsO p 0 (arr blk i) ∗ F) post := by
  induction r with
  | zero => intro i s F target post hr h0; omega
  | succ r ih =>
    intro i s F target post hr _ hpc hrun hal hx21 hx8 hnext
    have hi : i < 48 := by omega
    rw [focus5 p (arr blk i) i _ _ _ _ _ (arr_get blk hb i i (by omega)) (arr_get blk hb i (i + 1) (by omega))
      (arr_get blk hb i (i + 9) (by omega)) (arr_get blk hb i (i + 14) (by omega)) (arr_get16 blk hb i hi)]
    refine pre_eq (by simp only [sepConj_assoc]) (sched_body s p i hi ((W blk i)[i]!) ((W blk i)[i + 1]!)
      ((W blk i)[i + 9]!) ((W blk i)[i + 14]!) 0#32 (cellsO p 0 (holes (arr blk i) i) ∗ F) target post
      hpc hrun hal hx21 hx8 ?_)
    intro s1 hpc1 hrun1 hal1 hsp1 h21 h8 hk1
    have heq := focus5 p ((arr blk i).set (i + 16) (some (Spec.SHA256.ssig1 (W blk i)[i + 14]! + (W blk i)[i + 9]! +
      Spec.SHA256.ssig0 (W blk i)[i + 1]! + (W blk i)[i]!))) i _ _ _ _ _
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i i (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 1) (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 9) (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 14) (by omega))
      (by rw [List.getElem?_set_self (by simp [arr, W_length, hb]; omega)])
    rw [holes_set, arr_succ blk hb i hi] at heq
    by_cases hlast : i + 1 = 48
    · simp only [hlast, ↓reduceIte] at hpc1
      have h48 : arr blk (i + 1) = arr blk 48 := by rw [hlast]
      rw [h48] at heq
      refine pre_eq (by rw [heq]; simp only [sepConj_assoc]) (hnext s1 hpc1 hrun1 hal1 hsp1 hk1)
    · simp only [hlast, ↓reduceIte] at hpc1
      refine pre_eq (by rw [heq]; simp only [sepConj_assoc])
        (ih (i + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1 h21 h8 ?_)
      intro s' hpc' hrun' hal' hsp' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) (hk1.trans hk')

end Harness.Sha2.ThashPair16
