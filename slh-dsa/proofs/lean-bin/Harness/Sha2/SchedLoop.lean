/-
`schedule`'s extension loop (`0x219e28`): word `W_{i+16}` from `W_i`, `W_{i+1}`, `W_{i+9}`, `W_{i+14}`,
for `i = 0 … 47`, over the 64-word array at `sp`.
-/
import Harness.Sha2.SchedBase
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Sched

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- One pass of the loop body. -/
theorem body (s : State) (p : BitVec 64) (i : Nat) (hi : i < 48) (a b c d e : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219e28#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = p)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * i))
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = 48 then 0x219e6c#64 else 0x219e28#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = p → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * (i + 1)) →
      KeepRegs [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ a) ∗ ((p + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ b) ∗
         ((p + BitVec.ofNat 64 (4 * i) + 36#64) ↦₃₂ c) ∗ ((p + BitVec.ofNat 64 (4 * i) + 56#64) ↦₃₂ d) ∗
         ((p + BitVec.ofNat 64 (4 * i) + 64#64) ↦₃₂
            (Spec.SHA256.ssig1 d + c + Spec.SHA256.ssig0 b + a)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ a) ∗ ((p + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ b) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 36#64) ↦₃₂ c) ∗ ((p + BitVec.ofNat 64 (4 * i) + 56#64) ↦₃₂ d) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 64#64) ↦₃₂ e) ∗ F) post := by
  have hcode := sched_hasCode
  wp_sym_steps 17
  rw [sched_word]
  have h4 : BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) (by simp [wp_norm, h4]) ?_
  · simp only [wp_norm]
    rw [h4]
    by_cases h : i = 47
    · subst h; simp
    · have hne : BitVec.ofNat 64 (4 * (i + 1)) ≠ 192#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]


theorem pre_eq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P' = P) (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [← hP]; exact h

/-- The holes the loop body's five cells leave. -/
def holes (l : List (Option (BitVec 32))) (i : Nat) : List (Option (BitVec 32)) :=
  ((((l.set i none).set (i + 1) none).set (i + 9) none).set (i + 14) none).set (i + 16) none

theorem holes_set (l : List (Option (BitVec 32))) (i : Nat) (x : Option (BitVec 32)) :
    holes (l.set (i + 16) x) i = holes l i := by
  unfold holes
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set, List.length_set]
  by_cases h16 : i + 16 = j
  · simp [h16]
  · simp only [h16, ↓reduceIte]

theorem addr_k (p : BitVec 64) (i k : Nat) :
    p + BitVec.ofNat 64 (4 * (0 + (i + k))) = p + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem focus5 (p : BitVec 64) (l : List (Option (BitVec 32))) (i : Nat) (a b c d e : BitVec 32)
    (ha : l[i]? = some (some a)) (hb : l[i + 1]? = some (some b)) (hc : l[i + 9]? = some (some c))
    (hd : l[i + 14]? = some (some d)) (he : l[i + 16]? = some (some e)) :
    cellsO p 0 l = (((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ a) ∗ ((p + BitVec.ofNat 64 (4 * i) + 4#64) ↦₃₂ b) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 36#64) ↦₃₂ c) ∗ ((p + BitVec.ofNat 64 (4 * i) + 56#64) ↦₃₂ d) ∗
       ((p + BitVec.ofNat 64 (4 * i) + 64#64) ↦₃₂ e) ∗ cellsO p 0 (holes l i)) := by
  unfold holes
  rw [cellsO_focus p l 0 i a ha]
  rw [cellsO_focus p _ 0 (i + 1) b (by rw [List.getElem?_set_ne (by omega)]; exact hb)]
  rw [cellsO_focus p _ 0 (i + 9) c (by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hc)]
  rw [cellsO_focus p _ 0 (i + 14) d (by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hd)]
  rw [cellsO_focus p _ 0 (i + 16) e (by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]; exact he)]
  rw [show 0 + i = 0 + (i + 0) by rfl, addr_k p i 0, addr_k p i 1, addr_k p i 9, addr_k p i 14, addr_k p i 16]
  simp only [Nat.mul_zero, BitVec.add_zero]

/-- `W_0 … W_{15+i}`. -/
abbrev W (blk : List (BitVec 32)) (i : Nat) : List (BitVec 32) := Nat.repeat Spec.SHA256.scheduleStep i blk

theorem W_length (blk : List (BitVec 32)) : ∀ i, (W blk i).length = blk.length + i
  | 0 => rfl
  | i + 1 => by
    show (Spec.SHA256.scheduleStep (W blk i)).length = _
    simp only [Spec.SHA256.scheduleStep, List.length_append, List.length_singleton, W_length blk i]
    omega

/-- The array while the loop runs: words so far, then the memset's zeros. -/
abbrev arr (blk : List (BitVec 32)) (i : Nat) : List (Option (BitVec 32)) :=
  (W blk i ++ List.replicate (48 - i) 0#32).map some

theorem arr_get (blk : List (BitVec 32)) (hb : blk.length = 16) (i j : Nat) (hj : j < 16 + i) :
    (arr blk i)[j]? = some (some (W blk i)[j]!) := by
  have hl := W_length blk i
  simp only [arr, List.getElem?_map, List.getElem?_append_left (by omega : j < (W blk i).length)]
  rw [getElem!_pos (W blk i) j (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

theorem arr_get16 (blk : List (BitVec 32)) (hb : blk.length = 16) (i : Nat) (hi : i < 48) :
    (arr blk i)[i + 16]? = some (some 0#32) := by
  have hl := W_length blk i
  simp only [arr, List.getElem?_map, List.getElem?_append_right (by omega : (W blk i).length ≤ i + 16)]
  rw [List.getElem?_replicate]
  simp only [hl, hb]
  rw [ite_eq_left_iff.mpr (by omega)]
  rfl

theorem arr_succ (blk : List (BitVec 32)) (hb : blk.length = 16) (i : Nat) (hi : i < 48) :
    (arr blk i).set (i + 16) (some (Spec.SHA256.ssig1 (W blk i)[i + 14]! + (W blk i)[i + 9]! +
      Spec.SHA256.ssig0 (W blk i)[i + 1]! + (W blk i)[i]!)) = arr blk (i + 1) := by
  have hl := W_length blk i
  simp only [arr, ← List.map_set]
  congr 1
  show _ = Spec.SHA256.scheduleStep (W blk i) ++ _
  simp only [Spec.SHA256.scheduleStep, hl, hb]
  rw [show 48 - i = (48 - (i + 1)) + 1 by omega, List.replicate_succ,
    List.set_append_right _ _ (by omega)]
  rw [show i + 16 - (W blk i).length = 0 by omega, List.set_cons_zero, List.append_assoc,
    List.singleton_append]
  rw [show 16 + i - 2 = i + 14 by omega, show 16 + i - 7 = i + 9 by omega,
    show 16 + i - 15 = i + 1 by omega, show 16 + i - 16 = i by omega]

set_option maxHeartbeats 16000000 in
/-- The loop from its header with `r` passes to go. -/
theorem loop (p : BitVec 64) (blk : List (BitVec 32)) (hb : blk.length = 16) (r : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + r = 48 → 0 < r →
    s.pc = 0x219e28#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = p → s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * i) →
    (∀ s' : State, s'.pc = 0x219e6c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (cellsO p 0 (arr blk 48) ∗ F) post) →
    SepWP Harness.Text.textProg target s (cellsO p 0 (arr blk i) ∗ F) post := by
  induction r with
  | zero => intro i s F target post hr h0; omega
  | succ r ih =>
    intro i s F target post hr _ hpc hrun hal hx8 hx9 hnext
    have hi : i < 48 := by omega
    rw [focus5 p (arr blk i) i _ _ _ _ _ (arr_get blk hb i i (by omega)) (arr_get blk hb i (i + 1) (by omega))
      (arr_get blk hb i (i + 9) (by omega)) (arr_get blk hb i (i + 14) (by omega)) (arr_get16 blk hb i hi)]
    refine pre_eq (by simp only [sepConj_assoc]) (body s p i hi ((W blk i)[i]!) ((W blk i)[i + 1]!)
      ((W blk i)[i + 9]!) ((W blk i)[i + 14]!) 0#32 (cellsO p 0 (holes (arr blk i) i) ∗ F) target post
      hpc hrun hal hx8 hx9 ?_)
    intro s1 hpc1 hrun1 hal1 hsp1 h8 h9 hk1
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
        (ih (i + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1 h8 h9 ?_)
      intro s' hpc' hrun' hal' hsp' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) (hk1.trans hk')

end Harness.Sha2.Sched
