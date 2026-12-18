import Mathlib.Data.List.Nodup

namespace ParallelPool.ThreadId

/-- Successful CAS operations are recorded at their position in the modification
    order. Observations and failed attempts can occur between any two successes. -/
inductive History {Actor : Type} (initial : Nat) : Nat → List (Actor × Nat) → Prop where
  | begin : History initial initial []
  | observe (prior : History initial current ids) : History initial current ids
  | retry (prior : History initial current ids) (expected : Nat) (lost : expected ≠ current) :
      History initial current ids
  | success (prior : History initial current ids) (actor : Actor) (room : current < 2^64-1) :
      History initial (current+1) ((actor,current+1)::ids)

/-- A delayed return can select its own successful CAS by position. IDs at
    different successful positions cannot collide, including across retries. -/
theorem assigned {ids : List (Actor × Nat)} (h : History initial current ids) :
    current = initial + ids.length ∧
    (∀ i ∈ ids, initial < i.2 ∧ i.2 ≤ current) ∧
    ids.Pairwise (fun newer older => older.2 < newer.2) := by
  induction h with
  | begin => simp
  | observe _ ih => exact ih
  | retry _ _ _ ih => exact ih
  | success _ _ _ ih =>
    obtain ⟨count,bounds,ordered⟩ := ih
    refine ⟨by simp only [List.length_cons]; omega,?_,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
    · intro i member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact ⟨by simp [count]; omega, Nat.le_refl _⟩
      · exact ⟨(bounds _ earlier).1,Nat.le.step (bounds _ earlier).2⟩
    · intro i member
      exact Nat.lt_succ_of_le (bounds i member).2

theorem unique_returns {ids : List (Actor × Nat)} (history : History initial current ids) :
    Function.Injective (fun i : Fin ids.length => (ids.get i).2) := by
  have sorted := (assigned history).2.2
  intro i j eq
  apply Fin.ext
  by_contra ne
  have order : i.val < j.val ∨ j.val < i.val := by omega
  rcases order with lt|gt
  · have h := sorted.rel_getElem_of_lt i.isLt j.isLt lt
    exact (Nat.ne_of_lt h) eq.symm
  · have h := sorted.rel_getElem_of_lt j.isLt i.isLt gt
    exact (Nat.ne_of_lt h) eq

end ParallelPool.ThreadId
