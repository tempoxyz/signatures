module

public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic

public section

namespace ParallelCached.ClaimOrder

/-- Only writes to the captured counter occur in this order. Other memory
    events need no position in it. Each increment reads the preceding write. -/
structure History (width : Nat) where
  count : Nat
  returned : Fin count → Nat
  written : Fin count → Nat
  initial : ∀ i, i.val = 0 → returned i = 0
  predecessor : ∀ i j, i.val + 1 = j.val → returned j = written i
  increment : ∀ i, written i = (returned i + 1) % (2 ^ width)

theorem ticket (h : History width) (i : Fin h.count) :
    h.returned i = i.val % (2 ^ width) := by
  obtain ⟨k, bound⟩ := i
  induction k with
  | zero => simpa using h.initial ⟨0,bound⟩ rfl
  | succ k ih =>
    have lt : k < h.count := by omega
    rw [h.predecessor ⟨k,lt⟩ ⟨k+1,bound⟩ rfl, h.increment, ih lt]
    simp [Nat.mod_add_mod]

theorem distinct (h : History width) (room : h.count ≤ 2 ^ width) :
    ∀ i j, h.returned i = h.returned j → i = j := by
  intro i j same
  rw [ticket, ticket, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt room),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le j.isLt room)] at same
  exact Fin.ext same

/-- A returning fetch at or beyond the queue bound has every earlier job
    represented by a unique, strictly preceding increment of this counter. -/
theorem exhausted_prefix (h : History width) (room : h.count ≤ 2 ^ width)
    (stop : Fin h.count) (exhausted : jobs ≤ h.returned stop) (k : Fin jobs) :
    ∃ claim : Fin h.count, claim.val < stop.val ∧ h.returned claim = k.val ∧
      ∀ other, h.returned other = k.val → other = claim := by
  have index (i : Fin h.count) : h.returned i = i.val := by
    rw [ticket, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt room)]
  rw [index] at exhausted
  have before : k.val < stop.val := Nat.lt_of_lt_of_le k.isLt exhausted
  let claim : Fin h.count := ⟨k.val,Nat.lt_trans before stop.isLt⟩
  exact ⟨claim,before,index claim,fun other eq => distinct h room other claim (eq.trans (index claim).symm)⟩

/-- Each actor is one invocation of the cached worker. Its out-of-range
    branch returns directly, so it cannot claim a later ticket in this call. -/
structure Invocations (h : History width) (jobs workers : Nat) where
  actor : Fin h.count → Fin workers
  retired : ∀ i j, jobs ≤ h.returned i → i.val < j.val → actor i ≠ actor j

/-- Derive a bound on *every* finite modification history from the queue
    length and number of callbacks. Only the first hypothetical excess
    prefix is inspected, so no assumption about wraparound is needed. -/
theorem count_le (h : History width) (calls : Invocations h jobs workers)
    (capacity : jobs + workers < 2 ^ width) : h.count ≤ jobs + workers := by
  by_contra! excess
  let pos (i : Fin (workers+1)) : Fin h.count := ⟨jobs + i.val, by have := i.isLt; omega⟩
  have exhausted (i : Fin (workers+1)) : jobs ≤ h.returned (pos i) := by
    have hi := i.isLt
    rw [ticket, Nat.mod_eq_of_lt (show (pos i).val < 2 ^ width by dsimp [pos]; omega)]
    exact Nat.le_add_right _ _
  have unique : Function.Injective (fun i => calls.actor (pos i)) := by
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with before | same | after
    · exact False.elim (calls.retired _ _ (exhausted i) (Nat.add_lt_add_left before jobs) eq)
    · exact same
    · exact False.elim (calls.retired _ _ (exhausted j) (Nat.add_lt_add_left after jobs) eq.symm)
  have impossible := Fintype.card_le_of_injective _ unique
  simp only [Fintype.card_fin] at impossible
  omega

theorem returned_exhausts_once (h : History width) (calls : Invocations h jobs workers)
    (capacity : jobs + workers < 2 ^ width) (stop : Fin h.count)
    (exit : jobs ≤ h.returned stop) (k : Fin jobs) :
    ∃ claim : Fin h.count, claim.val < stop.val ∧ h.returned claim = k.val ∧
      ∀ other, h.returned other = k.val → other = claim :=
  exhausted_prefix h (Nat.le_trans (count_le h calls capacity) capacity.le) stop exit k

end ParallelCached.ClaimOrder
