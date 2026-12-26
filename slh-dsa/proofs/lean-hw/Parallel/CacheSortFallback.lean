import Mathlib.Data.List.Perm.Basic

/-! Permutation and index bounds for the Rust weighted queue's sorting fallbacks. -/

namespace ParallelCached.SortFallback

def compareAt (less : α → α → Bool) (cells : List α) (a b : Nat) : Bool :=
  match cells[a]?, cells[b]? with
  | some x, some y => less x y
  | _, _ => false

def childOf (less : α → α → Bool) (cells : List α) (limit node : Nat) : Nat :=
  let child := 2 * node + 1
  if child + 1 < limit then child + (compareAt less cells child (child + 1)).toNat else child

theorem childOf_bounds (less : α → α → Bool) (cells : List α) {limit node : Nat}
    (live : 2 * node + 1 < limit) :
    node < childOf less cells limit node ∧ childOf less cells limit node < limit := by
  unfold childOf
  dsimp only
  by_cases h : 2 * node + 1 + 1 < limit
  · cases compareAt less cells (2 * node + 1) (2 * node + 1 + 1) <;> simp [h] <;> omega
  · simp [h]
    omega

/-- `limit` is Rust's mutable prefix length. The tail stays in the same list
so the effect of each physical exchange is a permutation of the full queue. -/
def siftDown (less : α → α → Bool) (limit : Nat) (cells : List α) (node : Nat) : List α :=
  if _live : 2 * node + 1 < limit then
    let child := childOf less cells limit node
    if compareAt less cells node child then
      siftDown less limit (cells.swap node child) child
    else cells
  else cells
termination_by limit - node
decreasing_by
  obtain ⟨greater, bound⟩ := childOf_bounds less cells _live
  omega

theorem siftDown_perm (less : α → α → Bool) (limit : Nat) (cells : List α) (node : Nat) :
    (siftDown less limit cells node).Perm cells := by
  rw [siftDown]
  split
  next live =>
    simp only
    split
    · exact (siftDown_perm ..).trans (List.swap_perm ..)
    · rfl
  · rfl
termination_by limit - node
decreasing_by
  obtain ⟨greater, bound⟩ := childOf_bounds less cells ‹2 * node + 1 < limit›
  omega

def heapRounds (less : α → α → Bool) (len : Nat) : Nat → List α → List α
  | 0, cells => cells
  | i + 1, cells =>
    let input := if i < len then cells.swap 0 i else cells
    let node := if i < len then 0 else i - len
    heapRounds less len i (siftDown less (min i len) input node)

def heapsort (less : α → α → Bool) (cells : List α) : List α :=
  heapRounds less cells.length (cells.length + cells.length / 2) cells

theorem heapsort_perm (less : α → α → Bool) (cells : List α) :
    (heapsort less cells).Perm cells := by
  have rounds (len rounds : Nat) (xs : List α) : (heapRounds less len rounds xs).Perm xs := by
    induction rounds generalizing xs with
    | zero => rfl
    | succ i ih =>
      unfold heapRounds
      refine (ih _).trans ((siftDown_perm ..).trans ?_)
      split
      · exact List.swap_perm ..
      · rfl
  exact rounds ..

theorem heap_round_bounds {i len : Nat} (first : i < len + len / 2) :
    (if i < len then 0 else i - len) ≤ min i len := by
  split <;> omega

/-- `saved` is the removed element in Rust's stack temporary. Each shift
copies the previous cell into the gap. A final write restores the temporary. -/
def shift (less : α → α → Bool) (saved : α) (cells : List α) : Nat → List α
  | 0 => cells.set 0 saved
  | gap + 1 =>
    let previous := cells[gap]?.getD saved
    if less saved previous then shift less saved (cells.set (gap + 1) previous) gap
    else cells.set (gap + 1) saved

theorem shift_perm (less : α → α → Bool) (saved : α) (cells : List α) (gap : Nat)
    (bound : gap < cells.length) : (shift less saved cells gap).Perm (cells.set gap saved) := by
  induction gap generalizing cells with
  | zero => rfl
  | succ gap ih =>
    have prev : gap < cells.length := by omega
    simp only [shift]
    split
    · have eq : ((cells.set (gap + 1) (cells[gap]?.getD saved)).set gap saved) =
          (cells.set (gap + 1) saved).swap (gap + 1) gap := by
        rw [List.getElem?_eq_getElem prev, Option.getD_some]
        apply List.ext_getElem (by simp)
        intro i h₁ h₂
        by_cases hgap : i = gap
        · subst i
          simp [bound]
        by_cases htail : i = gap + 1
        · subst i
          simp [prev]
        · simp [hgap, htail, Ne.symm hgap, Ne.symm htail]
      exact (ih _ (by simpa using prev)).trans (eq ▸ List.swap_perm ..)
    · rfl

def insertTail (less : α → α → Bool) (cells : List α) (tail : Nat) : List α :=
  match cells[tail]? with
  | none => cells
  | some saved => shift less saved cells tail

theorem insertTail_perm (less : α → α → Bool) (cells : List α) (tail : Nat) :
    (insertTail less cells tail).Perm cells := by
  unfold insertTail
  split
  · rfl
  next saved read =>
    have live : tail < cells.length := List.getElem?_eq_some_iff.mp read |>.1
    rw [List.getElem?_eq_getElem live, Option.some.injEq] at read
    subst saved
    have restored : cells.set tail cells[tail] = cells := List.set_getElem_self live
    simpa only [restored] using shift_perm less cells[tail] cells tail live

def insertRange (less : α → α → Bool) (cells : List α) (start : Nat) : Nat → List α
  | 0 => cells
  | remaining + 1 => insertRange less (insertTail less cells start) (start + 1) remaining

theorem insertRange_perm (less : α → α → Bool) (cells : List α) (start count : Nat) :
    (insertRange less cells start count).Perm cells := by
  induction count generalizing cells start with
  | zero => rfl
  | succ remaining ih =>
    exact (ih ..).trans (insertTail_perm ..)

theorem shift_copy_bounds {gap len : Nat} (live : 0 < gap) (bound : gap < len) (bytes : Nat) :
    (gap - 1 + 1) * bytes ≤ gap * bytes ∧ (gap + 1) * bytes ≤ len * bytes := by
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ bound⟩

/-- Both machines in the replay have at least 32-bit words. The checked
queue bound of 723 jobs also makes these intermediates signed-word safe. -/
theorem heap_word_bounds {len node : Nat} (queue : len ≤ 723) (current : node ≤ len) :
    len + len / 2 < 2^31 ∧ 2 * node + 2 < 2^31 := by omega

end ParallelCached.SortFallback
