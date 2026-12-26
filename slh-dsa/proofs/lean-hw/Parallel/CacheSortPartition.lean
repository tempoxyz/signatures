import Mathlib.Data.List.Perm.Basic

/-! Permutation and index bounds for the pinned Rust sort's cyclic Lomuto partition. -/

namespace ParallelCached.SortPartition

structure Scan (α : Type) where
  cells : List α
  saved : α
  gap : Nat
  left : Nat
  right : Nat

def Scan.restore (s : Scan α) : List α := s.cells.set s.gap s.saved

def Scan.bounded (s : Scan α) : Prop :=
  s.left ≤ s.gap ∧ s.gap + 1 = s.right ∧ s.right ≤ s.cells.length

/-- The first copy permits aliasing. The second copy reads the current right
slot, which is above both destinations while the ordinary scan is running. -/
def Scan.advance (s : Scan α) (less : Bool) : Scan α :=
  let leftValue := s.cells[s.left]?.getD s.saved
  let rightValue := s.cells[s.right]?.getD s.saved
  ⟨(s.cells.set s.gap leftValue).set s.left rightValue, s.saved, s.right,
    s.left + less.toNat, s.right + 1⟩

/-- The final Rust iteration reads the saved value instead of the right
slot. The old temporary gap is filled and no deferred drop writes again. -/
def Scan.finish (s : Scan α) : List α :=
  (s.cells.set s.gap (s.cells[s.left]?.getD s.saved)).set s.left s.saved

private theorem restore_exchange (cells : List α) (saved : α) (left gap : Nat)
    (hi : left < cells.length) (hg : gap < cells.length) :
    (cells.set gap (cells[left]?.getD saved)).set left saved =
      (cells.set gap saved).swap gap left := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  by_cases h : left = gap
  · subst gap
    simp
  by_cases hl : i = left
  · subst i
    simp [hg]
  by_cases hg' : i = gap
  · subst i
    simp [hi, h, Ne.symm h]
  · simp [hl, hg', Ne.symm hl, Ne.symm hg']

theorem finish_perm (s : Scan α) (bound : s.bounded) : s.finish.Perm s.restore := by
  have hg : s.gap < s.cells.length := by obtain ⟨_, step, upper⟩ := bound; omega
  rw [Scan.finish, Scan.restore, restore_exchange _ _ _ _ (Nat.lt_of_le_of_lt bound.1 hg) hg]
  exact List.swap_perm ..

theorem advance_bounded (s : Scan α) (bound : s.bounded) (hr : s.right < s.cells.length)
    (less : Bool) : (s.advance less).bounded := by
  obtain ⟨hl, hg, _⟩ := bound
  cases less <;> simp [Scan.bounded, Scan.advance] <;> omega

/-- A `copy_nonoverlapping` in an ordinary iteration reads a whole cell
strictly above both destinations. The cursor advance can be one past the end. -/
theorem advance_ranges (s : Scan α) (bound : s.bounded) (hr : s.right < s.cells.length)
    (bytes : Nat) :
    (s.left + 1) * bytes ≤ s.right * bytes ∧
    (s.gap + 1) * bytes ≤ s.right * bytes ∧
    (s.right + 1) * bytes ≤ s.cells.length * bytes := by
  obtain ⟨hl, hg, _⟩ := bound
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega),
    Nat.mul_le_mul_right _ hr⟩

theorem advance_restore (s : Scan α) (bound : s.bounded) (hr : s.right < s.cells.length)
    (less : Bool) : (s.advance less).restore = (s.restore.swap s.gap s.left).swap s.left s.right := by
  obtain ⟨hl, hg, _⟩ := bound
  have hlr : s.left < s.right := by omega
  have hgr : s.gap < s.right := by omega
  have hl' : s.left < s.cells.length := Nat.lt_trans hlr hr
  have hg' : s.gap < s.cells.length := Nat.lt_trans hgr hr
  unfold Scan.restore
  rw [← restore_exchange _ _ _ _ hl' hg']
  simp only [Scan.advance, List.getElem?_eq_getElem hr, Option.getD_some]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  by_cases hleft : i = s.left
  · subst i
    simp [hr, Nat.ne_of_lt hgr, Nat.ne_of_lt hlr, (Nat.ne_of_lt hlr).symm]
  by_cases hright : i = s.right
  · subst i
    simp [hl']
  · simp [hleft, hright, Ne.symm hleft, Ne.symm hright]

/-- The count may advance according to any comparator result. Distinctness
of the jobs or of their weights plays no role in this proof. -/
theorem advance_perm (s : Scan α) (bound : s.bounded) (hr : s.right < s.cells.length)
    (less : Bool) : (s.advance less).restore.Perm s.restore := by
  rw [advance_restore s bound hr less]
  exact (List.swap_perm ..).trans (List.swap_perm ..)

def Scan.run (s : Scan α) (ordinaryResults : List Bool) (savedResult : Bool) : List α × Nat :=
  match ordinaryResults with
  | [] => (s.finish, s.left + savedResult.toNat)
  | less :: rest => (s.advance less).run rest savedResult

/-- The live Rust loop compares the current right cell and processes the
saved value last. The count here excludes that final comparison. -/
def Scan.comparisons (s : Scan α) (less : α → α → Bool) (pivot : α) : Nat → List Bool
  | 0 => []
  | remaining + 1 =>
    let choice := less (s.cells[s.right]?.getD s.saved) pivot
    choice :: (s.advance choice).comparisons less pivot remaining

theorem comparisons_length (s : Scan α) (less : α → α → Bool) (pivot : α) (n : Nat) :
    (s.comparisons less pivot n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [Scan.comparisons, ih]

/-- The copies are below the following cursor, so the comparator reads each
original tail cell in sequence, independent of earlier partition choices. -/
theorem comparisons_read_unmoved (s : Scan α) (less : α → α → Bool) (pivot : α) (n : Nat)
    (bound : s.bounded) (count : s.right + n = s.cells.length) :
    s.comparisons less pivot n = (s.cells.drop s.right).map (fun x => less x pivot) := by
  induction n generalizing s with
  | zero =>
    have empty : s.cells.drop s.right = [] := List.length_eq_zero_iff.mp (by simp; omega)
    simp [Scan.comparisons,empty]
  | succ n ih =>
    have live : s.right < s.cells.length := by omega
    have gap : s.gap < s.right + 1 := by have := bound.2.1; omega
    have left : s.left < s.right + 1 := Nat.lt_of_le_of_lt bound.1 gap
    simp only [Scan.comparisons, List.getElem?_eq_getElem live, Option.getD_some]
    rw [ih _ (advance_bounded s bound live _) (by simp [Scan.advance]; omega)]
    rw [List.drop_eq_getElem_cons live, List.map_cons]
    simp only [Scan.advance, List.drop_set_of_lt left, List.drop_set_of_lt gap]

theorem run_perm (s : Scan α) (bound : s.bounded) (ordinaryResults : List Bool)
    (count : s.right + ordinaryResults.length = s.cells.length) (savedResult : Bool) :
    (s.run ordinaryResults savedResult).1.Perm s.restore ∧
    (s.run ordinaryResults savedResult).2 ≤ s.cells.length := by
  induction ordinaryResults generalizing s with
  | nil =>
    obtain ⟨left, gap, right⟩ := bound
    refine ⟨finish_perm s ⟨left, gap, right⟩, ?_⟩
    cases savedResult <;> simp [Scan.run] <;> omega
  | cons less rest ih =>
    have hr : s.right < s.cells.length := by simp at count; omega
    have nextCount : (s.advance less).right + rest.length = (s.advance less).cells.length := by
      simp [Scan.advance] at count ⊢
      omega
    obtain ⟨perm, upper⟩ := ih (s.advance less) (advance_bounded s bound hr less) nextCount
    exact ⟨perm.trans (advance_perm s bound hr less), by simpa [Scan.run, Scan.advance] using upper⟩

/-- For a nonempty slice the saved slot starts at zero. The ordinary scans
consume the other elements, with the last comparison on the saved slot. -/
theorem partition_perm (head : α) (tail : List α) (ordinaryResults : List Bool)
    (count : ordinaryResults.length = tail.length) (savedResult : Bool) :
    let result := (Scan.mk (head :: tail) head 0 0 1).run ordinaryResults savedResult
    result.1.Perm (head :: tail) ∧ result.2 ≤ (head :: tail).length := by
  have bound : (Scan.mk (head :: tail) head 0 0 1).bounded := by simp [Scan.bounded]
  have steps : 1 + ordinaryResults.length = (head :: tail).length := by simp [count, Nat.add_comm]
  simpa [Scan.restore] using run_perm _ bound ordinaryResults steps savedResult

/-- The enclosing Rust partition moves the pivot to the front, processes the
tail and uses its returned count as the final pivot index. -/
theorem place_pivot_perm (entries tail : List α) (chosen : Nat) (pivot : α)
    (selected : entries.swap 0 chosen = pivot :: tail) (sortedTail : List α) (count : Nat)
    (partitioned : sortedTail.Perm tail) (fits : count ≤ tail.length) :
    ((pivot :: sortedTail).swap 0 count).Perm entries ∧ count < (pivot :: sortedTail).length := by
  refine ⟨(List.swap_perm ..).trans ((partitioned.cons pivot).trans ?_), ?_⟩
  · rw [← selected]
    exact List.swap_perm ..
  · simpa [partitioned.length_eq] using Nat.lt_succ_of_le fits

end ParallelCached.SortPartition
