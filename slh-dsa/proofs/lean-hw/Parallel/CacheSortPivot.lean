import Parallel.CacheSortFallback

/-! Numeric addresses of the pinned Rust pseudomedian sampling tree. -/

namespace ParallelCached.SortPivot

def median3 (less : Nat → Nat → Bool) (a b c : Nat) : Nat :=
  let x := less a b
  let y := less a c
  if x == y then
    if less b c != x then c else b
  else a

theorem median3_member (less : Nat → Nat → Bool) (a b c : Nat) :
    median3 less a b c = a ∨ median3 less a b c = b ∨ median3 less a b c = c := by
  unfold median3
  dsimp only
  split
  · split <;> simp
  · simp

/-- One sampling region. `median3_rec` visits the regions based at each of
its three arguments, then compares the three returned record addresses. -/
def sample (less : Nat → Nat → Bool) (base size : Nat) : Nat :=
  if recurse : 8 ≤ size then
    let step := size / 8
    median3 less (sample less base step) (sample less (base + step*4) step)
      (sample less (base + step*7) step)
  else base
termination_by size
decreasing_by all_goals omega

theorem sample_window (less : Nat → Nat → Bool) (base size : Nat) (live : 0 < size) :
    base ≤ sample less base size ∧ sample less base size < base + size := by
  rw [sample]
  split
  next recurses =>
    have pos : 0 < size/8 := by omega
    have qa := sample_window less base (size/8) pos
    have qb := sample_window less (base+(size/8)*4) (size/8) pos
    have qc := sample_window less (base+(size/8)*7) (size/8) pos
    rcases median3_member less (sample less base (size/8)) (sample less (base+(size/8)*4) (size/8))
      (sample less (base+(size/8)*7) (size/8)) with select | select | select <;>
      rw [select] <;> omega
  next => omega
termination_by size
decreasing_by all_goals omega

def chooseIndex (less : Nat → Nat → Bool) (size : Nat) : Nat :=
  let step := size / 8
  if size < 64 then median3 less 0 (step*4) (step*7)
  else median3 less (sample less 0 step) (sample less (step*4) step) (sample less (step*7) step)

theorem chooseIndex_bound (less : Nat → Nat → Bool) (size : Nat) (live : 8 ≤ size) :
    chooseIndex less size < size := by
  unfold chooseIndex
  dsimp only
  split
  · rcases median3_member less 0 (size/8*4) (size/8*7) with select | select | select <;>
      rw [select] <;> omega
  · have pos : 0 < size/8 := by omega
    have qa := sample_window less 0 (size/8) pos
    have qb := sample_window less (size/8*4) (size/8) pos
    have qc := sample_window less (size/8*7) (size/8) pos
    rcases median3_member less (sample less 0 (size/8)) (sample less (size/8*4) (size/8))
      (sample less (size/8*7) (size/8)) with select | select | select <;>
      rw [select] <;> omega

def choose (less : α → α → Bool) (cells : List α) : Nat :=
  chooseIndex (SortFallback.compareAt less cells) cells.length

theorem choose_bound (less : α → α → Bool) (cells : List α) (live : 8 ≤ cells.length) :
    choose less cells < cells.length := chooseIndex_bound _ _ live

theorem choose_record_bounds (less : α → α → Bool) (cells : List α) (live : 8 ≤ cells.length)
    (bounded : cells.length ≤ 723) (bytes : Nat) (record : bytes = 24 ∨ bytes = 32) :
    (choose less cells + 1) * bytes ≤ cells.length * bytes ∧ cells.length * bytes < 2^31 := by
  refine ⟨Nat.mul_le_mul_right _ (choose_bound less cells live),?_⟩
  rcases record with rfl | rfl <;> omega

end ParallelCached.SortPivot
