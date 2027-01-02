import Release.FunsExternal

open Aeneas Aeneas.Std ReleaseAdapters
namespace SlhSignRelease.Path

theorem flatten_rows {α : Type} (a : Array (Array α 35#usize) 8#usize) :
    (flatten a).val.length = 280 := by
  have len (xs : List (Array α 35#usize)) : (xs.flatMap Array.val).length = xs.length * 35 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [flatten, Slice.from_val, len, a.property]
  rfl

theorem restore_row {α : Type} (a : Array (Array α 35#usize) 8#usize)
    (s : Slice α) (h : s.val.length = 280) (i : Nat) (hi : i < 8) :
    ((restore a s).val[i]'(by simp [hi])).val = (s.val.drop (35*i)).take 35 := by
  simp only [restore, dite_eq_left h, Array.from_val, List.getElem_ofFn]

theorem flatten_restore {α : Type} (a : Array (Array α 35#usize) 8#usize)
    (s : Slice α) (h : s.val.length = 280) : flatten (restore a s) = s := by
  have split (n : Nat) :
      ((List.range n).flatMap fun i => (s.val.drop (35*i)).take 35) = s.val.take (35*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
        Nat.mul_succ, List.take_add]
  apply Slice.ext
  rw [flatten, Slice.from_val]
  have e : (restore a s).val = (List.range 8).map fun i =>
      (restore a s).val[i]?.getD (a.val[0]'(by simp)) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem h₁, Option.getD_some]
  rw [e, List.flatMap_map]
  refine Eq.trans (List.flatMap_congr ?_) ((split 8).trans (List.take_of_length_le (by omega)))
  intro i hi
  have hi' : i < 8 := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem (show i < (restore a s).val.length by
    simp [hi']), Option.getD_some, restore_row a s h i hi']

end SlhSignRelease.Path
