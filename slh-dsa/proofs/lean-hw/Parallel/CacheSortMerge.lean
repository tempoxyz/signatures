import Parallel.CacheSortSmall
import Mathlib.Data.List.Sort

/-! The two directional comparisons agree on the split of a stable merge. -/

namespace ParallelCached.SortMerge
open SortSmall (uses)

/-- Each scan reads both current heads before advancing the chosen side.
Backward scans use reversed runs and the opposite comparison. -/
def scan (chooseLeft : α → α → Bool) (left right : List α) : Nat → Option (List Bool)
  | 0 => some []
  | n + 1 =>
    match left, right with
    | x :: xs, y :: ys =>
      if chooseLeft x y then (scan chooseLeft xs right n).map (true :: ·)
      else (scan chooseLeft left ys n).map (false :: ·)
    | _, _ => none

theorem scan_map (f g : α → β) (cmp : β → β → Bool) (left right : List α) (n : Nat) :
    scan cmp (left.map f) (right.map g) n = scan (fun x y => cmp (f x) (g y)) left right n := by
  induction n generalizing left right with
  | zero => rfl
  | succ n ih =>
    cases left <;> cases right <;> try rfl
    case cons.cons a l b r =>
      have first := ih l (b :: r)
      have last := ih (a :: l) r
      simp only [List.map_cons] at first last
      simp only [List.map_cons, scan, first, last]

theorem scan_length {cmp : α → α → Bool} {left right : List α} {n : Nat} {picks : List Bool}
    (done : scan cmp left right n = some picks) : picks.length = n := by
  induction n generalizing left right picks with
  | zero => cases done; rfl
  | succ n ih =>
    cases left <;> cases right <;> try simp [scan] at done
    case cons.cons x xs y ys =>
      by_cases h : cmp x y
      · cases e : scan cmp xs (y :: ys) n <;> simp [scan,h,e] at done
        subst picks
        simp [ih e]
      · cases e : scan cmp (x :: xs) ys n <;> simp [scan,h,e] at done
        subst picks
        simp [ih e]

private theorem scan_eq {f : α → β} (cmp : α → α → Bool) (order : β → β → Bool)
    (side : β → Bool) (left right : List α) (n : Nat)
    (hl : n ≤ left.length) (hr : n ≤ right.length)
    (leftTag : ∀ x ∈ left, side (f x) = true) (rightTag : ∀ y ∈ right, side (f y) = false)
    (compare : ∀ x ∈ left, ∀ y ∈ right, cmp x y = order (f x) (f y)) :
    scan cmp left right n = some (((left.map f).merge (right.map f) order |>.take n).map side) := by
  induction n generalizing left right with
  | zero => rfl
  | succ n ih =>
    cases left with
    | nil => simp at hl
    | cons x xs =>
      cases right with
      | nil => simp at hr
      | cons y ys =>
        have hcmp := compare x (by simp) y (by simp)
        have hls := leftTag x (by simp)
        have hrs := rightTag y (by simp)
        simp only [scan, List.map_cons, List.cons_merge_cons, ← hcmp]
        split
        · rw [ih xs (y :: ys) (by simpa using hl) (by omega)
            (fun a ha => leftTag a (List.mem_cons_of_mem _ ha)) rightTag
            (fun a ha => compare a (List.mem_cons_of_mem _ ha))]
          simp [hls]
        · rw [ih (x :: xs) ys (by omega) (by simpa using hr) leftTag
            (fun b hb => rightTag b (List.mem_cons_of_mem _ hb))
            (fun a ha b hb => compare a ha b (List.mem_cons_of_mem _ hb))]
          simp [hrs]

private def tag (record : Bool × Nat) : Nat := 2 * record.2 + record.1.toNat

private def isLeft (code : Nat) : Bool := decide (code % 2 = 1)

private theorem isLeft_tag (b : Bool) (w : Nat) : isLeft (tag (b,w)) = b := by
  cases b <;> simp [isLeft, tag]

private theorem descending_tags (b : Bool) (keys : List Nat) (sorted : keys.SortedGE) :
    (keys.map (fun k => tag (b,k))).SortedGE := by
  rw [List.sortedGE_iff_pairwise] at sorted ⊢
  rw [List.pairwise_map]
  exact sorted.imp (fun e => by dsimp [tag]; omega)

private theorem reverse_merge (l r : List Nat) (ls : l.SortedGE) (rs : r.SortedGE) :
    l.reverse.merge r.reverse (fun x y => decide (x ≤ y)) =
      (l.merge r (fun x y => decide (y ≤ x))).reverse := by
  let forward := l.merge r (fun x y => decide (y ≤ x))
  let backward := l.reverse.merge r.reverse (fun x y => decide (x ≤ y))
  have fs : forward.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact ls.pairwise.merge rs.pairwise
  have bs : backward.SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    exact ls.reverse.pairwise.merge rs.reverse.pairwise
  have same : backward.Perm forward :=
    (List.merge_perm_append _).trans (((List.reverse_perm l).append (List.reverse_perm r)).trans
      (List.merge_perm_append _).symm)
  exact same.eq_reverse_of_sortedLE_of_sortedGE bs fs

private theorem uses_append (b : Bool) (xs ys : List Bool) :
    uses b (xs ++ ys) = uses b xs + uses b ys := by simp [uses]

private theorem uses_reverse (b : Bool) (xs : List Bool) : uses b xs.reverse = uses b xs := by
  simp [uses, List.filter_reverse]

private theorem all_sides (b c : Bool) (xs : List Nat) : uses b (xs.map (fun _ => c)) =
    if c = b then xs.length else 0 := by
  cases b <;> cases c <;> simp [uses]

/-- The forward loop picks left on a tie, as Rust's `!is_less(right,left)`
does. The backward loop picks right on that same tie. The optional middle
copy follows Rust's observed `left < left_end` comparison. -/
theorem terminal_cursors (left right : List Nat) (ls : left.SortedGE) (rs : right.SortedGE)
    (half : right.length = left.length ∨ right.length = left.length + 1) :
    let l := left.map (true, ·)
    let r := right.map (false, ·)
    let n := left.length
    ∃ up down : List Bool,
      scan (fun x y => decide (y.2 ≤ x.2)) l r n = some up ∧
      scan (fun x y => decide (x.2 < y.2)) l.reverse r.reverse n = some down ∧
      let middle := if left.length < right.length
        then [decide (uses true up + uses true down < left.length)] else []
      uses true up + uses true down + uses true middle = left.length ∧
      uses false up + uses false down + uses false middle = right.length := by
  dsimp only
  let l := left.map (fun k => tag (true,k))
  let r := right.map (fun k => tag (false,k))
  let common := (l.merge r (fun x y => decide (y ≤ x))).map isLeft
  have rightEnough : left.length ≤ right.length := by omega
  have front := scan_eq (f := tag) (fun x y => decide (y.2 ≤ x.2))
    (fun x y => decide (y ≤ x)) isLeft (left.map (true, ·)) (right.map (false, ·)) left.length
    (by simp) (by simpa using rightEnough)
    (by simp [isLeft_tag]) (by simp [isLeft_tag]) (by
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      change decide (y ≤ x) = decide (2*y ≤ 2*x+1)
      rw [decide_eq_decide]
      omega)
  have back := scan_eq (f := tag) (fun x y => decide (x.2 < y.2))
    (fun x y => decide (x ≤ y)) isLeft (left.map (true, ·)).reverse (right.map (false, ·)).reverse left.length
    (by simp) (by simpa using rightEnough)
    (by simp [isLeft_tag]) (by simp [isLeft_tag]) (by
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
      change decide (x < y) = decide (2*x+1 ≤ 2*y)
      rw [decide_eq_decide]
      omega)
  simp only [List.map_map, Function.comp_def, List.map_take] at front
  simp only [List.map_reverse, List.map_map, Function.comp_def, List.map_take] at back
  change _ = some (common.take left.length) at front
  change _ = some (((l.reverse.merge r.reverse (fun x y => decide (x ≤ y))).map isLeft).take left.length) at back
  rw [reverse_merge l r (descending_tags true left ls) (descending_tags false right rs), ← List.map_reverse] at back
  refine ⟨common.take left.length,common.reverse.take left.length,front,?_,?_⟩
  · simpa only [List.map_reverse] using back
  have tally (b : Bool) : uses b common = if b then left.length else right.length := by
    have perm : common.Perm ((l ++ r).map isLeft) := (List.merge_perm_append _).map isLeft
    have same := (perm.filter (· == b)).length_eq
    change uses b common = uses b ((l ++ r).map isLeft) at same
    have leftSides : l.map isLeft = left.map (fun _ => true) := by simp [l, List.map_map, Function.comp_def, isLeft_tag]
    have rightSides : r.map isLeft = right.map (fun _ => false) := by simp [r, List.map_map, Function.comp_def, isLeft_tag]
    rw [same, List.map_append, uses_append, leftSides, rightSides, all_sides, all_sides]
    cases b <;> simp
  have len : common.length = left.length + right.length := by simp [common,l,r]
  have extra : right.length - left.length ≤ 1 := by omega
  let center := (common.drop left.length).take (right.length - left.length)
  have count : center.length = right.length - left.length := by simp [center,len]
  have pieces : common.take left.length ++ center ++ (common.reverse.take left.length).reverse = common := by
    rw [List.reverse_take, List.length_reverse, List.reverse_reverse, len, Nat.add_sub_cancel_left]
    dsimp only [center]
    rw [← List.take_add]
    rw [Nat.add_sub_of_le rightEnough, List.take_append_drop]
  have total (b : Bool) := congrArg (uses b) pieces
  simp only [uses_append, uses_reverse, tally] at total
  by_cases odd : left.length < right.length
  · have one : center.length = 1 := by omega
    obtain ⟨choice, hchoice⟩ := List.length_eq_one_iff.mp one
    have ht := total true
    have hf := total false
    rw [hchoice] at ht hf
    have middlePick : decide (uses true (common.take left.length) + uses true (common.reverse.take left.length) < left.length) = choice := by
      cases choice
      · apply decide_eq_false
        simp [uses] at ht ⊢
        omega
      · apply decide_eq_true
        simp [uses] at ht ⊢
        omega
    rw [if_pos odd, middlePick]
    simpa [Nat.add_right_comm] using And.intro ht hf
  · have empty : center = [] := List.length_eq_zero_iff.mp (by omega)
    have ht := total true
    have hf := total false
    rw [empty] at ht hf
    simpa [odd, uses] using And.intro ht hf

end ParallelCached.SortMerge
