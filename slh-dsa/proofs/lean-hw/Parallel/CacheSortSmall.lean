import Parallel.CacheSortFallback

/-! Record conservation for the four-record copy sorter and the two-ended merge. -/

namespace ParallelCached.SortSmall

def sort4 (c1 c2 c3 c4 c5 : Bool) (x₀ x₁ x₂ x₃ : α) : List α :=
  let a := if c1 then x₁ else x₀
  let b := if c1 then x₀ else x₁
  let c := if c2 then x₃ else x₂
  let d := if c2 then x₂ else x₃
  let first := if c3 then c else a
  let last := if c4 then b else d
  let left := if c3 then a else if c4 then c else b
  let right := if c4 then d else if c3 then b else c
  [first, if c5 then right else left, if c5 then left else right, last]

theorem sort4_perm (c1 c2 c3 c4 c5 : Bool) (x₀ x₁ x₂ x₃ : α) :
    (sort4 c1 c2 c3 c4 c5 x₀ x₁ x₂ x₃).Perm [x₀,x₁,x₂,x₃] := by
  let value : Nat → α := fun i => if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then x₂ else x₃
  have shapes : (sort4 c1 c2 c3 c4 c5 0 1 2 3).Perm [0,1,2,3] := by
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;>
    simpa [sort4, value] using shapes.map value

/-- Consume the requested source at the current end of each run. For the
backward scan the supplied runs are reversed. `true` selects the left run. -/
def takeEnd (left right : List α) : List Bool → Option (List α × List α × List α)
  | [] => some ([],left,right)
  | true :: rest => do
    let x :: xs := left | none
    let (out,l,r) ← takeEnd xs right rest
    some (x :: out,l,r)
  | false :: rest => do
    let y :: ys := right | none
    let (out,l,r) ← takeEnd left ys rest
    some (y :: out,l,r)

theorem takeEnd_perm {left right out l r : List α} {picks : List Bool}
    (read : takeEnd left right picks = some (out,l,r)) : (out ++ l ++ r).Perm (left ++ right) := by
  induction picks generalizing left right out l r with
  | nil => cases read; simp
  | cons pick rest ih =>
    cases pick
    · cases right with
      | nil => simp [takeEnd] at read
      | cons y ys =>
        simp only [takeEnd, Option.bind_eq_bind] at read
        cases h : takeEnd left ys rest with
        | none => simp [h] at read
        | some triple =>
          obtain ⟨out',l',r'⟩ := triple
          simp [h] at read
          obtain ⟨rfl,rfl,rfl⟩ := read
          exact ((ih h).cons y).trans (List.perm_middle.symm)
    · cases left with
      | nil => simp [takeEnd] at read
      | cons x xs =>
        simp only [takeEnd, Option.bind_eq_bind] at read
        cases h : takeEnd xs right rest with
        | none => simp [h] at read
        | some triple =>
          obtain ⟨out',l',r'⟩ := triple
          simp [h] at read
          obtain ⟨rfl,rfl,rfl⟩ := read
          exact (ih h).cons x

def uses (side : Bool) (picks : List Bool) := (picks.filter (· == side)).length

/-- Before round `i`, each cursor has advanced at most `i` times. Even if the
comparison choices are inconsistent, every read is in the allocated scratch
array and the front and back destinations are distinct. -/
theorem merge_round_bounds {len i leftUp rightUp leftDown rightDown : Nat}
    (round : i < len / 2) (lu : leftUp ≤ i) (ru : rightUp ≤ i)
    (ld : leftDown ≤ i) (rd : rightDown ≤ i) :
    leftUp < len ∧ len / 2 + rightUp < len ∧
      leftDown ≤ len / 2 - 1 ∧ len / 2 - 1 - leftDown < len ∧
      rightDown ≤ len - 1 ∧ len - 1 - rightDown < len ∧ i < len - 1 - i := by omega

/-- After translating the terminal pointer equality to element offsets, the
forward positions are exactly one past the backward positions. The forward
counts here already include the optional odd-length copy. -/
theorem meeting_counts {left right lu ru ld rd : Nat}
    (leftMeet : (lu : Int) = (left : Int) - (ld : Int))
    (rightMeet : (ru : Int) = (right : Int) - (rd : Int)) :
    lu + ld = left ∧ ru + rd = right := by omega

theorem takeEnd_exists (left right : List α) (picks : List Bool)
    (lc : uses true picks ≤ left.length) (rc : uses false picks ≤ right.length) :
    ∃ out l r, takeEnd left right picks = some (out,l,r) ∧
      l.length + uses true picks = left.length ∧ r.length + uses false picks = right.length := by
  induction picks generalizing left right with
  | nil => exact ⟨[],left,right,rfl,by simp [uses],by simp [uses]⟩
  | cons pick rest ih =>
    cases pick
    · cases right with
      | nil => simp [uses] at rc
      | cons y ys =>
        simp [uses] at lc rc
        obtain ⟨out,l,r,e,hl,hr⟩ := ih left ys lc rc
        exact ⟨y :: out,l,r,by simp [takeEnd,e],by simpa [uses] using hl,by simp [uses] at hr ⊢; omega⟩
    · cases left with
      | nil => simp [uses] at lc
      | cons x xs =>
        simp [uses] at lc rc
        obtain ⟨out,l,r,e,hl,hr⟩ := ih xs right lc rc
        exact ⟨x :: out,l,r,by simp [takeEnd,e],by simp [uses] at hl ⊢; omega,by simpa [uses] using hr⟩

/-- The terminal cursor comparisons account for the front, back and optional
middle copy. On a normal return there is no outstanding source record. The
front and back reads may be grouped because their source scratch is immutable. -/
theorem merge_returned_perm (left right : List α) (up down middle : List Bool)
    (lc : uses true up + uses true down + uses true middle = left.length)
    (rc : uses false up + uses false down + uses false middle = right.length) :
    ∃ front l r back l' r' center,
      takeEnd left right up = some (front,l,r) ∧
      takeEnd l.reverse r.reverse down = some (back,l',r') ∧
      takeEnd l'.reverse r'.reverse middle = some (center,[],[]) ∧
      (front ++ center ++ back.reverse).Perm (left ++ right) := by
  obtain ⟨front,l,r,hup,lu,ru⟩ := takeEnd_exists left right up (by omega) (by omega)
  obtain ⟨back,l',r',hdown,ld,rd⟩ := takeEnd_exists l.reverse r.reverse down (by simp; omega) (by simp; omega)
  simp only [List.length_reverse] at ld rd
  obtain ⟨center,l'',r'',hm,lm,rm⟩ := takeEnd_exists l'.reverse r'.reverse middle (by simp; omega) (by simp; omega)
  have nil₁ : l'' = [] := List.length_eq_zero_iff.mp (by simp at lm; omega)
  have nil₂ : r'' = [] := List.length_eq_zero_iff.mp (by simp at rm; omega)
  subst l'' r''
  have p₁ := takeEnd_perm hup
  have p₂ := takeEnd_perm hdown
  have p₃ : center.Perm (l'.reverse ++ r'.reverse) := by simpa using takeEnd_perm hm
  have pres : center.Perm (l' ++ r') := p₃.trans ((List.reverse_perm l').append (List.reverse_perm r'))
  have suffix : (center ++ back.reverse).Perm (l ++ r) := by
    refine (pres.append (List.reverse_perm back)).trans (List.perm_append_comm.trans ?_)
    simpa [List.append_assoc] using p₂.trans ((List.reverse_perm l).append (List.reverse_perm r))
  have whole : (front ++ (center ++ back.reverse)).Perm (left ++ right) :=
    (suffix.append_left front).trans (by simpa [List.append_assoc] using p₁)
  exact ⟨front,l,r,back,l',r',center,hup,hdown,hm,by simpa [List.append_assoc] using whole⟩

structure Picks4 where
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool
  c5 : Bool

def prepare (less : α → α → Bool) (picks : Picks4) (four : Bool) (cells : List α) : List α :=
  let seed := if four then
    match cells with
    | a :: b :: c :: d :: rest => sort4 picks.c1 picks.c2 picks.c3 picks.c4 picks.c5 a b c d ++ rest
    | _ => cells
  else cells
  let start := if four then 4 else 1
  SortFallback.insertRange less seed start (cells.length - start)

theorem prepare_perm (less : α → α → Bool) (picks : Picks4) (four : Bool) (cells : List α) :
    (prepare less picks four cells).Perm cells := by
  unfold prepare
  refine (SortFallback.insertRange_perm ..).trans ?_
  split
  next =>
    split
    · exact (sort4_perm ..).append_right _
    · rfl
  next => rfl

def merge (left right : List α) (up down middle : List Bool) : Option (List α) := do
  let (front,l,r) ← takeEnd left right up
  let (back,l',r') ← takeEnd l.reverse r.reverse down
  let (center,[],[]) ← takeEnd l'.reverse r'.reverse middle | none
  some (front ++ center ++ back.reverse)

theorem merge_eq_of_returned (left right : List α) (up down middle : List Bool)
    (lc : uses true up + uses true down + uses true middle = left.length)
    (rc : uses false up + uses false down + uses false middle = right.length) :
    ∃ out, merge left right up down middle = some out ∧ out.Perm (left ++ right) := by
  obtain ⟨front,l,r,back,l',r',center,hup,hdown,hm,perm⟩ := merge_returned_perm left right up down middle lc rc
  exact ⟨_,by simp [merge,hup,hdown,hm],perm⟩

theorem prepared_merge_perm (less : α → α → Bool) (cells : List α) (p q : Picks4)
    (up down middle : List Bool) (out : List α)
    (lc : uses true up + uses true down + uses true middle = cells.length / 2)
    (rc : uses false up + uses false down + uses false middle = cells.length - cells.length / 2)
    (returned : merge (prepare less p (decide (8 ≤ cells.length)) (cells.take (cells.length / 2)))
      (prepare less q (decide (8 ≤ cells.length)) (cells.drop (cells.length / 2))) up down middle = some out) :
    out.Perm cells := by
  let m := cells.length / 2
  have size : m ≤ cells.length := Nat.div_le_self ..
  have l := prepare_perm less p (decide (8 ≤ cells.length)) (cells.take m)
  have r := prepare_perm less q (decide (8 ≤ cells.length)) (cells.drop m)
  change uses true up + uses true down + uses true middle = m at lc
  change uses false up + uses false down + uses false middle = cells.length - m at rc
  obtain ⟨other, e, perm⟩ := merge_eq_of_returned _ _ up down middle
    (by rw [l.length_eq,List.length_take,Nat.min_eq_left size]; exact lc)
    (by rw [r.length_eq,List.length_drop]; exact rc)
  rw [returned, Option.some.injEq] at e
  subst other
  exact perm.trans (by simpa using l.append r)

end ParallelCached.SortSmall
