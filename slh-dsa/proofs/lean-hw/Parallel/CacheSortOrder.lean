import Parallel.CacheSortMerge
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort

/-! The pinned scratch preparation sorts each half by descending weight. -/

namespace ParallelCached.SortOrder
open SortFallback SortSmall

def heavier (key : α → Nat) (a b : α) : Bool := decide (key b < key a)

def picks4 (key : α → Nat) (x₀ x₁ x₂ x₃ : α) : Picks4 :=
  let c1 := heavier key x₁ x₀
  let c2 := heavier key x₃ x₂
  let a := if c1 then x₁ else x₀
  let b := if c1 then x₀ else x₁
  let c := if c2 then x₃ else x₂
  let d := if c2 then x₂ else x₃
  let c3 := heavier key c a
  let c4 := heavier key d b
  let left := if c3 then a else if c4 then c else b
  let right := if c4 then d else if c3 then b else c
  ⟨c1, c2, c3, c4, heavier key right left⟩

theorem sort4_ordered (key : α → Nat) (x₀ x₁ x₂ x₃ : α) :
    let p := picks4 key x₀ x₁ x₂ x₃
    ((sort4 p.c1 p.c2 p.c3 p.c4 p.c5 x₀ x₁ x₂ x₃).map key).SortedGE := by
  simp only [picks4, sort4, heavier, decide_eq_true_eq]
  split_ifs <;> simp_all [List.sortedGE_iff_pairwise] <;> omega

private theorem shift_insert (key : α → Nat) (saved old : α) (pref suffix : List α) :
    shift (heavier key) saved (pref ++ old :: suffix) pref.length =
      (pref.reverse.orderedInsert (fun a b => key a ≤ key b) saved).reverse ++ suffix := by
  induction pref using List.reverseRecOn generalizing old suffix with
  | nil => simp [shift]
  | append_singleton pre x ih =>
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append]
    have last : (pre ++ x :: old :: suffix)[pre.length]?.getD saved = x := by
      rw [List.getElem?_append_right (by omega), Nat.sub_self]
      rfl
    rw [shift, last, List.orderedInsert_cons]
    by_cases cmp : key saved ≤ key x
    · simp [heavier, cmp, Nat.not_lt.mpr cmp, List.set_append, List.reverse_cons]
    · simp [heavier, cmp, Nat.lt_of_not_ge cmp, List.set_append, List.reverse_cons, ih]

theorem insertTail_ordered (key : α → Nat) (cells : List α) (start : Nat) (live : start < cells.length)
    (ordered : ((cells.take start).map key).SortedGE) :
    (((insertTail (heavier key) cells start).take (start + 1)).map key).SortedGE := by
  rw [insertTail, List.getElem?_eq_getElem live]
  let pref := cells.take start
  let suffix := cells.drop (start + 1)
  have split : pref ++ cells[start] :: suffix = cells := by
    simp [pref, suffix, ← List.drop_eq_getElem_cons live]
  have length : pref.length = start := List.length_take_of_le (Nat.le_of_lt live)
  have shifted := shift_insert key cells[start] cells[start] pref suffix
  -- The inserted pref has the same length as the copied pref plus the saved record.
  let head := (pref.reverse.orderedInsert (fun a b => key a ≤ key b) cells[start]).reverse
  have headLen : head.length = start + 1 := by
    have h := (List.perm_orderedInsert (fun a b => key a ≤ key b) cells[start] pref.reverse).length_eq
    simpa [head, length, Nat.add_comm] using h
  have shiftEq : shift (heavier key) cells[start] cells start = head ++ suffix := by
    simpa only [head, split, length] using shifted
  change ((shift (heavier key) cells[start] cells start |>.take (start + 1)).map key).SortedGE
  rw [shiftEq, ← headLen, List.take_left]
  have orderedBack : pref.reverse.Pairwise (fun a b => key a ≤ key b) := by
    have h := ordered.reverse.pairwise
    simpa only [pref, ← List.map_reverse, List.pairwise_map] using h
  letI : Std.Total (fun (a b : α) => key a ≤ key b) := ⟨fun a b => Nat.le_total ..⟩
  letI : IsTrans α (fun a b => key a ≤ key b) := ⟨fun _ _ _ h₁ h₂ => Nat.le_trans h₁ h₂⟩
  have h := orderedBack.orderedInsert cells[start] pref.reverse
  have sortedBack : ((pref.reverse.orderedInsert (fun a b => key a ≤ key b) cells[start]).map key).SortedLE :=
    List.sortedLE_iff_pairwise.mpr (List.pairwise_map.mpr h)
  simpa only [head, List.map_reverse] using sortedBack.reverse

theorem insertRange_ordered (key : α → Nat) (cells : List α) (start count : Nat)
    (steps : start + count = cells.length) (ordered : ((cells.take start).map key).SortedGE) :
    ((insertRange (heavier key) cells start count).map key).SortedGE := by
  induction count generalizing cells start with
  | zero =>
    have same : cells.take start = cells := List.take_of_length_le (by omega)
    simpa [insertRange, same] using ordered
  | succ count ih =>
    have live : start < cells.length := by omega
    apply ih _ (start + 1)
    · rw [(insertTail_perm (heavier key) cells start).length_eq]
      omega
    · exact insertTail_ordered key cells start live ordered

def seedPicks (key : α → Nat) : List α → Picks4
  | a :: b :: c :: d :: _ => picks4 key a b c d
  | _ => ⟨false,false,false,false,false⟩

private theorem prepare_four (key : α → Nat) (a b c d : α) (rest : List α) :
    ((prepare (heavier key) (seedPicks key (a :: b :: c :: d :: rest)) true (a :: b :: c :: d :: rest)).map key).SortedGE := by
  let p := picks4 key a b c d
  let seed := sort4 p.c1 p.c2 p.c3 p.c4 p.c5 a b c d
  change ((insertRange (heavier key) (seed ++ rest) 4 ((a :: b :: c :: d :: rest).length - 4)).map key).SortedGE
  have len : seed.length = 4 := by simp [seed,sort4]
  apply insertRange_ordered
  · simp [len]
  · have take : (seed ++ rest).take 4 = seed := by rw [← len, List.take_left]
    rw [take]
    exact sort4_ordered key a b c d

/-- The initial scratch copy consists of either one cell or the exact four
cells chosen by the pinned comparison sequence. Later copies use insertion. -/
theorem prepare_ordered (key : α → Nat) (four : Bool) (cells : List α)
    (room : (if four then 4 else 1) ≤ cells.length) :
    ((prepare (heavier key) (seedPicks key cells) four cells).map key).SortedGE := by
  cases four
  · change ((insertRange (heavier key) cells 1 (cells.length - 1)).map key).SortedGE
    apply insertRange_ordered
    · simp at room; omega
    · cases cells <;> simp [List.sortedGE_iff_pairwise]
  · rcases cells with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at room
    exact prepare_four key a b c d rest

/-- Both real scratch preparations use the same key order. The computed merge
choices meet the final cursor test without a postulated consumption receipt. -/
theorem prepared_cursors (key : α → Nat) (cells : List α) (valid : 2 ≤ cells.length) :
    let m := cells.length / 2
    let l := cells.take m
    let r := cells.drop m
    let four := decide (8 ≤ cells.length)
    let xs := prepare (heavier key) (seedPicks key l) four l
    let ys := prepare (heavier key) (seedPicks key r) four r
    ∃ up down : List Bool,
      SortMerge.scan (fun x y => decide (key y ≤ key x)) xs ys m = some up ∧
      SortMerge.scan (fun x y => decide (key x < key y)) xs.reverse ys.reverse m = some down ∧
      let middle := if xs.length < ys.length then [decide (uses true up + uses true down < xs.length)] else []
      uses true up + uses true down + uses true middle = xs.length ∧
      uses false up + uses false down + uses false middle = ys.length ∧
      ∃ out, merge xs ys up down middle = some out ∧ out.Perm cells := by
  dsimp only
  let m := cells.length / 2
  let l := cells.take m
  let r := cells.drop m
  let four := decide (8 ≤ cells.length)
  let xs := prepare (heavier key) (seedPicks key l) four l
  let ys := prepare (heavier key) (seedPicks key r) four r
  have h₁ : l.length = m := List.length_take_of_le (Nat.div_le_self ..)
  have h₂ : r.length = cells.length - m := List.length_drop
  have n₁ : xs.length = m := (prepare_perm ..).length_eq.trans h₁
  have n₂ : ys.length = cells.length - m := (prepare_perm ..).length_eq.trans h₂
  have p := prepare_ordered key four l (by rw [h₁]; by_cases h : 8 ≤ cells.length <;> simp [four,h,m] <;> omega)
  have q := prepare_ordered key four r (by rw [h₂]; by_cases h : 8 ≤ cells.length <;> simp [four,h,m] <;> omega)
  have half : (ys.map key).length = (xs.map key).length ∨ (ys.map key).length = (xs.map key).length + 1 := by
    simp only [List.length_map,n₁,n₂]
    dsimp [m]
    omega
  obtain ⟨up,down,hu,hd,lc,rc⟩ := SortMerge.terminal_cursors (xs.map key) (ys.map key) p q half
  simp only [List.length_map] at hu hd lc rc
  let middle := if xs.length < ys.length then [decide (uses true up + uses true down < xs.length)] else []
  obtain ⟨out,done,perm⟩ := merge_eq_of_returned xs ys up down middle lc rc
  have hl : xs.Perm l := prepare_perm ..
  have hr : ys.Perm r := prepare_perm ..
  have final := perm.trans (by simpa [l,r] using hl.append hr)
  refine ⟨up,down,?_,?_,lc,rc,out,done,final⟩
  · simpa only [List.map_map, Function.comp_def, SortMerge.scan_map, n₁] using hu
  · simpa only [← List.map_reverse, List.map_map, Function.comp_def, SortMerge.scan_map, n₁] using hd

end ParallelCached.SortOrder
