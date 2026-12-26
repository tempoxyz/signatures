import Parallel.CacheSortPartition
import Parallel.CacheSortOrder
import Parallel.CacheSortPivot

/-! Normal-return relation for the sort paths selected for the cached jobs. -/

namespace ParallelCached.SortDriver

inductive Partition : List α → List α → α → List α → Prop where
  | singleton (pivot : α) : Partition [pivot] [] pivot []
  | cyclic (input left right tail : List α) (pivot head : α) (index : Nat)
      (chosen : input.swap 0 index = pivot :: head :: tail)
      (scans : List Bool) (scanLength : scans.length = tail.length) (last : Bool)
      (layout : let result := (SortPartition.Scan.mk (head :: tail) head 0 0 1).run scans last
        (pivot :: result.1).swap 0 result.2 = left ++ pivot :: right) :
      Partition input left pivot right

theorem Partition.perm {input left right : List α} {pivot : α} (done : Partition input left pivot right) :
    (left ++ pivot :: right).Perm input := by
  cases done with
  | singleton => rfl
  | cyclic input left right tail pivot head index chosen scans scanLength last layout =>
    have execution := SortPartition.partition_perm head tail scans scanLength last
    obtain ⟨preserved, _⟩ := SortPartition.place_pivot_perm _ _ _ _ chosen _ _ execution.1 execution.2
    rw [layout] at preserved
    exact preserved

/-- The source starts by moving the selected pivot to slot zero. The tail's
cyclic scan then determines the final pivot slot and both slice boundaries. -/
def partitionAt (less : α → α → Bool) (input : List α) (index : Nat) : Option (List α × α × List α) :=
  match input.swap 0 index with
  | [] => none
  | [pivot] => some ([],pivot,[])
  | pivot :: head :: tail =>
    let scan := SortPartition.Scan.mk (head :: tail) head 0 0 1
    let scans := scan.comparisons less pivot tail.length
    let result := scan.run scans (less head pivot)
    let output := (pivot :: result.1).swap 0 result.2
    some (output.take result.2,pivot,output.drop (result.2 + 1))

theorem partitionAt_returns (less : α → α → Bool) (input : List α) (index : Nat)
    (live : index < input.length) :
    ∃ left pivot right, partitionAt less input index = some (left,pivot,right) ∧ Partition input left pivot right := by
  have moved := List.swap_perm input 0 index
  cases shape : input.swap 0 index with
  | nil =>
    have len := moved.length_eq
    rw [shape,List.length_nil] at len
    omega
  | cons pivot rest =>
    cases rest with
    | nil =>
      have eq : input = [pivot] := List.perm_singleton.mp (shape ▸ moved.symm)
      exact ⟨[],pivot,[],by simp [partitionAt,shape],eq ▸ Partition.singleton pivot⟩
    | cons head tail =>
      let scan := SortPartition.Scan.mk (head :: tail) head 0 0 1
      let scans := scan.comparisons less pivot tail.length
      let result := scan.run scans (less head pivot)
      let output := (pivot :: result.1).swap 0 result.2
      have len : scans.length = tail.length := SortPartition.comparisons_length ..
      have run := SortPartition.partition_perm head tail scans len (less head pivot)
      have target : result.2 < output.length := by
        have check := (SortPartition.place_pivot_perm _ _ _ _ shape _ _ run.1 run.2).2
        simpa only [output,List.length_swap] using check
      have hp : output[result.2] = pivot := by
        exact List.getElem_swap_right_of_lt (xs := pivot :: result.1) (i := 0) (j := result.2) (by simp) target
      have layout : output = output.take result.2 ++ pivot :: output.drop (result.2+1) := by
        have e := List.take_append_drop result.2 output
        rw [List.drop_eq_getElem_cons target,hp] at e
        exact e.symm
      exact ⟨_,pivot,_,by simp [partitionAt,shape,output,result,scans,scan],
        .cyclic input _ _ tail pivot head index shape scans len (less head pivot) layout⟩

inductive QuickSort (less : α → α → Bool) : Nat → List α → List α → Prop where
  | trivial (n : Nat) (input : List α) (size : input.length < 2) : QuickSort less n input input
  | small (n : Nat) (input out : List α) (p q : SortSmall.Picks4) (up down middle : List Bool)
      (size : 2 ≤ input.length ∧ input.length ≤ 32)
      (rounds : up.length = input.length / 2 ∧ down.length = input.length / 2 ∧ middle.length = input.length % 2)
      (leftMeet : ((SortSmall.uses true up + SortSmall.uses true middle : Nat) : Int) =
        ((input.length / 2 : Nat) : Int) - SortSmall.uses true down)
      (rightMeet : ((SortSmall.uses false up + SortSmall.uses false middle : Nat) : Int) =
        ((input.length - input.length / 2 : Nat) : Int) - SortSmall.uses false down)
      (returned : SortSmall.merge
        (SortSmall.prepare less p (decide (8 ≤ input.length)) (input.take (input.length / 2)))
        (SortSmall.prepare less q (decide (8 ≤ input.length)) (input.drop (input.length / 2)))
        up down middle = some out) : QuickSort less n input out
  | heap (input : List α) (size : 32 < input.length) : QuickSort less 0 input (SortFallback.heapsort less input)
  | split (n : Nat) (input left right lout rout : List α) (pivot : α)
      (size : 32 < input.length)
      (partitioned : Partition input left pivot right)
      (l : QuickSort less n left lout) (r : QuickSort less n right rout) :
      QuickSort less (n + 1) input (lout ++ pivot :: rout)
  | skipEqual (n : Nat) (input finished right rout : List α) (pivot : α)
      (size : 32 < input.length)
      (partitioned : Partition input finished pivot right) (r : QuickSort less n right rout) :
      QuickSort less (n + 1) input (finished ++ pivot :: rout)

theorem QuickSort.perm {less : α → α → Bool} {fuel : Nat} {input out : List α}
    (done : QuickSort less fuel input out) : out.Perm input := by
  induction done with
  | trivial => rfl
  | small _ input out p q up down middle _ _ leftMeet rightMeet returned =>
    have ⟨lc,rc⟩ := SortSmall.meeting_counts leftMeet rightMeet
    exact SortSmall.prepared_merge_perm less input p q up down middle out (by omega) (by omega) returned
  | heap input _ => exact SortFallback.heapsort_perm less input
  | split _ _ _ _ _ _ pivot _ partitioned _ _ l r =>
    exact (l.append (r.cons pivot)).trans partitioned.perm
  | skipEqual _ _ finished _ _ pivot _ partitioned _ r =>
    exact ((r.cons pivot).append_left finished).trans partitioned.perm

def smallAt (key : α → Nat) (input : List α) : Option (List α) := do
  let m := input.length / 2
  let l := input.take m
  let r := input.drop m
  let four := decide (8 ≤ input.length)
  let xs := SortSmall.prepare (SortOrder.heavier key) (SortOrder.seedPicks key l) four l
  let ys := SortSmall.prepare (SortOrder.heavier key) (SortOrder.seedPicks key r) four r
  let up ← SortMerge.scan (fun x y => decide (key y ≤ key x)) xs ys m
  let down ← SortMerge.scan (fun x y => decide (key x < key y)) xs.reverse ys.reverse m
  let middle := if xs.length < ys.length then [decide (SortSmall.uses true up + SortSmall.uses true down < xs.length)] else []
  SortSmall.merge xs ys up down middle

theorem small_returns (key : α → Nat) (fuel : Nat) (input : List α)
    (size : 2 ≤ input.length ∧ input.length ≤ 32) :
    ∃ out, smallAt key input = some out ∧ QuickSort (SortOrder.heavier key) fuel input out := by
  let m := input.length / 2
  let l := input.take m
  let r := input.drop m
  let p := SortOrder.seedPicks key l
  let q := SortOrder.seedPicks key r
  let four := decide (8 ≤ input.length)
  let xs := SortSmall.prepare (SortOrder.heavier key) p four l
  let ys := SortSmall.prepare (SortOrder.heavier key) q four r
  have nl : xs.length = m := (SortSmall.prepare_perm ..).length_eq.trans (List.length_take_of_le (Nat.div_le_self ..))
  have nr : ys.length = input.length - m := (SortSmall.prepare_perm ..).length_eq.trans List.length_drop
  obtain ⟨up,down,front,back,lc,rc,out,returned,_⟩ := SortOrder.prepared_cursors key input size.1
  let middle := if xs.length < ys.length then [decide (SortSmall.uses true up + SortSmall.uses true down < xs.length)] else []
  have midLen : middle.length = input.length % 2 := by
    simp only [middle,nl,nr]
    dsimp [m]
    split <;> simp <;> omega
  have done : smallAt key input = some out := by
    unfold smallAt
    dsimp only
    rw [front,back]
    exact returned
  change SortSmall.uses true up + SortSmall.uses true down + SortSmall.uses true middle = xs.length at lc
  change SortSmall.uses false up + SortSmall.uses false down + SortSmall.uses false middle = ys.length at rc
  rw [nl] at lc
  rw [nr] at rc
  refine ⟨out, done, .small fuel input out p q up down middle size ⟨SortMerge.scan_length front, SortMerge.scan_length back,midLen⟩
    (by change _ = (m : Int) - _; omega) (by change _ = ((input.length - m : Nat) : Int) - _; omega) returned⟩

def skipPivot (less : α → α → Bool) (ancestor : Option α) (pivot : α) : Bool :=
  ancestor.any (fun old => !less old pivot)

/-- The loop in Rust's right-hand continuation has the same decreased budget
as the call on the left. An equal-key partition resets the ancestor. -/
def quickAt (key : α → Nat) (fuel : Nat) (input : List α) (ancestor : Option α) : Option (List α) :=
  if input.length < 2 then some input
  else if input.length ≤ 32 then smallAt key input
  else
    match fuel with
    | 0 => some (SortFallback.heapsort (SortOrder.heavier key) input)
    | n+1 => do
      let less := SortOrder.heavier key
      let index := SortPivot.choose less input
      let selected ← input[index]?
      if skipPivot less ancestor selected then do
        let (finished,pivot,right) ← partitionAt (fun a b => !less b a) input index
        let out ← quickAt key n right none
        some (finished ++ pivot :: out)
      else do
        let (left,pivot,right) ← partitionAt less input index
        let lout ← quickAt key n left ancestor
        let rout ← quickAt key n right (some pivot)
        some (lout ++ pivot :: rout)
termination_by fuel

theorem quickAt_returns (key : α → Nat) (fuel : Nat) (input : List α) (ancestor : Option α) :
    ∃ out, quickAt key fuel input ancestor = some out ∧ QuickSort (SortOrder.heavier key) fuel input out := by
  by_cases short : input.length < 2
  · exact ⟨_, by rw [quickAt.eq_def,ite_eq_left short], .trivial fuel input short⟩
  by_cases small : input.length ≤ 32
  · obtain ⟨out,e,trace⟩ := small_returns key fuel input ⟨by omega,small⟩
    exact ⟨out, by rw [quickAt.eq_def,ite_eq_right short,ite_eq_left small,e],trace⟩
  have large : 32 < input.length := by omega
  cases fuel with
  | zero => exact ⟨_,by rw [quickAt.eq_def,ite_eq_right short,ite_eq_right small],.heap input large⟩
  | succ n =>
    let less := SortOrder.heavier key
    let index := SortPivot.choose less input
    have live : index < input.length := SortPivot.choose_bound less input (by omega)
    rw [quickAt.eq_def,ite_eq_right short,ite_eq_right small]
    dsimp only
    rw [List.getElem?_eq_getElem live]
    by_cases skip : skipPivot less ancestor input[index] = true
    · obtain ⟨finished,pivot,right,e,partition⟩ := partitionAt_returns (fun a b => !less b a) input index live
      obtain ⟨out,o,trace⟩ := quickAt_returns key n right none
      exact ⟨_,by simp [less,index,skip,e,o],.skipEqual n input finished right out pivot large partition trace⟩
    · obtain ⟨left,pivot,right,e,partition⟩ := partitionAt_returns less input index live
      obtain ⟨lout,lo,ll⟩ := quickAt_returns key n left ancestor
      obtain ⟨rout,ro,rr⟩ := quickAt_returns key n right (some pivot)
      exact ⟨_,by simp [less,index,skip,e,lo,ro],.split n input left right lout rout pivot large partition ll rr⟩
termination_by fuel

/-- The top-level Rust sort can finish early, run insertion sort, or use
ipnsort with the pinned recursive budget. The reversal covers the full run. -/
inductive Execution (less : α → α → Bool) : List α → List α → Prop where
  | unchanged (input : List α) : Execution less input input
  | reverse (input : List α) : Execution less input input.reverse
  | insertion (input : List α) (small : input.length ≤ 20) :
      Execution less input (SortFallback.insertRange less input 1 (input.length - 1))
  | quick (input out : List α) (done : QuickSort less (2 * Nat.log2 (input.length ||| 1)) input out) :
      Execution less input out

theorem Execution.perm {less : α → α → Bool} {input out : List α}
    (done : Execution less input out) : out.Perm input := by
  cases done with
  | unchanged => rfl
  | reverse => exact List.reverse_perm input
  | insertion _ => exact SortFallback.insertRange_perm less input 1 (input.length - 1)
  | quick _ done => exact done.perm

def wholeRun (less : α → α → Bool) (reversed : Bool) (previous : α) : List α → Bool
  | [] => true
  | current :: rest => (less current previous == reversed) && wholeRun less reversed current rest

/-- The short insertion route sees the original list. For a longer list,
ipnsort first checks whether the entire existing run can be kept or reversed. -/
def sortAt (key : α → Nat) (input : List α) : Option (List α) :=
  if input.length < 2 then some input
  else if input.length ≤ 20 then some (SortFallback.insertRange (SortOrder.heavier key) input 1 (input.length - 1))
  else
    match input with
    | first :: second :: rest =>
      let less := SortOrder.heavier key
      let reversed := less second first
      if wholeRun less reversed second rest then some (if reversed then input.reverse else input)
      else quickAt key (2 * Nat.log2 (input.length ||| 1)) input none
    | _ => some input

theorem sortAt_returns (key : α → Nat) (input : List α) :
    ∃ out, sortAt key input = some out ∧ Execution (SortOrder.heavier key) input out := by
  by_cases short : input.length < 2
  · exact ⟨_,by simp [sortAt,short],.unchanged input⟩
  by_cases small : input.length ≤ 20
  · exact ⟨_,by simp [sortAt,short,small],.insertion input small⟩
  obtain _ | ⟨first, _ | ⟨second,rest⟩⟩ := input
  · simp at short
  · simp at short
  by_cases run : wholeRun (SortOrder.heavier key) (SortOrder.heavier key second first) second rest = true
  · by_cases rev : SortOrder.heavier key second first = true
    · exact ⟨_,by simp only [sortAt,ite_eq_right short,ite_eq_right small,ite_eq_left run,ite_eq_left rev],.reverse _⟩
    · exact ⟨_,by simp only [sortAt,ite_eq_right short,ite_eq_right small,ite_eq_left run,ite_eq_right rev],.unchanged _⟩
  · obtain ⟨out,e,done⟩ := quickAt_returns key (2 * Nat.log2 ((first :: second :: rest).length ||| 1)) _ none
    exact ⟨out,by simp only [sortAt,ite_eq_right short,ite_eq_right small,ite_eq_right run,e],.quick _ _ done⟩

/-- The unsigned nonzero length has a leading-zero count bounded by the
word width minus one. LLVM doubles that count and XORs with 62 or 126. -/
theorem release_budget_32 (leading log : Nat) (width : leading + log = 31) :
    ((leading <<< 1) ^^^ 62) = 2 * log := by
  have encode : ∀ n : Fin 32, ((n.val <<< 1) ^^^ 62) = 2 * (31 - n.val) := by decide
  rw [encode ⟨leading, by omega⟩]
  change 2 * (31 - leading) = 2 * log
  omega

theorem release_budget_64 (leading log : Nat) (width : leading + log = 63) :
    ((leading <<< 1) ^^^ 126) = 2 * log := by
  have encode : ∀ n : Fin 64, ((n.val <<< 1) ^^^ 126) = 2 * (63 - n.val) := by decide
  rw [encode ⟨leading, by omega⟩]
  change 2 * (63 - leading) = 2 * log
  omega

end ParallelCached.SortDriver
