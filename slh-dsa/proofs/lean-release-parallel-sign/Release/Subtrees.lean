import Release.Indexed
import Spec.Fips205

open Spec.Fips205
namespace SlhParallel.Subtrees
set_option maxHeartbeats 1000000

/-- A contiguous row of independently scheduled roots. -/
def row (sk pk : Bytes) (a : Adrs) (h first count : Nat) : List Bytes :=
  (List.range count).map fun i => xmssNode shake_128s sk (first + i) h pk a

def parents (pk : Bytes) (a : Adrs) (h first : Nat) (xs : List Bytes) : List Bytes :=
  (List.range (xs.length / 2)).map fun i =>
    H shake_128s pk {a.setTypeAndClear TREE with word2 := h + 1, word3 := first + i}
      (xs[2*i]! ++ xs[2*i+1]!)

theorem parents_row (sk pk : Bytes) (a : Adrs) (h first n : Nat) :
    parents pk a h first (row sk pk a h (2 * first) (2 * n)) =
      row sk pk a (h+1) first n := by
  unfold parents row
  rw [List.length_map, List.length_range, Nat.mul_div_cancel_left _ (by decide)]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [getElem!_pos _ (2*i) (by simp; omega), getElem!_pos _ (2*i+1) (by simp; omega),
    List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range,
    xmssNode.eq_2, Nat.mul_add, Nat.add_assoc]

/-- Each reduction round consumes pairs in the order in which the jobs
    were submitted. The absolute index of the first node halves each time. -/
def reduce (pk : Bytes) (a : Adrs) : Nat → Nat → Nat → List Bytes → Bytes
  | 0, _, _, xs => xs[0]!
  | k+1, h, first, xs => reduce pk a k (h+1) (first/2) (parents pk a h (first/2) xs)

theorem reduce_row (sk pk : Bytes) (a : Adrs) (k h first : Nat) :
    reduce pk a k h (first*2^k) (row sk pk a h (first*2^k) (2^k)) =
      xmssNode shake_128s sk first (h+k) pk a := by
  induction k generalizing h with
  | zero => simp [reduce, row]
  | succ k ih =>
    rw [reduce, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide),
      Nat.mul_comm (first * 2^k), Nat.mul_comm (2^k), parents_row, ih,
      show h+1+k = h+(k+1) by omega]

def siblingAt (leaf h : Nat) := sibling (leaf / 2^h)

def low (sk pk : Bytes) (a : Adrs) (leaf : Nat) :=
  (List.range 5).map fun h => xmssNode shake_128s sk (siblingAt leaf h) h pk a

def jobs (sk pk : Bytes) (a : Adrs) (leaf k : Nat) :=
  row sk pk a 5 (siblingAt leaf (5+k) * 2^k) (2^k)

/-- The four groups have 1, 2, 4 and 8 subtrees of height five. -/
def high (sk pk : Bytes) (a : Adrs) (leaf : Nat) :=
  (List.range 4).map fun k => jobs sk pk a leaf k

def assemble (pk : Bytes) (a : Adrs) (leaf : Nat) (lo : List Bytes)
    (hi : List (List Bytes)) : Bytes :=
  lo.flatten ++ (List.range 4).flatMap fun k =>
    reduce pk a k 5 (siblingAt leaf (5+k) * 2^k) hi[k]!

theorem assemble_eq (sk pk : Bytes) (a : Adrs) (leaf : Nat) :
    assemble pk a leaf (low sk pk a leaf) (high sk pk a leaf) =
      xmssAuth shake_128s sk leaf pk a := by
  rw [xmssAuth, show shake_128s.hp = 5+4 by rfl, List.range_add, List.flatMap_append,
    List.flatMap_map, assemble, low, ← List.flatMap_def]
  apply congrArg (List.append _)
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k hk
  have h := List.mem_range.mp hk
  rw [high, getElem!_pos _ k (by simp [h]), List.getElem_map, List.getElem_range, jobs, reduce_row]
  rfl

end SlhParallel.Subtrees
