import Parallel.ForestPack

open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.ParallelCachedRead

@[rust_loop_body]
def copy.body
  {N : Std.Usize}
  (iter : core.slice.iter.Iter (Option (Array Std.U8 N)))
  (sig : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.slice.iter.Iter (Option
    (Array Std.U8 N))) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done sig)
  | some slot =>
    let o1 ← ParallelSignJoin.readCell slot
    let a ← core.option.Option.expect o1 (toStr "all FORS jobs joined")
    let s ← lift (Array.to_slice a)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s
    ok (cont (iter1, sig1))

/-- Read the remaining slots in physical FORS order. -/
@[rust_loop]
def copy
  {N : Std.Usize}
  (iter : core.slice.iter.Iter (Option (Array Std.U8 N)))
  (sig : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sig1) => copy.body iter1 sig1)
    (iter, sig)

/-- The joined cached worker appends its physical FORS cells after the
existing prefix, in iterator order. The prefix includes the randomizer. -/
theorem copy_fors {N : Usize} (init : alloc.vec.Vec U8)
    (cells : alloc.vec.Vec (Option (Array U8 N))) (field : Nat → Spec.Bytes)
    (published : ∀ j<cells.length, ∃ row, cells.val[j]! = some row ∧ bytes row.val=field j)
    (fits : init.length+cells.length*N.val≤Usize.max) :
    copy ⟨cells.deref,0⟩ init ⦃ out => bytes out.val=bytes init.val ++ (List.range cells.length).flatMap field ⦄ := by
  exact ParallelForestPack.append_spec init cells field published fits

end slhdsa.ParallelCachedRead
