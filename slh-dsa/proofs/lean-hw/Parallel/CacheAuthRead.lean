import Parallel.SignJoinRows

open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.ParallelCachedAuthRead
@[rust_loop_body]
def copy.body
  {N : Std.Usize} (i : Std.U32)
  (xmss_slots : alloc.vec.Vec (Option (Array Std.U8 N)))
  (j : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (sig : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done sig)
  | some height =>
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← j * i1
    let i3 ← lift (UScalar.cast .Usize height)
    let slot ← i2 + i3
    let ol ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (Option (Array Std.U8 N))) xmss_slots slot
    let o1 ← ParallelSignJoin.readCell ol
    let a ← core.option.Option.expect o1 (toStr "all XMSS jobs joined")
    let s ← lift (Array.to_slice a)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s
    ok (cont (iter1, sig1))

/-- Read the authentication nodes for one uncached layer. -/
@[rust_loop]
def copy
  {N : Std.Usize} (iter : core.ops.range.Range Std.U32) (i : Std.U32)
  (xmss_slots : alloc.vec.Vec (Option (Array Std.U8 N)))
  (sig : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sig1) => copy.body i
      xmss_slots j iter1 sig1)
    (iter, sig)

/-- Read exactly the published rows for this layer in increasing height order. -/
theorem copy_auth {N : Usize} (hp : U32) (j : Usize) (cells : alloc.vec.Vec (Option (Array U8 N)))
    (init : alloc.vec.Vec U8) (field : Nat → Spec.Bytes)
    (inside : (j.val+1)*hp.val ≤ cells.length)
    (ready : ∀ h<hp.val, ∃ row, cells.val[j.val*hp.val+h]! = some row ∧ bytes row.val=field h)
    (fits : init.length+hp.val*N.val≤Usize.max) :
    copy ⟨0#u32,hp⟩ hp cells init j ⦃ out => bytes out.val=bytes init.val ++ (List.range hp.val).flatMap field ⦄ := by
  unfold copy
  apply loop.spec_decr_nat (measure := fun q : core.ops.range.Range U32 × alloc.vec.Vec U8 => hp.val-q.1.start.val)
    (inv := fun q => q.1.end=hp ∧ q.1.start.val≤hp.val ∧ q.2.length=init.length+q.1.start.val*N.val ∧
      bytes q.2.val=bytes init.val ++ (List.range q.1.start.val).flatMap field)
  · rintro ⟨it,cur⟩ ⟨last,bounded,len,prior⟩
    simp only at last bounded len prior ⊢
    unfold copy.body
    by_cases more : it.start.val<hp.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag,lift,bind_ok]
      have cellBound : cells.length≤Usize.max := by simp
      rw [Nat.add_mul,one_mul] at inside
      step as ⟨base,mul⟩
      step as ⟨idx,add⟩
      step as ⟨slot,read⟩
      obtain ⟨row,found,eq⟩ := ready _ more
      have val : slot=some row := by
        rw [read,←getElem!_pos]
        simpa [add,mul] using found
      simp only [val,ParallelSignJoin.readCell,core.option.Option.expect,ofOption,bind_ok]
      have capacity := Nat.mul_le_mul_right N.val more
      rw [Nat.succ_mul] at capacity
      step with util_extend_from_slice_u8_spec cur row.to_slice
        (by simpa [len,Nat.add_assoc] using (Nat.add_le_add_left capacity init.length).trans fits) as ⟨out,saved,size⟩
      refine ⟨ends.trans last,by omega,?_,?_,by omega⟩
      · simp [size,len,inc,Nat.succ_mul,Nat.add_assoc]
      · simp [saved,bytes_append,Array.val_to_slice,prior,eq,inc,List.range_succ,List.append_assoc]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simpa [tag,step_simps,show it.start.val=hp.val by omega] using prior
  · exact ⟨rfl,by simp,by simp,by simp⟩

end slhdsa.ParallelCachedAuthRead
