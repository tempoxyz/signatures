import Parallel.CachePhysicalReads

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead

private theorem first_missing {N : Usize} (table : alloc.vec.Vec (Option (Array U8 N)))
    (init : alloc.vec.Vec U8) (present : 0<table.length) (first : table.val[0] = none) :
    copy ⟨table.deref,0⟩ init = fail .panic := by
  unfold copy
  rw [loop.eq_def]
  have step : core.slice.iter.IteratorSliceIter.next ⟨table.deref,0⟩ =
      ok (some (table.val[0]),⟨table.deref,1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,vec_deref_val,present]
    change table.deref.val[0]'(by simpa [vec_deref_val] using present) = table.val[0]
    simp [vec_deref_val]
  simp [copy.body,step,first,ParallelSignJoin.readCell,core.option.Option.expect,ofOption]

/-- With a valid parameter set the FORS table has at least one row. If its
    first publication is absent, the actual assembly loop takes its panic arm
    before attempting public-key recovery. -/
theorem forest_unpublished {N : Usize} (s : ForestSeed N)
    (p : CacheopsRust.params.Params) (pn : PN (CacheopsRust.toSlhParams p) N)
    (md : Slice U8) (a : CacheopsRust.address.Adrs) (r : Array U8 N)
    (base : Nat) (count : Usize) (size : count.val = p.k.val*(1+p.a.val)) :
    forestRoot s p md a r (tableView (fun _ => none) base count.val (by scalar_tac)) = fail .panic := by
  let table := tableView (N:=N) (fun _ => none) base count.val (by scalar_tac)
  have k : 0<p.k.val := pn.valid.k_pos
  have pos : 0<count.val := size ▸ Nat.mul_pos k (by omega)
  have nonempty : 0<table.length := by simpa [table,tableView,alloc.vec.Vec.length,alloc.vec.Vec.from_val] using pos
  have missing : table.val[0] = none := by simp [table,tableView,alloc.vec.Vec.from_val]
  change forestRoot s p md a r table = _
  unfold forestRoot forestPrefix
  rw [slhdsa.cache.endtoend.sig_bytes_eq]
  obtain ⟨cap,capacity,_⟩ := spec_imp_exists (sig_bytes_spec _ pn.valid)
  simp only [capacity,bind_ok,lift]
  obtain ⟨buf,extended,_⟩ := spec_imp_exists (util_extend_from_slice_u8_spec
    (alloc.vec.Vec.with_capacity U8 cap) r.to_slice (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  simp [extended,ParallelWorkerIterators.borrowed,core.slice.Slice.iter,first_missing table buf nonempty missing]

end slhdsa.ParallelCachedRead
