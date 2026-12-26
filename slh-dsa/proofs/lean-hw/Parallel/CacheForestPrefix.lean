import Parallel.CacheJoinedReads
import Parallel.WorkerIterators

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open ParallelCached

/-- Caller suffix from an allocated signature buffer through the range passed
to FORS public-key recovery. -/
def forestPrefix {N : Usize} (r : Array U8 N) (cap : Usize)
    (slots : alloc.vec.Vec (Option (Array U8 N))) : Result (alloc.vec.Vec U8 × Slice U8) := do
  let sig := alloc.vec.Vec.with_capacity U8 cap
  let s ← lift (Array.to_slice r)
  let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s
  let start := alloc.vec.Vec.len sig1
  let iter ← ParallelWorkerIterators.borrowed slots
  let sig2 ← copy iter sig1
  let fors ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sig2 { start := start }
  ok (sig2,fors)

theorem forest_prefix_fips {N : Usize} (p : Spec.Params) (md sk pk : Spec.Bytes) (a : Spec.Adrs)
    (tree leaf : Nat) (hit : Option (List Spec.Bytes)) (jobs : List (List Nat))
    (table : alloc.vec.Vec (Option (Array U8 N))) (r : Array U8 N) (cap : Usize)
    (count : table.length=p.k*(1+p.a)) (capacity : N.val+table.length*N.val≤Usize.max)
    (geometry : jobs.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    {heap} (joined : Run jobs.length (planWrites jobs (fun _ => desired p md sk pk a tree leaf hit)) jobs.length [] heap)
    (observed : TableAt table (activeLayers p hit*p.hp) heap) :
    forestPrefix r cap table ⦃ out => bytes out.1.val=bytes r.val ++ Spec.forsSign p md sk pk a ∧
      bytes out.2.val=Spec.forsSign p md sk pk a ⦄ := by
  unfold forestPrefix
  simp only [lift,bind_ok]
  step with util_extend_from_slice_u8_spec (alloc.vec.Vec.with_capacity U8 cap) r.to_slice
    (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨init,saved,size⟩
  have head : init.val=r.val := by simpa [alloc.vec.Vec.with_capacity] using saved
  have len : init.length=N.val := by simpa [alloc.vec.Vec.with_capacity] using size
  simp only [ParallelWorkerIterators.borrowed,core.slice.Slice.iter,bind_ok]
  step with joined_fors p md sk pk a tree leaf hit jobs table init count (by simpa [len] using capacity)
    geometry joined observed as ⟨sig,packed⟩
  rw [head] at packed
  have within : init.length≤sig.length := by
    have := congrArg List.length packed
    simp only [bytes_length,List.length_append,Array.property] at this
    change init.length ≤ sig.val.length
    omega
  step as ⟨part,read,rest⟩
  refine ⟨packed,?_⟩
  simp [read,bytes_drop,packed,alloc.vec.Vec.len,len]

end slhdsa.ParallelCachedRead
