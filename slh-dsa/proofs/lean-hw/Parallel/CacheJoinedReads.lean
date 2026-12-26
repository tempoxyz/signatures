import Parallel.CacheAuthRead
import Parallel.CacheForsRead

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open ParallelCached

/-- The physical table is a read-only view of the joined heap at this offset.
This relation concerns addresses and observed bytes, independently of FIPS. -/
def TableAt {N : Usize} (table : alloc.vec.Vec (Option (Array U8 N))) (base : Nat)
    (heap : Nat → Option Spec.Bytes) :=
  ∀ i<table.length, (table.val[i]!.map (fun a => bytes a.val))=heap (base+i)

private theorem table_read {N : Usize} {table : alloc.vec.Vec (Option (Array U8 N))}
    {base heap i value} (observed : TableAt table base heap) (inside : i<table.length)
    (stored : heap (base+i)=some value) :
    ∃ row, table.val[i]! = some row ∧ bytes row.val=value := by
  have h := (observed i inside).trans stored
  cases cell : table.val[i]! with
  | none => simp [cell] at h
  | some row => exact ⟨row,rfl,by simpa [cell] using h⟩

theorem joined_fors {N : Usize} (p : Spec.Params) (md sk pk : Spec.Bytes) (a : Spec.Adrs)
    (tree leaf : Nat) (hit : Option (List Spec.Bytes)) (jobs : List (List Nat))
    (table : alloc.vec.Vec (Option (Array U8 N))) (init : alloc.vec.Vec U8)
    (count : table.length=p.k*(1+p.a)) (capacity : init.length+table.length*N.val≤Usize.max)
    (geometry : jobs.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    {heap} (joined : Run jobs.length (planWrites jobs (fun _ => desired p md sk pk a tree leaf hit)) jobs.length [] heap)
    (observed : TableAt table (activeLayers p hit*p.hp) heap) :
    copy ⟨table.deref,0⟩ init ⦃ out => bytes out.val=bytes init.val ++ Spec.forsSign p md sk pk a ⦄ := by
  let rows := forsRows p md sk pk a
  have len : rows.length=table.length := (fors_length ..).trans count.symm
  have fields (i : Nat) (h : i<table.length) := joined_value jobs _ _ geometry joined
    (activeLayers p hit*p.hp+i) (by rw [count] at h; omega)
  have ready (i : Nat) (h : i<table.length) := table_read observed h (fields i h)
  apply WP.spec_mono (copy_fors init table (fun i => rows[i]!) (fun i h => by
    simpa [desired,rows] using ready i h) capacity)
  intro out result
  rw [result,←fors_bytes]
  apply congrArg (bytes init.val ++ ·)
  rw [List.flatMap_def]
  apply congrArg List.flatten
  change (List.range table.length).map (fun i => rows[i]!) = rows
  apply List.ext_getElem
  · simp [len]
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

theorem joined_auth {N : Usize} (p : Spec.Params) (md sk pk : Spec.Bytes) (a : Spec.Adrs)
    (tree leaf : Nat) (hit : Option (List Spec.Bytes)) (jobs : List (List Nat))
    (hp : U32) (height : hp.val=p.hp) (j : Usize) (layer : j.val<activeLayers p hit)
    (table : alloc.vec.Vec (Option (Array U8 N))) (init : alloc.vec.Vec U8)
    (count : table.length=activeLayers p hit*p.hp) (capacity : init.length+hp.val*N.val≤Usize.max)
    (geometry : jobs.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    {heap} (joined : Run jobs.length (planWrites jobs (fun _ => desired p md sk pk a tree leaf hit)) jobs.length [] heap)
    (observed : TableAt table 0 heap) :
    ParallelCachedAuthRead.copy ⟨0#u32,hp⟩ hp table init j ⦃ out =>
      bytes out.val=bytes init.val ++ (List.range hp.val).flatMap (fun h => xmssValue p sk pk tree leaf (j.val*p.hp+h)) ⦄ := by
  have fit : (j.val+1)*hp.val≤table.length := by rw [height,count];exact Nat.mul_le_mul_right _ layer
  apply ParallelCachedAuthRead.copy_auth hp j table init _ fit _ capacity
  intro h less
  rw [Nat.add_mul,one_mul] at fit
  have inside : j.val*hp.val+h<table.length := by omega
  have slot : j.val*hp.val+h<activeLayers p hit*p.hp := count ▸ inside
  have stored := joined_value jobs _ _ geometry joined (j.val*hp.val+h) (by omega)
  rw [desired,ite_eq_left slot] at stored
  exact table_read observed inside (by simpa only [Nat.zero_add,←height] using stored)

end slhdsa.ParallelCachedRead
