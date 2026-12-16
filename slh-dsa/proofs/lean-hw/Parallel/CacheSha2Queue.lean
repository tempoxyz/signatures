import Parallel.CacheSha2Plan

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.sha2Plan

private def project : U64 × Job → plan.Entry
  | (w,.Xmss j h s) => (w.val,j.val,h.val,s.val)
  | _ => (0,0,0,0)

def ofEntry (e : plan.Entry) := View.xmss e.1 e.2.1 e.2.2.1 e.2.2.2

private theorem recover_xmss (jobs : alloc.vec.Vec (U64 × Job)) (hp n : Nat)
    (fields : jobs.val.map project=plan.rows hp n) :
    jobs.val.map view=(plan.rows hp n).map ofEntry := by
  rw [←fields,List.map_map]
  apply List.map_congr_left
  rintro ⟨w,job⟩ mem
  have occurs := List.mem_map_of_mem (f:=project) mem
  rw [fields] at occurs
  have impossible : (0,0,0,0) ∉ plan.rows hp n := by
    intro h
    have weight := (plan.row_member.mp h).2.2.2
    norm_num at weight
  cases job <;> first | rfl | exact (impossible occurs).elim

private theorem xmss_slots (hp n base a : Nat) :
    ((plan.rows hp n).map ofEntry).flatMap (slots base a)=List.range (n*hp) := by
  induction n with
  | zero => simp [plan.rows]
  | succ n ih =>
    simp only [plan.rows,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,List.flatMap_append] at ih ⊢
    rw [ih,Nat.succ_mul]
    have row : (((List.range hp).map (plan.expected hp n)).map ofEntry).flatMap (slots base a)=List.range' (n*hp) hp := by
      simp [plan.expected,ofEntry,slots,List.flatMap_map,List.range'_eq_map_range]
      generalize List.range hp = items
      induction items with
      | nil => rfl
      | cons x xs rest => simp [rest]
    rw [row,List.range_eq_range',List.range_eq_range']
    simpa using (@List.range'_append 0 (n*hp) hp 1)

def build (p : params.Params) (active cap stride : Usize) (cut : U32) (digits : Slice U32) := do
  let init := alloc.vec.Vec.with_capacity (U64 × Job) cap
  let xs ← plan.layers Job.Xmss ⟨0#usize,active⟩ p.hp init
  forest ⟨⟨digits,0⟩,0#usize⟩ p.a stride xs cut

/-- Sorting can reorder any of the weighted jobs. Their physical write lists
still partition both source allocations for every message digit vector. -/
theorem sorted_ownership (p : params.Params) {N : Usize} (pn : slhdsa.PN (toSlhParams p) N)
    (active cap stride : Usize) (cut : U32) (digits : Slice U32) (depth : active.val≤p.d.val)
    (split : cut.val≤p.a.val) (strideEq : stride.val=p.a.val+1) (count : digits.length=p.k.val)
    (bounded : ∀ i<digits.length, digits.val[i]!.val<2^p.a.val) :
    let base := active.val*p.hp.val
    build p active cap stride cut digits ⦃ jobs =>
      jobs.val.map view=(plan.rows p.hp.val active.val).map ofEntry ++ forestPrefix p.a.val cut.val digits digits.length ∧
      ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
        (sorted.flatMap (fun job => slots base p.a.val (view job))).Perm (List.range (base+p.k.val*(p.a.val+1))) ⦄ := by
  intro base
  have small : p.hp.val≤9 := pn.valid.hp_le
  have d : p.d.val≤22 := pn.valid.d_le
  have k : p.k.val≤35 := pn.valid.k_le
  have a : p.a.val≤14 := pn.valid.a_le
  have lim := Nat.mul_le_mul (depth.trans d) small
  have forestBound := Nat.mul_le_mul (count.symm ▸ k : digits.length≤35) (show 1+(p.a.val-cut.val)≤15 by omega)
  have mx := slhdsa.cache.endtoend.usize_max_ge
  unfold build
  step with plan.layers_spec Job.Xmss project (fun _ _ _ _ => rfl) p.hp active (alloc.vec.Vec.with_capacity (U64 × Job) cap) small
    (by simp [alloc.vec.Vec.with_capacity];omega) as ⟨xs,len,fields⟩
  have exactRows := recover_xmss xs p.hp.val active.val (by simpa [alloc.vec.Vec.with_capacity] using fields)
  have size : xs.length=base := by simpa [alloc.vec.Vec.with_capacity,base] using len
  step with forest_spec p.a cut stride digits xs a (count.symm ▸ k) split bounded strideEq
    (by unfold base at size;omega) as ⟨jobs,total,entries⟩
  rw [exactRows] at entries
  refine ⟨entries,?_⟩
  intro sorted perm
  have reorders := (perm.map view).flatMap (f:=slots base p.a.val) (g:=slots base p.a.val) (fun _ _ => .refl _)
  rw [entries,List.flatMap_append,xmss_slots,forest_slots _ _ _ _ _ split,count] at reorders
  have cover : List.range base ++ List.range' base (p.k.val*(p.a.val+1))=List.range (base+p.k.val*(p.a.val+1)) := by
    simpa [List.range_eq_range'] using (@List.range'_append 0 base (p.k.val*(p.a.val+1)) 1)
  rw [show active.val*p.hp.val=base from rfl,cover] at reorders
  simpa only [List.flatMap_map,Function.comp_def] using reorders

end CacheopsRust.cache.parallelSign.sha2Plan
