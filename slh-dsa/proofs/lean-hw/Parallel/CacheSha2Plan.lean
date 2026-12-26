import Parallel.CacheForsSmall
import Parallel.CacheXmssPlanner

open Aeneas Aeneas.Std Result ControlFlow
namespace CacheopsRust.cache.parallelSign.sha2Plan
open slhdsa ParallelScalarFors

inductive Job where
  | Xmss (layer : Usize) (height : U32) (slot : Usize)
  | ForsNode (height node_idx : U32) (slot : Usize)
  | ForsSmall (tree idx small_end : U32)

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop body 4:
    Source: 'src/cache.rs', lines 420:12-426:13 -/
@[rust_loop_body]
def highs.body
  (i : Std.U32) (fors_stride : Std.Usize) (i1 : Std.Usize) (idx : Std.U32)
  (t : Std.U32) (iter : core.ops.range.Range Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × Job))
  :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (Std.U64 × Job))) (alloc.vec.Vec (Std.U64 ×
    Job)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done weighted_jobs)
  | some h =>
    let i2 ← idx >>> h
    let s ← lift (i2 ^^^ 1#u32)
    let i3 ← i - h
    let i4 ← t <<< i3
    let node_idx ← i4 + s
    let i5 ← i1 * fors_stride
    let i6 ← i5 + 1#usize
    let i7 ← lift (UScalar.cast .Usize h)
    let slot ← i6 + i7
    let i8 ← 1#u64 <<< h
    let weight ← i8 * 3#u64
    let weighted_jobs1 ←
      alloc.vec.Vec.push weighted_jobs (weight,
        Job.ForsNode h node_idx slot)
    ok (cont (iter1, weighted_jobs1))

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop 4:
    Source: 'src/cache.rs', lines 420:12-426:13 -/
@[rust_loop]
def highs
  (iter : core.ops.range.Range Std.U32) (i : Std.U32) (fors_stride : Std.Usize)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × Job))
  (i1 : Std.Usize) (idx : Std.U32) (t : Std.U32) :
  Result (alloc.vec.Vec (Std.U64 × Job))
  := do
  loop
    (fun (iter1, weighted_jobs1) =>
      highs.body i fors_stride i1 idx t
      iter1 weighted_jobs1)
    (iter, weighted_jobs)

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop body 3:
    Source: 'src/cache.rs', lines 416:8-427:9 -/
@[rust_loop_body]
def forest.body
  (i : Std.U32) (fors_stride : Std.Usize) (small_end : Std.U32)
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  Std.U32))
  (weighted_jobs : alloc.vec.Vec (Std.U64 × Job))
  :
  Result (ControlFlow ((core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.Iter Std.U32)) × (alloc.vec.Vec (Std.U64 ×
    Job))) (alloc.vec.Vec (Std.U64 ×
    Job)))
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U32) iter
  match o with
  | none => ok (done weighted_jobs)
  | some p =>
    let (i1, idx) := p
    let t ← lift (UScalar.cast .U32 i1)
    let i2 ← 1#u64 <<< small_end
    let small_weight ← i2 * 3#u64
    let weighted_jobs1 ←
      alloc.vec.Vec.push weighted_jobs (small_weight,
        Job.ForsSmall t idx small_end)
    let weighted_jobs2 ←
      highs
        { start := small_end, «end» := i } i fors_stride weighted_jobs1 i1
        idx t
    ok (cont (iter1, weighted_jobs2))

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop 3:
    Source: 'src/cache.rs', lines 416:8-427:9 -/
@[rust_loop]
def forest
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  Std.U32)) (i : Std.U32) (fors_stride : Std.Usize)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × Job))
  (small_end : Std.U32) :
  Result (alloc.vec.Vec (Std.U64 × Job))
  := do
  loop
    (fun (iter1, weighted_jobs1) => forest.body i
      fors_stride small_end iter1 weighted_jobs1)
    (iter, weighted_jobs)

/-- Read the actual source fields back as mathematical words. -/
inductive View where
  | xmss (w j h slot : Nat)
  | node (w h i slot : Nat)
  | small (w tree digit stop : Nat)
  deriving DecidableEq

def view : U64 × Job → View
  | (w,.Xmss j h slot) => .xmss w.val j.val h.val slot.val
  | (w,.ForsNode h i slot) => .node w.val h.val i.val slot.val
  | (w,.ForsSmall t digit stop) => .small w.val t.val digit.val stop.val

def highRow (a t digit h : Nat) := View.node (2^h*3) h (sibling t a h digit) (t*(a+1)+1+h)

def highPrefix (a t digit start : Nat) : Nat → List View
  | 0 => []
  | n+1 => highPrefix a t digit start n ++ [highRow a t digit (start+n)]

theorem highs_spec (a start : U32) (stride tree : Usize) (idx t : U32) (init : alloc.vec.Vec (U64 × Job))
    (ha : a.val≤14) (ht : t.val<35) (fromLe : start.val≤a.val) (bounded : idx.val<2^a.val)
    (tr : tree.val=t.val) (sz : stride.val=a.val+1) (room : init.length+(a.val-start.val)≤Usize.max) :
    highs ⟨start,a⟩ a stride init tree idx t ⦃ jobs =>
      jobs.length=init.length+(a.val-start.val) ∧
      jobs.val.map view=init.val.map view ++ highPrefix a.val t.val idx.val start.val (a.val-start.val) ⦄ := by
  unfold highs
  apply loop.spec_decr_nat (measure := fun q : core.ops.range.Range U32 × alloc.vec.Vec (U64 × Job) => a.val-q.1.start.val)
    (inv := fun q => q.1.end=a ∧ start.val≤q.1.start.val ∧ q.1.start.val≤a.val ∧
      q.2.length=init.length+(q.1.start.val-start.val) ∧
      q.2.val.map view=init.val.map view ++ highPrefix a.val t.val idx.val start.val (q.1.start.val-start.val))
  · rintro ⟨it,cur⟩ ⟨last,lower,upper,len,prior⟩
    simp only at last lower upper len prior ⊢
    unfold highs.body
    by_cases more : it.start.val<a.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag]
      obtain ⟨⟨w,h,i,s⟩,ran,weight,rfl,index,slot⟩ := spec_imp_exists
        (plan_fors_node a t idx it.start stride tree ha ht more bounded tr sz)
      let push := fun (q : U64 × U32 × U32 × Usize) => do
        let out ← alloc.vec.Vec.push cur (q.1,Job.ForsNode q.2.1 q.2.2.1 q.2.2.2)
        ok (cont (β := alloc.vec.Vec (U64 × Job)) (next,out))
      have same := congrArg (fun result => Aeneas.Std.bind result push) ran
      simp only [planForsNode,push,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] at same
      rw [same]
      step with alloc.vec.Vec.push_spec cur (w,Job.ForsNode it.start i s) (by change cur.length<Usize.max;omega) as ⟨out,saved⟩
      refine ⟨ends.trans last,by omega,by omega,?_,?_,by omega⟩
      · change out.val.length=_
        rw [saved,List.length_append];change cur.length+1=_;omega
      · have sub : next.start.val-start.val=(it.start.val-start.val)+1 := by omega
        simp [saved,prior,sub,highPrefix,view,highRow,weight,index,slot,Nat.add_sub_of_le lower,List.append_assoc]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simpa [tag,step_simps,show it.start.val=a.val by omega] using And.intro len prior
  · exact ⟨rfl,Nat.le_refl _,fromLe,by simp,by simp [highPrefix]⟩

def treeJobs (a stop t digit : Nat) :=
  View.small (2^stop*3) t digit stop :: highPrefix a t digit stop (a-stop)

def forestPrefix (a stop : Nat) (digits : Slice U32) (n : Nat) :=
  (List.range n).flatMap fun t => treeJobs a stop t digits.val[t]!.val

theorem forest_spec (a start : U32) (stride : Usize) (digits : Slice U32) (init : alloc.vec.Vec (U64 × Job))
    (ha : a.val≤14) (count : digits.length≤35) (fromLe : start.val≤a.val)
    (bounded : ∀ i<digits.length, digits.val[i]!.val<2^a.val) (sz : stride.val=a.val+1)
    (room : init.length+digits.length*(1+(a.val-start.val))≤Usize.max) :
    forest ⟨⟨digits,0⟩,0#usize⟩ a stride init start ⦃ jobs =>
      jobs.length=init.length+digits.length*(1+(a.val-start.val)) ∧
      jobs.val.map view=init.val.map view ++ forestPrefix a.val start.val digits digits.length ⦄ := by
  unfold forest
  let per := 1+(a.val-start.val)
  apply loop.spec_decr_nat (measure := fun q : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × alloc.vec.Vec (U64 × Job) =>
    digits.length-q.1.count.val)
    (inv := fun q => q.1.iter.slice=digits ∧ q.1.iter.i=q.1.count.val ∧ q.1.count.val≤digits.length ∧
      q.2.length=init.length+q.1.count.val*per ∧ q.2.val.map view=init.val.map view ++ forestPrefix a.val start.val digits q.1.count.val)
  · rintro ⟨it,cur⟩ ⟨slice,index,upper,len,prior⟩
    simp only at slice index upper len prior ⊢
    unfold forest.body
    by_cases more : it.count.val<digits.length
    · let inner := {it.iter with i:=it.iter.i+1}
      let d := digits.val[it.count.val]!
      have get : core.slice.iter.IteratorSliceIter.next it.iter=ok (some d,inner) := by
        have live : it.iter.i < it.iter.slice.len.val := by simpa [slice,index] using more
        simp [core.slice.iter.IteratorSliceIter.next,live,d,inner,slice,index,more,List.getElem?_eq_getElem more]
      step with core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec (core.iter.traits.iterator.IteratorSliceIter U32) it d inner
        (by change core.slice.iter.IteratorSliceIter.next it.iter ⦃ q => _ ⦄; rw [get];simp)
        (by scalar_tac) as ⟨_,next,tag,iterEq,inc⟩
      simp only [tag,lift,bind_ok]
      let t := UScalar.cast .U32 it.count
      have treeEq : t.val=it.count.val := by simp [t,UScalar.cast_val_eq];omega
      step as ⟨power,shifted,_⟩
      have powBound := Nat.pow_le_pow_right (by decide : 0<2) (show start.val≤14 by omega)
      have powerEq : power.val=2^start.val := by rw [shifted,Nat.one_shiftLeft,Nat.mod_eq_of_lt];rw [U64.size_eq];omega
      step as ⟨weight,weighted⟩
      have budget := Nat.mul_le_mul_right per more
      rw [Nat.succ_mul] at budget
      have fits : cur.length+per≤Usize.max := by change init.length+digits.length*per≤Usize.max at room;omega
      step with alloc.vec.Vec.push_spec cur (weight,Job.ForsSmall t d start) (by change cur.length<Usize.max;change cur.length+(1+(a.val-start.val))≤Usize.max at fits;omega)
        as ⟨base,pushed⟩
      have baseSize : base.length=cur.length+1 := by change base.val.length=_;simp [pushed,alloc.vec.Vec.length]
      step with highs_spec a start stride it.count d t base ha (by omega) fromLe (bounded _ more) treeEq.symm sz
        (by change cur.length+(1+(a.val-start.val))≤Usize.max at fits;omega) as ⟨out,size,entries⟩
      refine ⟨iterEq ▸ slice,?_,by omega,?_,?_,by omega⟩
      · rw [iterEq,inc];change it.iter.i+1=_;omega
      · rw [size,baseSize,len,inc,Nat.succ_mul];dsimp [per];omega
      · have fit32 : it.count.val<4294967296 := by omega
        simp [fit32,Nat.mod_eq_of_lt fit32,entries,pushed,prior,view,forestPrefix,inc,List.range_succ,treeJobs,treeEq,d,weighted,powerEq,List.append_assoc]
    · have endIt : core.slice.iter.IteratorSliceIter.next it.iter=ok (none,it.iter) := by
        simp [core.slice.iter.IteratorSliceIter.next,slice,index,more]
      step with core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec (core.iter.traits.iterator.IteratorSliceIter U32) it it.iter
        (by change core.slice.iter.IteratorSliceIter.next it.iter ⦃ q => _ ⦄;rw [endIt];simp) as ⟨_,_,tag,_,_⟩
      simpa [tag,step_simps,show it.count.val=digits.length by omega,per] using And.intro len prior
  · exact ⟨rfl,rfl,Nat.zero_le _,by simp,by simp [forestPrefix]⟩

/-- Slot addresses for the two cache tables, expressed in one heap with
the FORS allocation starting immediately after the XMSS allocation. -/
def slots (base a : Nat) : View → List Nat
  | .xmss _ _ _ s => [s]
  | .node _ _ _ s => [base+s]
  | .small _ t _ stop => List.range' (base+t*(a+1)) (stop+1)

theorem high_slots (base a t digit start n : Nat) :
    (highPrefix a t digit start n).flatMap (slots base a)=List.range' (base+t*(a+1)+1+start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [highPrefix,List.flatMap_append,ih,List.range'_concat]
    simp [highRow,slots,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem tree_slots (base a stop t digit : Nat) (cut : stop≤a) :
    (treeJobs a stop t digit).flatMap (slots base a)=List.range' (base+t*(a+1)) (a+1) := by
  simp only [treeJobs,List.flatMap_cons,slots,high_slots]
  have next : base+t*(a+1)+1+stop=base+t*(a+1)+1*(stop+1) := by omega
  rw [next,List.range'_append,show stop+1+(a-stop)=a+1 by omega]

theorem forest_slots (base a stop : Nat) (digits : Slice U32) (n : Nat) (cut : stop≤a) :
    (forestPrefix a stop digits n).flatMap (slots base a)=List.range' base (n*(a+1)) := by
  induction n with
  | zero => simp [forestPrefix]
  | succ n ih =>
    simp only [forestPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton] at ih ⊢
    rw [ih,tree_slots _ _ _ _ _ cut,Nat.succ_mul]
    simpa using (@List.range'_append base (n*(a+1)) (a+1) 1)

end CacheopsRust.cache.parallelSign.sha2Plan
