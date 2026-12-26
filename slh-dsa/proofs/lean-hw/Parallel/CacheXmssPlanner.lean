import Parallel.CacheXmssTicket
import Shakebatch.Range

open Aeneas Aeneas.Std Result ControlFlow
namespace CacheopsRust.cache.parallelSign.plan
/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop body 2:
    Source: 'src/cache.rs', lines 409:12-413:13 -/
@[rust_loop_body]
def heights.body {J : Type} (xmss : Usize → U32 → Usize → J)
  (i : Std.U32) (j : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × J))
  :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (Std.U64 × J))) (alloc.vec.Vec (Std.U64 ×
    J)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done weighted_jobs)
  | some height =>
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← j * i1
    let i3 ← lift (UScalar.cast .Usize height)
    let slot ← i2 + i3
    let i4 ← 1#u64 <<< height
    let weight ← i4 * 512#u64
    let weighted_jobs1 ←
      alloc.vec.Vec.push weighted_jobs (weight,
        xmss j height slot)
    ok (cont (iter1, weighted_jobs1))

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop 2:
    Source: 'src/cache.rs', lines 409:12-413:13 -/
@[rust_loop]
def heights {J : Type} (xmss : Usize → U32 → Usize → J)
  (iter : core.ops.range.Range Std.U32) (i : Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × J))
  (j : Std.Usize) :
  Result (alloc.vec.Vec (Std.U64 × J))
  := do
  loop
    (fun (iter1, weighted_jobs1) =>
      heights.body xmss i j iter1 weighted_jobs1)
    (iter, weighted_jobs)

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop body 1:
    Source: 'src/cache.rs', lines 408:8-414:9 -/
@[rust_loop_body]
def layers.body {J : Type} (xmss : Usize → U32 → Usize → J)
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × J))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × J))) (alloc.vec.Vec (Std.U64 ×
    J)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weighted_jobs)
  | some j =>
    let weighted_jobs1 ←
      heights xmss { start := 0#u32, «end» := i }
        i weighted_jobs j
    ok (cont (iter1, weighted_jobs1))

/-- [slhdsa::cache::sha2_ops::sign_parallel]: loop 1:
    Source: 'src/cache.rs', lines 408:8-414:9 -/
@[rust_loop]
def layers {J : Type} (xmss : Usize → U32 → Usize → J)
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 × J))
  :
  Result (alloc.vec.Vec (Std.U64 × J))
  := do
  loop
    (fun (iter1, weighted_jobs1) => layers.body xmss i
      iter1 weighted_jobs1)
    (iter, weighted_jobs)


/-- Weight, layer, height and physical destination of a planned job. -/
abbrev Entry := Nat × Nat × Nat × Nat

def expected (hp j h : Nat) : Entry := (2^h*512,j,h,j*hp+h)

def rows (hp n : Nat) := (List.range n).flatMap fun j => (List.range hp).map (expected hp j)

theorem heights_spec {J : Type} (xmss : Usize → U32 → Usize → J)
    (view : U64 × J → Entry) (encode : ∀ w j h slot, view (w,xmss j h slot)=(w.val,j.val,h.val,slot.val))
    (hp : U32) (j : Usize) (init : alloc.vec.Vec (U64 × J)) (small : hp.val≤9)
    (within : (j.val+1)*hp.val≤Usize.max) (fits : init.length+hp.val≤Usize.max) :
    heights xmss ⟨0#u32,hp⟩ hp init j ⦃ out => out.length=init.length+hp.val ∧
      out.val.map view=init.val.map view ++ (List.range hp.val).map (expected hp.val j.val) ⦄ := by
  unfold heights
  apply loop.spec_decr_nat (measure := fun q : core.ops.range.Range U32 × alloc.vec.Vec (U64 × J) => hp.val-q.1.start.val)
    (inv := fun q => q.1.end=hp ∧ q.1.start.val≤hp.val ∧ q.2.length=init.length+q.1.start.val ∧
      q.2.val.map view=init.val.map view ++ (List.range q.1.start.val).map (expected hp.val j.val))
  · rintro ⟨it,cur⟩ ⟨last,bounded,len,prior⟩
    simp only at last bounded len prior ⊢
    unfold heights.body
    by_cases more : it.start.val<hp.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag,lift,bind_ok]
      rw [Nat.add_mul,one_mul] at within
      step as ⟨base,mul⟩
      step as ⟨dest,add⟩
      step as ⟨power,shift⟩
      have powVal := slhdsa.ht_shl_val power it.start (by omega) shift
      have powBound := Nat.pow_le_pow_right (by decide : 0<2) (show it.start.val≤9 by omega)
      step as ⟨weight,weighted⟩
      step with alloc.vec.Vec.push_spec cur (weight,xmss j it.start dest) (by change cur.length<Usize.max; omega) as ⟨out,pushed⟩
      refine ⟨ends.trans last,by omega,?_,?_,by omega⟩
      · change out.val.length = _
        rw [pushed,List.length_append];change cur.length+1=_;omega
      · simp [pushed,prior,inc,List.range_succ,encode,expected,weighted,powVal,add,mul,List.append_assoc]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simpa [tag,step_simps,show it.start.val=hp.val by omega] using And.intro len prior
  · exact ⟨rfl,by simp,by simp,by simp⟩

/-- The two source loops emit every weighted XMSS job and its destination. -/
theorem layers_spec {J : Type} (xmss : Usize → U32 → Usize → J)
    (view : U64 × J → Entry) (encode : ∀ w j h slot, view (w,xmss j h slot)=(w.val,j.val,h.val,slot.val))
    (hp : U32) (n : Usize) (init : alloc.vec.Vec (U64 × J)) (small : hp.val≤9)
    (capacity : init.length+n.val*hp.val≤Usize.max) :
    layers xmss ⟨0#usize,n⟩ hp init ⦃ out => out.length=init.length+n.val*hp.val ∧
      out.val.map view=init.val.map view ++ rows hp.val n.val ⦄ := by
  unfold layers
  apply slhdsa.ShakeBatch.range_fold (layers.body xmss hp) n init (fun j v =>
    v.length=init.length+j*hp.val ∧ v.val.map view=init.val.map view ++ rows hp.val j)
  · simp [rows]
  · rintro it cur last live ⟨len,prior⟩
    unfold layers.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [last];exact live) as ⟨_,next,tag,inc,ends⟩
    simp only [tag]
    have bound := Nat.mul_le_mul_right hp.val live
    have fits : cur.length+hp.val≤Usize.max := by rw [Nat.succ_mul] at bound;omega
    step with heights_spec xmss view encode hp it.start cur small (bound.trans (by omega)) fits as ⟨out,size,entries⟩
    refine ⟨next,out,rfl,ends.trans last,inc,?_,?_⟩
    · rw [size,len,inc,Nat.succ_mul];omega
    · simp [entries,prior,rows,inc,List.range_succ,List.append_assoc]
  · intro it cur final last
    unfold layers.body
    obtain ⟨⟨_,_⟩,no,tag,_⟩ := slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [last,final]))
    simp [no,tag]

theorem row_member {hp n w j h slot : Nat} :
    (w,j,h,slot) ∈ rows hp n ↔ j<n ∧ h<hp ∧ slot=j*hp+h ∧ w=2^h*512 := by
  simp only [rows,List.mem_flatMap,List.mem_range,List.mem_map,expected,Prod.mk.injEq]
  constructor
  · rintro ⟨j',hj,h',hh,weight,rfl,rfl,rfl⟩
    exact ⟨hj,hh,rfl,weight.symm⟩
  · rintro ⟨hj,hh,rfl,rfl⟩
    exact ⟨j,hj,h,hh,rfl,rfl,rfl,rfl⟩

/-- Every XMSS job emitted before FORS is appended computes the FIPS
value for its own physical slot, for either cached hash family. -/
theorem planned_writes {J : Type} (xmss : Usize → U32 → Usize → J)
    (view : U64 × J → Entry) (encode : ∀ w j h slot, view (w,xmss j h slot)=(w.val,j.val,h.val,slot.val))
    {N : Usize} (s : slhdsa.ParallelCachedRead.ForestSeed N) (validSeed : s.valid)
    (p : params.Params) (pn : slhdsa.PN (toSlhParams p) N) (sk : Array U8 N)
    (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (active cap : Usize) (depth : active.val≤p.d.val) :
    layers xmss ⟨0#usize,active⟩ p.hp (alloc.vec.Vec.with_capacity (U64 × J) cap) ⦃ jobs =>
      jobs.length=active.val*p.hp.val ∧
      ∀ w j h slot, (w,xmss j h slot)∈jobs.val →
        (do let table ← build_layers p tree leaf
            xmssTicket s table j h slot sk) ⦃ (dest,row) =>
              dest=slot ∧ slhdsa.bytes row.val=ParallelCached.xmssValue (s.param p)
                (slhdsa.bytes sk.val) (slhdsa.bytes s.public.val) tree.val leaf.val dest.val ⦄ ⦄ := by
  have small : p.hp.val≤9 := pn.valid.hp_le
  have layersBound : p.d.val≤22 := pn.valid.d_le
  have limit := (Nat.mul_le_mul (depth.trans layersBound) small).trans
    (show 22*9≤Usize.max from (by decide : 22*9≤4294967295).trans slhdsa.cache.endtoend.usize_max_ge)
  apply WP.spec_mono (layers_spec xmss view encode p.hp active _ small (by simpa [alloc.vec.Vec.with_capacity] using limit))
  intro jobs donePlan
  obtain ⟨length,entries⟩ := donePlan
  refine ⟨by simpa [alloc.vec.Vec.with_capacity] using length,?_⟩
  intro w j h slot mem
  have represented := List.mem_map_of_mem (f:=view) mem
  rw [entries,encode] at represented
  have bounds := row_member.mp (by simpa [alloc.vec.Vec.with_capacity] using represented)
  exact xmss_ticket_fips s validSeed p pn sk tree leaf leafBound j (bounds.1.trans_le depth) h bounds.2.1 slot bounds.2.2.1

end CacheopsRust.cache.parallelSign.plan
