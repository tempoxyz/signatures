import Parallel.CacheForsNode

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign
open slhdsa

def smallSecret {N : Usize} (p : params.Params) (sk : Array U8 N) (seed : hash.Seed N)
    (a : address.Adrs) (t digit : U32) (stride : Usize) : Result (Usize × Array U8 N) := do
  let tree ← lift (UScalar.cast .Usize t)
  let base ← tree * stride
  let first ← t <<< p.a
  let absolute ← first + digit
  let value ← slhdsa.fors.fors_sk_gen sk (toSlhSeed seed) (toSlhAdrs a) absolute
  ok (base,value)

theorem small_secret_write {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (a : address.Adrs) (t digit : U32) (stride : Usize) (live : t.val<p.k.val)
    (stepSize : stride.val=p.a.val+1) (selected : digit.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t.val]!) :
    smallSecret p sk seed a t digit stride ⦃ (slot,v) => slot.val=t.val*(p.a.val+1) ∧ bytes v.val=
      (ParallelCached.forsRows (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
        (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)))[slot.val]! ⦄ := by
  have ht : t.val<35 := live.trans_le pn.valid.k_le
  have ha : p.a.val≤14 := pn.valid.a_le
  have bounded := Spec.base2b_getElem!_lt (bytes md.val) p.a.val p.k.val t.val live
  rw [←selected] at bounded
  have room := Nat.mul_le_mul ht.le (show p.a.val+1≤15 by omega)
  obtain ⟨shiftEq,limit⟩ := fors_shl_arith p.a.val t.val ha ht
  unfold smallSecret
  simp only [lift,bind_ok]
  step as ⟨base,mul⟩
  step as ⟨first,shift,_⟩
  have firstEq : first.val=t.val*2^p.a.val := by rw [shift,U32.size_eq];exact shiftEq
  step as ⟨absolute,add⟩
  step with fors_sk_gen_spec _ pn sk _ hs _ absolute as ⟨v,value⟩
  have dest : base.val=t.val*(p.a.val+1) := by simp [mul,stepSize]
  refine ⟨dest,?_⟩
  have field := RawFors.cached_field (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
    (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)) t.val 0 live (Nat.zero_le _)
  rw [dest]
  simp only [Nat.add_zero,paramsS_a,paramsS_k] at field
  rw [field]
  simpa only [add,firstEq,selected,paramsS_a,paramsS_k] using value
  all_goals first | (simp [stepSize] at *; scalar_tac) | omega

def smallNode {N : Usize} (p : params.Params) (sk : Array U8 N) (seed : hash.Seed N)
    (a : address.Adrs) (t digit h : U32) (base : Usize) : Result (Usize × Array U8 N) := do
  let high ← digit >>> h
  let sibling ← lift (high ^^^ 1#u32)
  let levels ← p.a-h
  let first ← t <<< levels
  let idx ← first+sibling
  let node ← slhdsa.fors.fors_node sk idx h (toSlhSeed seed) (toSlhAdrs a)
  let one ← base+1#usize
  let height ← lift (UScalar.cast .Usize h)
  let dest ← one+height
  ok (dest,node)

theorem small_node_write {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (a : address.Adrs) (t digit h : U32) (base : Usize) (live : t.val<p.k.val) (below : h.val<p.a.val)
    (row : base.val=t.val*(p.a.val+1)) (selected : digit.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t.val]!) :
    smallNode p sk seed a t digit h base ⦃ (slot,v) => slot.val=base.val+1+h.val ∧ bytes v.val=
      (ParallelCached.forsRows (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
        (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)))[slot.val]! ⦄ := by
  have ht : t.val<35 := live.trans_le pn.valid.k_le
  have ha : p.a.val≤14 := pn.valid.a_le
  have bounded := Spec.base2b_getElem!_lt (bytes md.val) p.a.val p.k.val t.val live
  rw [←selected] at bounded
  obtain ⟨firstAt,idxBound,nodeBound⟩ := fors_inner_arith p.a.val t.val digit.val h.val ha ht bounded below
  have room := Nat.mul_le_mul ht.le (show p.a.val+1≤15 by omega)
  unfold smallNode
  step as ⟨high,shift,_⟩
  simp only [lift,bind_ok]
  have flip : (high ^^^ 1#u32).val=digit.val/2^h.val ^^^ 1 := by simp [UScalar.val_xor,shift,Nat.shiftRight_eq_div_pow]
  step as ⟨levels,sub⟩
  step as ⟨first,moved,_⟩
  have firstEq : first.val=t.val*2^(p.a.val-h.val) := by rw [moved,sub,U32.size_eq];exact firstAt
  step as ⟨idx,added⟩
  step with fors_node_spec _ pn sk idx h _ hs _ (by rwa [added,firstEq,flip]) as ⟨v,value⟩
  step as ⟨one,plus⟩
  step as ⟨dest,add⟩
  have slot : dest.val=base.val+1+h.val := by simp [add,plus]
  refine ⟨slot,?_⟩
  have field := RawFors.cached_field (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
    (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)) t.val (h.val+1) live below
  change _[t.val*(p.a.val+1)+(h.val+1)]! = _ at field
  rw [slot,row,show t.val*(p.a.val+1)+1+h.val=t.val*(p.a.val+1)+(h.val+1) by omega,field]
  simpa only [forsAuth,added,firstEq,flip,selected,paramsS_k,paramsS_a] using value
  all_goals first | (rw [firstEq,flip,U32.max_eq]; exact idxBound) | scalar_tac

abbrev Stores (N : Usize) := List (Usize × Array U8 N)

def storeBytes (x : Usize × Array U8 N) := (x.1.val,bytes x.2.val)

/-- Journal the source set calls in program order for a normally returning
small ticket. Each node calculation consumes the height from Range::next. -/
def smallTrace {N : Usize} (p : params.Params) (sk : Array U8 N) (seed : hash.Seed N)
    (a : address.Adrs) (t digit stop : U32) (stride : Usize) : Result (Stores N) := do
  let (base,secret) ← smallSecret p sk seed a t digit stride
  loop (fun (it,acc) => do
    let (o,next) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 it
    match o with
    | none => ok (ControlFlow.done acc)
    | some h =>
      let write ← smallNode p sk seed a t digit h base
      ok (ControlFlow.cont (next,acc ++ [write])))
    (⟨0#u32,stop⟩,[(base,secret)])

theorem small_trace_fips {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (a : address.Adrs) (t digit stop : U32) (stride : Usize) (live : t.val<p.k.val) (endAt : stop.val≤p.a.val)
    (stepSize : stride.val=p.a.val+1) (selected : digit.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t.val]!) :
    let base := t.val*(p.a.val+1)
    let rows := ParallelCached.forsRows (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
        (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a))
    smallTrace p sk seed a t digit stop stride ⦃ writes =>
      writes.map storeBytes=(List.range (stop.val+1)).map (fun col => (base+col,rows[base+col]!)) ⦄ := by
  intro base rows
  unfold smallTrace
  step with small_secret_write p pn md sk seed hs a t digit stride live stepSize selected as ⟨first,secret,dest,cell⟩
  apply loop.spec_decr_nat (measure := fun q : core.ops.range.Range U32 × Stores N => stop.val-q.1.start.val)
    (inv := fun q => q.1.end=stop ∧ q.1.start.val≤stop.val ∧
      q.2.map storeBytes=(List.range (q.1.start.val+1)).map (fun col => (base+col,rows[base+col]!)))
  · rintro ⟨it,acc⟩ ⟨last,bounded,prior⟩
    simp only at last bounded prior ⊢
    by_cases more : it.start.val<stop.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag]
      step with small_node_write p pn md sk seed hs a t digit it.start first live (more.trans_le endAt)
        dest selected as ⟨write,pos,bytesEq⟩
      obtain ⟨slot,v⟩ := write
      dsimp only at pos bytesEq
      refine ⟨ends.trans last,by omega,?_,by omega⟩
      have whereAt : slot.val=base+(it.start.val+1) := by dsimp [base];omega
      rw [inc,@List.range_succ (it.start.val+1)]
      simp [List.map_append,storeBytes,prior,bytesEq,whereAt,rows]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simpa [tag,step_simps,show it.start.val=stop.val by omega] using prior
  · refine ⟨rfl,by simp,?_⟩
    simp [storeBytes,base,rows,dest,cell]

end CacheopsRust.cache.parallelSign
