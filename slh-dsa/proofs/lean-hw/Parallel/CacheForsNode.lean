import Parallel.CacheForestRoot
import Parallel.ScalarForsGeometry
import Parallel.ForsCover

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign
open slhdsa ParallelScalarFors

def planForsNode (i : U32) (fors_stride i1 : Usize) (idx t h : U32) :
    Result (U64 × U32 × U32 × Usize) := do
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
    ok (weight,h,node_idx,slot)

/-- An in-range tree and height determine all three fields of the source
FORS node job as well as the sort weight. -/
theorem plan_fors_node (a t digit h : U32) (stride tree : Usize)
    (ha : a.val≤14) (ht : t.val<35) (below : h.val<a.val) (selection : digit.val<2^a.val)
    (row : tree.val=t.val) (stepSize : stride.val=a.val+1) :
    planForsNode a stride tree digit t h ⦃ (weight,height,node,slot) =>
      weight.val=2^h.val*3 ∧ height=h ∧ node.val=sibling t.val a.val h.val digit.val ∧
      slot.val=t.val*(a.val+1)+1+h.val ⦄ := by
  have room := sibling_room _ _ _ _ ht ha below selection
  have indexBound := Nat.le_mul_of_pos_right (sibling t.val a.val h.val digit.val+1) (Nat.two_pow_pos h.val)
  have baseBound : t.val*2^(a.val-h.val) ≤ sibling t.val a.val h.val digit.val := Nat.le_add_right ..
  have sizeBound := Nat.mul_le_mul ht.le (show a.val+1≤15 by omega)
  unfold planForsNode
  step as ⟨high,shift,_⟩
  simp only [lift,bind_ok]
  have flipped : (high ^^^ 1#u32).val=digit.val/2^h.val ^^^ 1 := by simp [UScalar.val_xor,shift,Nat.shiftRight_eq_div_pow]
  step as ⟨diff,sub⟩
  step as ⟨base,moved,_⟩
  have start : base.val=t.val*2^(a.val-h.val) := by
    rw [moved,Nat.shiftLeft_eq,Nat.mod_eq_of_lt,sub]
    rw [sub,U32.size_eq];omega
  have sum : base.val+(high ^^^ 1#u32).val≤U32.max := by
    rw [start,flipped];change sibling _ _ _ _≤U32.max;rw [U32.max_eq];omega
  step as ⟨node,idx⟩
  step as ⟨offset,mul⟩
  step as ⟨one,plus⟩
  step as ⟨dest,add⟩
  step as ⟨power,shifted,_⟩
  have powBound := Nat.pow_le_pow_right (by decide : 0<2) (show h.val≤14 by omega)
  have powerEq : power.val=2^h.val := by rw [shifted,Nat.one_shiftLeft,Nat.mod_eq_of_lt];rw [U64.size_eq];omega
  step as ⟨weight,weighted⟩
  all_goals first | exact ⟨by rw [weighted,powerEq],by rw [idx,start,flipped];rfl,by simp [add,plus,mul,stepSize,row]⟩ |
    (simp [row,stepSize] at *;scalar_tac)

/-- Feed the high-node planner fields to the SHA-2 worker hash. The slot
indexes the actual FORS row for the message digit selected by Rust. -/
theorem fors_node_write {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (a : address.Adrs) (t digit h : U32) (stride tree : Usize) (live : t.val<p.k.val)
    (below : h.val<p.a.val) (row : tree.val=t.val) (stepSize : stride.val=p.a.val+1)
    (selection : digit.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t.val]!) :
    (do let (_,height,node,slot) ← planForsNode p.a stride tree digit t h
        let v ← slhdsa.fors.fors_node sk node height (toSlhSeed seed) (toSlhAdrs a)
        ok (slot,v)) ⦃ (slot,v) => slot.val=t.val*(p.a.val+1)+1+h.val ∧ bytes v.val=
          (ParallelCached.forsRows (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
            (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)))[slot.val]! ⦄ := by
  have bounded := Spec.base2b_getElem!_lt (bytes md.val) p.a.val p.k.val t.val live
  rw [←selection] at bounded
  have k : p.k.val≤35 := pn.valid.k_le
  have height : p.a.val≤14 := pn.valid.a_le
  step with plan_fors_node p.a t digit h stride tree height (by omega) below bounded row stepSize as
    ⟨w,z,idx,slot,weight,heightEq,index,dest⟩
  subst z
  have room := sibling_room _ _ _ _ (show t.val<35 by omega) height below bounded
  step with slhdsa.fors_node_spec _ pn sk idx h _ hs _ (by rw [index];omega) as ⟨out,value⟩
  refine ⟨dest,?_⟩
  have field := RawFors.cached_field (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
    (bytes seed.pk_seed.val) (adrsS (toSlhAdrs a)) t.val (h.val+1) live (by exact below)
  change _[t.val*(p.a.val+1)+(h.val+1)]! = _ at field
  rw [dest,show t.val*(p.a.val+1)+1+h.val=t.val*(p.a.val+1)+(h.val+1) by omega,field]
  simpa only [forsAuth,sibling,index,selection,paramsS_a,paramsS_k] using value

end CacheopsRust.cache.parallelSign
