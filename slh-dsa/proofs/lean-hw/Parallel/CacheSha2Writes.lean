import Parallel.CacheSha2Jobs
import Parallel.CachePhysicalReads

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.sha2Plan
open slhdsa ParallelCachedRead ParallelScalarFors

/-- Place the two independently indexed OnceLock arrays into one ledger.
The grouped worker retains its original publication order. -/
def ticket {N : Usize} (p : params.Params) (rows : Layers) (sk : Array U8 N) (seed : hash.Seed N)
    (addr : address.Adrs) (stride : Usize) (base : Nat) (job : Job) : Result (List (Nat × Array U8 N)) := do
  match job with
  | .Xmss l h s =>
    let (dest,v) ← xmssTicket (.sha2 seed) rows l h s sk
    ok [(dest.val,v)]
  | .ForsNode h idx s =>
    let v ← slhdsa.fors.fors_node sk idx h (toSlhSeed seed) (toSlhAdrs addr)
    ok [(base+s.val,v)]
  | .ForsSmall t digit stop =>
    let stores ← smallTrace p sk seed addr t digit stop stride
    ok (stores.map fun (dest,v) => (base+dest.val,v))

theorem ticket_writes {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (rows : Layers) (table : LayerTable p.hp.val tree.val leaf.val p.d.val rows)
    (active cut : Nat) (depth : active≤p.d.val) (split : cut≤p.a.val)
    (hit : Option (List Spec.Bytes)) (levels : ParallelCached.activeLayers (paramsS (toSlhParams p)) hit=active)
    (stride : Usize) (strideEq : stride.val=p.a.val+1) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decoded : ∀ t<digits.length, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (w : U64) (job : Job) (eligible : Eligible p.hp.val active p.a.val cut digits (view (w,job))) :
    let base := active*p.hp.val
    let value := ParallelCached.desired (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
      (bytes seed.pk_seed.val) (adrsS (toSlhAdrs addr)) tree.val leaf.val hit
    ticket p rows sk seed addr stride base job ⦃ writes =>
      writes.map byteEntry=(slots base p.a.val (view (w,job))).map (fun i => (i,value i)) ⦄ := by
  intro base value
  have offset : ParallelCached.activeLayers (paramsS (toSlhParams p)) hit * p.hp.val=base := by rw [levels]
  cases job with
  | Xmss l h s =>
    obtain ⟨live,below,place⟩ := eligible
    have inside : s.val<base := calc
      _ = l.val*p.hp.val+h.val := place
      _ < (l.val+1)*p.hp.val := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ _ := Nat.mul_le_mul_right _ live
    unfold ticket
    step with xmss_table_ticket_fips (.sha2 seed) hs p pn sk tree leaf leafBound l (live.trans_le depth)
      h below s place rows table as ⟨dest,v,eq,correct⟩
    subst dest
    simpa [slots,view,byteEntry,value,ParallelCached.desired,offset,inside,ForestSeed.param,ForestSeed.public] using correct
  | ForsNode h idx s =>
    obtain ⟨t,live,_,below,index,place⟩ := eligible
    have tk : t<p.k.val := count ▸ live
    have selected := decoded t live
    have room := sibling_room t p.a.val h.val digits.val[t]!.val (tk.trans_le pn.valid.k_le)
      pn.valid.a_le below (by rw [selected];exact Spec.base2b_getElem!_lt _ _ _ _ tk)
    unfold ticket
    step with slhdsa.fors_node_spec _ pn sk idx h _ hs _ (by rw [index];omega) as ⟨v,correct⟩
    have field := RawFors.cached_field (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val)
      (bytes seed.pk_seed.val) (adrsS (toSlhAdrs addr)) t (h.val+1) tk below
    change _[t*(p.a.val+1)+(h.val+1)]! = _ at field
    simp [view,slots,byteEntry,value,ParallelCached.desired,offset]
    rw [List.getElem!_eq_getElem?_getD] at field
    rw [place,show t*(p.a.val+1)+1+h.val=t*(p.a.val+1)+(h.val+1) by omega,field]
    simpa only [forsAuth,sibling,index,selected,paramsS_a,paramsS_k] using correct
  | ForsSmall t digit stop =>
    obtain ⟨live,select,cutEq⟩ := eligible
    unfold ticket
    step with small_trace_fips p pn md sk seed hs addr t digit stop stride (count ▸ live)
      (cutEq ▸ split) strideEq (select.trans (decoded _ live)) as ⟨writes,correct⟩
    have moved := congrArg (List.map (fun (entry : Nat × Spec.Bytes) => (base+entry.1,entry.2))) correct
    simpa [List.map_map,Function.comp_def,byteEntry,storeBytes,view,slots,List.range'_eq_map_range,
      value,ParallelCached.desired,offset,Nat.add_assoc] using moved

end CacheopsRust.cache.parallelSign.sha2Plan
