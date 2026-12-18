import Parallel.CacheSha2Writes

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.sha2Plan
open slhdsa ParallelCachedRead ParallelCached ParallelCached.Tickets

/-- Evaluate the per-ticket publication traces in queue order. The scheduler
may interleave individual stores from any claimed trace. -/
def traces {N : Usize} {J : Type} (run : J → Result (List (Nat × Array U8 N))) :
    List (U64 × J) → Result (List (List (Nat × Array U8 N)))
  | [] => ok []
  | (_,job)::tail => do
    let head ← run job
    let rest ← traces run tail
    ok (head::rest)

theorem traces_length {N : Usize} {J : Type} (run : J → Result (List (Nat × Array U8 N)))
    (jobs : List (U64 × J)) (physical : List (List (Nat × Array U8 N))) (ready : traces run jobs=ok physical) :
    physical.length=jobs.length := by
  induction jobs generalizing physical with
  | nil => simp [traces] at ready; simp [←ready]
  | cons job tail ih =>
    cases head : run job.2 <;> cases rest : traces run tail <;>
      simp [traces,head,rest,bind_ok] at ready
    subst physical
    simp [ih _ rest]

theorem traces_lookup {N : Usize} {J : Type} (run : J → Result (List (Nat × Array U8 N)))
    (jobs : List (U64 × J)) (physical : List (List (Nat × Array U8 N))) (ready : traces run jobs=ok physical)
    (i : Nat) (row : U64 × J) (lookup : jobs[i]?=some row) :
    ∃ ws, physical[i]?=some ws ∧ run row.2=ok ws := by
  induction jobs generalizing physical i with
  | nil => simp at lookup
  | cons job tail ih =>
    cases head : run job.2 <;> cases rest : traces run tail <;>
      simp [traces,head,rest,bind_ok] at ready
    subst physical
    cases i with
    | zero => simp_all
    | succ i => exact ih _ rest i lookup

theorem traces_spec {N : Usize} {J : Type} (run : J → Result (List (Nat × Array U8 N)))
    (slots : U64 × J → List Nat) (value : Nat → Spec.Bytes) (sorted : List (U64 × J))
    (correct : ∀ row ∈ sorted, run row.2 ⦃ writes => writes.map byteEntry=(slots row).map fun i => (i,value i) ⦄) :
    traces run sorted ⦃ physical => physical.map (List.map byteEntry)=
      (sorted.map slots).map (List.map (fun i => (i,value i))) ⦄ := by
  induction sorted with
  | nil => simp [traces]
  | cons head tail ih =>
    unfold traces
    step with correct head (by simp) as ⟨first,firstEq⟩
    step with ih (fun row mem => correct row (by simp [mem])) as ⟨rest,restEq⟩
    simp [firstEq,restEq]

def AuthReads {N : Usize} (P : Spec.Params) (sk pk : Spec.Bytes) (tree leaf : Nat) (hp : U32)
    (layers : Nat) (cells : Nat → Option (Array U8 N)) : Prop :=
  ∀ room : layers*hp.val≤Usize.max, ∀ (j : Usize), j.val<layers → ∀ init : alloc.vec.Vec U8,
    init.length+hp.val*N.val≤Usize.max →
    ParallelCachedAuthRead.copy ⟨0#u32,hp⟩ hp (tableView cells 0 (layers*hp.val) room) init j
      ⦃ out => bytes out.val=bytes init.val ++ (List.range hp.val).flatMap
        (fun h => xmssValue P sk pk tree leaf (j.val*hp.val+h)) ⦄

theorem published_root {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (r : Array U8 N) (hit : Option (List Spec.Bytes)) (active cap stride : Usize) (cut : U32)
    (levels : activeLayers (paramsS (toSlhParams p)) hit=active.val)
    (split : cut.val≤p.a.val) (strideEq : stride.val=p.a.val+1) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decoded : ∀ t<digits.length, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!) :
    let base := active.val*p.hp.val
    let countF := p.k.val*(1+p.a.val)
    let P := paramsS (toSlhParams p)
    let pub := bytes seed.pk_seed.val
    let a := adrsS (toSlhAdrs addr)
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pub a
    (do let layers ← build_layers p tree leaf
        let jobs ← build p active cap stride cut digits
        ok (layers,jobs)) ⦃ (layers,jobs) => ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
      traces (ticket p layers sk seed addr stride base) sorted ⦃ physical =>
        (physical.flatten.map Prod.fst).Perm (List.range (base+countF)) ∧
        BoundedQueue physical ∧
        ∀ {workers st}, Reach physical workers st → 0<workers → (¬∃ next, Step physical st next) →
          AuthReads P (bytes sk.val) pub tree.val leaf.val p.hp active.val st.cells ∧
          ∀ room : countF≤Usize.max, forestRoot (.sha2 seed) p md addr r (tableView st.cells base countF room)
            ⦃ out => bytes out.1.val=bytes r.val ++ fors ∧ bytes out.2.val=Spec.forsPkFromSig P fors (bytes md.val) pub a ⦄ ⦄ ⦄ := by
  intro base countF P pub a fors
  have depth : active.val≤p.d.val := by rw [←levels]; exact Nat.sub_le _ _
  have bounded (i) (live : i<digits.length) : digits.val[i]!.val<2^p.a.val := by
    rw [decoded i live];exact Spec.base2b_getElem!_lt _ _ _ _ (count ▸ live)
  step with layer_table p pn.valid.hp_le tree leaf as ⟨layers,table⟩
  step with sorted_ownership p pn active cap stride cut digits depth split strideEq count bounded as ⟨jobs,entries,geometry⟩
  intro sorted perm
  let slotList := fun row => slots base p.a.val (view row)
  let value := desired P (bytes md.val) (bytes sk.val) pub a tree.val leaf.val hit
  apply WP.spec_mono (traces_spec _ slotList value sorted (fun (w,job) live =>
    ticket_writes p pn md sk seed hs addr tree leaf leafBound layers table active.val cut.val depth split hit
      levels stride strideEq digits count decoded w job (sorted_ticket split entries perm live)))
  intro physical packed
  let plan := sorted.map slotList
  have cover : plan.flatten.Perm (List.range (base+p.k.val*(1+p.a.val))) := by
    simpa [plan,slotList,List.flatMap_def,base,Nat.add_comm 1] using geometry sorted perm
  obtain ⟨len,slotsCover,indexed⟩ := checked_ledger physical plan value _ packed cover
  have owns := slotsCover.nodup_iff.mpr List.nodup_range
  have geo : plan.flatten.Perm (List.range (activeLayers P hit*P.hp+P.k*(1+P.a))) := by
    simpa [P,levels,base] using cover
  have nonempty : ∀ row∈plan, row≠[] := by
    intro row mem
    obtain ⟨job,_,rfl⟩ := List.mem_map.mp mem
    dsimp only [slotList]
    cases h : view job <;> simp [h,slots]
  have limit : base+p.k.val*(1+p.a.val)≤723 := by
    simpa only [base,Nat.add_comm 1] using cached_slot_bound p pn active.val depth
  refine ⟨slotsCover,checked_queue_bound physical plan value _ packed cover nonempty limit,?_⟩
  intro workers st reach pos stopped
  constructor
  · intro enough j live init capacity
    have enough' : activeLayers P hit*P.hp≤Usize.max := by simpa [P,levels] using enough
    have h := physical_auth P (bytes md.val) (bytes sk.val) pub a tree.val leaf.val hit plan physical len
      owns reach pos stopped geo indexed enough' p.hp rfl j (by simpa [P,levels] using live) init capacity
    simpa only [P,levels,paramsS_hp] using h
  intro room
  have root := physical_root (.sha2 seed) hs p pn md digestSize (bytes sk.val) addr tree.val leaf.val hit
    plan r physical len owns reach pos stopped room
    (by simpa [ForestSeed.param,levels,base] using cover) indexed
  simpa only [ForestSeed.param,ForestSeed.public,levels,paramsS_hp,base,countF,fors,P,pub,a] using root

end CacheopsRust.cache.parallelSign.sha2Plan
