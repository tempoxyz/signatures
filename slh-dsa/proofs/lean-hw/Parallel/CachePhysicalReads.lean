import Parallel.CacheForestRoot

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open ParallelCached ParallelCached.Tickets

def byteEntry (x : Nat × Array U8 N) := (x.1,bytes x.2.val)

def BoundedQueue {A : Type} (tickets : List (List A)) : Prop :=
  (∀ writes∈tickets, writes≠[]) ∧ tickets.flatten.length≤723

theorem cached_slot_bound {N : Usize} (p : CacheopsRust.params.Params) (pn : PN (CacheopsRust.toSlhParams p) N)
    (layers : Nat) (depth : layers≤p.d.val) :
    layers*p.hp.val+p.k.val*(p.a.val+1)≤723 := by
  have xmss : layers*p.hp.val≤22*9 :=
    Nat.mul_le_mul (depth.trans pn.valid.d_le) pn.valid.hp_le
  have fors : p.k.val*(p.a.val+1)≤35*15 :=
    Nat.mul_le_mul pn.valid.k_le (Nat.add_le_add_right pn.valid.a_le 1)
  omega

theorem checked_queue_bound {N : Usize} (physical : List (List (Nat × Array U8 N)))
    (plan : List (List Nat)) (value : Nat → Spec.Bytes) (limit : Nat)
    (packed : physical.map (List.map byteEntry)=plan.map (List.map fun i => (i,value i)))
    (cover : plan.flatten.Perm (List.range limit))
    (nonempty : ∀ writes∈plan, writes≠[]) (bound : limit≤723) : BoundedQueue physical := by
  constructor
  · intro writes member empty
    have mapped := List.mem_map_of_mem (f:=List.map byteEntry) member
    rw [packed] at mapped
    obtain ⟨slots,mem,zero⟩ := List.mem_map.mp mapped
    exact nonempty slots mem (by simpa [empty] using zero)
  · have flat := congrArg (fun xs : List (List (Nat × Spec.Bytes)) => xs.flatten.length) packed
    have sized : physical.flatten.length=plan.flatten.length := by
      simpa only [←List.map_flatten,List.length_map] using flat
    simpa [sized,cover.length_eq] using bound

/-- The typed ledger has the checked ownership and bytes when its per-ticket
projection agrees with the planned physical slots. -/
theorem checked_ledger {N : Usize} (physical : List (List (Nat × Array U8 N)))
    (plan : List (List Nat)) (value : Nat → Spec.Bytes) (limit : Nat)
    (packed : physical.map (List.map byteEntry)=plan.map (List.map fun i => (i,value i)))
    (cover : plan.flatten.Perm (List.range limit)) :
    physical.length=plan.length ∧ (physical.flatten.map Prod.fst).Perm (List.range limit) ∧
      (∀ i<plan.length, (writes physical i).map byteEntry=planWrites plan (fun _ => value) i) := by
  have len : physical.length=plan.length := by simpa using congrArg List.length packed
  have flat : physical.flatten.map Prod.fst=plan.flatten := by
    have h := congrArg (fun xs : List (List (Nat × Spec.Bytes)) => xs.flatten.map Prod.fst) packed
    simpa [List.map_flatten,List.map_map,Function.comp_def,byteEntry] using h
  refine ⟨len,flat ▸ cover,?_⟩
  intro i live
  have h := congrArg (fun xs : List (List (Nat × Spec.Bytes)) => xs[i]?) packed
  simpa [writes,planWrites,List.getElem?_map,List.getElem?_eq_getElem live,
    List.getElem?_eq_getElem (len.symm ▸ live)] using h

theorem project_run {N n t} (actual : Nat → List (Nat × Array U8 N))
    (model : Nat → List (Nat × Spec.Bytes)) (agrees : ∀ i<n, (actual i).map byteEntry=model i)
    {pending cells} (run : Run n actual t pending cells) :
    Run n model t (pending.map byteEntry) (fun j => (cells j).map (fun a => bytes a.val)) := by
  induction run with
  | start => exact .start
  | claim _ live ih =>
    rw [List.map_append,agrees _ live]
    exact .claim ih live
  | @publish ticket before after cells slot value _ empty ih =>
    simp only [List.map_append,List.map_cons] at ih ⊢
    have no : (cells slot).map (fun a => bytes a.val)=none := by rw [empty];rfl
    have update : (fun j => (if j=slot then some value else cells j).map (fun a => bytes a.val)) =
        (fun j => if j=slot then some (bytes value.val) else (cells j).map (fun a => bytes a.val)) := by
      funext j
      by_cases eq : j=slot <;> simp [eq]
    rw [update]
    exact .publish ih no

/-- Recover the post-join physical vector at an offset from the typed worker
heap, including empty cells if the same view is taken before completion. -/
def tableView (cells : Nat → Option (Array U8 N)) (base count : Nat) (room : count≤Usize.max) :=
  alloc.vec.Vec.from ((List.range count).map (fun i => cells (base+i))) (by simpa using room)

theorem tableView_reads (cells : Nat → Option (Array U8 N)) (base count : Nat) (room : count≤Usize.max) :
    TableAt (tableView cells base count room) base (fun j => (cells j).map (fun a => bytes a.val)) := by
  intro i inside
  have ok : i<count := by simpa [tableView,alloc.vec.Vec.length,alloc.vec.Vec.from_val] using inside
  have live : i<(List.range count).length := by simpa using ok
  simp [tableView,alloc.vec.Vec.from_val,List.getElem?_eq_getElem live]


/-- A maximal trace with typed OnceLock payloads supplies both the joined
byte ledger and the exact table observed by the extracted FORS reader. -/
theorem physical_root {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : CacheopsRust.params.Params) (pn : PN (CacheopsRust.toSlhParams p) N) (md : Slice U8)
    (digestSize : md.length=(p.k.val*p.a.val+7)/8) (sk : Spec.Bytes) (a : CacheopsRust.address.Adrs)
    (tree leaf : Nat) (hit : Option (List Spec.Bytes)) (jobs : List (List Nat)) (r : Array U8 N)
    (physical : List (List (Nat × Array U8 N))) (length : physical.length=jobs.length)
    (owns : (physical.flatten.map Prod.fst).Nodup) {workers st} (run : Reach physical workers st)
    (positive : 0<workers) (stopped : ¬∃ next, Step physical st next) :
    let P := s.param p
    let pub := bytes s.public.val
    let address := adrsS (CacheopsRust.toSlhAdrs a)
    let base := activeLayers P hit*P.hp
    let count := p.k.val*(1+p.a.val)
    let fors := Spec.forsSign P (bytes md.val) sk pub address
    ∀ room : count≤Usize.max, jobs.flatten.Perm (List.range (base+P.k*(1+P.a))) →
      (∀ i<jobs.length, (writes physical i).map byteEntry =
        planWrites jobs (fun _ => desired P (bytes md.val) sk pub address tree leaf hit) i) →
      forestRoot s p md a r (tableView st.cells base count room) ⦃ out =>
        bytes out.1.val=bytes r.val ++ fors ∧ bytes out.2.val=Spec.forsPkFromSig P fors (bytes md.val) pub address ⦄ := by
  intro P pub address base count fors room geometry correct
  have joined := (maximal_join run positive owns stopped).2.2
  rw [length] at joined
  have projected := project_run (writes physical) _ correct joined
  apply forest_root_fips s validSeed p pn md digestSize sk a tree leaf hit jobs _ r _ geometry projected
  · exact tableView_reads st.cells base count room
  · simp [tableView,alloc.vec.Vec.length,alloc.vec.Vec.from_val,count]

/-- Every lower hypertree layer reads the same typed terminal heap as FORS.
The copy appends exactly the sibling nodes for the chosen XMSS leaf. -/
theorem physical_auth {N : Usize} (p : Spec.Params) (md sk pub : Spec.Bytes) (a : Spec.Adrs)
    (tree leaf : Nat) (hit : Option (List Spec.Bytes)) (jobs : List (List Nat))
    (physical : List (List (Nat × Array U8 N))) (length : physical.length=jobs.length)
    (owns : (physical.flatten.map Prod.fst).Nodup) {workers st} (run : Reach physical workers st)
    (positive : 0<workers) (stopped : ¬∃ next, Step physical st next)
    (geometry : jobs.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (correct : ∀ i<jobs.length, (writes physical i).map byteEntry =
        planWrites jobs (fun _ => desired p md sk pub a tree leaf hit) i)
    (room : activeLayers p hit*p.hp≤Usize.max) (hp : U32) (height : hp.val=p.hp)
    (j : Usize) (layer : j.val<activeLayers p hit) (init : alloc.vec.Vec U8)
    (capacity : init.length+hp.val*N.val≤Usize.max) :
    ParallelCachedAuthRead.copy ⟨0#u32,hp⟩ hp (tableView st.cells 0 (activeLayers p hit*p.hp) room) init j
      ⦃ out => bytes out.val=bytes init.val ++ (List.range hp.val).flatMap
        (fun h => xmssValue p sk pub tree leaf (j.val*p.hp+h)) ⦄ := by
  have joined := (maximal_join run positive owns stopped).2.2
  rw [length] at joined
  exact joined_auth p md sk pub a tree leaf hit jobs hp height j layer _ init
    (by simp [tableView,alloc.vec.Vec.length,alloc.vec.Vec.from_val]) capacity geometry
    (project_run (writes physical) _ correct joined) (tableView_reads st.cells 0 (activeLayers p hit*p.hp) room)

end slhdsa.ParallelCachedRead
