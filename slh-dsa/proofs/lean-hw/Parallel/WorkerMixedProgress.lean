import Parallel.WorkerMixedCallback

open Aeneas Aeneas.Std Result ControlFlow Aeneas.Data.Coinductive
open ParallelWorkerRuntime ParallelWorkerHeap ParallelWorkerInterleave ParallelDispatchWrites
open ParallelWorkerCounterSafety
namespace ParallelPhaseOne.Mixed

variable {N : Usize} {J : Type}

/-- Run the complete ordered stores of a heterogeneous job without disturbing
any other physical slot or changing any counter. -/
private theorem submit (p : Plan N J) (next : Bool → Program (Shared N) Unit)
    (peers : List (Program (Shared N) Unit)) (xs : List (Publication N)) (h : Shared N)
    (unique : (xs.map Publication.key).Nodup) (free : ∀ w∈xs,h.cells w.key=none) :
    ∃ t, Steps h (throughWait (prepend xs p.counter) next::peers) t (throughWait p.counter next::peers) ∧
      t.counts=h.counts ∧ ∀ k, k∉xs.map Publication.key → t.cells k=h.cells k := by
  induction xs generalizing h with
  | nil => exact ⟨h,.refl,rfl,fun _ _ => rfl⟩
  | cons w ws ih =>
    have vacant := free w List.mem_cons_self
    have distinct := List.nodup_cons.mp unique
    have keeps (k : Key) (ne : w.key≠k) : (put w.key w.value h).cells k=h.cells k := by
      simpa [put,slot,vacant] using ParallelWorkerHeap.frame h.toHeap k w.key ne w.value
    have counts : (put w.key w.value h).counts=h.counts := by simp [put,slot,vacant,write]
    have step := (writing_step p w ws h).continuation (fun _ => afterWait next) [] peers
    simp only [vacant,Option.isNone_none,ite_true,List.nil_append] at step
    obtain ⟨t,after,same,unchanged⟩ := ih (put w.key w.value h) distinct.2 (by
      intro v hv
      rw [keeps v.key (by intro eq;apply distinct.1;rw [eq];exact List.mem_map_of_mem hv)]
      exact free v (List.mem_cons_of_mem _ hv))
    refine ⟨t,step.single.trans after,same.trans counts,?_⟩
    intro k outside
    have sep : k≠w.key ∧ k∉ws.map Publication.key := by simpa using outside
    exact (unchanged _ sep.2).trans (keeps _ (Ne.symm sep.1))

/-- Execute a worker from an arbitrary queue offset while the other
callback frames remain available to the scheduler. -/
theorem executeTickets {p : Plan N J} (d : Dispatch p) (next : Bool → Program (Shared N) Unit)
    (stable : ∀ i,StableReceipt (d.jobAt i).receipt ())
    (unique : ∀ i,((d.writes i).map Publication.key).Nodup)
    (apart : ∀ i j : Fin p.total.val, i.val<j.val → List.Disjoint ((d.writes i).map Publication.key) ((d.writes j).map Publication.key))
    (i : Nat) (h : Shared N) (peers : List (Program (Shared N) Unit))
    (live : i<p.total.val) (issue : h.counts .phase1Next=i) (completed : h.counts .phase1Done=i)
    (free : ∀ j : Fin p.total.val, i≤j.val → ∀ w∈d.writes j,h.cells w.key=none) :
    ∃ t, Steps h (throughWait p.worker next :: peers) t (throughWait p.reducing next :: peers) ∧
      t.counts .phase1Done=p.total.val := by
  let idx : Fin p.total.val := ⟨i,live⟩
  let job := p.jobs.val[i]'(by change i<p.jobs.length;rw [d.size];exact live)
  have total : p.total.val<2^System.Platform.numBits := p.total.bv.isLt
  have atIndex : (oldTicket h .phase1Next).val=i := (current_ticket h .phase1Next (by omega)).trans issue
  have read : p.jobs.val[(oldTicket h .phase1Next).val]?=some job := by rw [atIndex];exact List.getElem?_eq_getElem _
  let begun := increment h .phase1Next 1#usize
  have fetched := (fetch_job p h [] job read).continuation (fun _ => afterWait next) [] peers
  have actual : (p.dispatch job >>= fun () => p.counter) = prepend (d.writes idx) p.counter := by
    rw [d.same]
    change ((d.jobAt idx).live.raw >>= _) = _
    rw [d.success idx (stable idx),prepend_bind,pure_bind]
  rw [actual] at fetched
  obtain ⟨mid,wrote,counts,others⟩ := submit p next peers _ begun (unique idx) (free idx (Nat.le_refl _))
  have before : mid.counts .phase1Done=i := by rw [counts];exact completed
  have issued : mid.counts .phase1Next=i+1 := by
    rw [counts,show begun.counts .phase1Next=h.counts .phase1Next+1 from increment_exact _ _ (by omega),issue]
  obtain ⟨n,ret,nv⟩ := completed_add (h:=mid) (total:=p.total) (by omega)
  let after := increment mid .phase1Done 1#usize
  have value : after.counts .phase1Done=i+1 := (increment_exact _ _ (by omega)).trans (by rw [before])
  have counted := (finished_job p mid [] n ret).continuation (fun _ => afterWait next) [] peers
  have beginning := fetched.single.trans wrote
  by_cases last : i+1=p.total.val
  · have eq : n=p.total := UScalar.eq_of_val_eq (by omega)
    have turn : Steps mid (throughWait p.counter next::peers) after (throughWait p.reducing next::peers) := by
      simpa only [eq,ite_true,throughWait,List.nil_append,after] using counted.single
    exact ⟨after,beginning.trans turn,value.trans last⟩
  · have ne : n≠p.total := by intro eq;rw [eq] at nv;omega
    have turn : Steps mid (throughWait p.counter next::peers) after (throughWait p.worker next::peers) := by
      simpa only [ne,ite_false,throughWait,List.nil_append] using counted.single
    obtain ⟨t,rest,done⟩ := executeTickets d next stable unique apart (i+1) after peers (by omega) issued value (by
      intro j ongoing w mem
      have other : w.key∉(d.writes idx).map Publication.key :=
        fun clash => apart idx j (by change i<_;omega) clash (List.mem_map_of_mem mem)
      exact (others _ other).trans (free j (by omega) w mem))
    exact ⟨t,(beginning.trans turn).trans rest,done⟩
termination_by p.total.val-i

/-- At least one schedule reaches the last-finisher cut. A worker may
execute arbitrary multi-store jobs while the remaining workers are idle.
No assumption about a completed callback appears in this theorem. -/
theorem reachableCut {p : Plan N J} (d : Dispatch p) (next : Bool → Program (Shared N) Unit)
    (stable : ∀ i,StableReceipt (d.jobAt i).receipt ())
    (unique : ∀ i,((d.writes i).map Publication.key).Nodup)
    (apart : ∀ i j : Fin p.total.val, i.val<j.val → List.Disjoint ((d.writes i).map Publication.key) ((d.writes j).map Publication.key))
    (workers : Nat) (positive : 0<p.total.val) (active : 0<workers)
    (room : p.total.val+workers<2^System.Platform.numBits) :
    ∃ mid threads, Steps (fresh N) (List.replicate workers (throughWait p.worker next)) mid threads ∧
      ReadyAt (throughWait · next) d mid threads := by
  cases workers with
  | zero => omega
  | succ n =>
    let peers := List.replicate n (throughWait p.worker next)
    obtain ⟨endHeap,ran,paid⟩ := executeTickets d next stable unique apart 0 (fresh N) peers positive rfl rfl
      (by intro _ _ _ _;rfl)
    rw [←List.replicate_succ] at ran
    obtain pending|cut := reflectMap d (throughWait · next) (fun h s => wait_projection next h s)
      positive room ran
    · obtain ⟨_,_,_,_,_,_,below,_⟩ := pending
      omega
    · obtain ⟨mid,threads,before,ready,_⟩ := cut
      exact ⟨mid,threads,before,ready⟩

/-- A duplicate-free projection of the actual queue suffices for all
within-ticket and cross-ticket checks, even if the projection itself can
map two keys to the same number. -/
theorem reachableOfQueue {p : Plan N J} (d : Dispatch p) (next : Bool → Program (Shared N) Unit)
    (stable : ∀ i,StableReceipt (d.jobAt i).receipt ())
    (fields : J → List Nat) (address : Key → Nat)
    (physical : ∀ i : Fin p.total.val, ((d.writes i).map Publication.key).map address =
      fields (p.jobs.val[i.val]'(by change i.val<p.jobs.length;rw [d.size];exact i.isLt)))
    (unique : (p.jobs.val.flatMap fields).Nodup)
    (workers : Nat) (positive : 0<p.total.val) (active : 0<workers)
    (room : p.total.val+workers<2^System.Platform.numBits) :
    ∃ mid threads, Steps (fresh N) (List.replicate workers (throughWait p.worker next)) mid threads ∧
      ReadyAt (throughWait · next) d mid threads := by
  have parts := List.pairwise_flatMap.mp unique
  apply reachableCut d next stable _ _ workers positive active room
  · intro i
    have chunk := parts.1 _ (List.getElem_mem (show i.val<p.jobs.length from by rw [d.size];exact i.isLt))
    rw [←physical i] at chunk
    exact (List.pairwise_map.mp chunk).imp (fun neq eq => neq (congrArg address eq))
  · intro i j order k first second
    have inI : i.val<p.jobs.length := by rw [d.size];exact i.isLt
    have inJ : j.val<p.jobs.length := by rw [d.size];exact j.isLt
    have both := List.pairwise_iff_getElem.mp parts.2 i.val j.val inI inJ order
    have x : address k ∈ fields p.jobs.val[i.val] := physical i ▸ List.mem_map_of_mem first
    have y : address k ∈ fields p.jobs.val[j.val] := physical j ▸ List.mem_map_of_mem second
    exact both _ x _ y rfl

end ParallelPhaseOne.Mixed
