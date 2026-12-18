import Parallel.CacheArmDispatchStack
import Parallel.LinkedWorkerCut
import Parallel.CacheArmSlotPublication

namespace ParallelCached.ArmBusy
open ParallelPool.Borrow slhdsa.LinkedWorkerCut
variable {n : Nat} (raw : Writes n Unit) (graph : FrameId → List DispatchEdge)

def visits (frame site : Nat) (steps : List (Nat × Nat × Nat)) : List Nat :=
  steps.filterMap fun (t,id,pc) => if id = frame ∧ pc = site then some t else none

private theorem visits_cons (id site t who pc : Nat) (steps : List (Nat × Nat × Nat)) :
    visits id site ((t,who,pc)::steps) =
      if who=id ∧ pc=site then t::visits id site steps else visits id site steps := by
  by_cases yes : who=id ∧ pc=site <;> simp [visits,yes]

abbrev flow (graph : List DispatchEdge) := graph.map (fun edge => (edge.1,edge.2.2))

theorem StackRun.site_count (run : StackRun raw graph thread s) (site id : Nat) :
    Counted (flow (graph (thread,id))) site 0 (s.frame id).pc (visits id site s.steps).length := by
  induction run with
  | start => exact .start
  | enter _ _ ih | leave _ _ _ ih | skip _ _ ih => exact ih
  | @edge s who tail tag dest _ _ taken _ _ ih | @store s who tail dest _ _ _ taken _ _ ih =>
    by_cases same : who = id
    · subst who
      have edge : ((s.frame id).pc,dest) ∈ flow (graph (thread,id)) := List.mem_map.mpr ⟨_,taken,rfl⟩
      have next := ih.step edge
      by_cases tagged : (s.frame id).pc = site <;>
        simpa [StackState.edge,StackState.store,visits_cons,tagged] using next
    · simpa [StackState.edge,StackState.store,visits_cons,same,Ne.symm same,Function.update_of_ne] using ih

theorem StackRun.positions (run : StackRun raw graph thread s) :
    (s.steps.map Prod.fst).Nodup ∧ ∀ step ∈ s.steps, step.1 < s.time := by
  induction run with
  | start => simp [StackState.start]
  | enter _ _ ih | leave _ _ _ ih | skip _ _ ih =>
    exact ⟨ih.1,fun step h => Nat.lt_succ_of_lt (ih.2 step h)⟩
  | @edge s who tail tag dest _ _ taken _ _ ih | @store s who tail dest _ _ _ taken _ _ ih =>
    have fresh : s.time ∉ s.steps.map Prod.fst := by
      intro mem
      obtain ⟨step,old,eq⟩ := List.mem_map.mp mem
      exact (ne_of_lt (ih.2 step old)) eq
    refine ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,?_⟩
    intro step present
    rcases List.mem_cons.mp present with rfl|old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih.2 step old)

theorem StackRun.unique_site (run : StackRun raw graph thread s)
    (one : t ∈ visits f pc s.steps) (two : t ∈ visits h ip s.steps) : f=h ∧ pc=ip := by
  have member {k p} (hit : t ∈ visits k p s.steps) : (t,k,p) ∈ s.steps := by
    obtain ⟨⟨u,id,atPC⟩,inside,tag⟩ := List.mem_filterMap.mp hit
    dsimp at tag
    split at tag <;> simp_all
  have injective := List.inj_on_of_nodup_map (run.positions raw graph).1 (member one) (member two) rfl
  simpa using injective

/-- Read the frame's swaps in execution order. Event identities come from
    instruction positions in the issuing thread, independent of slot rank. -/
def swapEvents (s : StackState n) (id site : Nat) (atTime : Nat → E) : List E :=
  (visits id site s.steps).reverse.map atTime

/-- An observed pending write on the issuing thread determines its dynamic
    frame and its exchange index, including in a partially published prefix. -/
theorem StackRun.publication_owner (run : StackRun raw graph thread s) (atTime : Nat → E)
    (position : E → Nat) (records : ∀ t id, (t,id,site) ∈ s.steps → position (atTime t) = t)
    (emitted : (t,f,site) ∈ s.steps) :
    ∃! pair : Nat × Nat, (swapEvents s pair.1 site atTime)[pair.2]? = some (atTime t) := by
  have visit_iff {id time} : time ∈ visits id site s.steps ↔ (time,id,site) ∈ s.steps := by
    constructor
    · intro hit
      obtain ⟨⟨u,frame,pc⟩,inside,tag⟩ := List.mem_filterMap.mp hit
      dsimp at tag
      split at tag <;> simp_all
    · intro hit
      exact List.mem_filterMap.mpr ⟨_,hit,by simp⟩
  have time_correct {time id} (inside : time ∈ visits id site s.steps) :
      position (atTime time) = time :=
    records time id (visit_iff.mp inside)
  have listed : atTime t ∈ swapEvents s f site atTime :=
    List.mem_map.mpr ⟨t,List.mem_reverse.mpr (visit_iff.mpr emitted),rfl⟩
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp listed
  refine ⟨(f,i),hit,?_⟩
  rintro ⟨h,j⟩ other
  have otherMem := List.mem_iff_getElem?.mpr ⟨_,other⟩
  obtain ⟨u,member,same⟩ := List.mem_map.mp otherMem
  have uh := List.mem_reverse.mp member
  have tu := time_correct (visit_iff.mpr emitted)
  have ut : u=t := (time_correct uh).symm.trans ((congrArg position same).trans tu)
  subst u
  obtain ⟨rfl,_⟩ := run.unique_site raw graph uh (visit_iff.mpr emitted)
  have unique : (visits h site s.steps).Nodup := by
    have sub : (visits h site s.steps).Sublist (s.steps.map Prod.fst) := by
      generalize s.steps = rows
      induction rows with
      | nil => exact .slnil
      | cons step rows ih =>
        rcases step with ⟨v,k,pc⟩
        rw [visits_cons]
        split
        · exact .cons_cons _ ih
        · exact .cons _ ih
    exact (run.positions raw graph).1.sublist sub
  have eventsUnique : (swapEvents s h site atTime).Nodup :=
    List.Nodup.map_on (fun x mx y my eq =>
      (time_correct (List.mem_reverse.mp mx)).symm.trans ((congrArg position eq).trans (time_correct (List.mem_reverse.mp my)))) (List.nodup_reverse.mpr unique)
  obtain ⟨jl,jval⟩ := List.getElem?_eq_some_iff.mp other
  obtain ⟨il,ival⟩ := List.getElem?_eq_some_iff.mp hit
  have indices := eventsUnique.get_inj_iff.mp (show _ = _ from jval.trans ival.symm)
  exact Prod.ext rfl (congrArg (fun v : Fin (swapEvents s h site atTime).length => v.val) indices)

/-- Decode the rf source of an observed pending slot all the way to the
    issuing frame and its captured helper. No publication exists in another
    frame's log, even if that frame published to the same slot earlier. -/
theorem StackRun.observed_publication (run : StackRun raw graph thread s)
    (atTime : Nat → E) (position : E → Nat)
    (records : ∀ u id, (u,id,site) ∈ s.steps → position (atTime u) = u)
    (emitted : (t,f,site) ∈ s.steps)
    (loopRun : ArmCoherence.SwapRun vector address base helpers cursor remaining (swapEvents s f site atTime))
    (slots : List ArmCoherence.Word) (success : ArmCoherence.Word → Bool) (limit : Nat) (unique : slots.Nodup)
    (size : helpers = (ParallelPool.SlotRouting.issuedSlots limit slots (ParallelPool.SlotRouting.spawnedSlots success slots)).length)
    (handles : ∀ (i : Nat) (hi : i < helpers), vector (base + BitVec.ofNat 64 (i*8)) =
      (ParallelPool.SlotRouting.issuedSlots limit slots (ParallelPool.SlotRouting.spawnedSlots success slots))[i]'(size ▸ hi))
    (worker : Fin helpers) (observed : address (atTime t) =
      (ParallelPool.SlotRouting.issuedSlots limit slots (ParallelPool.SlotRouting.spawnedSlots success slots))[worker.val]'(size ▸ worker.isLt) + 128) :
    ∀ frame index, (swapEvents s frame site atTime)[index]? = some (atTime t) ↔
      frame = f ∧ index = worker.val := by
  have mem : atTime t ∈ swapEvents s f site atTime := by
    apply List.mem_map.mpr
    refine ⟨t,List.mem_reverse.mpr ?_,rfl⟩
    exact List.mem_filterMap.mpr ⟨_,emitted,by simp⟩
  have hit := loopRun.observed_event slots success limit unique size handles worker mem observed
  obtain ⟨only,_,uniq⟩ := run.publication_owner raw graph atTime position records emitted
  intro frame index
  constructor
  · intro other
    have eq := (uniq (frame,index) other).trans (uniq (f,worker.val) hit).symm
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨rfl,rfl⟩
    exact hit

end ParallelCached.ArmBusy
