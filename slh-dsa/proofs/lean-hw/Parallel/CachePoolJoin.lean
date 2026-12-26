import Parallel.CacheRuntime
import Parallel.CacheSortDriver
import Parallel.OnceRead
import Parallel.PoolCellLog
import Parallel.PoolBlockLog
import Parallel.PoolFiniteExit
import Parallel.PoolFairDispatch
import Parallel.PoolJoinHandoff
import Parallel.PoolRetirementProgress
import Parallel.WorkerJoinedPool

open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive
namespace CacheopsRust.cache.parallelSign
open ParallelCached.Tickets ParallelWorkerInterleave
open slhdsa.ParallelKeygenHost (PoolOutcome participants)

structure CachePoolHeap (N : Usize) where
  counter : Nat
  cells : Nat → Option (Array U8 N)

namespace CachePoolHeap

variable {N : Usize}
abbrev Writes (N : Usize) := List (Nat × Array U8 N)

def start : CachePoolHeap N := ⟨0,fun _ => none⟩

/-- View the physical arrays as the callback's contiguous ticket destinations.
The flag and payload maps are relative to each cell in its own allocation. -/
def ofPublication (counter xmss fors : Nat)
    (layout : Bool → Nat → ParallelOnceRead.Layout)
    (flag : Bool → Nat → Nat → Nat) (payload : Bool → Nat → Nat → Array U8 N) : CachePoolHeap N :=
  let cell := fun isFors i =>
    (ParallelOnceRead.getRef (layout isFors i) (flag isFors i)).map (payload isFors i)
  ⟨counter, fun i => if i < xmss then cell false i
    else if i < xmss+fors then cell true (i-xmss) else none⟩

theorem publication_start (xmss fors : Nat) (layout : Bool → Nat → ParallelOnceRead.Layout)
    (flag : Bool → Nat → Nat → Nat) (payload : Bool → Nat → Nat → Array U8 N)
    (xmssEmpty : ∀ i < xmss, flag false i (layout false i).flag = 3)
    (forsEmpty : ∀ i < fors, flag true i (layout true i).flag = 3) :
    ofPublication 0 xmss fors layout flag payload = start := by
  apply congrArg (CachePoolHeap.mk 0)
  funext i
  by_cases hx : i < xmss
  · simp [hx, ParallelOnceRead.get_empty _ _ (xmssEmpty i hx)]
  by_cases hf : i < xmss+fors
  · have inside : i-xmss < fors := by omega
    simp [hx, hf, ParallelOnceRead.get_empty _ _ (forsEmpty _ inside)]
  · simp [hx, hf]

namespace PostJoin
open ParallelPool.Borrow

/-- Publication events are indexed by the flattened destination of this dispatch. -/
inductive Event where
  | pool (event : ParallelPool.Borrow.Event)
  | writePayload (slot : Nat)
  | complete (slot : Nat)
  | loadFlag (slot : Nat)
  | readPayload (slot : Nat)

inductive Setter (workers : Nat) where
  | caller
  | helper (index : Fin workers)

def Setter.callbackIndex : Setter workers → Nat
  | .caller => 0
  | .helper w => w.val+1

theorem Setter.of_index {i workers : Nat} (valid : i < workers+1) :
    ∃ setter : Setter workers, setter.callbackIndex = i := by
  cases i with
  | zero => exact ⟨.caller,rfl⟩
  | succ w => exact ⟨.helper ⟨w,by omega⟩,rfl⟩

theorem Setter.callbackIndex_injective : Function.Injective (@Setter.callbackIndex workers) := by
  intro a b same
  cases a <;> cases b <;> simp_all [Setter.callbackIndex,Fin.ext_iff]

inductive Dispatch where
  | direct
  | claimed (epochs : (e : Nat) → Epoch e) (epoch : Nat)

def Dispatch.workers : Dispatch → Nat
  | .direct => 0
  | .claimed epochs e => (epochs e).workers

def Dispatch.epoch : Dispatch → Nat
  | .direct => 0
  | .claimed _ e => e

def Dispatch.Coherence : Dispatch → Type
  | .direct => Unit
  | .claimed epochs _ => ParallelPool.Borrow.Coherent epochs

/-- The three flag modifications of a normally initialized cell are the initial
store, the successful claiming CAS and the completion exchange. Failed CAS
attempts and `get` do not modify this list. -/
def flagState {α : Type} (source : Fin 3) (value : α) : ParallelOnceRead.Uncontended α :=
  if source.val = 0 then .empty else if source.val = 1 then .running else .complete value

/-- A common happens-before graph for the borrowed pool and its cells. The
callback projection supplies the writer of each destination, and the machine
memory relation supplies the reads-from index and stable payload observation. -/
structure FlagObservation (dispatch : Dispatch)
    (cells : Nat → Option (Array U8 N)) (layout : Nat → ParallelOnceRead.Layout)
    (flag : Nat → Nat → Nat)
    (wrote : Nat → Array U8 N → Setter dispatch.workers → Prop) where
  order : Event → Event → Prop
  trans : ∀ {a b c}, order a b → order b c → order a c
  pool : ∀ {epochs e a b}, dispatch = .claimed epochs e → HB epochs a b → order (.pool a) (.pool b)
  storeBeforeComplete : ∀ i v, cells i = some v → order (.writePayload i) (.complete i)
  callerBeforeRead : ∀ i v, wrote i v .caller →
    order (.complete i) (.loadFlag i)
  helperBeforeDecrement : ∀ i v w, wrote i v (.helper w) →
    order (.complete i) (.pool (.decrement dispatch.epoch w))
  joinBeforeRead : ∀ i v w, wrote i v (.helper w) →
    order (.pool (.join dispatch.epoch)) (.loadFlag i)
  source : Nat → Fin 3
  observedFlag : ∀ i v, cells i = some v → flag i (layout i).flag = (flagState (source i) v).word
  writeRead : ∀ i v, cells i = some v → order (.complete i) (.loadFlag i) → 2 ≤ (source i).val
  loadBeforePayload : ∀ i v, cells i = some v → (source i).val = 2 → order (.loadFlag i) (.readPayload i)

structure Observation (dispatch : Dispatch)
    (cells : Nat → Option (Array U8 N)) (layout : Nat → ParallelOnceRead.Layout)
    (flag : Nat → Nat → Nat) (memory : Nat → Nat → Array U8 N)
    (wrote : Nat → Array U8 N → Setter dispatch.workers → Prop)
    extends FlagObservation dispatch cells layout flag wrote where
  singlePayload : ∀ i v, cells i = some v → order (.writePayload i) (.readPayload i) →
    memory i (layout i).payload = v

/-- The caller's own write is sequenced before its read. For any assigned
helper, its completion decrement belongs to the release sequence observed
by the terminal join load. Flag coherence then selects the sole complete
modification, and the payload write happens before the physical read. -/
theorem Observation.read_cell {dispatch cells layout flag memory wrote}
    (co : dispatch.Coherence) (obs : Observation (N:=N) dispatch cells layout flag memory wrote)
    {i v setter} (live : cells i = some v) (owner : wrote i v setter) :
    (ParallelOnceRead.getRef (layout i) (flag i)).map (memory i) = some v := by
  have complete : obs.order (.complete i) (.loadFlag i) := by
    cases setter with
    | caller => exact obs.callerBeforeRead i v owner
    | helper w =>
      cases dispatch with
      | direct => exact Fin.elim0 w
      | claimed epochs e =>
        have seq := coherent_counter_source epochs co e w w.isLt
        exact obs.trans (obs.helperBeforeDecrement i v w owner)
          (obs.trans (obs.pool rfl (.single (.sequenceAcquire e w seq))) (obs.joinBeforeRead i v w owner))
  have lower := obs.writeRead i v live complete
  have upper := (obs.source i).isLt
  have selected : (obs.source i).val = 2 := by omega
  have flagComplete : flag i (layout i).flag = (ParallelOnceRead.Uncontended.complete v).word := by
    simpa [flagState, selected] using obs.observedFlag i v live
  have copied := obs.singlePayload i v live (obs.trans (obs.storeBeforeComplete i v live)
    (obs.trans complete (obs.loadBeforePayload i v live selected)))
  exact ParallelOnceRead.Uncontended.get_projects (.complete v) _ _ _ flagComplete (by
    intro value eq
    cases eq
    exact copied)

end PostJoin

private def update : Writes N → CachePoolHeap N → CachePoolHeap N
  | [], h => {h with counter := h.counter+1}
  | (slot,value)::_, h =>
    if h.cells slot = none then
      {h with cells := fun k => if k=slot then some value else h.cells k}
    else h

private def next (jobs : TypedPlan N) : Writes N → CachePoolHeap N →
    Program (CachePoolHeap N) (ControlFlow (Writes N) Unit)
  | [], h => pure (match jobs[h.counter]? with
    | some writes => .cont writes
    | none => .done ())
  | (slot,_)::tail, h =>
    if h.cells slot = none then pure (.cont tail) else .vis (.fail .panic) PEmpty.elim

private def resume (jobs : TypedPlan N) (writes : Writes N) : Program (CachePoolHeap N) Unit :=
  runLoop (fun pending => .vis (.atomic (update pending)) (next jobs pending)) writes

def callback (jobs : TypedPlan N) := resume jobs []

private theorem resume_step (jobs : TypedPlan N) (writes : Writes N) :
    resume jobs writes = .vis (.atomic (update writes)) (fun h =>
      next jobs writes h >>= fun result =>
        match result with | .cont remaining => resume jobs remaining | .done () => pure ()) := by
  conv => lhs; unfold resume; rw [runLoop_unfold]
  rw [vis_bind]
  congr 1
  funext h
  congr 1
  funext result
  cases result with
  | cont _ => rfl
  | done val => cases val; rfl

private theorem resume_after_write (jobs : TypedPlan N) (slot : Nat) (value : Array U8 N)
    (tail : Writes N) (h : CachePoolHeap N) (empty : h.cells slot = none) :
    (next jobs ((slot,value)::tail) h >>= fun result =>
      match result with | .cont remaining => resume jobs remaining | .done () => pure ()) =
    resume jobs tail := by
  have ready : next jobs ((slot,value)::tail) h = pure (.cont tail) := if_pos empty
  rw [ready]
  exact itree_ret_bind (E := effects (CachePoolHeap N)) (ControlFlow.cont tail : ControlFlow (Writes N) Unit) _

/-- A worker with a different number of pending writes has a different
program. The empty heap distinguishes a claim from a put and lets both put
continuations run without an occupied-cell error. -/
private theorem resume_length (jobs : TypedPlan N) (left right : Writes N)
    (same : resume jobs left = resume jobs right) : left.length = right.length := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons row rest =>
      obtain ⟨slot,value⟩ := row
      rw [resume_step jobs [],resume_step jobs ((slot,value)::rest)] at same
      have effect := Operation.atomic.inj (vis_inj same).1
      have counter := congrArg (fun f => (f start).counter) effect
      simp [update,start] at counter
  | cons row tail ih =>
    obtain ⟨slot,value⟩ := row
    cases right with
    | nil =>
      rw [resume_step jobs ((slot,value)::tail),resume_step jobs []] at same
      have effect := Operation.atomic.inj (vis_inj same).1
      have counter := congrArg (fun f => (f start).counter) effect
      simp [update,start] at counter
    | cons row rest =>
      obtain ⟨other,nextValue⟩ := row
      rw [resume_step jobs ((slot,value)::tail),resume_step jobs ((other,nextValue)::rest)] at same
      have continued := congrFun (eq_of_heq (vis_inj same).2) start
      rw [resume_after_write jobs slot value tail start rfl,
        resume_after_write jobs other nextValue rest start rfl] at continued
      exact congrArg Nat.succ (ih rest continued)

abbrev Configuration (N : Usize) := CachePoolHeap N × List (Program (CachePoolHeap N) Unit)

def Move (a b : Configuration N) : Prop := ParallelWorkerInterleave.Step a.1 a.2 b.1 b.2

/-- The selected callback index is the length of the unchanged prefix.
Index zero is the caller; helper `w` runs at index `w+1`. -/
inductive AdmittedMove (admitted : Nat → Prop) : Configuration N → Configuration N → Prop where
  | atomic (heap : CachePoolHeap N) (left right : List (Program (CachePoolHeap N) Unit))
      (f : CachePoolHeap N → CachePoolHeap N) (k : CachePoolHeap N → Program (CachePoolHeap N) Unit)
      (ready : admitted left.length) :
      AdmittedMove admitted (heap, left ++ ITree.vis (E := effects (CachePoolHeap N)) (.atomic f) k :: right)
        (f heap, left ++ k heap :: right)

theorem AdmittedMove.move {admitted : Nat → Prop} {a b : Configuration N}
    (step : AdmittedMove admitted a b) : Move a b := by
  cases step with
  | atomic heap left right f k _ => exact ParallelWorkerInterleave.Step.atomic heap left right f k

private theorem Move.admitted {a b : Configuration N} (step : Move a b) :
    AdmittedMove (fun _ => True) a b := by
  obtain ⟨h,left⟩ := a
  obtain ⟨h',right⟩ := b
  cases step with
  | atomic left right f k => exact .atomic h left right f k trivial

/-- A publication has the index of the callback that executed the store.
Retired callbacks remain in this list, so the index also identifies the helper slot. -/
inductive PublicationMove (jobs : TypedPlan N) (slot : Nat) (value : Array U8 N) :
    Nat → Configuration N → Configuration N → Prop where
  | store (heap : CachePoolHeap N) (left right : List (Program (CachePoolHeap N) Unit))
      (tail : Writes N) (empty : heap.cells slot = none) :
      PublicationMove jobs slot value left.length
        (heap, left ++ resume jobs ((slot,value)::tail) :: right)
        (update ((slot,value)::tail) heap, left ++ ((next jobs ((slot,value)::tail) heap) >>= fun result =>
          match result with | .cont remaining => resume jobs remaining | .done () => pure ()) :: right)

theorem PublicationMove.actor_lt {jobs : TypedPlan N} {slot value actor a b}
    (step : PublicationMove jobs slot value actor a b) : actor < a.2.length := by
  cases step
  simp

theorem PublicationMove.fresh {jobs : TypedPlan N} {slot value actor a b}
    (step : PublicationMove jobs slot value actor a b) : a.1.cells slot = none ∧ b.1.cells slot = some value := by
  cases step with
  | store _ _ _ _ empty => simp [update, empty]

theorem PublicationMove.actor_changes {jobs : TypedPlan N} {slot value actor a b}
    (step : PublicationMove jobs slot value actor a b) : a.2[actor]? ≠ b.2[actor]? := by
  cases step with
  | store heap left right tail empty =>
    intro same
    simp only [List.getElem?_append,Nat.lt_irrefl,if_false,Nat.sub_self,List.getElem?_cons_zero,
      Option.some.injEq] at same
    have resumeSame : resume jobs ((slot,value)::tail) = resume jobs tail := by
      exact same.trans (resume_after_write jobs slot value tail heap empty)
    have lengths := resume_length jobs _ _ resumeSame
    simp at lengths

theorem PublicationMove.other_unchanged {jobs : TypedPlan N} {slot value actor a b}
    (step : PublicationMove jobs slot value actor a b) {other : Nat} (apart : other ≠ actor) :
    a.2[other]? = b.2[other]? := by
  cases step with
  | store heap left right tail empty =>
    by_cases earlier : other < left.length
    · simp [List.getElem?_append,earlier]
    · have pos : 0 < other-left.length := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      simp [List.getElem?_append,earlier,hk]

/-- Only one callback changes on the publication move, so its index is
recoverable from the shared before and after configurations. -/
theorem PublicationMove.actor_unique {jobs : TypedPlan N} {slot value actor other a b}
    (step : PublicationMove jobs slot value actor a b) (also : PublicationMove jobs slot value other a b) :
    actor = other := by
  by_contra apart
  exact step.actor_changes (also.other_unchanged apart)

private def code (jobs : TypedPlan N) : Option (Writes N) → Program (CachePoolHeap N) Unit
  | none => pure ()
  | some writes => resume jobs writes

private def project (h : CachePoolHeap N) (issued : Nat) (frames : List (Option (Writes N))) : TypedHeap N :=
  ⟨issued,h.counter,frames.filterMap id,h.cells⟩

private def related (jobs : TypedPlan N) (workers : Nat)
    (h : CachePoolHeap N) (threads : List (Program (CachePoolHeap N) Unit)) : Prop :=
  ∃ issued frames, threads=frames.map (code jobs) ∧ Reach jobs workers (project h issued frames)

private theorem project_step (jobs : TypedPlan N) (workers : Nat) {admitted : Nat → Prop}
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    {h h' : CachePoolHeap N} {threads threads' : List (Program (CachePoolHeap N) Unit)}
    (issued : Nat) (frames : List (Option (Writes N))) (programs : threads=frames.map (code jobs))
    (reach : Reach jobs workers (project h issued frames)) (step : AdmittedMove admitted (h,threads) (h',threads')) :
    ∃ issued' frames', threads'=frames'.map (code jobs) ∧
      ParallelCached.Tickets.Step jobs (project h issued frames) (project h' issued' frames') ∧
      ∀ i v, h.cells i ≠ some v → h'.cells i = some v →
        ∃ actor, admitted actor ∧ PublicationMove jobs i v actor (h,threads) (h',threads') := by
  subst threads
  generalize splitThreads : frames.map (code jobs)=programs at step
  cases step with
  | atomic _ left right effect continuation' ready =>
    obtain ⟨front,rest,split,leftEq,tailEq⟩ := List.map_eq_append_iff.mp splitThreads
    obtain ⟨frame,back,rfl,codeEq,rightEq⟩ := List.map_eq_cons_iff.mp tailEq
    subst frames left right
    cases frame with
    | none => exact False.elim (not_vis_ret codeEq)
    | some writes =>
      change resume jobs writes = _ at codeEq
      rw [resume_step] at codeEq
      obtain ⟨effectEq,continuation⟩ := vis_inj codeEq
      have updateEq := Operation.atomic.inj effectEq
      subst effect
      have k := eq_of_heq continuation
      subst continuation'
      have beforeEq : project h issued (front++some writes::back) =
        ⟨issued,h.counter,front.filterMap id++writes::back.filterMap id,h.cells⟩ := by
        simp [project]
      rw [beforeEq] at reach ⊢
      cases writes with
      | nil =>
        obtain ⟨_,issuedLe,countEq⟩ := counter_exact reach
        by_cases valid : issued<jobs.length
        · have index : h.counter=issued := (countEq valid).1
          have nextEq : jobs[h.counter]?=some jobs[issued] := by rw [index,List.getElem?_eq_getElem valid]
          refine ⟨issued+1,front++some jobs[issued]::back,?_,?_,?_⟩
          · simp only [List.map_append,List.map_cons,next,nextEq,code,pure_bind]
          · simpa [project,update] using
              (ParallelCached.Tickets.Step.claim (front.filterMap id) (back.filterMap id) issued h.counter h.cells valid)
          · intro i v old new
            exact False.elim (old new)
        · change issued≤jobs.length at issuedLe
          have done : issued=jobs.length := by omega
          have noJob : jobs[h.counter]?=none := by
            apply List.getElem?_eq_none
            obtain ⟨balance,_,_⟩ := counter_exact reach
            have live := live_bound reach
            change (front.filterMap id++[]::back.filterMap id).length≤workers at live
            change h.counter + (front.filterMap id++[]::back.filterMap id).length=issued+workers at balance
            omega
          refine ⟨issued,front++none::back,?_,?_,?_⟩
          · simp only [List.map_append,List.map_cons,next,noJob,code,pure_bind]
          · simpa [project,update] using
              (ParallelCached.Tickets.Step.retire (front.filterMap id) (back.filterMap id) issued h.counter h.cells done)
          · intro i v old new
            exact False.elim (old new)
      | cons entry writes =>
        obtain ⟨slot,value⟩ := entry
        obtain ⟨pending,permutation,journal⟩ := ledger reach
        have member : (slot,value)∈pending := permutation.mem_iff.mpr (by simp [List.flatten_append])
        have empty := ParallelCached.pending_empty journal (by simpa only [allWrites] using owns)
          (counter_exact reach).2.1 member
        change h.cells slot=none at empty
        refine ⟨issued,front++some writes::back,?_,?_,?_⟩
        · simp only [List.map_append,List.map_cons,next,empty,ite_true,code,pure_bind]
        · simpa [project,update,empty] using
            (ParallelCached.Tickets.Step.store (front.filterMap id) (back.filterMap id) writes
              issued h.counter h.cells slot value empty)
        · intro i v old new
          have stepValue : (if i=slot then some value else h.cells i) = some v := by
            simpa [update,empty] using new
          have index : i=slot := by by_contra apart; exact old (by simpa [apart] using stepValue)
          subst i
          have same : value=v := by simpa using stepValue
          subst v
          refine ⟨(front.map (code jobs)).length,ready,?_⟩
          simpa only [resume_step jobs ((slot,value)::writes)] using
            (PublicationMove.store (jobs:=jobs) (value:=value) h (front.map (code jobs))
              (back.map (code jobs)) writes empty)

private theorem related_step (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    {h h' : CachePoolHeap N} {threads threads' : List (Program (CachePoolHeap N) Unit)}
    (before : related jobs workers h threads) (step : ParallelWorkerInterleave.Step h threads h' threads') :
    related jobs workers h' threads' := by
  obtain ⟨issued,frames,programs,reach⟩ := before
  obtain ⟨next,rest,agrees,projected,_⟩ := project_step jobs workers owns issued frames programs reach (Move.admitted step)
  exact ⟨next,rest,agrees,Reach.next reach projected⟩

def FairCallbacks (trace : Nat → Configuration N) : Prop :=
  (∀ t, trace (t+1)=trace t ∨ Move (trace t) (trace (t+1))) ∧
    (∀ t, (∃ next, Move (trace t) next) → ∃ u≥t, Move (trace u) (trace (u+1)))

private theorem first_move {trace : Nat → Configuration N} (fair : FairCallbacks trace)
    (t : Nat) (enabled : ∃ next, Move (trace t) next) :
    ∃ u≥t, Move (trace t) (trace (u+1)) := by
  classical
  obtain ⟨u,above,move⟩ := fair.2 t enabled
  have later : ∃ d, Move (trace (t+d)) (trace (t+d+1)) := by
    refine ⟨u-t,?_⟩
    rwa [show t+(u-t)=u by omega]
  let d := Nat.find later
  have before (k : Nat) (bound : k≤d) : trace (t+k)=trace t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases fair.1 (t+k) with same|acted
      · exact same.trans (ih (by omega))
      · exact False.elim (Nat.find_min later (show k<d by omega) acted)
  have same := before d (Nat.le_refl _)
  have acted : Move (trace t) (trace (t+d+1)) := same ▸ Nat.find_spec later
  exact ⟨t+d,by omega,acted⟩

private theorem fair_stop {trace : Nat → Configuration N} (fair : FairCallbacks trace)
    (jobs : TypedPlan N) (workers : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (t issued : Nat) (frames : List (Option (Writes N))) (programs : (trace t).2=frames.map (code jobs))
    (reach : Reach jobs workers (project (trace t).1 issued frames)) :
    ∃ u≥t, ¬∃ next, Move (trace u) next := by
  classical
  by_cases pending : ∃ next, Move (trace t) next
  · obtain ⟨u,above,acted⟩ := first_move fair t pending
    obtain ⟨next,rest,agrees,projected,_⟩ := project_step jobs workers owns issued frames programs reach acted.admitted
    obtain ⟨v,after,stopped⟩ := fair_stop fair jobs workers owns (u+1) next rest agrees (Reach.next reach projected)
    exact ⟨v,by omega,stopped⟩
  · exact ⟨t,Nat.le_refl _,pending⟩
termination_by fuel jobs (project (trace t).1 issued frames)
decreasing_by
  have less : fuel jobs (project (trace (u+1)).1 next rest) <
      fuel jobs (project (trace t).1 issued frames) := by
    have := decreases projected
    omega
  exact less

private theorem related_steps (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    {h h' : CachePoolHeap N} {threads threads' : List (Program (CachePoolHeap N) Unit)}
    (before : related jobs workers h threads) (steps : Steps h threads h' threads') :
    related jobs workers h' threads' := by
  have extend {a b : CachePoolHeap N × List (Program (CachePoolHeap N) Unit)}
      (path : Relation.ReflTransGen (fun x y => ParallelWorkerInterleave.Step x.1 x.2 y.1 y.2) a b)
      (started : related jobs workers a.1 a.2) : related jobs workers b.1 b.2 := by
    induction path with
    | refl => exact started
    | tail _ step ih => exact related_step jobs workers owns ih step
  exact extend steps before

private theorem step_has_live (jobs : TypedPlan N) {a b : TypedHeap N}
    (step : ParallelCached.Tickets.Step jobs a b) : a.live≠[] := by
  cases step <;> simp

private theorem initial_related (jobs : TypedPlan N) (workers : Nat) :
    related jobs workers start (List.replicate workers (callback jobs)) := by
  refine ⟨0,List.replicate workers (some []),by simp [code,callback],?_⟩
  simpa [project,start,initial] using (Reach.start : Reach jobs workers (initial workers))

/-- Every reachable atomic counter value, including after failed claims, fits
the machine word under the bound checked by the cached planner. -/
theorem prefix_counter_fits (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+workers<Usize.max)
    (heap : CachePoolHeap N) (threads : List (Program (CachePoolHeap N) Unit))
    (run : Steps start (List.replicate workers (callback jobs)) heap threads) :
    heap.counter<Usize.max := by
  obtain ⟨_,_,_,reachable⟩ := related_steps jobs workers owns (initial_related jobs workers) run
  exact (fetch_bound reachable capacity).1


namespace Replay

/-- A callback between atomic instructions. Occupied cells take the panic
    continuation. They cannot return normally. -/
inductive Frame (N : Usize) where
  | running (pending : Writes N)
  | returned
  | panicked

abbrev Worker (N : Usize) := Program (CachePoolHeap N) Unit

def codeFor (run : Writes N → Worker N) : Frame N → Worker N
  | .running ws => run ws
  | .returned => pure ()
  | .panicked => .vis (.fail .panic) PEmpty.elim

def nextFrame (jobs : TypedPlan N) (h : CachePoolHeap N) : Writes N → Frame N
  | [] => match jobs[h.counter]? with | some ws => .running ws | none => .returned
  | (slot,_)::tail => if h.cells slot = none then .running tail else .panicked

def nextHeap (h : CachePoolHeap N) : Writes N → CachePoolHeap N
  | [] => {h with counter := h.counter+1}
  | (slot,value)::_ => if h.cells slot = none then
      {h with cells := fun i => if i=slot then some value else h.cells i} else h

/-- A local obligation at a single callback and a single heap. Other
    callbacks and entire OS schedules do not appear in the premise. -/
def EachInstruction (jobs : TypedPlan N) (run : Writes N → Worker N) : Prop :=
  ∀ h ws, h.counter < Usize.max →
    ParallelWorkerInterleave.Step h [run ws] (nextHeap h ws) [codeFor run (nextFrame jobs h ws)]

private theorem model_instruction (jobs : TypedPlan N) (h : CachePoolHeap N) (ws : Writes N) :
    ParallelWorkerInterleave.Step h [resume jobs ws] (nextHeap h ws) [codeFor (resume jobs) (nextFrame jobs h ws)] := by
  let k := fun heap => next jobs ws heap >>= fun r => match r with
    | .cont remaining => resume jobs remaining | .done () => pure ()
  have one := ParallelWorkerInterleave.Step.atomic h [] [] (update ws) k
  rw [resume_step]
  change ParallelWorkerInterleave.Step h [_] _ [_]
  change ParallelWorkerInterleave.Step h [_] _ [_] at one
  convert one using 2
  · cases ws <;> rfl
  · cases ws with
    | nil =>
      cases got : jobs[h.counter]? <;> simp [k,next,nextFrame,got,codeFor,Bind.bind,itree_ret_bind]
    | cons w tail =>
      rcases w with ⟨slot,v⟩
      by_cases empty : h.cells slot = none
      · simp [k,next,nextFrame,empty,codeFor,Bind.bind,itree_ret_bind]
      · simp [k,next,nextFrame,empty,codeFor,Bind.bind,itree_vis_bind]
        congr 1; funext x; cases x

/-- Each admitted physical queue has a local interpreter witnessing its
    individual publication and ticket-claim steps. -/
theorem instruction_witness (jobs : TypedPlan N) : ∃ run, EachInstruction jobs run :=
  ⟨resume jobs,fun h ws _ => model_instruction jobs h ws⟩

private theorem lift_step {a b : Worker N} {h h' : CachePoolHeap N}
    (step : ParallelWorkerInterleave.Step h [a] h' [b]) (left right : List (Worker N)) :
    ParallelWorkerInterleave.Step h (left++a::right) h' (left++b::right) := by
  obtain ⟨f,k,rfl,rfl,rfl⟩ := step.single_view
  exact ParallelWorkerInterleave.Step.atomic h left right f k

/-- Match a scheduled worker at precisely the same list index, preserving
    every other worker and sharing the actual before and after heaps. -/
private theorem match_step (jobs : TypedPlan N) (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (h h' : CachePoolHeap N) (frames : List (Frame N)) (out : List (Worker N)) (room : h.counter<Usize.max)
    (step : ParallelWorkerInterleave.Step h (frames.map (codeFor run)) h' out) :
    ∃ fs : List (Frame N), out=fs.map (codeFor run) ∧
      ParallelWorkerInterleave.Step h (frames.map (codeFor (resume jobs))) h' (fs.map (codeFor (resume jobs))) := by
  generalize before : frames.map (codeFor run) = threads at step
  cases step with
  | atomic left right f k =>
    obtain ⟨front,rest,split,ls,rs⟩ := List.map_eq_append_iff.mp before
    obtain ⟨frame,back,rfl,here,rs⟩ := List.map_eq_cons_iff.mp rs
    subst frames left right
    cases frame with
    | returned => exact False.elim (not_vis_ret here)
    | panicked =>
      have impossible := (vis_inj here).1
      cases impossible
    | running ws =>
      have actual : ParallelWorkerInterleave.Step h [run ws] (f h) [k h] := by
        change run ws = _ at here
        rw [here]
        exact ParallelWorkerInterleave.Step.atomic h [] [] f k
      obtain ⟨heap,thread⟩ := actual.unique_worker (localSteps h ws room)
      refine ⟨front++nextFrame jobs h ws::back,by simp [thread],?_⟩
      rw [heap]
      simpa only [List.map_append,List.map_cons,codeFor] using
        lift_step (model_instruction jobs h ws) (front.map (codeFor (resume jobs))) (back.map (codeFor (resume jobs)))

/-- Every finite interleaving of a worker satisfying the local instruction
    equations has a lockstep model execution on exactly the same heaps. The
    planner capacity and the model prefix derive the machine-word bound. -/
theorem finite_prefix (jobs : TypedPlan N) (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (workers : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+workers<Usize.max)
    (h : CachePoolHeap N) (out : List (Worker N))
    (steps : Steps start (List.replicate workers (run [])) h out) :
    ∃ fs : List (Frame N), out=fs.map (codeFor run) ∧
      Steps start (List.replicate workers (callback jobs)) h (fs.map (codeFor (resume jobs))) := by
  let aligned := fun (config : Configuration N) =>
    ∃ fs : List (Frame N), config.2=fs.map (codeFor run) ∧ Steps start (List.replicate workers (callback jobs)) config.1
      (fs.map (codeFor (resume jobs)))
  have initial : aligned (start,List.replicate workers (run [])) := by
    refine ⟨List.replicate workers (.running []),by simp [codeFor],?_⟩
    simp only [List.map_replicate,codeFor]
    exact Relation.ReflTransGen.refl
  have extend {a b : Configuration N} (path : Relation.ReflTransGen Move a b) (initial : aligned a) :
      aligned b := by
    induction path with
    | refl => exact initial
    | @tail x y _ step ih =>
      obtain ⟨fs,threads,history⟩ := ih
      have room := prefix_counter_fits jobs workers owns capacity x.1 _ history
      obtain ⟨after,equal,moved⟩ := match_step jobs run localSteps x.1 y.1 fs y.2 room (threads ▸ step)
      exact ⟨after,equal,Steps.follow history moved⟩
  exact extend steps initial

/-- A normal return of all source callbacks gives the modeled join the same
    final heap and the same ordered list of returned callbacks. -/
theorem normal_return (jobs : TypedPlan N) (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (workers : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+workers<Usize.max)
    (h : CachePoolHeap N) (out : List (Worker N)) (normal : ∀ t∈out, t=pure ())
    (steps : Steps start (List.replicate workers (run [])) h out) :
    Steps start (List.replicate workers (callback jobs)) h out := by
  obtain ⟨frames,eq,history⟩ := finite_prefix jobs run localSteps workers owns capacity h out steps
  have room := prefix_counter_fits jobs workers owns capacity h _ history
  have same : frames.map (codeFor (resume jobs)) = frames.map (codeFor run) := by
    apply List.map_congr_left
    intro frame inside
    have returned := normal (codeFor run frame) (eq ▸ List.mem_map_of_mem inside)
    cases frame with
    | returned => rfl
    | panicked => rfl
    | running ws =>
      obtain ⟨_,_,active,_,_⟩ := (localSteps h ws room).single_view
      change run ws = pure () at returned
      exact False.elim (not_vis_ret (returned.symm.trans active))
  rwa [same,←eq] at history

end Replay

private theorem normal_of_stopped (jobs : TypedPlan N) (configuration : Configuration N)
    (workers : Nat) (relatedRun : related jobs workers configuration.1 configuration.2)
    (stopped : ¬∃ next, Move configuration next) :
    ∀ thread∈configuration.2, thread=pure () := by
  obtain ⟨heap,threads⟩ := configuration
  obtain ⟨_,frames,programs,_⟩ := relatedRun
  intro thread member
  change threads=frames.map (code jobs) at programs
  rw [programs] at member
  obtain ⟨frame,present,rfl⟩ := List.mem_map.mp member
  cases frame with
  | none => rfl
  | some pending =>
    obtain ⟨left,right,eq⟩ := List.append_of_mem present
    exfalso
    apply stopped
    rw [eq,List.map_append,List.map_cons,code,resume_step] at programs
    subst threads
    let k : CachePoolHeap N → Program (CachePoolHeap N) Unit := fun h => do
      match ← next jobs pending h with
      | .cont remaining => resume jobs remaining
      | .done () => pure ()
    refine ⟨(update pending heap,left.map (code jobs)++k heap::right.map (code jobs)),?_⟩
    exact ParallelWorkerInterleave.Step.atomic heap (left.map (code jobs)) (right.map (code jobs)) (update pending) k

private theorem same_count {a b : Configuration N} (moved : Move a b) : b.2.length=a.2.length := by
  obtain ⟨h,left⟩ := a
  obtain ⟨h',right⟩ := b
  cases moved
  simp

/-- Give a finite synchronous history a clock, with stuttering after its
last step. The claimed pool already supplies its own shared clock. -/
private theorem clock_of_steps {a b : Configuration N} (path : Steps a.1 a.2 b.1 b.2) :
    ∃ (trace : Nat → Configuration N) (last : Nat), trace 0 = a ∧
      (∀ t, trace (t+1) = trace t ∨ Move (trace t) (trace (t+1))) ∧ ∀ u ≥ last, trace u = b := by
  have extend {a b : Configuration N} (ran : Relation.ReflTransGen (@Move N) a b) :
      ∃ (trace : Nat → Configuration N) (last : Nat), trace 0 = a ∧
        (∀ t, trace (t+1) = trace t ∨ Move (trace t) (trace (t+1))) ∧ ∀ u ≥ last, trace u = b := by
    induction ran with
    | refl => exact ⟨fun _ => a,0,rfl,fun _ => Or.inl rfl,fun _ _ => rfl⟩
    | @tail mid dest _ next ih =>
      obtain ⟨trace,last,first,moves,stable⟩ := ih
      let joined (t : Nat) := if t ≤ last then trace t else dest
      refine ⟨joined,last+1,by simpa [joined] using first,?_,?_⟩
      · intro t
        by_cases earlier : t < last
        · simpa [joined, Nat.succ_le_of_lt earlier, Nat.le_of_lt earlier] using moves t
        · by_cases atLast : t = last
          · subst t
            exact .inr (by simpa [joined, stable last (Nat.le_refl _)] using next)
          · exact .inl (by simp [joined, show ¬t≤last by omega, show ¬t+1≤last by omega])
      · intro u after
        simp [joined, show ¬u≤last by omega]
  cases a
  cases b
  exact extend path

private theorem move_publication (jobs : TypedPlan N) (workers : Nat) {admitted : Nat → Prop}
    (owns : (jobs.flatten.map Prod.fst).Nodup) {a b : Configuration N}
    (before : related jobs workers a.1 a.2) (move : AdmittedMove admitted a b) {i v}
    (old : a.1.cells i ≠ some v) (new : b.1.cells i = some v) :
    ∃ actor, admitted actor ∧ PublicationMove jobs i v actor a b := by
  obtain ⟨issued,frames,programs,reach⟩ := before
  obtain ⟨_,_,_,_,origin⟩ := project_step jobs workers owns issued frames programs reach move
  exact origin i v old new

private theorem trace_related (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (trace : Nat → Configuration N) (admitted : Nat → Nat → Prop)
    (starts : trace 0 = (start,List.replicate workers (callback jobs)))
    (moves : ∀ u, trace (u+1) = trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1))) (u : Nat) :
    related jobs workers (trace u).1 (trace u).2 ∧ (trace u).2.length=workers := by
  induction u with
  | zero =>
    rw [starts]
    exact ⟨initial_related jobs workers, List.length_replicate⟩
  | succ u ih =>
    rcases moves u with same|moved
    · rwa [same]
    · exact ⟨related_step jobs workers owns ih.1 moved.move,(same_count moved.move).trans ih.2⟩

/-- A populated cell has a specific owning callback and publication time on
the supplied trace. Stuttering and earlier publications preserve the witness. -/
theorem trace_publication (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (trace : Nat → Configuration N) (admitted : Nat → Nat → Prop)
    (starts : trace 0 = (start,List.replicate workers (callback jobs)))
    (moves : ∀ u, trace (u+1) = trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1)))
    (t i : Nat) (v : Array U8 N) (live : (trace t).1.cells i = some v) :
    ∃ u < t, ∃ actor < workers, admitted u actor ∧ PublicationMove jobs i v actor (trace u) (trace (u+1)) := by
  have ready := trace_related jobs workers owns trace admitted starts moves
  induction t with
  | zero => simp [starts,start] at live
  | succ t ih =>
    by_cases old : (trace t).1.cells i = some v
    · obtain ⟨u,lt,actor,bound,step⟩ := ih old
      exact ⟨u,lt.trans (Nat.lt_succ_self _),actor,bound,step⟩
    · rcases moves t with same|moved
      · exact False.elim (old (same ▸ live))
      obtain ⟨actor,active,step⟩ := move_publication jobs workers owns (ready t).1 moved old live
      exact ⟨t,Nat.lt_succ_self t,actor,(ready t).2 ▸ step.actor_lt,active,step⟩

theorem trace_cell_persists (jobs : TypedPlan N) (workers : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (trace : Nat → Configuration N) (admitted : Nat → Nat → Prop)
    (starts : trace 0 = (start,List.replicate workers (callback jobs)))
    (moves : ∀ u, trace (u+1) = trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1)))
    {u t i v} (later : u ≤ t) (live : (trace u).1.cells i = some v) : (trace t).1.cells i = some v := by
  induction later with
  | refl => exact live
  | @step t _ ih =>
    rcases moves t with same|moved
    · rwa [same]
    · obtain ⟨issued,frames,programs,reach⟩ := (trace_related jobs workers owns trace admitted starts moves t).1
      obtain ⟨_,_,_,projected,_⟩ := project_step jobs workers owns issued frames programs reach moved
      exact projected.preserves_cell ih

private theorem callback_prefix (cb : Replay.Worker N) (count : Nat) (trace : Nat → Configuration N)
    (starts : trace 0 = (start,List.replicate count cb))
    (moves : ∀ t, trace (t+1) = trace t ∨ Move (trace t) (trace (t+1))) (t : Nat) :
    Steps start (List.replicate count cb) (trace t).1 (trace t).2 ∧
      (trace t).2.length = count := by
  induction t with
  | zero => rw [starts]; exact ⟨Relation.ReflTransGen.refl,by simp⟩
  | succ t ih =>
    rcases moves t with same | moved
    · rwa [same]
    · exact ⟨ih.1.follow moved,(same_count moved).trans ih.2⟩

private theorem clock_stays {trace : Nat → Configuration N}
    (moves : ∀ t, trace (t+1) = trace t ∨ Move (trace t) (trace (t+1)))
    (t : Nat) (stopped : ¬∃ next, Move (trace t) next) :
    ∀ u ≥ t, trace u = trace t := by
  have stable (d : Nat) : trace (t+d)=trace t := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rcases moves (t+d) with same|moved
      · exact same.trans ih
      · exact False.elim (stopped ⟨_,ih ▸ moved⟩)
  intro u later
  simpa only [show t+(u-t)=u by omega] using stable (u-t)

private theorem fair_callback_steps (jobs : TypedPlan N) (count : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (trace : Nat → Configuration N)
    (starts : trace 0=(start,List.replicate count (callback jobs)))
    (fair : FairCallbacks trace) :
    ∃ t, Steps start (List.replicate count (callback jobs)) (trace t).1 (List.replicate count (pure ())) ∧
      (trace t).2 = List.replicate count (pure ()) ∧ ∀ u≥t, trace u=trace t := by
  have beginRun : related jobs count (trace 0).1 (trace 0).2 := by
    rw [starts]
    exact initial_related jobs count
  obtain ⟨issued,frames,programs,reach⟩ := beginRun
  obtain ⟨t,_,stopped⟩ := fair_stop fair jobs count owns 0 issued frames programs reach
  obtain ⟨run,counts⟩ := callback_prefix (callback jobs) count trace starts fair.1 t
  have relatedEnd := related_steps jobs count owns (initial_related jobs count) run
  have normal := normal_of_stopped jobs (trace t) count relatedEnd stopped
  have ordered := (List.eq_replicate_iff).mpr ⟨counts,normal⟩
  exact ⟨t,ordered ▸ run,ordered,clock_stays fair.1 t stopped⟩

namespace Replay

/-- A fair execution of the source workers reaches a state with no further
    instructions. Each scheduled step consumes one unit of the ticket
    model's finite fuel, including the final out-of-range claims. -/
private theorem source_stop (jobs : TypedPlan N) (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (workers : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+workers<Usize.max)
    (trace : Nat → Configuration N) (fair : FairCallbacks trace) (t : Nat) (frames : List (Frame N))
    (aligned : (trace t).2=frames.map (codeFor run))
    (history : Steps start (List.replicate workers (callback jobs)) (trace t).1 (frames.map (codeFor (resume jobs))))
    (issued : Nat) (model : List (Option (Writes N)))
    (same : frames.map (codeFor (resume jobs))=model.map (code jobs))
    (reach : Reach jobs workers (project (trace t).1 issued model)) :
    ∃ u≥t, ¬∃ next, Move (trace u) next := by
  classical
  by_cases enabled : ∃ next, Move (trace t) next
  · obtain ⟨u,above,step⟩ := first_move fair t enabled
    have room := prefix_counter_fits jobs workers owns capacity (trace t).1 _ history
    obtain ⟨after,matchOut,modelStep⟩ := match_step jobs run localSteps (trace t).1 (trace (u+1)).1 frames
      (trace (u+1)).2 room (aligned ▸ step)
    obtain ⟨n,rest,eq,projected,_⟩ := project_step jobs workers owns issued model same reach (Move.admitted (a:=((trace t).1,frames.map (codeFor (resume jobs))))
        (b:=((trace (u+1)).1,after.map (codeFor (resume jobs)))) modelStep)
    obtain ⟨v,later,stopped⟩ := source_stop jobs run localSteps workers owns capacity trace fair (u+1) after
      matchOut (Steps.follow history modelStep) n rest eq (Reach.next reach projected)
    exact ⟨v,by omega,stopped⟩
  · exact ⟨t,Nat.le_refl _,enabled⟩
termination_by fuel jobs (project (trace t).1 issued model)
decreasing_by have := decreases projected; omega

theorem fair_return (jobs : TypedPlan N) (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (pool : PoolOutcome) (limit : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+participants pool limit<Usize.max)
    (trace : Nat → Configuration N) (starts : trace 0=(start,List.replicate (participants pool limit) (run [])))
    (fair : FairCallbacks trace) :
    ∃ t, ParallelWorkerPool.Returned pool limit (run []) start (trace t).1 ∧
      (trace t).2=List.replicate (participants pool limit) (pure ()) ∧ ∀ u≥t, trace u=trace t := by
  let n := participants pool limit
  let frames := List.replicate n (Frame.running ([] : Writes N))
  have aligned : (trace 0).2=frames.map (codeFor run) := by simp [starts,frames,codeFor,n]
  have hist : Steps start (List.replicate n (callback jobs)) (trace 0).1 (frames.map (codeFor (resume jobs))) := by
    simp only [starts,frames,List.map_replicate,codeFor]
    exact Relation.ReflTransGen.refl
  obtain ⟨issued,model,eq,reach⟩ := related_steps jobs n owns (initial_related jobs n) hist
  obtain ⟨t,_,stopped⟩ := source_stop jobs run localSteps n owns capacity trace fair 0 frames aligned hist issued model eq reach
  obtain ⟨steps,length⟩ := callback_prefix (run []) n trace starts fair.1 t
  obtain ⟨fs,out,simulation⟩ := finite_prefix jobs run localSteps n owns capacity _ _ steps
  have room := prefix_counter_fits jobs n owns capacity _ _ simulation
  have relatedEnd := related_steps jobs n owns (initial_related jobs n) simulation
  have returned : ∀ thread∈(trace t).2, thread=pure () := by
    intro thread member
    rw [out] at member
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp member
    cases f with
    | returned => rfl
    | running ws =>
      obtain ⟨left,right,parts⟩ := List.append_of_mem mem
      have move := lift_step (localSteps (trace t).1 ws room) (left.map (codeFor run)) (right.map (codeFor run))
      apply False.elim
      apply stopped
      refine ⟨(nextHeap (trace t).1 ws, left.map (codeFor run) ++
        codeFor run (nextFrame jobs (trace t).1 ws) :: right.map (codeFor run)),?_⟩
      simpa [Move,out,parts,codeFor] using move
    | panicked =>
      obtain ⟨_,model,eq,_⟩ := relatedEnd
      have failMem := List.mem_map_of_mem (f:=codeFor (resume jobs)) mem
      rw [eq] at failMem
      obtain ⟨f,_,bad⟩ := List.mem_map.mp failMem
      cases f with
      | none => exact False.elim (not_vis_ret bad)
      | some ws =>
        change resume jobs ws = _ at bad
        rw [resume_step] at bad
        have badOp := (vis_inj bad).1
        cases badOp
  have allReturned := List.eq_replicate_iff.mpr ⟨length,returned⟩
  exact ⟨t,ParallelWorkerPool.Returned.of_steps (allReturned ▸ steps),allReturned,clock_stays fair.1 t stopped⟩

end Replay

/-- A fair interleaving of admitted callbacks has a normal returned-pool
witness, irrespective of the order in which the workers took their tickets. -/
theorem fair_returned (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (trace : Nat → Configuration N)
    (starts : trace 0=(start,List.replicate (participants pool limit) (callback jobs)))
    (fair : FairCallbacks trace) :
    ∃ t, ParallelWorkerPool.Returned pool limit (callback jobs) start (trace t).1 ∧
      ∀ u≥t, trace u=trace t := by
  obtain ⟨t,ran,_,stable⟩ := fair_callback_steps jobs (participants pool limit) owns trace starts fair
  exact ⟨t,ParallelWorkerPool.Returned.of_steps ran,stable⟩

open ParallelPool.Borrow ParallelPool.Lease ParallelPool.Lease.Worker in
/-- Partial correctness at an observed successful guard join. Callback moves
and worker control share a clock. Even an indefinitely starved execution is
covered if it reached this observation before starvation. -/
theorem observed_zero_returned (cb : Replay.Worker N) (pool : PoolOutcome) (limit : Nat)
    (epochs : (e : Nat) → Epoch e) (co : Coherent epochs) (e : Nat)
    (claimed : pool.claimed = true) (positive : 0 < (epochs e).workers)
    (helpers : (epochs e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
    (source : Fin (epochs e).workers → Option Write)
    (visible : ∀ w : Fin (epochs e).workers, Visible epochs (.copyJob e w) (source w))
    (trace : Nat → Configuration N)
    (starts : trace 0 = (start,List.replicate ((epochs e).workers+1) cb))
    (moves : ∀ u, trace (u+1) = trace u ∨ Move (trace u) (trace (u+1)))
    (worker : Nat → Snapshot (epochs e).workers) (clock : WorkerClock graph worker)
    (checked : check graph cert = true) (writes : WritesMatch worker (epochs e).modifications)
    (onOk : ∀ u w, SnapshotStep graph (worker u) w .ok (worker (u+1)) →
      (trace u).2[w.val+1]? = some (pure ()))
    (t : Nat) (callerReturned : (trace t).2[0]? = some (pure ()))
    (available : (epochs e).counter.source < (epochs e).counter.older.length +
      (counterWindow (epochs e).workers (worker t).modifications).length)
    (zero : (epochs e).counter.seen.count = 0) :
    ParallelWorkerPool.Returned pool limit cb start (trace t).1 ∧
      ∀ u ≥ t, trace u = trace t := by
  obtain ⟨lower,upper⟩ := coherent_counter_bounds epochs co e
  have helpersReturned := clock.zero_guard_returned checked writes onOk
    (fun w u returned => (moves u).elim (fun eq => eq ▸ returned)
      (fun step => step.return_preserved returned)) t (epochs e).counter lower available zero
  obtain ⟨ran,count⟩ := callback_prefix cb ((epochs e).workers+1) trace starts moves t
  have allReturned : (trace t).2 = List.replicate ((epochs e).workers+1) (pure ()) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨count,?_⟩
    intro program member
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
    by_cases caller : i = 0
    · subst i
      exact Option.some.inj (atIndex.symm.trans (callerReturned))
    · have bound := (List.getElem?_eq_some_iff.mp atIndex).1
      rw [count] at bound
      let worker : Fin (epochs e).workers := ⟨i-1,by omega⟩
      have index : worker.val+1 = i := by change i-1+1=i; omega
      rw [←index] at atIndex
      exact Option.some.inj (atIndex.symm.trans (helpersReturned worker))
  have inside := (epochs e).counter.origin lower upper
  obtain ⟨retired,_,history,flags⟩ := zero_sample (epochs e).legal _ inside zero
  have sample := terminal_sample (epochs e).legal _ inside (by omega)
  have exactCounter : (epochs e).counter.seen = ⟨(epochs e).count,(epochs e).modifications⟩ := by
    exact (show (epochs e).counter.seen = ⟨(epochs e).counter.seen.count,(epochs e).counter.seen.mods⟩ from rfl).trans
      (by rw [sample.2.1,history])
  refine ⟨ParallelWorkerPool.Returned.of_observed_counter epochs co e claimed positive helpers object
    source visible (allReturned ▸ ran) retired (fun ⟨w,h⟩ => flags w h) exactCounter,?_⟩
  apply clock_stays moves t
  rintro ⟨_,step⟩
  exact step.not_after_all_returns ((List.eq_replicate_iff.mp allReturned).2)

open ParallelPool.Borrow ParallelPool.Lease ParallelPool.JoinWake in
/-- A fair callback trace and its observed guard execution give a cached pool
return for the supplied dispatch epoch and the heap of that callback trace. -/
theorem fair_observed_claimed_returned (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    (epochs : (e : Nat) → Epoch e) (co : Coherent epochs) (e : Nat)
    (claimed : pool.claimed = true) (positive : 0 < (epochs e).workers)
    (helpers : (epochs e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
    (source : Fin (epochs e).workers → Option Write)
    (visible : ∀ w : Fin (epochs e).workers, Visible epochs (.copyJob e w) (source w))
    (trace : Nat → Configuration N)
    (starts : trace 0 = (start, List.replicate ((epochs e).workers+1) (callback jobs)))
    (fair : FairCallbacks trace)
    (admitted : Fin (epochs e).workers → Nat → Prop)
    (allAdmitted : ∃ k, ∀ u ≥ k, ∀ w, admitted w u)
    (guard : Nat → Guard (epochs e).workers (epochs e).modifications) (entry : guard 0 = .start)
    (retirement : ParallelPool.Lease.Worker.ObservedRetirement admitted
      (fun w u => (trace u).2[w.val+1]? = some (pure ())) (epochs e).modifications (fun u => (guard u).outerRead))
    (guardFair : GuardSchedule guard)
    (callerReturned : ∀ t outer, guard t = .tail (.joined outer) → (trace t).2[0]? = some (pure ()))
    (sameLoad : ∀ t outer, guard t = .tail (.joined outer) → (epochs e).counter = outer.read) :
    ∃ t outer, guard t = .tail (.joined outer) ∧
      ParallelWorkerPool.Returned pool limit (callback jobs) start (trace t).1 ∧
      ∀ u ≥ t, trace u = trace t := by
  obtain ⟨t,_,returned,stable⟩ := fair_callback_steps jobs ((epochs e).workers+1) owns trace starts fair
  obtain ⟨ready,seenAll⟩ := allAdmitted
  have done : ∃ k, ∀ u ≥ k, ∀ w : Fin (epochs e).workers,
      admitted w u ∧ (trace u).2[w.val+1]? = some (pure ()) := by
    refine ⟨max t ready,fun u later w => ⟨seenAll u (by omega) w,?_⟩⟩
    rw [stable u (by omega),returned]
    exact List.getElem?_replicate_of_lt (by omega)
  have persists (w : Fin (epochs e).workers) (u : Nat)
      (complete : (trace u).2[w.val+1]? = some (pure ())) :
      (trace (u+1)).2[w.val+1]? = some (pure ()) := by
    rcases fair.1 u with same | step
    · rwa [same]
    · exact step.return_preserved complete
  obtain ⟨legal,normal⟩ := (retirement.normal persists done (epochs e).legal).exact_history
  obtain ⟨joinedAt,outer,joined,_,low,_⟩ :=
    fair_guard_completion legal positive rfl guard entry guardFair
  have completed := joined joinedAt (Nat.le_refl _)
  have outerAt : (guard joinedAt).outerRead = some outer.read := by rw [completed]; rfl
  have observed := retirement.joined persists outer.read outerAt outer.lower low legal
  have retired : (epochs e).left = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [observed.2.1.count_workers,List.length_nil] using (epochs e).legal.count_workers.symm
  have exactCounter : (epochs e).counter.seen = ⟨(epochs e).count,(epochs e).modifications⟩ := by
    rw [sameLoad joinedAt outer completed]
    exact observed.1
  obtain ⟨ran,count⟩ := callback_prefix (callback jobs) ((epochs e).workers+1) trace starts fair.1 joinedAt
  have allReturned : (trace joinedAt).2 = List.replicate ((epochs e).workers+1) (pure ()) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨count,?_⟩
    intro program member
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
    by_cases caller : i = 0
    · subst i
      exact Option.some.inj (atIndex.symm.trans (callerReturned joinedAt outer completed))
    · have bound := (List.getElem?_eq_some_iff.mp atIndex).1
      rw [count] at bound
      let worker : Fin (epochs e).workers := ⟨i-1,by omega⟩
      have index : worker.val+1 = i := by change i-1+1=i; omega
      rw [←index] at atIndex
      exact Option.some.inj (atIndex.symm.trans (observed.2.2 worker))
  have stopped : ¬∃ next, Move (trace joinedAt) next := by
    rintro ⟨next,step⟩
    exact step.not_after_all_returns ((List.eq_replicate_iff.mp allReturned).2)
  exact ⟨joinedAt,outer,completed,ParallelWorkerPool.Returned.of_observed_counter
    epochs co e claimed positive helpers object source visible (allReturned ▸ ran) retired normal exactCounter,
    clock_stays fair.1 joinedAt stopped⟩

private theorem fair_after {trace : Nat → Configuration N}
    (moves : ∀ t, trace (t+1)=trace t ∨ Move (trace t) (trace (t+1)))
    (ready : Nat)
    (progress : ∀ t≥ready, (∃ next, Move (trace t) next) → ∃ u≥t, Move (trace u) (trace (u+1))) :
    FairCallbacks trace := by
  refine ⟨moves,?_⟩
  intro t enabled
  by_contra noMove
  have stable (d : Nat) : trace (t+d)=trace t := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rcases moves (t+d) with same|acted
      · exact same.trans ih
      · exact False.elim (noMove ⟨t+d,by omega,acted⟩)
  have waited := stable (ready-t)
  obtain ⟨u,later,taken⟩ := progress (t+(ready-t)) (by omega) (waited.symm ▸ enabled)
  exact noMove ⟨u,by omega,taken⟩

open ParallelPool.Borrow ParallelPool.Lease ParallelPool.Publication in
/-- Helper admission and callback progress can use distinct fairness
conditions. The caller may already execute while helpers are being admitted. -/
theorem fair_claimed_returned (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (claimed : pool.claimed=true)
    (epochs : (e : Nat) → Epoch e) (coherent : Coherent epochs) (e : Nat)
    (helpers : (epochs e).workers=min (limit-1) pool.spawned) (object : Nat → Object)
    (admission : Nat → Nat → ParallelPool.Publication.State)
    (seen : Fin (epochs e).workers → Nat → Option Write)
    (schedule : ∀ w<(epochs e).workers, Schedule (admission w))
    (fair : ∀ w<(epochs e).workers, Fair (admission w))
    (visible : ∀ (w : Fin (epochs e).workers) t,(admission w t).1=.reading →
      Visible epochs (.copyJob e w) (seen w t))
    (trace : Nat → Configuration N)
    (starts : trace 0=(start,List.replicate (participants pool limit) (callback jobs)))
    (moves : ∀ t, trace (t+1)=trace t ∨ Move (trace t) (trace (t+1)))
    (progress : ∀ t, ParallelWorkerPool.currentParticipants epochs e object (callback jobs) admission seen t =
        some (List.replicate (participants pool limit) (callback jobs)) →
      (∃ next, Move (trace t) next) → ∃ u≥t, Move (trace u) (trace (u+1))) :
    ∃ t, ParallelWorkerPool.Returned pool limit (callback jobs) start (trace t).1 ∧
      ∀ u≥t, trace u=trace t := by
  obtain ⟨ready,admitted⟩ := ParallelWorkerPool.fair_dispatch epochs coherent e object (callback jobs)
    admission seen schedule fair visible
  have count : participants pool limit=(epochs e).workers+1 := by
    simp [participants,claimed,helpers,Nat.add_comm]
  apply fair_returned jobs pool limit owns trace starts
  apply fair_after moves ready
  intro t later
  exact progress t (by simpa only [count] using admitted t later)

open ParallelPool.Borrow ParallelPool.Lease ParallelPool.Publication ParallelPool.JoinWake in
/-- One execution of the cached pool boundary. Admission and callback moves
share a clock. A claimed run also supplies the guard execution from its own epoch.
The terminal heap in the result is the one reported by that execution. -/
inductive ObservedExecution (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) : Prop where
  | direct (serial : pool.claimed = false ∨ limit ≤ 1 ∨ pool.spawned = 0)
      (ran : Steps start [callback jobs] final [pure ()])
  | claimed (epochs : (e : Nat) → Epoch e) (coherent : Coherent epochs) (e : Nat)
      (claimed : pool.claimed = true) (positive : 0 < (epochs e).workers)
      (helpers : (epochs e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
      (admission : Nat → Nat → ParallelPool.Publication.State)
      (seen : Fin (epochs e).workers → Nat → Option Write)
      (schedule : ∀ w < (epochs e).workers, Schedule (admission w))
      (fair : ∀ w < (epochs e).workers, Fair (admission w))
      (visible : ∀ (w : Fin (epochs e).workers) t, (admission w t).1 = .reading →
        Visible epochs (.copyJob e w) (seen w t))
      (trace : Nat → Configuration N)
      (starts : trace 0 = (start, List.replicate ((epochs e).workers+1) (callback jobs)))
      (moves : ∀ t, trace (t+1) = trace t ∨
        AdmittedMove (fun i => i = 0 ∨ ∃ w < (epochs e).workers,
          i = w+1 ∧ (admission w t).1 = .reading) (trace t) (trace (t+1)))
      (progress : ∀ t, (∀ w < (epochs e).workers, (admission w t).1 = .reading) →
        (∃ next, Move (trace t) next) → ∃ u ≥ t, Move (trace u) (trace (u+1)))
      (guard : Nat → Guard (epochs e).workers (epochs e).modifications) (entry : guard 0 = .start)
      (retirement : ParallelPool.Lease.Worker.ObservedRetirement
        (fun (w : Fin (epochs e).workers) u => (admission w.val u).1 = .reading)
        (fun w u => (trace u).2[w.val+1]? = some (pure ())) (epochs e).modifications (fun u => (guard u).outerRead))
      (guardFair : GuardSchedule guard)
      (callerReturned : ∀ t outer, guard t = .tail (.joined outer) → (trace t).2[0]? = some (pure ()))
      (reported : ∀ t outer, guard t = .tail (.joined outer) → final = (trace t).1)
      (sameLoad : ∀ t outer, guard t = .tail (.joined outer) → (epochs e).counter = outer.read)

  /-- A normal exit already observed at a finite time. Supply successful
  callback edges and the guard's actual read on the worker clock. -/
  | normalExit (epochs : (e : Nat) → Epoch e) (coherent : Coherent epochs) (e : Nat)
      (claimed : pool.claimed = true) (positive : 0 < (epochs e).workers)
      (helpers : (epochs e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
      (trace : Nat → Configuration N) (admission : Nat → Nat → ParallelPool.Publication.State)
      (starts : trace 0 = (start,List.replicate ((epochs e).workers+1) (callback jobs)))
      (moves : ∀ t, trace (t+1) = trace t ∨
        AdmittedMove (fun i => i = 0 ∨ ∃ w < (epochs e).workers,
          i = w+1 ∧ (admission w t).1 = .reading) (trace t) (trace (t+1)))
      (log : Worker.MirLog (epochs e).workers) (path : log.Follows graph)
      (checked : Worker.check graph cert = true) (writes : Worker.WritesMatch log.snapshot (epochs e).modifications)
      (seen : Fin (epochs e).workers → Nat → Option Write)
      (onCopy : ∀ u w dest, log u = some (w,.copy,dest) →
        (admission w u).1 = .reading ∧ Visible epochs (.copyJob e w) (seen w u))
      (onOk : ∀ u w dest, log u = some (w,.ok,dest) →
        (trace u).2[w.val+1]? = some (pure ()))
      (caller : Caller.MirLog) (entryPC : Nat) (callerGraph : List Caller.Edge)
      (callerPath : ∀ u a dest, caller u = some (a,dest) → ((caller.state entryPC u).1,a,dest) ∈ callerGraph)
      (onCall : ∀ u dest, caller u = some (.call,dest) → (trace u).2[0]? = some (pure ()))
      (t : Nat) (normal : (caller.state entryPC t).2 = .returned) (reported : (trace t).1 = final)
      (available : (epochs e).counter.source < (epochs e).counter.older.length +
        (counterWindow (epochs e).workers (log.snapshot t).modifications).length)
      (zero : (epochs e).counter.seen.count = 0)

open ParallelPool.Borrow ParallelPool.Lease in
/-- Obtain the cached signing execution from a finite comparison at
normal return and the tested edges of the non-unwinding guard. -/
theorem ObservedExecution.of_guard_exit (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) (records : (e : Nat) → Worker.DispatchRecord e)
    (coherent : Coherent (fun e => (records e).epoch)) (e : Nat)
      (claimed : pool.claimed = true) (positive : 0 < (records e).workers)
      (helpers : (records e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
      (trace : Nat → Configuration N) (admission : Nat → Nat → ParallelPool.Publication.State)
      (starts : trace 0 = (start,List.replicate ((records e).workers+1) (callback jobs)))
      (moves : ∀ t, trace (t+1) = trace t ∨
        AdmittedMove (fun i => i = 0 ∨ ∃ w < (records e).workers,
          i = w+1 ∧ (admission w t).1 = .reading) (trace t) (trace (t+1)))
      (cell : CellLog (fun j => (records j).epoch))
      (onCopy : ∀ u w dest, (records e).blocks.decode (records e).graph u = some (w,.copy,dest) →
        (admission w u).1 = .reading)
      (onOk : ∀ u w dest, (records e).blocks.decode (records e).graph u = some (w,.ok,dest) →
        (trace u).2[w.val+1]? = some (pure ()))
      (caller : Caller.BlockLog) (entryPC : Nat) (callerGraph : List Caller.Edge)
      (callerPath : caller.Follows callerGraph entryPC) (callerLabels : labelsExact callerGraph = true)
      (onCall : ∀ u dest, caller.decode callerGraph entryPC u = some (.call,dest) → (trace u).2[0]? = some (pure ()))
      (normal : ((caller.decode callerGraph entryPC).state entryPC (records e).time).2 = .returned)
      (reported : (trace (records e).time).1 = final)
      (ret : (records e).exitPC = (records e).retPC) (running : (records e).unwinding = false) :
    ObservedExecution jobs pool limit final := by
  let r := records e
  have workerPath := r.blocks.decoded_path r.path r.labels
  have clock := (r.blocks.decode r.graph).clock workerPath
  obtain ⟨writes,available,zero⟩ := clock.finite_exit (e := e) coherent r.checked r.time rfl (r.success ret running)
  exact .normalExit (fun j => (records j).epoch) coherent e claimed positive helpers object trace admission starts moves
    _ workerPath r.checked writes (fun w _ => cell.load (cell.stamp (.copyJob e w)))
    (fun u w dest edge => ⟨onCopy u w dest edge,cell.visible coherent e w⟩) onOk _ entryPC callerGraph
    (fun _ _ _ => caller.decoded_path callerPath callerLabels) onCall
    r.time normal reported available zero

open ParallelPool.Borrow ParallelPool.Lease in
/-- Recover any extracted callback’s normal pool return from a finite comparison at
normal return and the tested edges of the non-unwinding guard. -/
theorem callback_guard_return (cb : Replay.Worker N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) (records : (e : Nat) → Worker.DispatchRecord e)
    (coherent : Coherent (fun e => (records e).epoch)) (e : Nat)
      (claimed : pool.claimed = true) (positive : 0 < (records e).workers)
      (helpers : (records e).workers = min (limit-1) pool.spawned) (object : Nat → Object)
      (trace : Nat → Configuration N)
      (starts : trace 0 = (start,List.replicate ((records e).workers+1) cb))
      (moves : ∀ t, trace (t+1) = trace t ∨ Move (trace t) (trace (t+1)))
      (cell : CellLog (fun j => (records j).epoch))
      (onOk : ∀ u w dest, (records e).blocks.decode (records e).graph u = some (w,.ok,dest) →
        (trace u).2[w.val+1]? = some (pure ()))
      (caller : Caller.BlockLog) (entryPC : Nat) (callerGraph : List Caller.Edge)
      (callerPath : caller.Follows callerGraph entryPC) (callerLabels : labelsExact callerGraph = true)
      (onCall : ∀ u dest, caller.decode callerGraph entryPC u = some (.call,dest) → (trace u).2[0]? = some (pure ()))
      (normal : ((caller.decode callerGraph entryPC).state entryPC (records e).time).2 = .returned)
      (reported : (trace (records e).time).1 = final)
      (ret : (records e).exitPC = (records e).retPC) (running : (records e).unwinding = false) :
    ParallelWorkerPool.Returned pool limit cb start final := by
  let r := records e
  let epochs := fun j => (records j).epoch
  let log := r.blocks.decode r.graph
  have workerPath := r.blocks.decoded_path r.path r.labels
  have clock := log.clock workerPath
  obtain ⟨writes,available,zero⟩ := clock.finite_exit (e := e) coherent r.checked r.time rfl (r.success ret running)
  have callerClock := (caller.decode callerGraph entryPC).clock entryPC callerGraph
    (fun _ _ _ => caller.decoded_path callerPath callerLabels) onCall
  have callerDone := callerClock.normal_returned (fun u done => (moves u).elim
    (fun eq => eq ▸ done) (fun step => step.return_preserved done)) r.time normal
  let source := fun w : Fin r.workers => cell.load (cell.stamp (.copyJob e w))
  have visible (w : Fin r.workers) : Visible epochs (.copyJob e w) (source w) := cell.visible coherent e w
  have onSuccess u w (step : Worker.SnapshotStep r.graph (log.snapshot u) w .ok (log.snapshot (u+1))) :
      (trace u).2[w.val+1]? = some (pure ()) := by
    obtain ⟨dest,fromLog⟩ := log.callback_edge workerPath r.checked (.inr rfl) step
    exact onOk u w dest fromLog
  obtain ⟨returned,_⟩ := observed_zero_returned cb pool limit epochs coherent e claimed positive helpers
    object source visible trace starts moves log.snapshot clock r.checked writes onSuccess r.time
    callerDone available zero
  exact reported ▸ returned

structure ReturnedPublications (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) where
  returned : ParallelWorkerPool.Returned pool limit (callback jobs) start final
  dispatch : PostJoin.Dispatch
  coherence : dispatch.Coherence
  trace : Nat → Configuration N
  last : Nat
  admitted : Nat → Nat → Prop
  starts : trace 0 = (start,List.replicate (dispatch.workers+1) (callback jobs))
  moves : ∀ u, trace (u+1) = trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1))
  terminal : (trace last).1 = final
  stable : ∀ u ≥ last, trace u = trace last

def ReturnedPublications.wrote {jobs pool limit final}
    (run : ReturnedPublications (N:=N) jobs pool limit final) (i : Nat) (v : Array U8 N)
    (setter : PostJoin.Setter run.dispatch.workers) : Prop :=
  ∃ u<run.last, run.admitted u setter.callbackIndex ∧
    PublicationMove jobs i v setter.callbackIndex (run.trace u) (run.trace (u+1))

theorem ReturnedPublications.writes {jobs : TypedPlan N} {pool limit final}
    (history : ReturnedPublications jobs pool limit final) (owns : (jobs.flatten.map Prod.fst).Nodup)
    {i v} (live : final.cells i = some v) : ∃ setter, history.wrote i v setter := by
  obtain ⟨u,early,actor,valid,allowed,step⟩ := trace_publication jobs _ owns history.trace history.admitted
    history.starts history.moves history.last i v (by simpa only [history.terminal] using live)
  obtain ⟨setter,identity⟩ := PostJoin.Setter.of_index valid
  exact ⟨setter,u,early,identity ▸ allowed,identity ▸ step⟩

/-- A slot never becomes empty after publication, and the publishing callback
changes at exactly one index. The time, payload, and worker of that write are unique. -/
theorem ReturnedPublications.publication_unique {jobs : TypedPlan N} {pool limit final}
    (history : ReturnedPublications jobs pool limit final) (owns : (jobs.flatten.map Prod.fst).Nodup)
    {u t i v v' actor actor'}
    (first : PublicationMove jobs i v actor (history.trace u) (history.trace (u+1)))
    (second : PublicationMove jobs i v' actor' (history.trace t) (history.trace (t+1))) :
    u=t ∧ v=v' ∧ actor=actor' := by
  have persists {a b value} (later : a≤b) (live : (history.trace a).1.cells i = some value) :
      (history.trace b).1.cells i = some value :=
    trace_cell_persists jobs _ owns history.trace history.admitted history.starts history.moves later live
  rcases lt_trichotomy u t with earlier|same|later
  · have live := persists (Nat.succ_le_of_lt earlier) first.fresh.2
    exact False.elim (by rw [second.fresh.1] at live; cases live)
  · subst t
    have same : v=v' := Option.some.inj (first.fresh.2.symm.trans second.fresh.2)
    subst v'
    exact ⟨rfl,rfl,first.actor_unique second⟩
  · have live := persists (Nat.succ_le_of_lt later) second.fresh.2
    exact False.elim (by rw [first.fresh.1] at live; cases live)

theorem ReturnedPublications.unique_writer {jobs : TypedPlan N} {pool limit final}
    (history : ReturnedPublications jobs pool limit final) (owns : (jobs.flatten.map Prod.fst).Nodup)
    {i v} (live : final.cells i = some v) : ∃! setter, history.wrote i v setter := by
  obtain ⟨setter,origin⟩ := history.writes owns live
  refine ⟨setter,origin,?_⟩
  intro other also
  obtain ⟨u,_,_,first⟩ := also
  obtain ⟨t,_,_,second⟩ := origin
  exact PostJoin.Setter.callbackIndex_injective (history.publication_unique owns first second).2.2

open ParallelPool.Publication in
/-- Normal return keeps the publication history of its own callback trace.
A direct dispatch supplies a clock on its finite path. A claimed dispatch
keeps the same clock used to check its helper admissions. -/
theorem ObservedExecution.returned_with_publications (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (observed : ObservedExecution jobs pool limit final) :
    Nonempty (ReturnedPublications jobs pool limit final) := by
  cases observed with
  | direct serial ran =>
    obtain ⟨trace,t,first,moves,stable⟩ := clock_of_steps
      (a:=(start,[callback jobs])) (b:=(final,[pure ()])) ran
    have last : (trace t).1 = final := congrArg Prod.fst (stable t (Nat.le_refl _))
    exact ⟨⟨.direct serial ran,.direct,(),trace,t,fun _ _ => True,first,
      fun t => (moves t).imp id Move.admitted,last,
      fun u after => (stable u after).trans (stable t (Nat.le_refl _)).symm⟩⟩
  | claimed epochs co e claimed positive helpers object admission seen schedule fair visible
      trace starts moves progress guard entry retirement guardFair callerReturned reported sameLoad =>
    obtain ⟨ready,reading⟩ := all_fair_readers (epochs e).workers admission schedule fair
    have callbacks : FairCallbacks trace :=
      fair_after (fun t => (moves t).imp id AdmittedMove.move) ready
        (fun t later => progress t (reading t later))
    obtain ⟨t,outer,joined,result,stable⟩ := fair_observed_claimed_returned jobs pool limit owns
      epochs co e claimed positive helpers object (fun w => seen w ready)
      (fun w => visible w ready (reading ready (Nat.le_refl _) w w.isLt))
      trace starts callbacks (fun w u => (admission w.val u).1 = .reading)
      ⟨ready,fun u later w => reading u later w w.isLt⟩ guard entry retirement guardFair callerReturned sameLoad
    have last := (reported t outer joined).symm
    let admitted (u i : Nat) : Prop := i = 0 ∨ ∃ w < (epochs e).workers,
      i = w+1 ∧ (admission w u).1 = .reading
    exact ⟨⟨last ▸ result,.claimed epochs e,co,trace,t,admitted,starts,moves,last,stable⟩⟩
  | normalExit epochs co e claimed positive helpers object trace admission starts moves
      log path checked writes seen onCopy onOk caller entryPC callerGraph callerPath onCall t normal reported available zero =>
    rename_i graph cert
    have clock := log.clock path
    have callerClock := caller.clock entryPC callerGraph callerPath onCall
    have callbackMoves := fun u => (moves u).imp id AdmittedMove.move
    have callerReturned := callerClock.normal_returned (fun u done => (callbackMoves u).elim
      (fun eq => eq ▸ done) (fun step => step.return_preserved done)) t normal
    have lower := (ParallelPool.Borrow.coherent_counter_bounds epochs co e).1
    have wordLow : (epochs e).counter.seen.count < 2 := by omega
    obtain ⟨_,_,cleanup,finished,_⟩ := clock.guard_outcomes checked writes t _ lower available wordLow
    have copied (w : Fin (epochs e).workers) := clock.copied_before_retirement t w
      ⟨cleanup w,finished w⟩
    let source := fun w => seen w (copied w).choose
    have visible (w : Fin (epochs e).workers) : ParallelPool.Lease.Visible epochs (.copyJob e w) (source w) := by
      obtain ⟨dest,fromLog⟩ := log.callback_edge path checked (.inl rfl) (copied w).choose_spec.2
      exact (onCopy _ w dest fromLog).2
    have onSuccess u w (step : ParallelPool.Lease.Worker.SnapshotStep graph (log.snapshot u) w .ok (log.snapshot (u+1))) :
        (trace u).2[w.val+1]? = some (pure ()) := by
      obtain ⟨dest,fromLog⟩ := log.callback_edge path checked (.inr rfl) step
      exact onOk u w dest fromLog
    obtain ⟨returned,stable⟩ := observed_zero_returned (callback jobs) pool limit epochs co e claimed positive
      helpers object source visible trace starts callbackMoves log.snapshot clock checked writes onSuccess t
      callerReturned available zero
    exact ⟨⟨reported ▸ returned,.claimed epochs e,co,trace,t,_,starts,moves,reported,stable⟩⟩

theorem ObservedExecution.returned (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (final : CachePoolHeap N) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (observed : ObservedExecution jobs pool limit final) :
    ParallelWorkerPool.Returned pool limit (callback jobs) start final := by
  obtain ⟨run⟩ := observed.returned_with_publications jobs pool limit final owns
  exact run.returned

/-- The pool's normal return supplies the terminal typed heap. The callback
events are relaxed ticket increments and successful OnceLock publications. -/
theorem terminal_of_callbacks (jobs : TypedPlan N) (count : Nat) (live : 0<count)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (final : CachePoolHeap N)
    (threads : List (Replay.Worker N))
    (ran : ParallelWorkerInterleave.Steps start (List.replicate count (callback jobs)) final threads)
    (normal : ∀ t∈threads, t=pure ()) :
    let st : TypedHeap N := ⟨jobs.length,final.counter,[],final.cells⟩
    Reach jobs count st ∧ ¬∃ next, ParallelCached.Tickets.Step jobs st next := by
  obtain ⟨issued,frames,programs,reached⟩ := related_steps jobs count owns (initial_related jobs count) ran
  have drained : frames.filterMap id=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro writes mem
    obtain ⟨frame,present,found⟩ := List.mem_filterMap.mp mem
    have finished := normal (code jobs frame) (programs ▸ List.mem_map_of_mem present)
    cases frame with
    | none => contradiction
    | some pending =>
      change resume jobs pending = pure () at finished
      rw [resume_step] at finished
      exact not_vis_ret finished.symm
  have terminal : ¬∃ next, ParallelCached.Tickets.Step jobs (project final issued frames) next := by
    rintro ⟨_,step⟩
    exact step_has_live jobs step drained
  have countEq := (maximal_join reached live owns terminal).1
  have balance := (counter_exact reached).1
  change final.counter+ (frames.filterMap id).length=issued+count at balance
  change final.counter=jobs.length+count at countEq
  rw [drained,List.length_nil,Nat.add_zero,countEq] at balance
  have all : issued=jobs.length := by omega
  exact ⟨by simpa only [project,all,drained] using reached,
    by simpa only [project,all,drained] using terminal⟩

theorem returned_join (jobs : TypedPlan N) (pool : PoolOutcome) (limit : Nat)
    (positive : 0<limit) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (final : CachePoolHeap N) (joined : ParallelWorkerPool.Returned pool limit (callback jobs) start final) :
    let st : TypedHeap N := ⟨jobs.length,final.counter,[],final.cells⟩
    ∃ workers, 0<workers ∧ workers≤limit ∧ Reach jobs workers st ∧
      ¬∃ next, ParallelCached.Tickets.Step jobs st next := by
  let count := participants pool limit
  have live : 0<count := by unfold count participants; split <;> omega
  have bound : count≤limit := by
    unfold count participants
    split
    · have := Nat.min_le_left (limit-1) pool.spawned
      omega
    · omega
  obtain ⟨threads,ran,normal⟩ := joined.callbacks
  exact ⟨count,live,bound,terminal_of_callbacks jobs count live owns final threads ran normal⟩

/-- The scheduled atomic action at this callback index introduced the observed
    cell value. The heap and both callback lists belong to that transition. -/
def InstalledAt (slot : Nat) (value : Array U8 N) (actor : Nat) (a b : Configuration N) : Prop :=
  a.1.cells slot ≠ some value ∧ b.1.cells slot = some value ∧
    AdmittedMove (fun i => i=actor) a b

def clockWriter (dispatch : PostJoin.Dispatch) (trace : Nat → Configuration N)
    (admitted : Nat → Nat → Prop) (last slot : Nat) (value : Array U8 N)
    (setter : PostJoin.Setter dispatch.workers) : Prop :=
  ∃ u<last, admitted u setter.callbackIndex ∧ InstalledAt slot value setter.callbackIndex (trace u) (trace (u+1))

theorem clock_writer (dispatch : PostJoin.Dispatch) (cb : Replay.Worker N) (trace : Nat → Configuration N)
    (admitted : Nat → Nat → Prop) (starts : trace 0=(start,List.replicate (dispatch.workers+1) cb))
    (moves : ∀ u, trace (u+1)=trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1)))
    (last slot : Nat) (v : Array U8 N) (new : (trace last).1.cells slot=some v) :
    ∃ setter, clockWriter dispatch trace admitted last slot v setter := by
  induction last with
  | zero => simp [starts,start] at new
  | succ u ih =>
    by_cases old : (trace u).1.cells slot=some v
    · obtain ⟨setter,t,early,allowed,edge⟩ := ih old
      exact ⟨setter,t,by omega,allowed,edge⟩
    · obtain same|edge := moves u
      · exact False.elim (old (same ▸ new))
      have length := (callback_prefix cb _ trace starts (fun t => (moves t).imp id AdmittedMove.move) u).2
      have locate {a b : Configuration N} (step : AdmittedMove (admitted u) a b)
          (len : a.2.length=dispatch.workers+1) :
          ∃ setter : PostJoin.Setter dispatch.workers, admitted u setter.callbackIndex ∧
            AdmittedMove (fun i => i=setter.callbackIndex) a b := by
        cases step with
        | atomic h left right f k enabled =>
          simp only [List.length_append,List.length_cons] at len
          obtain ⟨setter,index⟩ := PostJoin.Setter.of_index (show left.length<dispatch.workers+1 by omega)
          exact ⟨setter,index ▸ enabled,.atomic h left right f k index.symm⟩
      obtain ⟨setter,allowed,atSetter⟩ := locate edge length
      exact ⟨setter,u,by omega,allowed,old,new,atSetter⟩

theorem terminal_slots (jobs : TypedPlan N) (workers xmss fors : Nat) (live : 0<workers)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) (final : CachePoolHeap N)
    (run : Reach jobs workers (⟨jobs.length, final.counter, [], final.cells⟩ : TypedHeap N))
    (stopped : ¬∃ next, ParallelCached.Tickets.Step jobs (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N) next)
    (i : Nat) : (∃ v, final.cells i = some v) ↔ i < xmss+fors := by
  have owns := cover.nodup_iff.mpr List.nodup_range
  have drained := (maximal_join run live owns stopped).2.2
  rw [← List.mem_range, ← cover.mem_iff, List.mem_map, ← allWrites jobs]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨ticket, hTicket, hValue⟩ := (ParallelCached.joined drained i v).mp hv
    exact ⟨(i,v), ⟨ticket,hTicket,hValue⟩, rfl⟩
  · rintro ⟨⟨_,v⟩, ⟨ticket,hTicket,hValue⟩, rfl⟩
    exact ⟨v,(ParallelCached.joined drained _ _).mpr ⟨ticket,hTicket,hValue⟩⟩

/-- A physical read after a terminal schedule can use the writer of the
    observed callback transition, including when the callback was extracted. -/
theorem terminal_publication (jobs : TypedPlan N) (workers xmss fors : Nat) (live : 0<workers)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) (final : CachePoolHeap N)
    (run : Reach jobs workers (⟨jobs.length, final.counter, [], final.cells⟩ : TypedHeap N))
    (stopped : ¬∃ next, ParallelCached.Tickets.Step jobs (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N) next)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (wrote : Nat → Array U8 N → PostJoin.Setter dispatch.workers → Prop)
    (writer : ∀ i v, final.cells i=some v → ∃ setter, wrote i v setter)
    (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat) (memory : Nat → Nat → Array U8 N)
    (obs : PostJoin.Observation dispatch final.cells layout flag memory wrote) :
    let row := fun isFors i => if isFors then xmss+i else i
    ofPublication final.counter xmss fors (fun b i => layout (row b i))
      (fun b i => flag (row b i)) (fun b i => memory (row b i)) = final := by
  have slot := terminal_slots jobs workers xmss fors live cover final run stopped
  have get (i : Nat) (inside : i < xmss+fors) :
      (ParallelOnceRead.getRef (layout i) (flag i)).map (memory i) = final.cells i := by
    obtain ⟨v,hv⟩ := (slot i).mpr inside
    obtain ⟨setter,published⟩ := writer i v hv
    exact (obs.read_cell co hv published).trans hv.symm
  cases final with
  | mk counter cells =>
    apply congrArg (CachePoolHeap.mk counter)
    funext i
    by_cases hx : i < xmss
    · simp [hx, get i (by omega : i < xmss+fors)]
    by_cases hf : i < xmss+fors
    · have index : xmss+(i-xmss)=i := by omega
      simp [hx, hf, index, get i hf]
    · have empty : cells i = none := by
        cases h : cells i with
        | none => rfl
        | some v => exact False.elim (hf ((slot i).mp ⟨v,h⟩))
      simp [hx, hf, empty]

/-- The implementation callback trace itself supplies the physical writer.
    The memory observation relates actual flags and payloads to that trace. -/
theorem callback_publication (jobs : TypedPlan N) (workers xmss fors : Nat) (live : 0<workers)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) (final : CachePoolHeap N)
    (run : Reach jobs workers (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N))
    (stopped : ¬∃ next, ParallelCached.Tickets.Step jobs (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N) next)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence) (cb : Replay.Worker N)
    (trace : Nat → Configuration N) (admitted : Nat → Nat → Prop)
    (starts : trace 0=(start,List.replicate (dispatch.workers+1) cb))
    (moves : ∀ u, trace (u+1)=trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1)))
    (last : Nat) (exitHeap : (trace last).1=final)
    (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat) (memory : Nat → Nat → Array U8 N)
    (obs : PostJoin.Observation dispatch final.cells layout flag memory (clockWriter dispatch trace admitted last)) :
    let row := fun isFors i => if isFors then xmss+i else i
    ofPublication final.counter xmss fors (fun b i => layout (row b i))
      (fun b i => flag (row b i)) (fun b i => memory (row b i)) = final := by
  apply terminal_publication jobs workers xmss fors live cover final run stopped dispatch co _ _ layout flag memory obs
  intro i v hv
  exact clock_writer dispatch cb trace admitted starts moves last i v (exitHeap ▸ hv)

/-- Observations used by the physical readback of a completed callback trace. -/
structure SlotReadback (cb : Replay.Worker N) (final : CachePoolHeap N) where
  dispatch : PostJoin.Dispatch
  coherence : dispatch.Coherence
  trace : Nat → Configuration N
  admitted : Nat → Nat → Prop
  starts : trace 0=(start,List.replicate (dispatch.workers+1) cb)
  moves : ∀ u, trace (u+1)=trace u ∨ AdmittedMove (admitted u) (trace u) (trace (u+1))
  last : Nat
  exitHeap : (trace last).1=final
  layout : Nat → ParallelOnceRead.Layout
  flag : Nat → Nat → Nat
  memory : Nat → Nat → Array U8 N
  observed : PostJoin.Observation dispatch final.cells layout flag memory (clockWriter dispatch trace admitted last)

/-- With a physical observation, read the flag and payload fields of each
    allocation. The heap view is also available to model-only consumers. -/
def readHeap {cb : Replay.Worker N} {final : CachePoolHeap N}
    (xmss fors : Nat) : Option (SlotReadback cb final) → CachePoolHeap N
  | none => final
  | some r =>
    let row := fun isFors i => if isFors then xmss+i else i
    ofPublication final.counter xmss fors (fun b i => r.layout (row b i))
      (fun b i => r.flag (row b i)) (fun b i => r.memory (row b i))

theorem readHeap_eq {cb : Replay.Worker N} {final : CachePoolHeap N} (jobs : TypedPlan N)
    (workers xmss fors : Nat) (live : 0<workers)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (run : Reach jobs workers (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N))
    (stopped : ¬∃ next, ParallelCached.Tickets.Step jobs (⟨jobs.length,final.counter,[],final.cells⟩ : TypedHeap N) next)
    (reads : Option (SlotReadback cb final)) : readHeap xmss fors reads=final := by
  cases reads with
  | none => rfl
  | some r =>
    exact callback_publication jobs workers xmss fors live cover final run stopped r.dispatch
      r.coherence cb r.trace r.admitted r.starts r.moves r.last r.exitHeap r.layout r.flag r.memory r.observed

/-- Every physical slot read after a normal return agrees with the corresponding
cell of the terminal ticket heap. The planner covers both arrays exactly. -/
theorem returned_publication (jobs : TypedPlan N) (pool : PoolOutcome) (limit xmss fors : Nat)
    (positive : 0 < limit) (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (final : CachePoolHeap N) (history : ReturnedPublications jobs pool limit final)
    (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat)
    (memory : Nat → Nat → Array U8 N)
    (obs : PostJoin.Observation history.dispatch final.cells layout flag memory history.wrote) :
    let row := fun isFors i => if isFors then xmss+i else i
    ofPublication final.counter xmss fors (fun b i => layout (row b i))
      (fun b i => flag (row b i)) (fun b i => memory (row b i)) = final := by
  have owns := cover.nodup_iff.mpr List.nodup_range
  obtain ⟨workers,live,_,run,stopped⟩ := returned_join jobs pool limit positive owns final history.returned
  exact terminal_publication jobs workers xmss fors live cover final run stopped _ history.coherence _
    (fun _ _ hv => history.writes owns hv) layout flag memory obs

end CachePoolHeap

/-- A cached-signing runtime can be supplied by the source pool's normal-return
relation. The physical result is exactly the heap observed at the pool exit. -/
def CacheRuntime.ofReturned {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J)))
    (sort_perm : ∀ {J : Type} (jobs : List (U64 × J)), sort jobs ⦃ out => out.Perm jobs ⦄)
    (execute : Nat → TypedPlan N → Result (PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out =>
        ParallelWorkerPool.Returned out.1 limit (CachePoolHeap.callback jobs) CachePoolHeap.start out.2 ⦄) :
    CacheRuntime N where
  available := available
  sort := sort
  sort_perm := sort_perm
  join limit _ _ jobs := do
    let (_,heap) ← execute limit jobs
    ok ⟨jobs.length,heap.counter,[],heap.cells⟩
  joined limit _ _ jobs positive capacity coverage := by
    have ownership := coverage.nodup_iff.mpr List.nodup_range
    apply WP.spec_bind (observed limit jobs positive capacity ownership)
    rintro ⟨pool,heap⟩ returned
    exact (WP.spec_ok _).mpr (CachePoolHeap.returned_join jobs pool limit positive ownership heap returned)

/-- Public cached callers can use one runtime contract expressed in terms of
the observed serial or claimed execution of each requested dispatch. -/
def CacheRuntime.ofObserved {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J)))
    (sort_perm : ∀ {J : Type} (jobs : List (U64 × J)), sort jobs ⦃ out => out.Perm jobs ⦄)
    (execute : Nat → TypedPlan N → Result (PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄) :
    CacheRuntime N :=
  CacheRuntime.ofReturned available sort sort_perm execute (fun limit jobs positive fits owns =>
    WP.spec_mono (observed limit jobs positive fits owns) (fun out ran => ran.returned jobs out.1 limit out.2 owns))

/-- A normal trace of the weighted-job sort supplies the permutation needed by
the cached queue. This adapter uses that trace alongside the pool observation. -/
abbrev ObservedSort (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J))) : Prop :=
  ∀ {J : Type} (jobs : List (U64 × J)), sort jobs ⦃ out =>
    ParallelCached.SortDriver.Execution (fun a b => decide (b.1.val < a.1.val)) jobs out ⦄

def CacheRuntime.ofObservedSort {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J)))
    (sorted : ObservedSort sort)
    (execute : Nat → TypedPlan N → Result (PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄) :
    CacheRuntime N :=
  CacheRuntime.ofObserved available sort
    (fun jobs => WP.spec_mono (sorted jobs) (fun _ ran => ran.perm)) execute observed

def modeledWeightedSort {J : Type} (jobs : List (U64 × J)) : Result (List (U64 × J)) :=
  match ParallelCached.SortDriver.sortAt (fun x => x.1.val) jobs with
  | some out => ok out
  | none => fail .panic

theorem modeled_weighted_sort_observed : ObservedSort (@modeledWeightedSort) := by
  intro J jobs
  obtain ⟨out, returned, trace⟩ := ParallelCached.SortDriver.sortAt_returns (fun x => x.1.val) jobs
  rw [modeledWeightedSort,returned]
  exact (WP.spec_ok _).mpr trace

/-- This adapter discharges sorting with the checked sort model. Only the
pool execution observation remains as a runtime input. -/
def CacheRuntime.ofModeledSort {N : Usize} (available : Usize)
    (execute : Nat → TypedPlan N → Result (PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄) :
    CacheRuntime N :=
  CacheRuntime.ofObservedSort available (@modeledWeightedSort) modeled_weighted_sort_observed execute observed

end CacheopsRust.cache.parallelSign
