import Parallel.WorkerReducerCut

open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive
open ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave ParallelWorkerCounterSafety
open ParallelWorkerFrozenReads ParallelDispatchWrites ParallelReducerPeers ParallelPhaseOne.Mixed

namespace ParallelWorkerSplitCut

/-- A finite read/write segment with a constructive execution on unoccupied
destinations. The count and ready flag also stay fixed while the leader runs. -/
structure Productive (base : Shared N) (tail p : Program (Shared N) A) (ws : List (Publication N)) : Prop where
  segment : Segment base tail p ws
  perform : ∀ (h : Shared N), Extends base h → (ws.map Publication.key).Nodup →
    (∀ w∈ws,h.cells w.key=none) → ∃ t, Steps h [p] t [tail] ∧ Changed h t ws ∧ t.counts=h.counts ∧ t.ready=h.ready

theorem Productive.stop (base : Shared N) (p : Program (Shared N) A) : Productive base p p [] :=
  ⟨.stop,fun h _ _ _ => ⟨h,.refl,.initial h,rfl,rfl⟩⟩

theorem Productive.read {p : Program (Shared N) A} {v : A} (read : Reads base p v)
    (k : A → Program (Shared N) B) {ws} (after : Productive base tail (k v) ws) :
    Productive base tail (p >>= k) ws := by
  refine ⟨Segment.read read k after.segment,?_⟩
  intro h ext unique free
  obtain ⟨t,ran,changed,counters,ready⟩ := after.perform h ext unique free
  exact ⟨t,(read.resume ext k [] []).trans ran,changed,counters,ready⟩

theorem Productive.store {N T B} {base : Shared N} (ref : Physical N T) (v : T) (d : core.fmt.Debug T)
    (msg : Str) (p tail : Program (Shared N) B) {ws} (after : Productive base tail p ws) :
    Productive base tail (do
      let answer ← (ParallelWorkerCounterSafety.set ref v).raw
      let _ ← liftM (core.result.Result.expect d answer msg)
      p) (⟨ref.key,ref.payloadType.symm ▸ v⟩::ws) := by
  refine ⟨Segment.store ref v d msg p tail after.segment,?_⟩
  intro h ext unique free
  let w : Publication N := ⟨ref.key,ref.payloadType.symm ▸ v⟩
  let t := put w.key w.value h
  have vacant := free w List.mem_cons_self
  have distinct := List.nodup_cons.mp unique
  have updates : Extends base t := fun k val old => put_keeps w ⟨k,val⟩ h (ext k val old)
  obtain ⟨u,run,changed,counters,ready⟩ := after.perform t updates distinct.2 (by
    intro v mem
    have ne : w.key≠v.key := by intro eq; apply distinct.1; change w.key∈ws.map Publication.key; rw [eq]; exact List.mem_map_of_mem mem
    change (put w.key w.value h).cells v.key=none
    simpa [put,slot,vacant,ParallelWorkerHeap.frame _ _ _ ne] using free v (List.mem_cons_of_mem w mem))
  rw [checkedStore_eq]
  refine ⟨u,?_,Changed.prepend w vacant changed,?_,?_⟩
  · have atomic (f : Shared N → Shared N) (k : Shared N → Program (Shared N) B) (v : Program (Shared N) B)
        (eq : k h=v) : Steps h [ITree.vis (.atomic f) k] (f h) [v] := by
      subst v; exact (Step.atomic h [] [] f k).single
    apply Relation.ReflTransGen.trans _ run
    apply atomic
    change h.cells ref.key=none at vacant
    simp [vacant]
  · simpa [t,put,slot,vacant,write] using counters
  · simpa [t,put,slot,vacant,write] using ready

end ParallelWorkerSplitCut

namespace ParallelReducerPeers
open ParallelPhaseOne

/-- Preserve all peer continuations while the scheduler runs the reducer alone. -/
theorem leader_run {p : Plan N J} (next : Bool → Program (Shared N) Unit)
    {h t : Shared N} {roles : List Role} (hl : roles.count .leader=1)
    {q q' : Program (Shared N) Unit} (solo : Steps h [q] t [q']) :
    Steps h (roles.map (Role.code p next q)) t (roles.map (Role.code p next q')) := by
  obtain ⟨l,r,split⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0<roles.count .leader))
  subst roles
  simp only [List.count_append,List.count_cons_self] at hl
  have a := List.count_eq_zero.mp (by omega : l.count .leader=0)
  have b := List.count_eq_zero.mp (by omega : r.count .leader=0)
  simp only [List.map_append,List.map_cons,Role.code]
  rw [no_leader next q' q l a,no_leader next q' q r b]
  let frame := fun (x : Shared N × List (Program (Shared N) Unit)) =>
    (x.1,l.map (Role.code p next q) ++ x.2 ++ r.map (Role.code p next q))
  have lift {x y : Shared N × List (Program (Shared N) Unit)}
      (steps : Relation.ReflTransGen (fun x y : Shared N × List (Program (Shared N) Unit) => Step x.1 x.2 y.1 y.2) x y) :
      Steps (frame x).1 (frame x).2 (frame y).1 (frame y).2 := by
    induction steps with
    | refl => exact .refl
    | @tail y z _ edge ih =>
      apply ih.follow
      rcases y with ⟨h,ys⟩; rcases z with ⟨t,zs⟩
      change Step h ys t zs at edge
      cases edge with
      | atomic left right f k =>
        simpa [frame,List.append_assoc] using Step.atomic _ (l.map (Role.code p next q)++left) (right++r.map (Role.code p next q)) f k
  simpa [frame,List.append_assoc] using lift (x:=(h,[q])) (y:=(t,[q'])) solo

end ParallelReducerPeers
