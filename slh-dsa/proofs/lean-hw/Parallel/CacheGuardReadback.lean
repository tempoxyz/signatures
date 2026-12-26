import Parallel.CacheByteVisibility

open Aeneas Aeneas.Std ParallelWorkerInterleave
namespace CacheopsRust.cache.parallelSign
open CachePoolHeap CachePoolHeap.Replay ParallelPool.Borrow ParallelPool.Lease

private theorem preserve_frame {i : Nat} {left right : List (Frame N)} {ws : Writes N} {replacement : Frame N}
    (prior : (left ++ .running ws::right)[i]?=some .returned) :
    (left ++ replacement::right)[i]?=some .returned := by
  by_cases early : i<left.length
  · rw [List.getElem?_append_left early] at prior ⊢
    exact prior
  · have later : left.length ≤ i := by omega
    rw [List.getElem?_append_right later] at prior ⊢
    cases off : i-left.length with
    | zero => simp [off] at prior
    | succ j => simpa [off] using prior

theorem CachePoolHeap.Replay.OwnedTick.preserves_frame {i : Nat} {a b : OwnedState N} (step : OwnedTick jobs actor event a b)
    (prior : a.frames[i]?=some .returned) : b.frames[i]?=some .returned := by
  cases step <;> exact preserve_frame prior

private theorem tick_length {a b : OwnedState N} (step : OwnedTick jobs actor event a b) :
    b.frames.length=a.frames.length := by cases step <;> simp

/-- The callback-side observations associated with one concrete worker
    block log and caller block log. Return is a decoded control-flow
    event at the sampled guard exit. -/
structure ReturnLog (records : (e : Nat) → Worker.DispatchRecord e) (e : Nat) (frames : Nat → List α) (finished : α) where
  caller : Caller.BlockLog
  entryPC : Nat
  graph : List Caller.Edge
  path : caller.Follows graph entryPC
  labels : labelsExact graph=true
  onCall : ∀ u dest, caller.decode graph entryPC u=some (.call,dest) → (frames u)[0]?=some finished
  onOk : ∀ u w dest, (records e).blocks.decode (records e).graph u=some (w,.ok,dest) →
    (frames u)[w.val+1]?=some finished
  normal : ((caller.decode graph entryPC).state entryPC (records e).time).2=.returned
  exit : (records e).exitPC=(records e).retPC
  notUnwinding : (records e).unwinding=false

abbrev GuardFrames (records : (e : Nat) → Worker.DispatchRecord e) (e : Nat) (trace : Nat → OwnedState N) :=
  ReturnLog records e (fun t => (trace t).frames) .returned

theorem ReturnLog.retired {frames : Nat → List α} {records : (e : Nat) → Worker.DispatchRecord e}
    (guard : ReturnLog records e frames finished) (coherent : Coherent (fun j => (records j).epoch))
    (size : ∀ t, (frames t).length = (records e).workers+1)
    (persist : ∀ (i t : Nat), (frames t)[i]? = some finished → (frames (t+1))[i]? = some finished) :
    frames (records e).time = List.replicate ((records e).workers+1) finished := by
  let r := records e
  let worker := r.blocks.decode r.graph
  have path := r.blocks.decoded_path r.path r.labels
  have clock := worker.clock path
  obtain ⟨writes,available,zero⟩ := clock.finite_exit (e:=e) coherent r.checked r.time rfl (r.success guard.exit guard.notUnwinding)
  have caller := (guard.caller.decode guard.graph guard.entryPC).clock guard.entryPC guard.graph
    (fun _ _ _ => guard.caller.decoded_path guard.path guard.labels) guard.onCall
  have callerDone := caller.normal_returned (persist 0) r.time guard.normal
  have ok (u) (w : Fin r.workers)
      (step : Worker.SnapshotStep r.graph (worker.snapshot u) w .ok (worker.snapshot (u+1))) :
      (frames u)[w.val+1]?=some finished := by
    obtain ⟨dest,took⟩ := worker.callback_edge path r.checked (.inr rfl) step
    exact guard.onOk u w dest took
  have helpers := clock.zero_guard_returned r.checked writes ok (fun w => persist (w.val+1))
    r.time r.epoch.counter (coherent_counter_bounds _ coherent e).1 available zero
  apply List.eq_replicate_iff.mpr
  refine ⟨size _,?_⟩
  intro f mem
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  cases i with
  | zero => exact Option.some.inj (atIndex.symm.trans callerDone)
  | succ i =>
    have within := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [size] at within
    exact Option.some.inj (atIndex.symm.trans (helpers ⟨i,by dsimp [r]; omega⟩))

theorem GuardFrames.retired {records : (e : Nat) → Worker.DispatchRecord e} {trace : Nat → OwnedState N}
    (guard : GuardFrames records e trace) (coherent : Coherent (fun j => (records j).epoch))
    (count : (trace 0).frames.length=(records e).workers+1) (moves : OwnedMoves jobs trace admitted) :
    (trace (records e).time).frames=List.replicate ((records e).workers+1) .returned := by
  let r := records e
  have persist (i t : Nat) (prior : (trace t).frames[i]?=some .returned) :
      (trace (t+1)).frames[i]?=some .returned := by
    rcases moves t with same|⟨_,_,_,step⟩
    · rwa [same]
    · exact step.preserves_frame prior
  have size (t : Nat) : (trace t).frames.length=r.workers+1 := by
    induction t with
    | zero => exact count
    | succ t ih =>
      rcases moves t with same|⟨_,_,_,step⟩
      · rwa [same]
      · exact (tick_length step).trans ih
  exact ReturnLog.retired guard coherent size persist

theorem stable_retired {trace : Nat → OwnedState N} (moves : OwnedMoves jobs trace admitted)
    (done : (trace last).frames=List.replicate n .returned) :
    ∀ u≥last, trace u=trace last := by
  have impossible {a b : OwnedState N} {actor event} (one : OwnedTick jobs actor event a b)
      (retired : a.frames=List.replicate n .returned) : False := by
    have allDone := (List.eq_replicate_iff.mp retired).2
    cases one with
    | fetch => cases allDone (.running []) (by simp)
    | cell _ _ _ _ i v tail _ _ _ => cases allDone (.running ((i,v)::tail)) (by simp)
  intro u hu
  induction hu with
  | refl => rfl
  | step h ih =>
    rcases moves _ with same|⟨_,_,_,step⟩
    · exact same.trans ih
    · exact False.elim (impossible step (ih ▸ done))

theorem progress_of_retired {trace : Nat → OwnedState N} (moves : OwnedMoves jobs trace admitted)
    (done : (trace last).frames=List.replicate n .returned) (run : Writes N → Worker N) :
    ∀ t, (∃ next, Move ((trace t).erase.project run) next) → ∃ u≥t, trace (u+1)≠trace u := by
  classical
  intro t enabled
  by_contra unchanged
  push Not at unchanged
  have fixed (d : Nat) : trace (t+d)=trace t := by
    induction d with
    | zero => rfl
    | succ d ih => exact (unchanged (t+d) (Nat.le_add_right _ _)).trans ih
  have same := (fixed last).symm.trans (stable_retired moves done (t+last) (by omega))
  rw [same] at enabled
  obtain ⟨_,step⟩ := enabled
  apply step.not_after_all_returns (value:=())
  intro worker mem
  change worker ∈ (trace last).frames.map (codeFor run) at mem
  rw [done,List.map_replicate] at mem
  exact (List.mem_replicate.mp mem).2

/-- A recorded successful guard exit supplies the progress witness for the
    actual observed source trace. No fairness of the OS or CAS is required. -/
noncomputable def GuardFrames.sourceFill {N : Usize} {out : PhysicalReturn N} {jobs : TypedPlan N}
    (records : (e : Nat) → Worker.DispatchRecord e) (e : Nat)
    (coherent : Coherent (fun j => (records j).epoch)) (run : Writes N → Worker N)
    (instructions : EachInstruction jobs run) (geometry : ArrayGeometry xmss fors out)
    (count : slhdsa.ParallelKeygenHost.participants out.pool limit=(records e).workers+1)
    (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop) (moves : OwnedMoves jobs trace admitted)
    (starts : trace 0=⟨0#usize,fun _ => .empty,List.replicate ((records e).workers+1) (.running [])⟩)
    (guard : GuardFrames records e trace) : SourceFill jobs limit xmss fors out where
  run := run
  instructions := instructions
  geometry := geometry
  dispatch := .claimed (fun j => (records j).epoch) e
  coherent := coherent
  count := count
  trace := trace
  admitted := admitted
  starts := starts
  moves := moves
  progress := progress_of_retired moves (guard.retired coherent (by simp [starts]) moves) run

/-- Use the same claimed epoch for the resolved callback objects, the
    guard's counter sample, and the post-join cell loads. The finite guard
    observations supply retirement on this exact clock. -/
theorem GuardFrames.physical_return {N : Usize} {out : PhysicalReturn N} {jobs : TypedPlan N}
    (fill : SourceFill jobs limit xmss fors out) (records : (e : Nat) → Worker.DispatchRecord e) (e : Nat)
    (coherent : Coherent (fun j => (records j).epoch))
    (epoch : fill.dispatch=.claimed (fun j => (records j).epoch) e)
    (claimed : out.pool.claimed=true) (positive : 0<(records e).workers)
    (helpers : (records e).workers=min (limit-1) out.pool.spawned)
    (object : Nat → Object) (cell : CellLog (fun j => (records j).epoch))
    (guard : GuardFrames records e fill.trace) (memory : fill.MemoryReads (records e).time)
    (capacity : jobs.length+(fill.dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned out.pool limit (fill.run []) start (out.readHeap xmss fors) ∧
      out.readHeap xmss fors=(fill.trace (records e).time).erase.1.heap := by
  let r := records e
  have workers : fill.dispatch.workers=r.workers := by rw [epoch]; rfl
  have count : (fill.trace 0).frames.length=r.workers+1 := by simp [fill.starts,workers]
  have done := guard.retired coherent count fill.moves
  have initial : (fill.trace 0).erase=FillState.initial (fill.dispatch.workers+1) := by rw [fill.starts]; rfl
  have stopped : (fill.trace r.time).frames=List.replicate (fill.dispatch.workers+1) .returned := workers ▸ done
  let reads := memory.reads stopped capacity cover
  let clock := fun t => (fill.trace t).erase
  let src := fun t => (clock t).project fill.run
  let flags := fill.moves.erase.flag_observation initial (out.layoutAt xmss) (out.flagAt xmss)
    reads.loads reads.loaded reads.coherence
  have bytes := reads.sources
  rw [fill.geometry.xmssValid.1] at bytes
  have eq := (fill.moves.erase.physical_return fill.run fill.instructions out limit xmss fors fill.geometry
    fill.dispatch fill.coherent fill.count cover capacity clock fill.admitted initial r.time stopped
    reads.counter flags bytes).2
  obtain ⟨first,edges⟩ := fill.moves.erase.project fill.run fill.instructions _ (cover.nodup_iff.mpr List.nodup_range)
    capacity clock fill.admitted initial
  have atIndex (u i : Nat) (finished : (fill.trace u).frames[i]?=some .returned) :
      (src u).2[i]?=some (pure ()) := by
    change ((fill.trace u).frames.map (codeFor fill.run))[i]?=_
    simp [List.getElem?_map,finished,codeFor]
  refine ⟨?_,eq⟩
  rw [eq]
  exact callback_guard_return (fill.run []) out.pool limit _ records coherent e claimed positive helpers object src
    (workers ▸ first) (fun t => (edges t).imp id AdmittedMove.move) cell
    (fun u w dest step => atIndex u _ (guard.onOk u w dest step)) guard.caller guard.entryPC guard.graph
    guard.path guard.labels (fun u dest step => atIndex u _ (guard.onCall u dest step))
    guard.normal rfl guard.exit guard.notUnwinding

private theorem direct_count (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit : Nat)
    (direct : pool.claimed=false ∨ limit≤1 ∨ pool.spawned=0) :
    slhdsa.ParallelKeygenHost.participants pool limit=1 := by
  unfold slhdsa.ParallelKeygenHost.participants
  split <;> rcases direct with h|h|h <;> simp_all

/-- The synchronous fallback has exactly one frame. A return of that
    frame is enough to construct the source history, even on a busy pool. -/
def directSourceFill {N : Usize} {out : PhysicalReturn N} {jobs : TypedPlan N}
    (direct : out.pool.claimed=false ∨ limit≤1 ∨ out.pool.spawned=0)
    (run : Writes N → Worker N) (instructions : EachInstruction jobs run)
    (geometry : ArrayGeometry xmss fors out) (trace : Nat → OwnedState N)
    (admitted : Nat → Nat → Prop) (moves : OwnedMoves jobs trace admitted)
    (starts : trace 0=⟨0#usize,fun _ => .empty,[.running []]⟩)
    (last : Nat) (caller : (trace last).frames[0]?=some .returned) : SourceFill jobs limit xmss fors out where
  run := run
  instructions := instructions
  geometry := geometry
  dispatch := .direct
  coherent := ()
  count := direct_count _ _ direct
  trace := trace
  admitted := admitted
  starts := starts
  moves := moves
  progress := by
    have size (t : Nat) : (trace t).frames.length=1 := by
      induction t with
      | zero => simp [starts]
      | succ u ih =>
        rcases moves u with same|⟨_,_,_,tick⟩
        · rwa [same]
        · exact (tick_length tick).trans ih
    have done : (trace last).frames=[.returned] := by
      have n := size last
      cases h : (trace last).frames with
      | nil => simp [h] at n
      | cons f fs =>
        simp [h] at caller n
        simp [caller,n]
    exact progress_of_retired (n:=1) moves done run

theorem direct_physical_return {N : Usize} {out : PhysicalReturn N} {jobs : TypedPlan N}
    (fill : SourceFill jobs limit xmss fors out) (serial : fill.dispatch=.direct)
    (direct : out.pool.claimed=false ∨ limit≤1 ∨ out.pool.spawned=0)
    (last : Nat) (caller : (fill.trace last).frames[0]?=some .returned)
    (memory : fill.MemoryReads last) (capacity : jobs.length+1<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned out.pool limit (fill.run []) start (out.readHeap xmss fors) ∧
      out.readHeap xmss fors=(fill.trace last).erase.1.heap := by
  have zero : fill.dispatch.workers=0 := by rw [serial]; rfl
  have size (t : Nat) : (fill.trace t).frames.length=1 := by
    induction t with
    | zero => simp [fill.starts,zero]
    | succ u ih =>
      rcases fill.moves u with same|⟨_,_,_,tick⟩
      · rwa [same]
      · exact (tick_length tick).trans ih
  have done : (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned := by
    have n := size last
    rw [zero]
    cases h : (fill.trace last).frames with
    | nil => simp [h] at n
    | cons f fs =>
      simp [h] at caller n
      simp [caller,n]
  have cap : jobs.length+(fill.dispatch.workers+1)<Usize.max := by rwa [zero]
  let reads := memory.reads done cap cover
  have initial : (fill.trace 0).erase=FillState.initial (fill.dispatch.workers+1) := by rw [fill.starts]; rfl
  let flags := fill.moves.erase.flag_observation initial (out.layoutAt xmss) (out.flagAt xmss)
    reads.loads reads.loaded reads.coherence
  have bytes := reads.sources
  rw [fill.geometry.xmssValid.1] at bytes
  obtain ⟨returned,eq⟩ := fill.moves.erase.physical_return fill.run fill.instructions out limit xmss fors
    fill.geometry fill.dispatch fill.coherent fill.count cover cap _ _ initial last done reads.counter flags bytes
  refine ⟨?_,eq⟩
  cases returned with
  | direct _ path => exact .direct direct path
  | claimed epochs co e acquired live helpers _ _ _ _ _ _ _ _ _ =>
    rcases direct with busy|small|empty
    · simp [acquired] at busy
    · have zero : limit-1=0 := by omega
      simp [zero] at helpers
      omega
    · simp [empty] at helpers
      omega

end CacheopsRust.cache.parallelSign
