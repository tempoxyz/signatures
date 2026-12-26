import Parallel.CacheGuardReadback

open Aeneas Aeneas.Std ParallelWorkerInterleave ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill

inductive Local (N : Usize) where
  | ready
  | compare (ticket : Usize)
  | write (remaining : Writes N)
  | returned

def Local.view (jobs : TypedPlan N) : Local N → Frame N
  | .ready => .running []
  | .compare t => match jobs[t.val]? with | some ws => .running ws | none => .returned
  | .write ws => .running ws
  | .returned => .returned

structure State (N : Usize) where
  counter : Usize
  reservations : Nat → Option Usize
  cells : Nat → OwnedCell (Array U8 N)
  frames : List (Local N)

def State.view (jobs : TypedPlan N) (s : State N) : OwnedState N :=
  ⟨s.counter,s.cells,s.frames.map (Local.view jobs)⟩

def initial (workers : Nat) : State N :=
  ⟨0#usize,fun _ => none,fun _ => .empty,List.replicate workers .ready⟩

/-- Successful exclusive stores return the actor's reserved word. Any successful
    increment invalidates all prior reservations on the shared counter. -/
inductive Increment : Usize → (Nat → Option Usize) → Nat → Usize → Prop where
  | add : Increment word r a word
  | conditional (held : r a = some old) : Increment word r a old

inductive Step (jobs : TypedPlan N) : Nat → State N → State N → Prop where
  | reserve (s : State N) (atClaim : s.frames[a]? = some .ready) :
    Step jobs a s {s with reservations := Function.update s.reservations a (some s.counter)}
  | lose (s : State N) (a : Nat) :
    Step jobs a s {s with reservations := Function.update s.reservations a none}
  | fetch {word : Usize} {r : Nat → Option Usize} {old : Usize} {cells : Nat → OwnedCell (Array U8 N)} (left right : List (Local N)) (inc : Increment word r left.length old) :
    Step jobs left.length ⟨word,r,cells,left ++ .ready::right⟩
      ⟨old.wrapping_add 1#usize,fun _ => none,cells,left ++ .compare old::right⟩
  | inRange {cells : Nat → OwnedCell (Array U8 N)} {t : Usize} (left right : List (Local N)) (ok : jobs[t.val]? = some ws) :
    Step jobs left.length ⟨word,r,cells,left ++ .compare t::right⟩
      ⟨word,r,cells,left ++ .write ws::right⟩
  | exhaust {cells : Nat → OwnedCell (Array U8 N)} {t : Usize} (left right : List (Local N)) (endOfQueue : jobs[t.val]? = none) :
    Step jobs left.length ⟨word,r,cells,left ++ .compare t::right⟩
      ⟨word,r,cells,left ++ .returned::right⟩
  | backedge {cells : Nat → OwnedCell (Array U8 N)} (left right : List (Local N)) :
    Step jobs left.length ⟨word,r,cells,left ++ .write []::right⟩
      ⟨word,r,cells,left ++ .ready::right⟩
  | cell {cells : Nat → OwnedCell (Array U8 N)} {next : OwnedCell (Array U8 N)} {word : Usize} {r : Nat → Option Usize} (left right : List (Local N)) (slot : Nat) (v : Array U8 N) (tail : Writes N)
      (op : Uncontended.Action) (one : OwnedCell.Step left.length v (cells slot) op next) :
    Step jobs left.length ⟨word,r,cells,left ++ .write ((slot,v)::tail)::right⟩
      ⟨word,r,fun i => if i=slot then next else cells i,
        left ++ .write (if op=.release then tail else (slot,v)::tail)::right⟩

def State.coherent (s : State N) := ∀ a old, s.reservations a = some old → old = s.counter

theorem Step.coherent {s out : State N} (one : Step jobs a s out) (prior : s.coherent) : out.coherent := by
  intro b old held
  cases one with
  | fetch => contradiction
  | reserve s _ =>
    by_cases eq : b = a
    · simpa [Function.update,eq] using held.symm
    · exact prior b old (by simpa [Function.update,eq] using held)
  | lose s a =>
    by_cases eq : b = a
    · simp [Function.update,eq] at held
    · exact prior b old (by simpa [Function.update,eq] using held)
  | inRange | exhaust | backedge | cell => exact prior b old held

theorem Step.projects {s out : State N} (one : Step jobs a s out) (prior : s.coherent) :
    out.view jobs = s.view jobs ∨ ∃ event, OwnedTick jobs a event (s.view jobs) (out.view jobs) := by
  cases one with
  | reserve | lose => exact .inl rfl
  | inRange left right ok => left; simp [State.view, Local.view,ok]
  | exhaust left right exhausted => left; simp [State.view,Local.view,exhausted]
  | backedge => left; simp [State.view,Local.view]
  | @fetch word r old cells left right inc =>
    have same : old = word := by
      cases inc with
      | add => rfl
      | conditional held => exact prior _ _ held
    subst old
    right
    refine ⟨.fetch,?_⟩
    cases found : jobs[word.val]? <;> simpa [State.view, Local.view, nextFrame,found] using
      OwnedTick.fetch (jobs:=jobs) word cells (left.map (Local.view jobs)) (right.map (Local.view jobs))
  | @cell cells next word r left right slot v tail op one =>
    right
    refine ⟨.cell slot op,?_⟩
    simpa [State.view,Local.view] using OwnedTick.cell (jobs:=jobs) word cells (left.map (Local.view jobs))
      (right.map (Local.view jobs)) slot v tail op next (by simpa using one)

def Moves (jobs : TypedPlan N) (trace : Nat → State N) (admitted : Nat → Nat → Prop) :=
  ∀ t, trace (t+1) = trace t ∨ ∃ a, admitted t a ∧ Step jobs a (trace t) (trace (t+1))

theorem Moves.owned {trace : Nat → State N} (moves : Moves jobs trace admitted)
    (starts : trace 0 = initial workers) :
    OwnedMoves jobs (fun t => (trace t).view jobs) admitted := by
  have coherent (t : Nat) : (trace t).coherent := by
    induction t with
    | zero => simp [starts,initial,State.coherent]
    | succ t ih =>
      rcases moves t with same | ⟨_,_,one⟩
      · rwa [same]
      · exact one.coherent ih
  intro t
  rcases moves t with same | ⟨a,allowed,one⟩
  · exact .inl (congrArg (State.view jobs) same)
  · rcases one.projects (coherent t) with same | ⟨event,acted⟩
    · exact .inl same
    · exact .inr ⟨a,event,allowed,acted⟩

/-- The write argument and actor are taken from the unprojected machine frame. -/
def Operation (trace : Nat → State N) (admitted : Nat → Nat → Prop) (i t actor : Nat)
    (op : Uncontended.Action) (v : Array U8 N) : Prop :=
  admitted t actor ∧ (∃ tail, (trace t).frames[actor]? = some (.write ((i,v)::tail))) ∧
    OwnedCell.Step actor v ((trace t).cells i) op ((trace (t+1)).cells i)

theorem Moves.slot_history {trace : Nat → State N} (moves : Moves jobs trace admitted)
    (starts : trace 0 = initial workers) (i : Nat) :
    OwnedHistory (fun t => (trace t).cells i) (Operation trace admitted i) := by
  refine ⟨by simp [starts, initial], ?_⟩
  intro t
  rcases moves t with same | ⟨a,admit,one⟩
  · exact .inl (congrArg (fun s : State _ => s.cells i) same)
  have localStep {a : Nat} {s out : State N} (step : Step jobs a s out) :
      out.cells i = s.cells i ∨ ∃ op v, (∃ tail, s.frames[a]? = some (.write ((i,v)::tail))) ∧
        OwnedCell.Step a v (s.cells i) op (out.cells i) := by
    cases step with
    | reserve | lose | fetch | inRange | exhaust | backedge => exact .inl rfl
    | cell left right slot v tail op one =>
      by_cases eq : i = slot
      · subst i
        exact .inr ⟨op,v,⟨tail,by simp⟩,by simpa using one⟩
      · exact .inl (by simp [eq])
  rcases localStep one with same | ⟨op,v,frame,step⟩
  · exact .inl same
  · exact .inr ⟨a,op,v,⟨admit,frame,step⟩,step⟩

/-- A finite observed return supplies a source signing certificate on this
    same clock. The physical reads are subsequently taken from its owned cells. -/
def Moves.sourceFill {jobs : TypedPlan N} {out : PhysicalReturn N}
    (run : Writes N → Worker N) (instructions : EachInstruction jobs run)
    (geometry : ArrayGeometry xmss fors out) (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (count : slhdsa.ParallelKeygenHost.participants out.pool limit = dispatch.workers+1)
    (trace : Nat → State N) (admitted : Nat → Nat → Prop) (moves : Moves jobs trace admitted)
    (starts : trace 0 = initial (dispatch.workers+1)) (last : Nat)
    (done : (trace last).frames = List.replicate (dispatch.workers+1) .returned) :
    SourceFill jobs limit xmss fors out where
  run := run
  instructions := instructions
  geometry := geometry
  dispatch := dispatch
  coherent := co
  count := count
  trace t := (trace t).view jobs
  admitted := admitted
  starts := by simp [starts,initial,State.view,Local.view]
  moves := moves.owned starts
  progress := progress_of_retired (moves.owned starts) (last:=last) (n:=dispatch.workers+1) (by simp [State.view,done,Local.view]) run

/-- Tie post-join physical reads and their actual writer to the same counter,
    bounds-test and setter clock. One observation at the given exit suffices. -/
theorem Moves.physical_return {jobs : TypedPlan N} {out : PhysicalReturn N}
    (run : Writes N → Worker N) (instructions : EachInstruction jobs run)
    (geometry : ArrayGeometry xmss fors out) (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (count : slhdsa.ParallelKeygenHost.participants out.pool limit = dispatch.workers+1)
    (trace : Nat → State N) (admitted : Nat → Nat → Prop) (moves : Moves jobs trace admitted)
    (starts : trace 0 = initial (dispatch.workers+1)) (last : Nat)
    (done : (trace last).frames = List.replicate (dispatch.workers+1) .returned)
    (memory : (moves.sourceFill run instructions geometry dispatch co count trace admitted starts last done).MemoryReads last)
    (capacity : jobs.length+(dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned out.pool limit (run []) start (out.readHeap xmss fors) ∧
      ∀ i v, (out.readHeap xmss fors).cells i = some v →
        ∃ a c u t, c<u ∧ u<t ∧ t<last ∧ Operation trace admitted i c a .claim v ∧
          Operation trace admitted i u a .write v ∧ Operation trace admitted i t a .release v := by
  let fill := moves.sourceFill run instructions geometry dispatch co count trace admitted starts last done
  have stopped : (fill.trace last).frames = List.replicate (dispatch.workers+1) .returned := by
    change (trace last).frames.map _ = _
    simp [done,Local.view]
  let obs := memory.reads stopped capacity cover
  have first : (fill.trace 0).erase = FillState.initial (dispatch.workers+1) := by rw [fill.starts]; rfl
  let flags := fill.moves.erase.flag_observation first (out.layoutAt xmss) (out.flagAt xmss)
    obs.loads obs.loaded obs.coherence
  have bytes := obs.sources
  rw [geometry.xmssValid.1] at bytes
  obtain ⟨ret,equal⟩ := fill.moves.erase.physical_return run instructions out limit xmss fors geometry
    dispatch co count cover capacity (fun t => (fill.trace t).erase) admitted first last stopped obs.counter flags bytes
  refine ⟨ret, ?_⟩
  intro i v observed
  rw [equal] at observed
  change ((trace last).cells i).erase.published = some v at observed
  cases cell : (trace last).cells i with
  | empty | running | written => simp [cell,OwnedCell.erase,Uncontended.published] at observed
  | complete a value =>
    have same : value = v := by simpa [cell,OwnedCell.erase,Uncontended.published] using observed
    subst v
    exact ⟨a,(moves.slot_history starts i).publication cell⟩

/-- Evidence supplied by one concrete call of the extracted signing worker. -/
structure Readback (cb : Worker N) (pool : slhdsa.ParallelKeygenHost.PoolOutcome)
    (limit xmss fors : Nat) (heap : CachePoolHeap N) where
  jobs : TypedPlan N
  out : PhysicalReturn N
  run : Writes N → Worker N
  callback : run [] = cb
  samePool : out.pool = pool
  resultHeap : out.readHeap xmss fors = heap
  instructions : EachInstruction jobs run
  geometry : ArrayGeometry xmss fors out
  dispatch : PostJoin.Dispatch
  coherent : dispatch.Coherence
  count : slhdsa.ParallelKeygenHost.participants out.pool limit = dispatch.workers+1
  trace : Nat → State N
  admitted : Nat → Nat → Prop
  moves : Moves jobs trace admitted
  starts : trace 0 = initial (dispatch.workers+1)
  last : Nat
  done : (trace last).frames = List.replicate (dispatch.workers+1) .returned
  memory : (moves.sourceFill run instructions geometry dispatch coherent count trace admitted starts last done).MemoryReads last
  capacity : jobs.length+(dispatch.workers+1)<Usize.max
  cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))

theorem Readback.returned (raw : Readback cb pool limit xmss fors heap) :
    ParallelWorkerPool.Returned pool limit cb start heap := by
  simpa only [raw.samePool,raw.callback,raw.resultHeap] using
    (raw.moves.physical_return raw.run raw.instructions raw.geometry raw.dispatch raw.coherent raw.count
      raw.trace raw.admitted raw.starts raw.last raw.done raw.memory raw.capacity raw.cover).1

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
