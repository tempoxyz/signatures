import Parallel.CachePhysicalRuntime

open Aeneas Aeneas.Std Result ParallelWorkerInterleave
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay
open ParallelOnceRead

/-- Memory during a fill. A setter can hold a cell in the running or
    written state while a different callback takes tickets or writes. -/
structure FillMemory (N : Usize) where
  counter : Usize
  cells : Nat → Uncontended (Array U8 N)

def FillMemory.heap (m : FillMemory N) : CachePoolHeap N :=
  ⟨m.counter.val, fun i => (m.cells i).published⟩

def FillMemory.set (m : FillMemory N) (i : Nat) (s : Uncontended (Array U8 N)) : FillMemory N :=
  {m with cells := fun j => if j=i then s else m.cells j}

abbrev FillState (N : Usize) := FillMemory N × List (Frame N)

def FillState.project (run : Writes N → Worker N) (state : FillState N) : Configuration N :=
  (state.1.heap,state.2.map (codeFor run))

def FillState.initial (n : Nat) : FillState N :=
  (⟨0#usize,fun _ => .empty⟩,List.replicate n (.running []))

inductive FillEvent where
  | fetch
  | cell (slot : Nat) (action : Uncontended.Action)

inductive FillStep (jobs : TypedPlan N) : Nat → FillEvent → FillState N → FillState N → Prop where
  | fetch (m : FillMemory N) (left right : List (Frame N)) :
      FillStep jobs left.length .fetch (m,left ++ .running []::right)
        (⟨m.counter.wrapping_add 1#usize,m.cells⟩,left ++ nextFrame jobs m.heap []::right)
  | cell (m : FillMemory N) (left right : List (Frame N)) (slot : Nat) (value : Array U8 N) (tail : Writes N)
      (action : Uncontended.Action) (state : Uncontended (Array U8 N)) (one : Uncontended.Step value (m.cells slot) action state) :
      FillStep jobs left.length (.cell slot action) (m,left ++ .running ((slot,value)::tail)::right)
        (m.set slot state, left ++ .running (if action=.release then tail else (slot,value)::tail)::right)

private theorem put_heap (m : FillMemory N) (slot : Nat) (s : Uncontended (Array U8 N)) :
    (m.set slot s).heap = {m.heap with cells := fun j => if j=slot then s.published else m.heap.cells j} := by
  apply congrArg (CachePoolHeap.mk m.counter.val)
  funext j
  by_cases h : j=slot <;> simp [FillMemory.heap,FillMemory.set,h]

private theorem invisible (m : FillMemory N) (slot : Nat) (s : Uncontended (Array U8 N))
    (same : s.published=(m.cells slot).published) : (m.set slot s).heap=m.heap := by
  rw [put_heap]
  apply congrArg (CachePoolHeap.mk m.counter.val)
  funext j
  by_cases h : j=slot <;> simp [h,same,FillMemory.heap]

private theorem schedule_at {h h' : CachePoolHeap N} {a b : Worker N} (one : Step h [a] h' [b])
    (left right : List (Worker N)) :
    AdmittedMove (fun i => i=left.length) (h,left++a::right) (h',left++b::right) := by
  obtain ⟨f,k,rfl,rfl,rfl⟩ := one.single_view
  exact .atomic h left right f k rfl

/-- Fetches and releases project to the same worker index and payload
    as the extracted instruction. Retries, reservations and payload copies
    are invisible to the published heap. -/
theorem FillStep.projects (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    {actor event} {before after : FillState N} (step : FillStep jobs actor event before after)
    (room : before.1.counter.val<Usize.max) :
    after.project run=before.project run ∨
    AdmittedMove (fun i => i=actor) (before.project run) (after.project run) := by
  cases step with
  | fetch m left right =>
    right
    have fits : m.counter.val+1 < 2^System.Platform.numBits := by
      change m.counter.val<Usize.max at room
      rw [Usize.max,Usize.numBits] at room
      change m.counter.val<2^System.Platform.numBits-1 at room
      omega
    have added : (m.counter.wrapping_add 1#usize).val=m.counter.val+1 := by
      change (UScalar.wrapping_add m.counter 1#usize).val=_
      simp only [UScalar.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using fits)
    have move := schedule_at (localSteps m.heap [] room) (left.map (codeFor run)) (right.map (codeFor run))
    simpa [FillState.project,FillMemory.heap,added,codeFor,nextHeap] using move
  | cell m left right slot v tail action state one =>
    generalize old : m.cells slot = previous at one
    cases one with
    | retry | claim | write =>
      left
      simp [FillState.project]
      apply invisible
      simp [old,Uncontended.published]
    | release =>
      right
      have empty : m.heap.cells slot=none := by simp [FillMemory.heap,old,Uncontended.published]
      have move := schedule_at (localSteps m.heap ((slot,v)::tail) room) (left.map (codeFor run)) (right.map (codeFor run))
      simpa [FillState.project,put_heap,codeFor,nextFrame,nextHeap,empty,Uncontended.published] using move

/-- A clock of the cell protocol. Events identify the actor, including
    operations before that actor releases a cell. -/
def FillMoves (jobs : TypedPlan N) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) : Prop :=
  ∀ t, trace (t+1)=trace t ∨ ∃ actor event, admitted t actor ∧ FillStep jobs actor event (trace t) (trace (t+1))

theorem FillMoves.project (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (n : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+n<Usize.max)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (starts : trace 0=FillState.initial n)
    (moves : FillMoves jobs trace admitted) :
    let projected := fun t => (trace t).project run
    projected 0=(start,List.replicate n (run [])) ∧
    ∀ t, projected (t+1)=projected t ∨ AdmittedMove (admitted t) (projected t) (projected (t+1)) := by
  intro projected
  have initial : projected 0=(start,List.replicate n (run [])) := by
    simp [projected,starts,FillState.initial,FillState.project,FillMemory.heap,start,Uncontended.published,codeFor]
  have one (t : Nat) (path : Steps start (List.replicate n (run [])) (projected t).1 (projected t).2) :
      projected (t+1)=projected t ∨ AdmittedMove (admitted t) (projected t) (projected (t+1)) := by
    obtain ⟨fs,_,simulation⟩ := finite_prefix jobs run localSteps n owns capacity _ _ path
    have room := prefix_counter_fits jobs n owns capacity _ _ simulation
    rcases moves t with same|⟨actor,event,allowed,step⟩
    · exact .inl (congrArg (FillState.project run) same)
    rcases step.projects run localSteps room with same|scheduled
    · exact .inl same
    · right
      have weaken {a b : Configuration N} (move : AdmittedMove (fun i => i=actor) a b) :
          AdmittedMove (admitted t) a b := by
        cases move with
        | atomic h left right f k eq => exact .atomic h left right f k (eq ▸ allowed)
      exact weaken scheduled
  refine ⟨initial,?_⟩
  intro t
  apply one
  induction t with
  | zero => rw [initial]; exact Relation.ReflTransGen.refl
  | succ t ih =>
    rcases one t ih with same|step
    · rwa [same]
    · exact Steps.follow ih step.move

theorem FillStep.installs {before after : FillState N} {actor event}
    (step : FillStep jobs actor event before after) (slot : Nat) (v : Array U8 N)
    (old : before.1.heap.cells slot≠some v) (new : after.1.heap.cells slot=some v) :
    event=.cell slot .release := by
  cases step with
  | fetch => exact False.elim (old new)
  | cell m left right i value rest action state one =>
    have changed : i=slot := by
      by_contra different
      exact old (by simpa [FillMemory.set,FillMemory.heap,Ne.symm different] using new)
    subst i
    have visible : state.published=some v := by simpa [FillMemory.heap,FillMemory.set] using new
    generalize prev : m.cells slot = beforeCell at one
    cases one <;> simp_all [Uncontended.published]

def releasedBy (jobs : TypedPlan N) (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N)
    (admitted : Nat → Nat → Prop) (last i : Nat) (v : Array U8 N) (setter : PostJoin.Setter dispatch.workers) : Prop :=
  ∃ t<last, admitted t setter.callbackIndex ∧
    FillStep jobs setter.callbackIndex (.cell i .release) (trace t) (trace (t+1)) ∧ (trace (t+1)).1.heap.cells i=some v

private theorem FillStep.count {before after : FillState N} {actor event}
    (step : FillStep jobs actor event before after) : after.2.length=before.2.length ∧ actor<before.2.length := by
  cases step <;> simp

theorem FillMoves.release_writer (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N)
    (admitted : Nat → Nat → Prop) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (moves : FillMoves jobs trace admitted) (last i : Nat) (v : Array U8 N)
    (live : (trace last).1.heap.cells i=some v) :
    ∃ setter, releasedBy jobs dispatch trace admitted last i v setter := by
  have count (u : Nat) : (trace u).2.length=dispatch.workers+1 := by
    induction u with
    | zero => simp [starts,FillState.initial]
    | succ u ih =>
      rcases moves u with same|⟨_,_,_,step⟩
      · rwa [same]
      · exact step.count.1.trans ih
  induction last with
  | zero => simp [starts,FillState.initial,FillMemory.heap,Uncontended.published] at live
  | succ t ih =>
    by_cases old : (trace t).1.heap.cells i=some v
    · obtain ⟨setter,u,early,found⟩ := ih old
      exact ⟨setter,u,by omega,found⟩
    · rcases moves t with same|⟨actor,event,allowed,step⟩
      · exact False.elim (old (same ▸ live))
      obtain ⟨setter,idx⟩ := PostJoin.Setter.of_index (count t ▸ step.count.2)
      have release := step.installs i v old live
      subst event
      exact ⟨setter,t,by omega,idx ▸ allowed,idx ▸ step,live⟩

/-- A payload copy is present before the complete flag is released. -/
def copiedPayload : Uncontended α → Option α
  | .written v | .complete v => some v
  | _ => none

theorem FillStep.keeps_payload {a b : FillState N} (s : FillStep jobs actor event a b)
    {i v} (old : copiedPayload (a.1.cells i)=some v) : copiedPayload (b.1.cells i)=some v := by
  cases s with
  | fetch => exact old
  | cell m left right slot val tail action state one =>
    by_cases h : i=slot
    · subst i
      change copiedPayload (m.cells slot)=some v at old
      generalize eq : m.cells slot=previous at one old
      cases one <;> simp_all [copiedPayload,FillMemory.set]
    · simpa [FillMemory.set,h] using old

theorem FillMoves.keeps_payload {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    {t u i v} (le : t≤u) (old : copiedPayload ((trace t).1.cells i)=some v) :
    copiedPayload ((trace u).1.cells i)=some v := by
  induction le with
  | refl => exact old
  | step _ ih =>
    rcases moves _ with same|⟨_,_,_,s⟩
    · rwa [same]
    · exact s.keeps_payload ih

theorem FillStep.copy_source {a b : FillState N} (s : FillStep jobs actor event a b)
    {i v} (old : copiedPayload (a.1.cells i)≠some v) (new : copiedPayload (b.1.cells i)=some v) :
    event=.cell i .write ∧ a.1.cells i=.running ∧ b.1.cells i=.written v := by
  cases s with
  | fetch => exact False.elim (old new)
  | cell m left right slot val tail action state one =>
    by_cases h : i=slot
    · subst i
      change copiedPayload (m.cells slot)≠some v at old
      simp only [FillMemory.set] at new ⊢
      generalize eq : m.cells slot=previous at one old ⊢
      cases one <;> simp_all [copiedPayload]
    · exact False.elim (old (by simpa [FillMemory.set,h] using new))

/-- Every visible value has an actual earlier payload-copy event. -/
theorem FillMoves.copy_history {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    (starts : trace 0=FillState.initial n) {t i v} (live : copiedPayload ((trace t).1.cells i)=some v) :
    ∃ u<t, ∃ actor, admitted u actor ∧ FillStep jobs actor (.cell i .write) (trace u) (trace (u+1)) ∧
      (trace u).1.cells i=.running ∧ (trace (u+1)).1.cells i=.written v := by
  induction t with
  | zero => simp [starts,FillState.initial,copiedPayload] at live
  | succ t ih =>
    by_cases old : copiedPayload ((trace t).1.cells i)=some v
    · obtain ⟨u,hu,rest⟩ := ih old
      exact ⟨u,by omega,rest⟩
    · rcases moves t with same|⟨actor,event,allowed,s⟩
      · exact False.elim (old (same ▸ live))
      obtain ⟨rfl,pre,post⟩ := s.copy_source old live
      exact ⟨t,by omega,actor,allowed,s,pre,post⟩

/-- A physical read sourced from any earlier copy at this slot returns
    the unique published value. Its reads-from witness can select any time. -/
theorem FillMoves.payload_read {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    {t u i v observed} (early : u≤t) (live : (trace t).1.heap.cells i=some v)
    (source : copiedPayload ((trace u).1.cells i)=some observed) : observed=v := by
  have final := moves.keeps_payload early source
  change ((trace t).1.cells i).published=some v at live
  generalize eq : (trace t).1.cells i=cell at live final
  cases cell <;> simp_all [copiedPayload,Uncontended.published]

/-- The generic memory premise gives the physical read a source at the
    same cell before join. The returned bytes are determined by the fill
    history, independently of which permissible source time it selected. -/
def FillMoves.observation {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    (last : Nat) (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat)
    (memory : Nat → Nat → Array U8 N)
    (flags : PostJoin.FlagObservation dispatch (trace last).1.heap.cells layout flag wrote)
    (readsFrom : ∀ i, flags.order (.writePayload i) (.readPayload i) →
      ∃ u≤last, copiedPayload ((trace u).1.cells i)=some (memory i (layout i).payload)) :
    PostJoin.Observation dispatch (trace last).1.heap.cells layout flag memory wrote where
  toFlagObservation := flags
  singlePayload := by
    intro i v live hb
    obtain ⟨u,early,source⟩ := readsFrom i hb
    exact moves.payload_read early live source

/-- Bytes may independently read from different times and records.
    Absolute address equality identifies the slot and byte. Monotonicity
    then fixes the byte value for every permissible source. -/
theorem FillMoves.absolute_payload_read {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out)
    {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    {last i v} (inside : i<xmss+fors) (live : (trace last).1.heap.cells i=some v)
    (sources : ∀ k<N.val, ∃ u≤last, ∃ j<xmss+fors, ∃ l<N.val, ∃ copied,
      out.payloadByte xmss i k=out.payloadByte xmss j l ∧
      copiedPayload ((trace u).1.cells j)=some copied ∧
      (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k]?=copied.val[l]?) :
    out.payloadAt xmss i (out.layoutAt xmss i).payload=v := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro k left right
    have bound : k<N.val := by simpa using right
    obtain ⟨u,early,j,hj,l,hl,copied,address,stored,observed⟩ := sources k bound
    obtain ⟨rfl,rfl⟩ := g.payloadByte_injective inside hj bound hl address
    obtain rfl := moves.payload_read early live stored
    rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] at observed
    exact Option.some.inj observed

/-- Physical loads are synchronized with actual cell releases on this
    clock. The proof supplies each writer from the low-level fill history. -/
theorem FillMoves.read_heap (jobs : TypedPlan N) (workers xmss fors : Nat) (positive : 0<workers)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence) (trace : Nat → FillState N)
    (admitted : Nat → Nat → Prop) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (moves : FillMoves jobs trace admitted) (last : Nat)
    (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat) (memory : Nat → Nat → Array U8 N)
    (obs : PostJoin.Observation dispatch (trace last).1.heap.cells layout flag memory
      (releasedBy jobs dispatch trace admitted last)) :
    let final := (trace last).1.heap
    let terminal : TypedHeap N := ⟨jobs.length,final.counter,[],final.cells⟩
    ParallelCached.Tickets.Reach jobs workers terminal →
    (¬∃ next, ParallelCached.Tickets.Step jobs terminal next) →
    let row := fun isFors i => if isFors then xmss+i else i
    ofPublication final.counter xmss fors (fun b i => layout (row b i))
      (fun b i => flag (row b i)) (fun b i => memory (row b i)) = final := by
  intro final terminal reached stopped
  exact terminal_publication jobs workers xmss fors positive cover final reached stopped dispatch co _
    (fun i v => moves.release_writer dispatch trace admitted starts last i v) layout flag memory obs

/-- A finite normally completed cell-level trace produces the source
    callback return on its actual heap. The counter bound is derived
    at every prefix, even when reservations and copies interleave. -/
theorem FillMoves.returned (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop)
    (starts : trace 0=FillState.initial (slhdsa.ParallelKeygenHost.participants pool limit))
    (moves : FillMoves jobs trace admitted) (last : Nat)
    (done : (trace last).2=List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) .returned) :
    ParallelWorkerPool.Returned pool limit (run []) start (trace last).1.heap := by
  let n := slhdsa.ParallelKeygenHost.participants pool limit
  let src := fun t => (trace t).project run
  obtain ⟨first,edges⟩ := moves.project run localSteps n owns capacity trace admitted starts
  have path (t : Nat) : Steps start (List.replicate n (run [])) (src t).1 (src t).2 := by
    induction t with
    | zero =>
      change src 0=(start,List.replicate n (run [])) at first
      rw [first]
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      rcases edges t with same|acted
      · change src (t+1) = src t at same
        rwa [same]
      · exact Steps.follow ih acted.move
  have out : (src last).2 = List.replicate n (pure ()) := by simp [src,FillState.project,done,codeFor,n]
  exact ParallelWorkerPool.Returned.of_steps (out ▸ path last)

/-- The same cell history justifies both normal source callback return
    and the physical heap used during signature assembly. -/
theorem FillMoves.joined_readback (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (count : slhdsa.ParallelKeygenHost.participants pool limit=dispatch.workers+1)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (capacity : jobs.length+(dispatch.workers+1)<Usize.max)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop)
    (starts : trace 0=FillState.initial (dispatch.workers+1))
    (moves : FillMoves jobs trace admitted) (last : Nat)
    (done : (trace last).2=List.replicate (dispatch.workers+1) .returned)
    (layout : Nat → ParallelOnceRead.Layout) (flag : Nat → Nat → Nat) (memory : Nat → Nat → Array U8 N)
    (obs : PostJoin.Observation dispatch (trace last).1.heap.cells layout flag memory
      (releasedBy jobs dispatch trace admitted last)) :
    let final := (trace last).1.heap
    let row := fun isFors i => if isFors then xmss+i else i
    ParallelWorkerPool.Returned pool limit (run []) start final ∧
      ofPublication final.counter xmss fors (fun b i => layout (row b i))
        (fun b i => flag (row b i)) (fun b i => memory (row b i)) = final := by
  have owns := cover.nodup_iff.mpr List.nodup_range
  have result := moves.returned run localSteps pool limit owns (count ▸ capacity) trace admitted
    (count ▸ starts) last (count ▸ done)
  obtain ⟨out,path,normal⟩ := result.callbacks
  rw [count] at path
  have ran := normal_return jobs run localSteps _ owns capacity _ out normal path
  have term := terminal_of_callbacks jobs _ (by omega) owns _ out ran normal
  exact ⟨result,moves.read_heap jobs _ xmss fors (by omega) cover dispatch co trace admitted starts last
    layout flag memory obs term.1 term.2⟩

/-- Joined physical readback with independently sourced bytes. The
    terminal slot range comes from the returned workers and queue coverage. -/
theorem FillMoves.physical_return (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (out : PhysicalReturn N) (limit xmss fors : Nat) (g : ArrayGeometry xmss fors out)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (count : slhdsa.ParallelKeygenHost.participants out.pool limit=dispatch.workers+1)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (capacity : jobs.length+(dispatch.workers+1)<Usize.max)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop)
    (starts : trace 0=FillState.initial (dispatch.workers+1))
    (moves : FillMoves jobs trace admitted) (last : Nat)
    (done : (trace last).2=List.replicate (dispatch.workers+1) .returned)
    (counter : out.counter=(trace last).1.counter.val)
    (flags : PostJoin.FlagObservation dispatch (trace last).1.heap.cells (out.layoutAt xmss)
      (out.flagAt xmss) (releasedBy jobs dispatch trace admitted last))
    (sources : ∀ i<xmss+fors, flags.order (.writePayload i) (.readPayload i) →
      ∀ k<N.val, ∃ u≤last, ∃ j<xmss+fors, ∃ l<N.val, ∃ copied,
        out.payloadByte xmss i k=out.payloadByte xmss j l ∧
        copiedPayload ((trace u).1.cells j)=some copied ∧
        (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k]?=copied.val[l]?) :
    ParallelWorkerPool.Returned out.pool limit (run []) start (out.readHeap xmss fors) ∧
      out.readHeap xmss fors=(trace last).1.heap := by
  have owns := cover.nodup_iff.mpr List.nodup_range
  have ret := moves.returned run localSteps out.pool limit owns (count ▸ capacity) trace admitted
    (count ▸ starts) last (count ▸ done)
  obtain ⟨threads,path,normal⟩ := ret.callbacks
  rw [count] at path
  have ran := normal_return jobs run localSteps _ owns capacity _ threads normal path
  have term := terminal_of_callbacks jobs _ (by omega) owns _ threads ran normal
  let obs : PostJoin.Observation dispatch (trace last).1.heap.cells (out.layoutAt xmss)
      (out.flagAt xmss) (out.payloadAt xmss) (releasedBy jobs dispatch trace admitted last) :=
    { toFlagObservation := flags
      singlePayload := by
        intro i v live before
        have inside := (terminal_slots jobs _ xmss fors (by omega) cover _ term.1 term.2 i).mp ⟨v,live⟩
        exact moves.absolute_payload_read g inside live (sources i inside before) }
  have eq := moves.read_heap jobs _ xmss fors (by omega) cover dispatch co trace admitted starts last _ _ _ obs term.1 term.2
  have physical : out.readHeap xmss fors=(trace last).1.heap := by
    unfold PhysicalReturn.readHeap
    rw [counter]
    exact eq
  exact ⟨physical ▸ ret,physical⟩

/-- A single valid ticket can be claimed, followed by infinitely many
    attempts at its permitted weak compare-exchange. Scheduling the sole
    worker on every tick does not force a release under these rules. -/
theorem retry_forever (slot : Nat) (value : Array U8 N) :
    let jobs : TypedPlan N := [[(slot,value)]]
    ∃ trace : Nat → FillState N, trace 0=FillState.initial 1 ∧
      FillStep jobs 0 .fetch (trace 0) (trace 1) ∧
      (∀ t, FillStep jobs 0 (.cell slot .retry) (trace (t+1)) (trace (t+2))) ∧
      ∀ t, (trace t).1.heap.cells slot=none ∧ (trace t).2≠[.returned] := by
  intro jobs
  let m : FillMemory N := ⟨0#usize,fun _ => .empty⟩
  let claimed : FillMemory N := ⟨m.counter.wrapping_add 1#usize,m.cells⟩
  let busy : FillState N := (claimed,[.running [(slot,value)]])
  let trace : Nat → FillState N := fun t => match t with | 0 => FillState.initial 1 | _+1 => busy
  refine ⟨trace,rfl,?_,?_,?_⟩
  · exact FillStep.fetch m [] []
  · intro t
    have eq : claimed.set slot .empty=claimed := by
      apply congrArg (FillMemory.mk claimed.counter)
      funext i
      simp [claimed,m]
    simpa only [trace,busy,List.nil_append,List.length_nil,eq,ite_false,reduceCtorEq] using
      (FillStep.cell (jobs:=jobs) claimed [] [] slot value [] .retry .empty .retry)
  · intro t
    cases t <;> simp [trace,busy,FillState.initial,claimed,m,FillMemory.heap,Uncontended.published]

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay
