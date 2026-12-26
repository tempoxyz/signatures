import Parallel.CacheFillFlags

open Aeneas Aeneas.Std ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay

/-- Keep the worker index of the successful CAS in its active setter.
    Every retry of another thread leaves this activation unchanged. -/
inductive OwnedCell (α : Type) where
  | empty
  | running (owner : Nat) (input : α)
  | written (owner : Nat) (value : α)
  | complete (owner : Nat) (value : α)

def OwnedCell.erase : OwnedCell α → Uncontended α
  | .empty => .empty
  | .running _ _ => .running
  | .written _ v => .written v
  | .complete _ v => .complete v

inductive OwnedCell.Step (actor : Nat) (v : α) : OwnedCell α → Uncontended.Action → OwnedCell α → Prop where
  | retry : Step actor v .empty .retry .empty
  | claim : Step actor v .empty .claim (.running actor v)
  | write : Step actor v (.running actor v) .write (.written actor v)
  | release : Step actor v (.written actor v) .release (.complete actor v)

theorem OwnedCell.Step.erase {a b : OwnedCell α} (s : Step actor v a op b) :
    Uncontended.Step v a.erase op b.erase := by
  cases s <;> constructor

/-- For one slot, project a thread-interleaved history of source
    activations. Other cells and unproductive ticks leave this cell alone. -/
def OwnedHistory (state : Nat → OwnedCell α) (stepAt : Nat → Nat → Uncontended.Action → α → Prop) : Prop :=
  state 0=.empty ∧ ∀ t, state (t+1)=state t ∨
    ∃ actor op v, stepAt t actor op v ∧ OwnedCell.Step actor v (state t) op (state (t+1))

theorem OwnedHistory.reservation {state : Nat → OwnedCell α} (h : OwnedHistory state stepAt)
    {u actor v} (running : state u=.running actor v) :
    ∃ c<u, stepAt c actor .claim v ∧ state c=.empty ∧ state (c+1)=.running actor v := by
  induction u with
  | zero => rw [h.1] at running; contradiction
  | succ t ih =>
    by_cases old : state t=.running actor v
    · obtain ⟨c,early,ev⟩ := ih old
      exact ⟨c,by omega,ev⟩
    · rcases h.2 t with same|⟨worker,op,v,took,step⟩
      · exact False.elim (old (same ▸ running))
      rw [running] at step
      generalize eq : state t=previous at step
      cases step
      exact ⟨t,by omega,took,eq,running⟩

theorem OwnedHistory.payload_copy {state : Nat → OwnedCell α} (h : OwnedHistory state stepAt)
    {t actor v} (written : state t=.written actor v) :
    ∃ u<t, stepAt u actor .write v ∧ state u=.running actor v ∧ state (u+1)=.written actor v := by
  induction t with
  | zero => rw [h.1] at written; contradiction
  | succ t ih =>
    by_cases old : state t=.written actor v
    · obtain ⟨u,early,ev⟩ := ih old
      exact ⟨u,by omega,ev⟩
    · rcases h.2 t with same|⟨worker,op,val,took,step⟩
      · exact False.elim (old (same ▸ written))
      rw [written] at step
      generalize eq : state t=previous at step
      cases step
      exact ⟨t,by omega,took,eq,written⟩

/-- The successful claim, payload copy and release in a published
    slot were all executed by the same setter, in strict program order. -/
theorem OwnedHistory.publication {state : Nat → OwnedCell α} (h : OwnedHistory state stepAt)
    {last actor v} (done : state last=.complete actor v) :
    ∃ c u t, c<u ∧ u<t ∧ t<last ∧ stepAt c actor .claim v ∧
      stepAt u actor .write v ∧ stepAt t actor .release v := by
  induction last with
  | zero => rw [h.1] at done; contradiction
  | succ t ih =>
    by_cases old : state t=.complete actor v
    · obtain ⟨c,u,r,a,b,early,ev⟩ := ih old
      exact ⟨c,u,r,a,b,by omega,ev⟩
    · rcases h.2 t with same|⟨worker,op,val,took,step⟩
      · exact False.elim (old (same ▸ done))
      rw [done] at step
      generalize eq : state t=previous at step
      cases step
      obtain ⟨u,prior,copy,active,_⟩ := h.payload_copy eq
      obtain ⟨c,early,claim,_⟩ := h.reservation active
      exact ⟨c,u,t,early,prior,by omega,claim,copy,took⟩

structure OwnedState (N : Usize) where
  counter : Usize
  cells : Nat → OwnedCell (Array U8 N)
  frames : List (Frame N)

def OwnedState.erase (s : OwnedState N) : FillState N :=
  (⟨s.counter,fun i => (s.cells i).erase⟩,s.frames)

inductive OwnedTick (jobs : TypedPlan N) : Nat → FillEvent → OwnedState N → OwnedState N → Prop where
  | fetch (counter : Usize) (cells : Nat → OwnedCell (Array U8 N)) (left right : List (Frame N)) :
      OwnedTick jobs left.length .fetch ⟨counter,cells,left ++ .running []::right⟩
        ⟨counter.wrapping_add 1#usize,cells,left ++ nextFrame jobs (⟨counter.val,fun i => (cells i).erase.published⟩) []::right⟩
  | cell (counter : Usize) (cells : Nat → OwnedCell (Array U8 N)) (left right : List (Frame N))
      (slot : Nat) (v : Array U8 N) (tail : Writes N) (op : Uncontended.Action) (next : OwnedCell (Array U8 N))
      (one : OwnedCell.Step left.length v (cells slot) op next) :
      OwnedTick jobs left.length (.cell slot op) ⟨counter,cells,left ++ .running ((slot,v)::tail)::right⟩
        ⟨counter,(fun i => if i=slot then next else cells i),
          left ++ .running (if op=.release then tail else (slot,v)::tail)::right⟩

theorem OwnedTick.erase {a b : OwnedState N} (tick : OwnedTick jobs actor event a b) :
    FillStep jobs actor event a.erase b.erase := by
  cases tick with
  | fetch => exact .fetch _ _ _
  | cell counter cells left right i v tail op next one =>
    have step := FillStep.cell (jobs:=jobs) ⟨counter,fun j => (cells j).erase⟩ left right i v tail op next.erase one.erase
    simpa only [OwnedState.erase,FillMemory.set,apply_ite OwnedCell.erase] using step

def OwnedMoves (jobs : TypedPlan N) (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop) : Prop :=
  ∀ t, trace (t+1)=trace t ∨ ∃ actor event, admitted t actor ∧ OwnedTick jobs actor event (trace t) (trace (t+1))

theorem OwnedMoves.erase {trace : Nat → OwnedState N} (moves : OwnedMoves jobs trace admitted) :
    FillMoves jobs (fun t => (trace t).erase) admitted := by
  intro t
  rcases moves t with same|⟨actor,event,allowed,tick⟩
  · exact .inl (congrArg OwnedState.erase same)
  · exact .inr ⟨actor,event,allowed,tick.erase⟩

def sourceOperation (jobs : TypedPlan N) (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop)
    (i t actor : Nat) (op : Uncontended.Action) (v : Array U8 N) : Prop :=
  admitted t actor ∧ OwnedTick jobs actor (.cell i op) (trace t) (trace (t+1)) ∧
  ∃ tail, (trace t).frames[actor]?=some (.running ((i,v)::tail))

theorem OwnedMoves.slot_history {trace : Nat → OwnedState N} (moves : OwnedMoves jobs trace admitted)
    (empty : ∀ i, (trace 0).cells i=.empty) (i : Nat) :
    OwnedHistory (fun t => (trace t).cells i) (sourceOperation jobs trace admitted i) := by
  refine ⟨empty i,?_⟩
  intro t
  rcases moves t with same|⟨actor,event,allowed,tick⟩
  · exact .inl (congrArg (fun s : OwnedState _ => s.cells i) same)
  have localStep {a b : OwnedState N} (step : OwnedTick jobs actor event a b) :
      b.cells i=a.cells i ∨ ∃ op v, event=.cell i op ∧ (∃ tail,a.frames[actor]?=some (.running ((i,v)::tail))) ∧
        OwnedCell.Step actor v (a.cells i) op (b.cells i) := by
    cases step with
    | fetch => exact .inl rfl
    | cell counter cells left right slot v tail op next one =>
      by_cases h : i=slot
      · subst i
        right
        exact ⟨op,v,rfl,⟨tail,by simp⟩,by simpa using one⟩
      · exact .inl (by simp [h])
  rcases localStep tick with unchanged|⟨op,v,rfl,frame,one⟩
  · exact .inl unchanged
  · exact .inr ⟨actor,op,v,⟨allowed,tick,frame⟩,one⟩

/-- A normally terminating trace of indexed setters produces both the
    callback return on the byte-addressed readback and the three source
    operations of the same activating worker for every published cell. -/
theorem OwnedMoves.physical_return (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (out : PhysicalReturn N) (limit xmss fors : Nat) (g : ArrayGeometry xmss fors out)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence)
    (count : slhdsa.ParallelKeygenHost.participants out.pool limit=dispatch.workers+1)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (capacity : jobs.length+(dispatch.workers+1)<Usize.max)
    (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop)
    (starts : trace 0=⟨0#usize,fun _ => .empty,List.replicate (dispatch.workers+1) (.running [])⟩)
    (moves : OwnedMoves jobs trace admitted) (last : Nat)
    (done : (trace last).frames=List.replicate (dispatch.workers+1) .returned)
    (counter : out.counter=(trace last).counter.val)
    (loads : ∀ i, FlagLoad (fun t => (trace t).erase) last i)
    (loaded : ∀ i, out.flagAt xmss i (out.layoutAt xmss i).flag=(loads i).word)
    (coherence : ∀ i, FillOrder jobs dispatch (fun t => (trace t).erase) admitted last (.complete i) (.loadFlag i) →
      ∀ t<last, ∀ actor, admitted t actor →
      FillStep jobs actor (.cell i .release) (trace t).erase (trace (t+1)).erase →
      flagIndex ((trace (t+1)).cells i).erase≤flagIndex ((trace (loads i).sourceTime).cells i).erase)
    (sources : ∀ i<xmss+fors, FillOrder jobs dispatch (fun t => (trace t).erase) admitted last (.writePayload i) (.readPayload i) →
      ∀ k<N.val, ∃ u≤last, ∃ j<xmss+fors, ∃ l<N.val, ∃ copied,
        out.payloadByte xmss i k=out.payloadByte xmss j l ∧
        copiedPayload ((trace u).cells j).erase=some copied ∧
        (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k]?=copied.val[l]?) :
    ParallelWorkerPool.Returned out.pool limit (run []) start (out.readHeap xmss fors) ∧
      ∀ i v, (out.readHeap xmss fors).cells i=some v →
        ∃ actor c u t, c<u ∧ u<t ∧ t<last ∧
          sourceOperation jobs trace admitted i c actor .claim v ∧
          sourceOperation jobs trace admitted i u actor .write v ∧
          sourceOperation jobs trace admitted i t actor .release v := by
  have initial : (trace 0).erase=FillState.initial (dispatch.workers+1) := by rw [starts]; rfl
  let flags := moves.erase.flag_observation initial (out.layoutAt xmss) (out.flagAt xmss) loads loaded coherence
  obtain ⟨ret,readback⟩ := moves.erase.physical_return run localSteps out limit xmss fors g dispatch co count
    cover capacity (fun t => (trace t).erase) admitted initial last done counter flags sources
  refine ⟨ret,?_⟩
  intro i v live
  rw [readback] at live
  change ((trace last).cells i).erase.published=some v at live
  have history := moves.slot_history (by simp [starts]) i
  cases state : (trace last).cells i with
  | empty | running | written => simp [state,OwnedCell.erase,Uncontended.published] at live
  | complete actor value =>
    have same : value=v := by simpa [state,OwnedCell.erase,Uncontended.published] using live
    subst v
    exact ⟨actor,history.publication state⟩

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay
