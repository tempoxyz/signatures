import Parallel.CacheMachineFill
import Parallel.CacheCopyRegisters
import Parallel.CacheAllocationHistory
import Parallel.CacheFlagReadback
import Parallel.CacheEpochMemory
import Parallel.CacheArmReadback

open Aeneas Aeneas.Std ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill

/-- An absent entry means the byte still has its pre-fill contents. -/
abbrev Copies := Nat → Option (Option U8)

def laneStore (out : PhysicalReturn N) (xmss slot : Nat) (v : Array U8 N)
    (mem : Copies) (k : Fin N.val) : Copies :=
  Function.update mem (out.payloadByte xmss slot k.val) (some v.val[k.val]?)

def Agrees (out : PhysicalReturn N) (xmss fors : Nat) (state : State N) (mem : Copies) :=
  ∀ i < xmss+fors, ∀ k : Fin N.val,
    let atByte := mem (out.payloadByte xmss i k.val)
    match state.cells i with
    | .empty => atByte = none
    | .running _ v => atByte = none ∨ atByte = some v.val[k.val]?
    | .written _ v | .complete _ v => atByte = some v.val[k.val]?

private theorem store_agrees {out : PhysicalReturn N} {s : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (inside : slot<xmss+fors) (owner : s.cells slot = .running actor v) (lane : Fin N.val) :
    Agrees out xmss fors s (laneStore out xmss slot v mem lane) := by
  intro i hi k
  by_cases same : out.payloadByte xmss i k.val = out.payloadByte xmss slot lane.val
  · obtain ⟨rfl,offset⟩ := g.payloadByte_injective hi inside k.isLt lane.isLt same
    obtain rfl := Fin.ext offset
    simp [laneStore,owner]
  · simpa [laneStore,Function.update,same] using prior i hi k

private theorem stores_agree {out : PhysicalReturn N} {s : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (inside : slot<xmss+fors) (owner : s.cells slot = .running actor v) (lanes : List (Fin N.val)) :
    Agrees out xmss fors s (lanes.foldl (laneStore out xmss slot v) mem) := by
  induction lanes generalizing mem with
  | nil => exact prior
  | cons lane rest ih => exact ih (store_agrees g prior inside owner lane)

/-- Byte stores can pause at any subset of a digest, with arbitrary
    interleavings between workers. A copy can finish only after every byte
    has been stored. Ordinary payload reads start after the observed join. -/
inductive ByteTick (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat) :
    Nat → State N → Copies → State N → Copies → Prop where
  | store (s : State N) (mem : Copies) (lanes : List (Fin N.val))
      (source : s.frames[a]? = some (.write ((slot,v)::tail)))
      (inside : slot<xmss+fors) (owner : s.cells slot = .running a v) :
    ByteTick jobs out xmss fors a s mem s (lanes.foldl (laneStore out xmss slot v) mem)
  | machine (step : Step jobs a s nextState) (mem : Copies)
      (copied : ∀ i<xmss+fors, ∀ actor v, s.cells i = .running actor v →
        nextState.cells i = .written actor v → ∀ k : Fin N.val, mem (out.payloadByte xmss i k.val) ≠ none) :
    ByteTick jobs out xmss fors a s mem nextState mem

private theorem ByteTick.agrees {out : PhysicalReturn N} {s nextState : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (tick : ByteTick jobs out xmss fors a s mem nextState afterMem) :
    Agrees out xmss fors nextState afterMem := by
  cases tick with
  | store _ _ lanes _ inside owner => exact stores_agree g prior inside owner lanes
  | machine step mem copied =>
    intro i hi k
    have old := prior i hi k
    cases step with
    | reserve | lose | fetch | inRange | exhaust | backedge => exact old
    | @cell cells next word r left right slot v tail action one =>
      by_cases atSlot : i = slot
      · subst i
        generalize eq : cells slot = before at one
        cases one with
        | retry | claim | release => simp_all
        | write =>
          have stored := copied slot hi left.length v (by simpa using eq) (by simp) k
          simpa [eq,stored] using old
      · simpa [atSlot] using old

structure ByteClock (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (trace : Nat → State N) (image : Nat → Copies) (admitted : Nat → Nat → Prop) : Prop where
  fresh : image 0 = fun _ => none
  moves : ∀ t, (trace (t+1) = trace t ∧ image (t+1) = image t) ∨
    ∃ a, admitted t a ∧ ByteTick jobs out xmss fors a (trace t) (image t) (trace (t+1)) (image (t+1))

theorem ByteClock.machine (clock : ByteClock jobs out xmss fors trace image admitted) : Moves jobs trace admitted := by
  intro t
  rcases clock.moves t with same | ⟨a,allowed,tick⟩
  · exact .inl same.1
  · generalize b : trace (t+1) = after at tick ⊢
    generalize m : image (t+1) = post at tick
    cases tick with
    | store => exact .inl rfl
    | machine step => exact .inr ⟨a,allowed,step⟩

theorem ByteClock.agrees (clock : ByteClock jobs out xmss fors trace image admitted)
    (starts : trace 0 = initial workers) (g : ArrayGeometry xmss fors out) (t : Nat) :
    Agrees out xmss fors (trace t) (image t) := by
  induction t with
  | zero => simp [starts,initial,clock.fresh,Agrees]
  | succ t ih =>
    rcases clock.moves t with ⟨same,bytes⟩ | ⟨_,_,tick⟩
    · rwa [same,bytes]
    · exact tick.agrees g ih

/-- Once a payload byte has been written, later stores to the same physical
    address can only repeat its value, including during the copy itself. -/
private theorem stores_persist {out : PhysicalReturn N} {s : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (inside : slot<xmss+fors) (owner : s.cells slot = .running actor v)
    (lanes : List (Fin N.val)) (seen : mem address=some b) :
    lanes.foldl (laneStore out xmss slot v) mem address=some b := by
  induction lanes generalizing mem with
  | nil => exact seen
  | cons k rest ih =>
    apply ih (store_agrees g prior inside owner k)
    by_cases same : address=out.payloadByte xmss slot k.val
    · subst address
      have agrees := prior slot inside k
      have value : b=v.val[k.val]? := by simpa [owner,seen] using agrees
      simp [laneStore,value]
    · simpa [laneStore,Function.update,same] using seen

theorem ByteClock.byte_persists {trace : Nat → State N} {out : PhysicalReturn N}
    (clock : ByteClock jobs out xmss fors trace image admitted) (starts : trace 0=initial workers)
    (g : ArrayGeometry xmss fors out) (before : t≤u) (seen : image t address=some b) :
    image u address=some b := by
  induction before with
  | refl => exact seen
  | step before ih =>
    rcases clock.moves _ with ⟨_,mem⟩ | ⟨a,_,tick⟩
    · rwa [mem]
    · generalize state : trace (_+1)=post at tick
      generalize eq : image (_+1)=after at tick ⊢
      cases tick with
      | store _ _ lanes _ inside owner => exact stores_persist g (clock.agrees starts g _) inside owner lanes ih
      | machine => exact ih

private theorem ByteTick.joined {s post : State N} (tick : ByteTick jobs out xmss fors a s mem post afterMem)
    (done : s.frames = List.replicate workers .returned) :
    post.frames = s.frames ∧ post.counter = s.counter ∧ afterMem = mem := by
  have allDone := (List.eq_replicate_iff.mp done).2
  cases tick with
  | store _ _ _ source _ _ =>
    have bad := allDone _ (List.mem_of_getElem? source)
    contradiction
  | machine step _ _ =>
    cases step with
    | lose => simp
    | reserve _ atClaim =>
      have bad := allDone _ (List.mem_of_getElem? atClaim)
      contradiction
    | fetch => cases allDone .ready (by simp)
    | inRange | exhaust => cases allDone _ (List.mem_append_right _ List.mem_cons_self)
    | backedge => cases allDone (.write []) (by simp)
    | cell _ _ slot v tail _ _ => cases allDone (.write ((slot,v)::tail)) (by simp)

theorem ByteClock.after_join {trace : Nat → State N} (clock : ByteClock jobs out xmss fors trace image admitted)
    (done : (trace last).frames = List.replicate workers .returned) (after : last≤u) :
    (trace u).frames = (trace last).frames ∧ (trace u).counter = (trace last).counter ∧ image u = image last := by
  induction after with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | step h ih =>
    rcases clock.moves _ with ⟨s,bytes⟩ | ⟨_,_,step⟩
    · exact ⟨(congrArg State.frames s).trans ih.1, (congrArg State.counter s).trans ih.2.1,bytes.trans ih.2.2⟩
    · obtain ⟨frames,counter,mem⟩ := step.joined (ih.1.trans done)
      exact ⟨frames.trans ih.1, counter.trans ih.2.1, mem.trans ih.2.2⟩

/-- A post-join ordinary load reads the byte at its effective address.
    Pre-fill contents are arbitrary, including for bytes never initialized. -/
def ObservedBytes {N : Usize} (out : PhysicalReturn N) (xmss fors : Nat)
    (initialBytes : Nat → Option U8) (image : Copies) : Prop :=
  ∀ i<xmss+fors, ∀ k : Fin N.val,
    let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? = (image addr).getD (initialBytes addr)

theorem ByteClock.visible_at {initialBytes : Nat → Option U8} {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} {image : Nat → Copies} {ordered : ByteStore N → Prop} {actor : Nat} {v : Array U8 N}
    (clock : ByteClock jobs out xmss fors trace image admitted)
    (g : ArrayGeometry xmss fors out) (starts : trace 0 = initial workers)
    (actual : (trace last).cells i = .complete actor v) (inside : i<xmss+fors) (k : Fin N.val)
    (read : (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? =
      (image last (out.payloadByte xmss i k.val)).getD (initialBytes (out.payloadByte xmss i k.val))) :
    HeapByte out xmss fors
      (fun s => s.OccurredOn jobs (fun t => (trace t).view jobs) admitted (xmss+fors) last)
      ordered (out.payloadByte xmss i k.val) ((out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?) := by
  have stored := clock.agrees starts g last i inside k
  simp [actual] at stored
  let projected := fun t => (trace t).view jobs
  have moves := clock.machine.owned starts
  have history := moves.slot_history (by simp [starts,State.view,initial]) i
  have completed : (projected last).cells i = .complete actor v := actual
  obtain ⟨_,u,t,_,before,early,_,copy,_⟩ := history.publication completed
  exact .data (.copied ⟨u,actor,i,k,v⟩ ⟨Nat.lt_trans before early,inside,copy⟩ rfl
    (by simpa [stored] using read))

theorem ByteClock.visible {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} {image : Nat → Copies} {ordered : ByteStore N → Prop} {actor : Nat} {v : Array U8 N}
    (clock : ByteClock jobs out xmss fors trace image admitted)
    (g : ArrayGeometry xmss fors out) (starts : trace 0 = initial workers)
    (obs : ObservedBytes out xmss fors initialBytes (image last))
    (actual : (trace last).cells i = .complete actor v) (inside : i<xmss+fors) (k : Fin N.val) :
    HeapByte out xmss fors
      (fun s => s.OccurredOn jobs (fun t => (trace t).view jobs) admitted (xmss+fors) last)
      ordered (out.payloadByte xmss i k.val) ((out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?) := by
  exact clock.visible_at (initialBytes:=initialBytes) g starts actual inside k (obs i inside k)

open ParallelCached.CopyProgram

private theorem store_preserves (out : PhysicalReturn N) (v : Array U8 N) (lanes : List (Fin N.val))
    (present : mem addr ≠ none) : lanes.foldl (laneStore out xmss slot v) mem addr ≠ none := by
  induction lanes generalizing mem with
  | nil => exact present
  | cons k rest ih =>
    apply ih
    by_cases eq : addr = out.payloadByte xmss slot k.val <;> simp_all [laneStore, Function.update]

private theorem store_present (out : PhysicalReturn N) (v : Array U8 N) {k : Fin N.val}
    (lanes : List (Fin N.val)) (contains : k ∈ lanes) :
    lanes.foldl (laneStore out xmss slot v) mem (out.payloadByte xmss slot k.val) ≠ none := by
  induction lanes generalizing mem with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp contains with rfl | tail
    · exact store_preserves out v rest (by simp [laneStore])
    · exact ih tail

/-- The cursor counts the stores already executed by this cell's callback.
    Other callbacks can execute arbitrary instructions between its stores. -/
inductive ProgramTick (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (program : Nat → Program N.val) : Nat → State N → Copies → (Nat → Nat) →
      State N → Copies → (Nat → Nat) → Prop where
  | store (s : State N) (mem : Copies) (pc : Nat → Nat)
      (instruction : (program slot)[pc slot]? = some lanes)
      (source : s.frames[a]? = some (.write ((slot,v)::tail))) (inside : slot<xmss+fors)
      (owner : s.cells slot = .running a v) :
    ProgramTick jobs out xmss fors program a s mem pc s (lanes.foldl (laneStore out xmss slot v) mem)
      (Function.update pc slot (pc slot+1))
  | machine (step : Step jobs a s nextState) (mem : Copies) (pc : Nat → Nat)
      (finished : ∀ i<xmss+fors, ∀ actor v, s.cells i = .running actor v →
        nextState.cells i = .written actor v → pc i = (program i).length) :
    ProgramTick jobs out xmss fors program a s mem pc nextState mem pc

private def Prefix (out : PhysicalReturn N) (xmss : Nat) (program : Nat → Program N.val)
    (mem : Copies) (pc : Nat → Nat) :=
  ∀ i n, n < pc i → ∀ (h : n < (program i).length) (k : Fin N.val), k ∈ (program i)[n] →
    mem (out.payloadByte xmss i k.val) ≠ none

private theorem ProgramTick.prefix {out : PhysicalReturn N}
    (tick : ProgramTick jobs out xmss fors program a s mem pc nextState afterMem nextPC)
    (prior : Prefix out xmss program mem pc) : Prefix out xmss program afterMem nextPC := by
  cases tick with
  | machine => exact prior
  | @store slot lanes a v tail s mem pc instruction source inside owner =>
    intro i n before h k member
    by_cases same : i = slot
    · subst i
      simp at before
      by_cases earlier : n < pc slot
      · exact store_preserves out v lanes (prior slot n earlier h k member)
      · have eq : n = pc slot := by omega
        subst n
        have atPC := List.getElem?_eq_getElem h
        rw [atPC] at instruction
        obtain rfl := Option.some.inj instruction
        exact store_present out v _ member
    · exact store_preserves out v lanes (prior i n (by simpa [Function.update,same] using before) h k member)

/-- Execute the destination address and input register byte independently. -/
def operandStore (out : PhysicalReturn N) (xmss slot : Nat) (v : Array U8 N)
    (mem : Copies) (p : Fin N.val × Fin N.val) : Copies :=
  Function.update mem (out.payloadByte xmss slot p.1.val) (some v.val[p.2.val]?)

inductive OperandTick (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (ops : Nat → Operands N.val) : Nat → State N → Copies → (Nat → Nat) →
      State N → Copies → (Nat → Nat) → Prop where
  | store (s : State N) (mem : Copies) (pc : Nat → Nat)
      (instruction : (ops slot)[pc slot]? = some row)
      (source : s.frames[a]? = some (.write ((slot,v)::tail))) (inside : slot<xmss+fors)
      (owner : s.cells slot = .running a v) :
    OperandTick jobs out xmss fors ops a s mem pc s (row.foldl (operandStore out xmss slot v) mem)
      (Function.update pc slot (pc slot+1))
  | machine (step : Step jobs a s nextState) (mem : Copies) (pc : Nat → Nat)
      (finished : ∀ i<xmss+fors, ∀ actor v, s.cells i = .running actor v →
        nextState.cells i = .written actor v → pc i = (ops i).length) :
    OperandTick jobs out xmss fors ops a s mem pc nextState mem pc

theorem OperandTick.project {out : PhysicalReturn N}
    (tick : OperandTick jobs out xmss fors ops a s mem pc post afterMem nextPC)
    (checked : ∀ i<xmss+fors, checkOperands (ops i) = true) :
    ProgramTick jobs out xmss fors (fun i => destinations (ops i)) a s mem pc post afterMem nextPC := by
  cases tick with
  | machine step mem pc finished =>
    exact .machine step mem pc (by simpa [destinations] using finished)
  | @store slot row a v tail s mem pc instruction source inside owner =>
    have same := (operands_sound (checked slot inside)).2 row (List.mem_of_getElem? instruction)
    have eq (xs : List (Fin N.val × Fin N.val)) (h : ∀ p ∈ xs, p.1 = p.2) (m : Copies) :
        xs.foldl (operandStore out xmss slot v) m =
          (xs.map Prod.fst).foldl (laneStore out xmss slot v) m := by
      induction xs generalizing m with
      | nil => rfl
      | cons p xs ih =>
        have first := h p List.mem_cons_self
        have rest := ih (fun q mem => h q (List.mem_cons_of_mem _ mem)) (operandStore out xmss slot v m p)
        simpa [operandStore,laneStore,first] using rest
    rw [eq row (fun p mem => same p.1 p.2 mem)]
    exact .store s mem pc (by simp [destinations,List.getElem?_map,instruction]) source inside owner

structure ProgramClock (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (trace : Nat → State N) (image : Nat → Copies) (admitted : Nat → Nat → Prop) where
  code : Nat → List (Transfer N.val)
  checked : ∀ i<xmss+fors, accepts (code i) = true
  cursor : Nat → Nat → Nat
  entry : cursor 0 = fun _ => 0
  fresh : image 0 = fun _ => none
  moves : ∀ t, (trace (t+1) = trace t ∧ image (t+1) = image t ∧ cursor (t+1) = cursor t) ∨
    ∃ a, admitted t a ∧ OperandTick jobs out xmss fors (fun i => decodedOperands (code i)) a
      (trace t) (image t) (cursor t) (trace (t+1)) (image (t+1)) (cursor (t+1))

theorem ProgramClock.bytes (clock : ProgramClock jobs out xmss fors trace image admitted) :
    ByteClock jobs out xmss fors trace image admitted := by
  let operands := fun i => decodedOperands (clock.code i)
  have valid (i : Nat) (hi : i<xmss+fors) : checkOperands (operands i) = true := (accepted (clock.checked i hi)).2
  have covered (t : Nat) : Prefix out xmss (fun i => destinations (operands i)) (image t) (clock.cursor t) := by
    induction t with
    | zero => simp [Prefix, clock.entry]
    | succ t ih =>
      rcases clock.moves t with ⟨_,mem,pc⟩ | ⟨_,_,step⟩
      · rwa [mem,pc]
      · exact (step.project valid).prefix ih
  refine ⟨clock.fresh, ?_⟩
  intro t
  rcases clock.moves t with ⟨s,mem,_⟩ | ⟨a,allowed,took⟩
  · exact .inl ⟨s,mem⟩
  · have lift {s post : State _} {mem afterMem pc nextPC}
        (tick : ProgramTick jobs out xmss fors (fun i => destinations (operands i)) a s mem pc post afterMem nextPC)
        (prior : Prefix out xmss (fun i => destinations (operands i)) mem pc) : ByteTick jobs out xmss fors a s mem post afterMem := by
      cases tick with
      | store s mem pc instruction source inside owner => exact .store s mem _ source inside owner
      | machine step mem pc finished =>
        apply ByteTick.machine step mem
        intro i inside actor v running written k
        obtain ⟨n,h,member⟩ := covers _ (operands_sound (valid i inside)).1 k
        exact prior i n ((finished i inside actor v running written) ▸ h) h k member
    exact .inr ⟨a,allowed,lift (took.project valid) (covered t)⟩

/-- Only allocated cells have physical flag addresses. -/
structure FlagReads (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (last : Nat) where
  load : ∀ i, i<xmss+fors → FlagLoad trace last i
  loaded : ∀ i (hi : i<xmss+fors), out.flagAt xmss i (out.layoutAt xmss i).flag = (load i hi).word
  coherence : ∀ i (hi : i<xmss+fors),
    FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i) →
    ∀ t<last, ∀ actor, admitted t actor →
      FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)) →
      flagIndex ((trace (t+1)).1.cells i) ≤ flagIndex ((trace (load i hi).sourceTime).1.cells i)

private def acquireReadback {out : PhysicalReturn N} {trace : Nat → FillState N}
    (flags : AcquireFlags jobs out xmss fors dispatch trace admitted last)
    (geometry : ArrayGeometry xmss fors out) (moves : FillMoves jobs trace admitted)
    (starts : trace 0=FillState.initial workers) (stable : ∀ t≥last, trace t=trace last) :
    FlagReads jobs out xmss fors dispatch trace admitted last where
  load i hi := ⟨min ((flags.source i).map Nat.succ |>.getD 0) last, Nat.min_le_right _ _,
    out.flag (out.flagAddress xmss i),flags.sample geometry starts stable hi⟩
  loaded _ _ := rfl
  coherence := by
    intro i hi hb t early actor _ released
    have src := flags.reads_release moves geometry hi hb early released
    simp [src,Nat.min_eq_left (Nat.succ_le_of_lt early)]

private def FlagReads.observation {trace : Nat → FillState N}
    (flags : FlagReads jobs out xmss fors dispatch trace admitted last)
    (moves : FillMoves jobs trace admitted) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (inside : ∀ i v, (trace last).1.heap.cells i=some v → i<xmss+fors) :
    PostJoin.FlagObservation dispatch (trace last).1.heap.cells (out.layoutAt xmss) (out.flagAt xmss)
      (releasedBy jobs dispatch trace admitted last) := by
  let load (i : Nat) : FlagLoad trace last i := if hi : i<xmss+fors then flags.load i hi
    else ⟨last,Nat.le_refl _,((trace last).1.cells i).word,rfl⟩
  let observed := moves.flag_observation starts (out.layoutAt xmss) (fun i _ => (load i).word)
    load (fun _ => rfl) (by
      intro i hb t early actor allowed step
      by_cases hi : i<xmss+fors
      · simpa [load,hi] using flags.coherence i hi hb t early actor allowed step
      · simpa [load,hi] using moves.flag_order (i:=i) (Nat.succ_le_of_lt early))
  refine { observed with observedFlag := ?_ }
  intro i v live
  have hi := inside i v live
  exact (flags.loaded i hi).trans (by simpa [load,hi] using observed.observedFlag i v live)

private theorem replace_live {i : Nat} {left right : List (Local N)} {old update : Local N}
    (live : old ≠ .returned) (prior : (left ++ old::right)[i]? = some .returned) :
    (left ++ update::right)[i]? = some .returned := by
  by_cases early : i<left.length
  · rw [List.getElem?_append_left early] at prior ⊢
    exact prior
  · have late : left.length ≤ i := by omega
    rw [List.getElem?_append_right late] at prior ⊢
    cases pos : i-left.length with
    | zero => simp [pos,live] at prior
    | succ j => simpa [pos] using prior

private theorem Step.persistent {i : Nat} {s post : State N} (step : Step jobs a s post)
    (done : s.frames[i]? = some .returned) : post.frames[i]? = some .returned := by
  cases step with
  | reserve | lose => exact done
  | fetch | inRange | exhaust | backedge | cell => exact replace_live (by intro eq; cases eq) done

open ParallelPool.Borrow ParallelPool.Lease

/-- A claimed epoch supplies the helper and caller return edges of the actual
    pool log. Synchronous dispatch supplies the single caller return. -/

inductive Exit (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit : Nat) (trace : Nat → State N) :
    PostJoin.Dispatch → Nat → Type where
  | direct (fallback : pool.claimed=false ∨ limit≤1 ∨ pool.spawned=0)
      (caller : (trace last).frames[0]? = some .returned) : Exit pool limit trace .direct last
  | claimed (records : (e : Nat) → Worker.DispatchRecord e) (e : Nat)
      (acquired : pool.claimed=true) (positive : 0<(records e).workers)
      (helpers : (records e).workers=min (limit-1) pool.spawned)
      (object : Nat → Object) (cell : CellLog (fun j => (records j).epoch))
      (guard : ReturnLog records e (fun t => (trace t).frames) .returned) :
    Exit pool limit trace (.claimed (fun j => (records j).epoch) e) (records e).time

theorem Exit.count (exit : Exit pool limit trace dispatch last) :
    slhdsa.ParallelKeygenHost.participants pool limit = dispatch.workers+1 := by
  cases exit with
  | direct fallback caller =>
    unfold slhdsa.ParallelKeygenHost.participants
    split <;> rcases fallback with h|h|h <;> simp_all [PostJoin.Dispatch.workers]
  | claimed _ _ claimed _ helpers _ _ _ =>
    simp only [slhdsa.ParallelKeygenHost.participants,claimed,ite_true,PostJoin.Dispatch.workers,Worker.DispatchRecord.epoch]
    omega

theorem Exit.retired {trace : Nat → State N} (exit : Exit pool limit trace dispatch last)
    (moves : Moves jobs trace admitted) (starts : trace 0 = initial (dispatch.workers+1))
    (coherent : dispatch.Coherence) :
    (trace last).frames = List.replicate (dispatch.workers+1) .returned := by
  have size (t : Nat) : (trace t).frames.length = dispatch.workers+1 := by
    induction t with
    | zero => simp [starts,initial]
    | succ t ih =>
      rcases moves t with same | ⟨_,_,one⟩
      · rwa [same]
      · have equal {a : Nat} {s post : State N} (step : Step jobs a s post) :
            post.frames.length = s.frames.length := by cases step <;> simp
        exact (equal one).trans ih
  cases exit with
  | direct _ caller =>
    apply List.eq_replicate_iff.mpr
    refine ⟨size _,?_⟩
    intro f mem
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    have within := (List.getElem?_eq_some_iff.mp found).1
    rw [size] at within
    change i < 1 at within
    obtain rfl : i = 0 := by omega
    exact Option.some.inj (found.symm.trans caller)
  | claimed records e _ _ _ _ _ guard =>
    apply guard.retired coherent size
    intro i t done
    rcases moves t with same | ⟨_,_,one⟩
    · rwa [same]
    · exact one.persistent done

theorem Exit.source_return {trace : Nat → State N} (exit : Exit pool limit trace dispatch last)
    (moves : Moves jobs trace admitted) (starts : trace 0 = initial (dispatch.workers+1))
    (coherent : dispatch.Coherence) (run : Writes N → Worker N) (instructions : EachInstruction jobs run)
    (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+(dispatch.workers+1)<Usize.max) :
    ParallelWorkerPool.Returned pool limit (run []) start ((trace last).view jobs).erase.1.heap := by
  let clock := fun t => ((trace t).view jobs).erase
  let src := fun t => (clock t).project run
  have machine := (moves.owned starts).erase
  have first : clock 0=FillState.initial (dispatch.workers+1) := by
    simp [clock,starts,initial,State.view,OwnedState.erase,FillState.initial,Local.view,OwnedCell.erase]
  have finished := exit.retired moves starts coherent
  have done : (clock last).2=List.replicate (dispatch.workers+1) .returned := by
    simp [clock,State.view,OwnedState.erase,finished,Local.view]
  have count := exit.count
  cases exit with
  | direct =>
    exact machine.returned run instructions pool limit owns (count ▸ capacity) clock admitted
      (count ▸ first) _ (count ▸ done)
  | claimed records e acquired positive helpers object cell guard =>
    obtain ⟨entry,edges⟩ := machine.project run instructions _ owns capacity clock admitted first
    have atIndex (u i : Nat) (ret : (trace u).frames[i]? = some .returned) :
        (src u).2[i]?=some (pure ()) := by
      simp [src,clock,FillState.project,State.view,OwnedState.erase,List.getElem?_map,ret,Local.view,codeFor]
    exact callback_guard_return (run []) pool limit _ records coherent e acquired positive helpers object src
      entry (fun t => (edges t).imp id AdmittedMove.move) cell
      (fun u w dest took => atIndex u _ (guard.onOk u w dest took)) guard.caller guard.entryPC guard.graph
      guard.path guard.labels (fun u dest took => atIndex u _ (guard.onCall u dest took)) guard.normal rfl
      guard.exit guard.notUnwinding

/-- Each ordinary byte read selects a source snapshot at its address.
    Write-read coherence excludes a snapshot before a happens-before
    store that first initializes that byte. -/
structure PayloadReads (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop)
    (last : Nat) (initialBytes : Nat → Option U8) (image : Nat → Copies) where
  time : Nat → Fin N.val → Nat
  source : Nat → Fin N.val → Nat
  afterJoin : ∀ i<xmss+fors, ∀ k, last≤time i k
  beforeRead : ∀ i<xmss+fors, ∀ k, source i k≤time i k
  observed : ∀ i<xmss+fors, ∀ k : Fin N.val, let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? = (image (source i k) addr).getD (initialBytes addr)
  coherence : ∀ i<xmss+fors, ∀ k, ∀ t<last, let addr := out.payloadByte xmss i k.val
    image t addr=none → image (t+1) addr≠none →
    FillOrder jobs dispatch trace admitted last (.writePayload i) (.readPayload i) → t<source i k

private theorem first_store {image : Nat → Copies} (empty : image 0 addr=none)
    (present : image last addr≠none) :
    ∃ t<last, image t addr=none ∧ image (t+1) addr≠none := by
  induction last with
  | zero => contradiction
  | succ n ih =>
    by_cases old : image n addr=none
    · exact ⟨n,Nat.lt_succ_self _,old,present⟩
    · obtain ⟨t,early,first,wrote⟩ := ih old
      exact ⟨t,by omega,first,wrote⟩

theorem PayloadReads.joined_byte {out : PhysicalReturn N} {trace : Nat → State N}
    (reads : PayloadReads jobs out xmss fors dispatch projected admitted last initialBytes image)
    (clock : ByteClock jobs out xmss fors trace image admitted) (starts : trace 0=initial workers)
    (g : ArrayGeometry xmss fors out) (inside : i<xmss+fors) (k : Fin N.val)
    (actual : (trace last).cells i = .complete actor v)
    (hb : FillOrder jobs dispatch projected admitted last (.writePayload i) (.readPayload i)) :
    let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? = (image last addr).getD (initialBytes addr) := by
  let addr := out.payloadByte xmss i k.val
  have final := clock.agrees starts g last i inside k
  simp [actual] at final
  have existsByte : image last addr≠none := by simp [addr,final]
  obtain ⟨t,before,fresh,changed⟩ := first_store (by simp [clock.fresh]) existsByte
  have lower := reads.coherence i inside k t before fresh changed hb
  obtain ⟨b,stored⟩ := Option.ne_none_iff_exists'.mp changed
  have atRead := clock.byte_persists starts g (Nat.succ_le_of_lt lower) stored
  have atLast := clock.byte_persists starts g (Nat.succ_le_of_lt before) stored
  dsimp only [addr] at atRead atLast
  simpa only [atRead,atLast] using reads.observed i inside k

open ParallelCached.RC11

/-- Decode the modification stamp selected by a physical read. -/
def sourceTick : Nat → Option Nat
  | 0 => none
  | t+1 => some t

/-- Physical reads and returned values, before supplying the proof that
    a particular pool invocation orders the stores before those reads. -/
structure ReadSamples (out : PhysicalReturn N) (xmss fors last : Nat) where
  events : Type
  model : Events events
  callerReturn : events
  programOrder : ∀ {a b c}, model.po a b → model.po b c → model.po a c
  location : Nat → Location model.candidate
  flag : ∀ i (_ : i < xmss+fors), Read model.candidate (location (out.flagAddress xmss i))
  byte : ∀ i (_ : i < xmss+fors) (k : Fin N.val), Read model.candidate (location (out.payloadByte xmss i k.val))
  flagTime : Nat → Nat
  byteTime : Nat → Fin N.val → Nat
  flagIssued : ∀ i (hi : i < xmss+fors), last≤flagTime i ∧ (flag i hi).source≤flagTime i
  byteIssued : ∀ i (hi : i < xmss+fors), ∀ k, last≤byteTime i k ∧ (byte i hi k).source≤byteTime i k

structure PhysicalReads (out : PhysicalReturn N) (xmss fors : Nat) (trace : Nat → FillState N)
    (last : Nat) (initialBytes : Nat → Option U8) (image : Nat → Copies)
    extends ReadSamples out xmss fors last where
  flagValue : ∀ i (hi : i < xmss+fors), let addr := out.flagAddress xmss i
    match sourceTick (flag i hi).source with
    | none => out.flag addr=3
    | some t => FlagStore out xmss fors trace t addr (out.flag addr)
  byteValue : ∀ i (hi : i < xmss+fors), ∀ k, let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? =
      (image (byte i hi k).source addr).getD (initialBytes addr)
/-- Both flags and payloads use the same physical reads and the same dispatch guard. -/
structure MemoryReadback (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (co : dispatch.Coherence) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop)
    (last : Nat) (initialBytes : Nat → Option U8) (image : Nat → Copies)
    extends PhysicalReads out xmss fors trace last initialBytes image where
  epoch : EpochMemory model.candidate dispatch
  visibility : ParallelCached.ArmReadback.Visibility model (epoch.guard co)
  flagOrder : ∀ i (hi : i < xmss+fors), (epoch.guard co).afterReturn callerReturn (flag i hi).event
  byteOrder : ∀ i (hi : i < xmss+fors), ∀ k, (epoch.guard co).afterReturn callerReturn (byte i hi k).event
  flagEvents : ∀ i (hi : i < xmss+fors), ∀ t<last, let loc := location (out.flagAddress xmss i)
    FlagStore out xmss fors trace t (out.flagAddress xmss i) 0 →
    loc.modified (t+1) ∧ visibility.access (loc.event (t+1)) (flag i hi).event ∧ (epoch.guard co).beforeReturn callerReturn (loc.event (t+1))
  byteEvents : ∀ i (hi : i < xmss+fors), ∀ k : Fin N.val, ∀ t<last, let addr := out.payloadByte xmss i k.val
    image t addr=none → image (t+1) addr≠none →
    (location addr).modified (t+1) ∧ visibility.access ((location addr).event (t+1)) (byte i hi k).event ∧
      (epoch.guard co).beforeReturn callerReturn ((location addr).event (t+1))

def MemoryReadback.flags (m : MemoryReadback jobs out xmss fors dispatch co trace admitted last initialBytes image) :
    AcquireFlags jobs out xmss fors dispatch trace admitted last where
  time := m.flagTime
  afterJoin i h := (m.flagIssued i h).1
  source i := if hi : i < xmss+fors then sourceTick (m.flag i hi).source else none
  read := by
    intro i hi
    simp only [dite_eq_left hi]
    have val := m.flagValue i hi
    have time := (m.flagIssued i hi).2
    cases stamp : (m.flag i hi).source with
    | zero => simpa [stamp,sourceTick] using val
    | succ t =>
      rw [stamp] at time
      exact ⟨time,by simpa [stamp,sourceTick] using val⟩
  coherence := by
    intro i hi t early word store before zero
    subst word
    simp only [dite_eq_left hi]
    obtain ⟨write,access,storeOrder⟩ := m.flagEvents i hi t early store
    have path := (m.epoch.guard co).order_of_return m.programOrder storeOrder (m.flagOrder i hi)
    have bound := m.visibility.after_guard (m.flag i hi) write access m.programOrder path
    cases stamp : (m.flag i hi).source with
    | zero => omega
    | succ u => exact ⟨u,rfl,by omega⟩

def MemoryReadback.payload (m : MemoryReadback jobs out xmss fors dispatch co trace admitted last initialBytes image) :
    PayloadReads jobs out xmss fors dispatch trace admitted last initialBytes image where
  time := m.byteTime
  source i k := if hi : i < xmss+fors then (m.byte i hi k).source else 0
  afterJoin i h k := (m.byteIssued i h k).1
  beforeRead i h k := by simpa [h] using (m.byteIssued i h k).2
  observed i hi k := by simpa [hi] using m.byteValue i hi k
  coherence := by
    intro i hi k t early addr empty wrote before
    obtain ⟨write,access,storeOrder⟩ := m.byteEvents i hi k t early empty wrote
    have path := (m.epoch.guard co).order_of_return m.programOrder storeOrder (m.byteOrder i hi k)
    simp only [dite_eq_left hi]
    exact m.visibility.after_guard (m.byte i hi k) write access m.programOrder path

/-- Machine observations for the queue actually prepared by the signer.
    The worker semantics, queue capacity and coverage are supplied by the
    extracted signer proof when the observations are consumed. -/
structure Execution (computed : Result (TypedPlan N))
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit xmss fors : Nat) where
  jobs : TypedPlan N
  queue : computed = Result.ok jobs
  out : PhysicalReturn N
  samePool : out.pool = pool
  allocations : CapturedReservations xmss fors out
  dispatch : PostJoin.Dispatch
  coherent : dispatch.Coherence
  trace : Nat → State N
  admitted : Nat → Nat → Prop
  image : Nat → Copies
  program : ProgramClock jobs out xmss fors trace image admitted
  starts : trace 0 = initial (dispatch.workers+1)
  last : Nat
  exit : Exit out.pool limit trace dispatch last
  initialBytes : Nat → Option U8
  memory : MemoryReadback jobs out xmss fors dispatch coherent (fun t => ((trace t).view jobs).erase) admitted last initialBytes image

/-- The Rust caller reads only the cell arrays. The proof retains the ticket
    counter from the worker machine as logical state at the observed exit. -/
def Execution.heap {computed : Result (TypedPlan N)} (r : Execution computed pool limit xmss fors) : CachePoolHeap N :=
  ⟨(r.trace r.last).counter.val,(r.out.readHeap xmss fors).cells⟩

structure Recorded (computed : Result (TypedPlan N))
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit xmss fors : Nat) (heap : CachePoolHeap N)
    extends Execution computed pool limit xmss fors where
  resultHeap : toExecution.heap = heap

theorem Recorded.returned {jobs : TypedPlan N} {run : Writes N → Worker N} (raw : Recorded computed pool limit xmss fors heap)
    (ready : computed = Result.ok jobs) (steps : EachInstruction jobs run)
    (capacity : jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned pool limit (run []) start heap := by
  have eq : jobs = raw.jobs := by simpa using ready.symm.trans raw.queue
  subst jobs
  have count := raw.exit.count
  rw [raw.samePool] at count
  rw [count] at capacity
  let clock := raw.program.bytes
  have done := raw.exit.retired clock.machine raw.starts raw.coherent
  let moves := clock.machine
  let fill := moves.sourceFill run steps raw.allocations.geometry raw.dispatch raw.coherent raw.exit.count raw.trace raw.admitted
    raw.starts raw.last done
  have stopped : (fill.trace raw.last).frames = List.replicate (raw.dispatch.workers+1) .returned := by
    change (raw.trace raw.last).frames.map _ = _
    simp [done,Local.view]
  let projected := fun t => (fill.trace t).erase
  have initial : projected 0 = FillState.initial (raw.dispatch.workers+1) := by change (fill.trace 0).erase = _; rw [fill.starts]; rfl
  have inside (i : Nat) (v : Array U8 N) (live : (projected raw.last).1.heap.cells i=some v) :
      i<xmss+fors := (fill.terminal_slots_iff raw.last stopped capacity cover i).mp ⟨v,live⟩
  have stable (t : Nat) (after : raw.last≤t) : projected t = projected raw.last :=
    congrArg OwnedState.erase (stable_retired fill.moves stopped t after)
  let reads := acquireReadback raw.memory.flags raw.allocations.geometry fill.moves.erase initial stable
  let obs := reads.observation fill.moves.erase initial inside
  let physical := {raw.out with counter := (raw.trace raw.last).counter.val}
  have geom := raw.allocations.geometry
  have geometry : ArrayGeometry xmss fors physical := ⟨geom.xmssValid,geom.forsValid,geom.arraysDisjoint⟩
  have result := fill.moves.erase.physical_return run steps physical limit xmss fors geometry
    raw.dispatch raw.coherent raw.exit.count cover capacity projected raw.admitted initial raw.last stopped rfl obs (by
      intro i hi hb k hk
      obtain ⟨actor,v,complete⟩ := fill.terminal_range _ stopped capacity cover i hi
      have byte := raw.memory.payload.joined_byte clock raw.starts raw.allocations.geometry hi ⟨k,hk⟩ complete hb
      have read := clock.visible_at (initialBytes:=raw.initialBytes) (ordered := fun s => FillOrder raw.jobs raw.dispatch projected raw.admitted raw.last
        (.writePayload s.slot) (.readPayload i)) raw.allocations.geometry raw.starts complete hi ⟨k,hk⟩ byte
      exact fill.byte_sources raw.last stopped capacity cover i hi hb ⟨k,hk⟩ (read.data_at raw.allocations.geometry hi hk))
  have joined := raw.exit.source_return moves raw.starts raw.coherent run steps (cover.nodup_iff.mpr List.nodup_range) capacity
  have ret : ParallelWorkerPool.Returned raw.out.pool limit (run []) start raw.toExecution.heap := by
    change ParallelWorkerPool.Returned raw.out.pool limit (run []) start (physical.readHeap xmss fors)
    rw [result.2]
    exact joined
  simpa only [raw.samePool,raw.resultHeap] using ret

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
