import Parallel.CacheArmDispatchWalk

namespace ParallelCached.ArmBusy
open ParallelPool.Borrow

/-- A frame identity is the thread and the instruction position where its
    dispatcher invocation began. Stack address reuse therefore cannot alias
    two sequential calls. -/
abbrev FrameId := Nat × Nat

structure FrameInfo (n : Nat) where
  pc : Nat
  next : Nat
  writes : List (Fin n)

structure StackState (n : Nat) where
  time : Nat
  stack : List Nat
  frame : Nat → FrameInfo n
  owner : Fin n → Option Nat
  steps : List (Nat × Nat × Nat)

namespace StackState

def start : StackState n := ⟨0,[],fun _ => ⟨0,0,[]⟩,fun _ => none,[]⟩

def move (s : StackState n) (stack : List Nat) := { s with time := s.time+1, stack := stack }

def edge (s : StackState n) (id dest : Nat) : StackState n :=
  { s with
    time := s.time+1
    frame := Function.update s.frame id { s.frame id with pc := dest }
    steps := (s.time,id,(s.frame id).pc)::s.steps }

def store (s : StackState n) (id dest : Nat) (i : Fin n) : StackState n :=
  { s with
    time := s.time+1
    owner := Function.update s.owner i (some id)
    frame := Function.update s.frame id ⟨dest,s.time+1,i::(s.frame id).writes⟩
    steps := (s.time,id,(s.frame id).pc)::s.steps }

end StackState

variable {n : Nat} (raw : Writes n Unit) (graph : FrameId → List DispatchEdge)

/-- The finite Arm graph contains no busy-byte write at this instruction. -/
def ClearPosition (thread time : Nat) := ∀ i : Fin n, raw.counter.thread i.succ = thread →
  raw.counter.position i.succ ≠ time

/-- A per-thread trace with dispatcher entry, normal or unwinding exit,
    and decoded flag edges. Store steps name a coherence event, never
    an invocation. The currently active dispatcher is selected by the stack. -/
inductive StackRun (thread : Nat) : StackState n → Prop where
  | start : StackRun thread .start
  | enter (prior : StackRun thread s) (clear : ClearPosition raw thread s.time) : StackRun thread (s.move (s.time::s.stack))
  | leave (prior : StackRun thread s) (top : s.stack = who::tail) (clear : ClearPosition raw thread s.time) : StackRun thread (s.move tail)
  | skip (prior : StackRun thread s) (clear : ClearPosition raw thread s.time) : StackRun thread (s.move s.stack)
  | edge (prior : StackRun thread s) (top : s.stack = who::tail)
      (taken : ((s.frame who).pc,tag,dest) ∈ graph (thread,who)) (silent : tag = none ∨ tag = some .lose)
      (clear : ClearPosition raw thread s.time) :
      StackRun thread (s.edge who dest)
  | store (prior : StackRun thread s) (top : s.stack = who::tail) (i : Fin n)
      (taken : ((s.frame who).pc,some (raw.change i).action,dest) ∈ graph (thread,who))
      (onThread : raw.counter.thread i.succ = thread) (atTime : raw.counter.position i.succ = s.time) :
      StackRun thread (s.store who dest i)

private structure Invariant (thread : Nat) (s : StackState n) : Prop where
  walk : ∀ id, FrameWalk raw () thread (graph (thread,id)) (s.frame id).pc (s.frame id).next (s.frame id).writes
  clock : ∀ id, (s.frame id).next ≤ s.time
  seen : ∀ id i, s.owner i = some id ↔ i ∈ (s.frame id).writes

private theorem StackRun.invariant (run : StackRun raw graph thread s) : Invariant raw graph thread s := by
  induction run with
  | start => exact ⟨fun _ => .start,fun _ => Nat.le_refl _,by simp [StackState.start]⟩
  | enter _ _ ih | leave _ _ _ ih | skip _ _ ih =>
    exact ⟨ih.walk,fun id => Nat.le_succ_of_le (ih.clock id),ih.seen⟩
  | @edge s id _ tag dest _ _ taken silent _ ih =>
    constructor
    · intro k
      by_cases eq : k = id
      · subst k; simpa [StackState.edge] using (ih.walk id).quiet taken silent
      · simpa [StackState.edge,Function.update_of_ne eq] using ih.walk k
    · intro k
      by_cases eq : k = id <;> simp [StackState.edge,eq,Function.update,ih.clock,Nat.le_succ_of_le]
    · intro k j
      by_cases eq : k = id <;> simp [StackState.edge,eq,Function.update,ih.seen]
  | @store s id _ dest _ _ i taken onThread atTime ih =>
    have fresh (k : Nat) : i ∉ (s.frame k).writes := by
      intro mem
      have bound := ((ih.walk k).positions raw).2 i mem
      have clock := ih.clock k
      omega
    constructor
    · intro k
      by_cases eq : k = id
      · subst k
        have walk := (ih.walk id).store i taken (Subsingleton.elim _ _) onThread (atTime ▸ ih.clock id)
        simpa [StackState.store,atTime] using walk
      · simpa [StackState.store,Function.update_of_ne eq] using ih.walk k
    · intro k
      by_cases eq : k = id
      · simp [StackState.store,eq]
      · exact Nat.le_succ_of_le (by simpa [StackState.store,Function.update_of_ne eq] using ih.clock k)
    · intro k j
      by_cases owner : k = id <;> by_cases same : j = i <;>
        simp_all [StackState.store,Function.update,ih.seen,eq_comm]

/-- Every earlier busy write on the thread has an owner. Completeness
    follows by examining the graph at each instruction position. -/
theorem StackRun.covered (run : StackRun raw graph thread s) (i : Fin n)
    (onThread : raw.counter.thread i.succ = thread) (before : raw.counter.position i.succ < s.time) :
    (s.owner i).isSome := by
  induction run with
  | start => exact (Nat.not_lt_zero _ before).elim
  | enter _ clear ih | leave _ _ clear ih | skip _ clear ih | edge _ _ _ _ clear ih =>
    exact ih (by have ne := clear i onThread; change _ < _+1 at before; omega)
  | @store s who tail dest _ _ j taken t atTime ih =>
    by_cases same : i = j
    · simp [StackState.store,same]
    · have ne : raw.counter.position i.succ ≠ s.time := by
        intro eq
        have idx := raw.counter.uniquePosition i.succ j.succ (onThread.trans t.symm) (eq.trans atTime.symm)
        exact same (Fin.succ_inj.mp idx)
      have old := ih (by change _ < s.time+1 at before; omega)
      simpa [StackState.store,Function.update_of_ne same] using old

def Writes.withActor (raw : Writes n Unit) (who : Fin n → Call) : Writes n Call :=
  ⟨raw.counter,raw.change,who,raw.byte,raw.initial,raw.store,raw.success,raw.arm⟩

private theorem relabel {call : Call} (who : Fin n → Call)
    (walk : FrameWalk raw () thread edges pc next xs) (owned : ∀ i ∈ xs, who i = call) :
    FrameWalk (raw.withActor who) call thread edges pc next xs := by
  induction walk with
  | start => exact .start
  | quiet _ edge silent ih => exact (ih owned).quiet edge silent
  | store _ i edge _ t after ih =>
    exact (ih (fun j mem => owned j (List.mem_cons_of_mem _ mem))).store i edge
      (owned i List.mem_cons_self) t after

/-- Look up each write only in the record of its issuing thread. The
    completeness hypothesis below rules out the default for an unseen write. -/
def attributed (threads : Nat → StackState n) (i : Fin n) : FrameId :=
  let t := raw.counter.thread i.succ
  (t,((threads t).owner i).getD 0)

theorem stack_ownership (threads : Nat → StackState n)
    (runs : ∀ t, StackRun raw graph t (threads t))
    (extent : ∀ i : Fin n, raw.counter.position i.succ < (threads (raw.counter.thread i.succ)).time)
    (states : FrameId → List DispatchState)
    (checked : ∀ id, dispatchCertificate (graph id) (states id) = true) :
    let w := raw.withActor (attributed raw threads)
    ∃ epoch live history, BusyMachine epoch (w.byte (Fin.last n)) live history ∧
      ∀ id, id ∈ live ↔ invocation id (w.log n (Nat.le_refl _)) = [.win] := by
  apply Writes.frame_ownership _ graph states checked
  rintro ⟨t,id⟩
  have inv := (runs t).invariant raw graph
  have walk := inv.walk id
  refine ⟨t,_,_,_,relabel raw _ walk ?_,?_⟩
  · intro i mem
    have same := ((walk.positions raw).2 i mem).2.1
    simp [attributed,same,(inv.seen id i).2 mem]
  · intro i owner
    change attributed raw threads i = (t,id) at owner
    have same := congrArg Prod.fst owner
    change raw.counter.thread i.succ = t at same
    have observed := (runs t).covered raw graph i same (by simpa only [same] using extent i)
    have name := congrArg Prod.snd owner
    simp only [attributed,same] at name
    apply (inv.seen id i).1
    cases h : (threads t).owner i <;> simp_all

end ParallelCached.ArmBusy
