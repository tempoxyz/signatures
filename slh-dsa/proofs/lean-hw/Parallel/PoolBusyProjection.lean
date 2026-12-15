import Parallel.PoolBusyMachine

namespace ParallelPool.Borrow

inductive FlagAction where
  | win | lose | release
  deriving DecidableEq

/-- A native observation of the pool flag. Stores of false do not require a
    token in this semantics. Successful CAS operations read false and write
    true. Failed CAS observations see true and leave the byte unchanged. -/
inductive FlagTrace {Call : Type} : Bool → List (Call × FlagAction) → Prop where
  | init : FlagTrace false []
  | win (before : FlagTrace false events) (id : Call) : FlagTrace true ((id,.win)::events)
  | lose (before : FlagTrace true events) (id : Call) : FlagTrace true ((id,.lose)::events)
  | release (before : FlagTrace byte events) (id : Call) : FlagTrace false ((id,.release)::events)

variable {Call : Type} [DecidableEq Call]

def invocation (id : Call) : List (Call × FlagAction) → List FlagAction
  | [] => []
  | (actor,op)::rest => if actor=id then op::invocation id rest else invocation id rest

/-- Newest first. A direct dispatch has no guard to release. A claimed dispatch
    can reach its destructor through either normal return or exception cleanup. -/
def LocalGuard (ops : List FlagAction) : Prop :=
  ops=[] ∨ ops=[.lose] ∨ ops=[.win] ∨ ops=[.release,.win]

private theorem local_tail {op : FlagAction} {ops} (h : LocalGuard (op::ops)) : LocalGuard ops := by
  rcases h with h|h|h|h <;> cases h <;> simp [LocalGuard]

private theorem local_release (h : LocalGuard (.release::ops)) : ops=[.win] := by
  rcases h with h|h|h|h <;> cases h; rfl

private theorem local_cas {op : FlagAction} (cas : op≠.release) (h : LocalGuard (op::ops)) : ops=[] := by
  rcases h with h|h|h|h <;> cases h <;> simp_all

private theorem previous_local {id : Call} {op : FlagAction} {events : List (Call × FlagAction)} (valid : ∀ k, LocalGuard (invocation k ((id,op)::events))) :
    ∀ k, LocalGuard (invocation k events) := by
  intro k
  by_cases same : id=k
  · exact local_tail (by simpa [invocation,same] using valid k)
  · simpa [invocation,same] using valid k

/-- Combine the flag modification order with the local control flow for each
    invocation. Every release consumes its own live claim. No global matching
    of release instructions to outstanding guard tokens is a premise. -/
theorem FlagTrace.project {events : List (Call × FlagAction)} (trace : FlagTrace byte events)
    (valid : ∀ id, LocalGuard (invocation id events)) :
    ∃ epoch live history, BusyMachine epoch byte live history ∧
      ∀ id, id ∈ live ↔ invocation id events = [.win] := by
  induction trace with
  | init => exact ⟨0,[],[.init],.initial,by simp [invocation]⟩
  | win before id ih =>
    obtain ⟨e,live,h,run,owners⟩ := ih (previous_local valid)
    have empty := local_cas (by decide : FlagAction.win ≠ .release) (by simpa [invocation] using valid id)
    refine ⟨_,_,_,run.claim id,?_⟩
    intro k
    by_cases same : id=k
    · subst k; simp [invocation,empty]
    · simpa [invocation,same,Ne.symm same] using owners k
  | lose before id ih =>
    obtain ⟨e,live,h,run,owners⟩ := ih (previous_local valid)
    have empty := local_cas (by decide : FlagAction.lose ≠ .release) (by simpa [invocation] using valid id)
    refine ⟨_,_,_,run.failed id,?_⟩
    intro k
    by_cases same : id=k
    · subst k; simp [invocation,owners,empty]
    · simpa [invocation,same] using owners k
  | release before id ih =>
    obtain ⟨e,live,h,run,owners⟩ := ih (previous_local valid)
    have claimed := local_release (by simpa [invocation] using valid id)
    have only := (run.held ((owners id).2 claimed)).2
    subst live
    refine ⟨_,_,_,BusyMachine.release (left:=[]) (right:=[]) run,?_⟩
    intro k
    by_cases same : id=k
    · subst k; simp [invocation]
    · have absent : invocation k _ ≠ [.win] := fun eq =>
        same (List.mem_singleton.mp ((owners k).2 eq)).symm
      simp [invocation,same,absent]

abbrev DispatchEdge := Nat × Option FlagAction × Nat
abbrev DispatchState := Nat × List FlagAction

inductive DispatchWalk (graph : List DispatchEdge) : Nat → List FlagAction → Prop where
  | start : DispatchWalk graph 0 []
  | step (before : DispatchWalk graph pc ops) (edge : (pc,tag,dest) ∈ graph) :
      DispatchWalk graph dest (tag.toList ++ ops)

def dispatchCertificate (graph : List DispatchEdge) (states : List DispatchState) : Bool :=
  states.contains (0,[]) && states.all (fun s =>
    [[],[.win],[.lose],[.release,.win]].contains s.2 &&
    graph.all (fun edge => edge.1 != s.1 ||
      states.contains (edge.2.2,edge.2.1.toList ++ s.2)))

theorem DispatchWalk.in_certificate (checked : dispatchCertificate graph states = true)
    (walk : DispatchWalk graph pc ops) : (pc,ops) ∈ states := by
  simp only [dispatchCertificate,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true] at checked
  induction walk with
  | start => exact checked.1
  | step _ edge ih => simpa using (checked.2 _ ih).2 _ edge

theorem DispatchWalk.localGuard (checked : dispatchCertificate graph states = true)
    (walk : DispatchWalk graph pc ops) : LocalGuard ops := by
  have mem := walk.in_certificate checked
  simp only [dispatchCertificate,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true] at checked
  have valid := (checked.2 _ mem).1
  simpa [LocalGuard,or_assoc,or_comm,or_left_comm] using valid

inductive FlagEffect : Bool → Option FlagAction → Bool → Prop where
  | silent (byte) : FlagEffect byte none byte
  | win : FlagEffect false (some .win) true
  | lose : FlagEffect true (some .lose) true
  | release (byte) : FlagEffect byte (some .release) false

/-- Different calls can use different native graphs. Control steps interleave
    freely; the shared byte constrains the CAS result but never guards a release. -/
inductive DispatchRun (graph : Call → List DispatchEdge) :
    (Call → Nat) → Bool → List (Call × FlagAction) → Prop where
  | start : DispatchRun graph (fun _ => 0) false []
  | step {control : Call → Nat} (before : DispatchRun graph control byte events) (who : Call)
      (edge : (control who,tag,dest) ∈ graph who) (effect : FlagEffect byte tag nextByte) :
      DispatchRun graph (fun k => if k=who then dest else control k) nextByte
        (tag.toList.map (fun op => (who,op)) ++ events)

variable {graph : Call → List DispatchEdge} {control : Call → Nat} {states : Call → List DispatchState}

theorem DispatchRun.histories (run : DispatchRun graph control byte events) :
    FlagTrace byte events ∧ ∀ id, DispatchWalk (graph id) (control id) (invocation id events) := by
  induction run with
  | start => exact ⟨.init,fun _ => .start⟩
  | step before who edge effect ih =>
    constructor
    · cases effect with
      | silent => exact ih.1
      | win => exact ih.1.win who
      | lose => exact ih.1.lose who
      | release => exact ih.1.release who
    · intro id
      by_cases eq : who=id
      · subst id
        have walk := (ih.2 who).step edge
        cases effect <;> simpa [invocation] using walk
      · cases effect <;> simpa [invocation,eq,Ne.symm eq] using ih.2 id

theorem DispatchRun.ownership (checked : ∀ id, dispatchCertificate (graph id) (states id) = true)
    (run : DispatchRun graph control byte events) :
    ∃ epoch live history, BusyMachine epoch byte live history ∧
      ∀ id, id ∈ live ↔ invocation id events = [.win] :=
  run.histories.1.project (fun id => (run.histories.2 id).localGuard (checked id))

end ParallelPool.Borrow
