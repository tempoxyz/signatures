import Parallel.PoolWorkerLease
import Parallel.PoolGuard
namespace ParallelPool.Lease.Caller

inductive Action where
  | other | publish | call | callUnwind | drop | normal | unwind
  deriving DecidableEq, Repr

inductive Phase where
  | owns | called | callUnwound | dropped (outcome : Option Bool)
  | returned | unwound (outcome : Option Bool) | bad
  deriving DecidableEq, Repr

def next : Phase → Action → Phase
  | p,.other => p
  | .owns,.publish => .owns
  | .owns,.call => .called
  | .owns,.callUnwind => .callUnwound
  | .owns,.drop => .dropped none
  | .called,.drop => .dropped (some true)
  | .callUnwound,.drop => .dropped (some false)
  | .dropped (some true),.normal => .returned
  | .dropped b,.unwind => .unwound b
  | _,_ => .bad

def keep : Action → Bool
  | .other | .publish => false
  | _ => true

def calls : Option Bool → List Action
  | some true => [.call]
  | some false => [.callUnwind]
  | none => []

def events : Phase → List Action
  | .owns | .bad => []
  | .called => [.call]
  | .callUnwound => [.callUnwind]
  | .dropped b => .drop :: calls b
  | .returned => [.normal,.drop,.call]
  | .unwound b => .unwind :: .drop :: calls b

abbrev Edge := Nat × Action × Nat
abbrev Certificate := List (Nat × Phase)

def check (start : Nat) (g : List Edge) (states : Certificate) : Bool :=
  states.contains (start,.owns) && states.all (fun st =>
    st.2 != .bad && g.all (fun e => e.1 != st.1 || states.contains (e.2.2,next st.2 e.2.1)))

inductive Walk (start : Nat) (g : List Edge) : Nat → Phase → List Action → Prop where
  | begin : Walk start g start .owns []
  | step {pc p hist a dest} : Walk start g pc p hist → (pc,a,dest)∈g →
      Walk start g dest (next p a) (a::hist)

private theorem history_step (p : Phase) (a : Action) (safe : next p a ≠ .bad)
    (hist : List Action) (earlier : hist.filter keep = events p) :
    (a::hist).filter keep = events (next p a) := by
  rw [List.filter_cons]
  cases p <;> cases a <;> simp_all [next,keep,events,calls]
  all_goals rename_i invoked
  all_goals cases invoked with
    | none => simp_all [next,events,calls]
    | some ok => cases ok <;> simp_all [next,events,calls]

theorem all_paths {start g states} (valid : check start g states=true) {pc p hist}
    (path : Walk start g pc p hist) :
    (pc,p)∈states ∧ p≠.bad ∧ hist.filter keep=events p := by
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at valid
  induction path with
  | begin => exact ⟨valid.1,by decide,rfl⟩
  | @step q prior trace a dest _ edge ih =>
    have member : (dest,next prior a)∈states := by simpa using (valid.2 _ ih.1).2 _ edge
    have good : next prior a≠.bad := by simpa using (valid.2 _ member).1
    refine ⟨member,good,?_⟩
    exact history_step prior a good trace ih.2.2

theorem normal_order {start g states} (valid : check start g states=true) {pc p hist d}
    (path : Walk start g pc p hist) (exit : (pc,.normal,d)∈g) :
    hist.filter keep=[.drop,.call] := by
  have safe := (all_paths valid (.step path exit)).2.1
  have order := (all_paths valid path).2.2
  cases p <;> simp_all [next,events,calls]
  rename_i invoked
  cases invoked with
  | none => simp_all [next,calls]
  | some ok => cases ok <;> simp_all [next,calls]

theorem unwind_order {start g states} (valid : check start g states=true) {pc p hist d}
    (path : Walk start g pc p hist) (exit : (pc,.unwind,d)∈g) :
    ∃ invoked, hist.filter keep=.drop :: calls invoked := by
  have safe := (all_paths valid (.step path exit)).2.1
  have order := (all_paths valid path).2.2
  cases p <;> simp_all [next,events]
  rename_i invoked
  exact ⟨invoked,rfl⟩

/-- A caller observation clock can pause at any MIR block. Its call edge
is the successful return of the dispatcher's own callback. -/
structure Clock (start : Nat) (graph : List Edge) (trace : Nat → Nat × Phase)
    (returned : Nat → Prop) : Prop where
  starts : trace 0 = (start,.owns)
  steps : ∀ t, trace (t+1) = trace t ∨ ∃ a dest,
    ((trace t).1,a,dest) ∈ graph ∧ trace (t+1) = (dest,next (trace t).2 a) ∧
    (a = .call → returned t)

/-- At normal exit the caller's callback has returned, independently of
progress and the worker count. Unwind exits have no such requirement. -/
theorem Clock.normal_returned (clock : Clock start graph trace returned)
    (persists : ∀ t, returned t → returned (t+1)) (t : Nat)
    (normal : (trace t).2 = .returned) : returned t := by
  let passed : Phase → Prop
    | .called | .dropped (some true) | .returned => True
    | _ => False
  have prior {p a} (h : passed (next p a)) : a = .call ∨ passed p := by
    cases p <;> cases a <;> simp_all [next,passed]
    all_goals rename_i outcome
    all_goals cases outcome with
      | none => simp_all
      | some b => cases b <;> simp_all
  suffices h : ∀ u, passed (trace u).2 → returned u by exact h t (normal ▸ trivial)
  intro u
  induction u with
  | zero => simp [clock.starts,passed]
  | succ u ih =>
    intro done
    apply persists
    rcases clock.steps u with same | ⟨a,dest,_,edge,call⟩
    · exact ih (same ▸ done)
    · rw [edge] at done
      exact (prior done).elim call ih

end ParallelPool.Lease.Caller
