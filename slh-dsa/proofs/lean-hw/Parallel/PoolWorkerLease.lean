import Parallel.PoolLease
namespace ParallelPool.Lease.Worker

inductive Action where
  | other | copy | catchReturn | ok | panic | markFailed
  | payloadReturn | payloadOk | payloadPanic | forgetSecond
  | skipScrub | needScrub | scrub | idle | decrement | finish
  deriving DecidableEq, Repr

/-- A missing cleanup result means the callback returned normally. A present
result records whether dropping the callback's panic payload also panicked. -/
inductive Phase where
  | waiting | copied | caught | normal | panicked | flagged | payloadCaught | secondPending
  | cleaned (second : Bool)
  | mustScrub (cleanup : Option Bool)
  | ready (cleanup : Option Bool) (scrubbed : Bool)
  | idle (cleanup : Option Bool) (scrubbed : Bool)
  | retired (cleanup : Option Bool) (scrubbed : Bool)
  | finished (cleanup : Option Bool) (scrubbed : Bool) | bad
  deriving DecidableEq, Repr

def next : Phase → Action → Phase
  | p,.other => p
  | .waiting,.copy => .copied
  | .copied,.catchReturn => .caught
  | .caught,.ok => .normal
  | .caught,.panic => .panicked
  | .panicked,.markFailed => .flagged
  | .flagged,.payloadReturn => .payloadCaught
  | .payloadCaught,.payloadOk => .cleaned false
  | .payloadCaught,.payloadPanic => .secondPending
  | .secondPending,.forgetSecond => .cleaned true
  | .normal,.skipScrub => .ready none false
  | .normal,.needScrub => .mustScrub none
  | .cleaned b,.skipScrub => .ready (some b) false
  | .cleaned b,.needScrub => .mustScrub (some b)
  | .mustScrub outcome,.scrub => .ready outcome true
  | .ready outcome scrubbed,.idle => .idle outcome scrubbed
  | .idle outcome scrubbed,.decrement => .retired outcome scrubbed
  | .retired outcome scrubbed,.finish => .finished outcome scrubbed
  | _,_ => .bad

def callbackEvents : Option Bool → List Action
  | none => [.ok,.catchReturn,.copy]
  | some false => [.payloadOk,.payloadReturn,.markFailed,.panic,.catchReturn,.copy]
  | some true => [.forgetSecond,.payloadPanic,.payloadReturn,.markFailed,.panic,.catchReturn,.copy]

def resultEvents (cleanup : Option Bool) (scrubbed : Bool) : List Action :=
  if scrubbed then .scrub :: .needScrub :: callbackEvents cleanup
  else .skipScrub :: callbackEvents cleanup

def events : Phase → List Action
  | .waiting | .bad => []
  | .copied => [.copy]
  | .caught => [.catchReturn,.copy]
  | .normal => callbackEvents none
  | .panicked => [.panic,.catchReturn,.copy]
  | .flagged => [.markFailed,.panic,.catchReturn,.copy]
  | .payloadCaught => [.payloadReturn,.markFailed,.panic,.catchReturn,.copy]
  | .secondPending => [.payloadPanic,.payloadReturn,.markFailed,.panic,.catchReturn,.copy]
  | .cleaned b => callbackEvents (some b)
  | .mustScrub outcome => .needScrub :: callbackEvents outcome
  | .ready outcome b => resultEvents outcome b
  | .idle outcome b => .idle :: resultEvents outcome b
  | .retired outcome b => .decrement :: .idle :: resultEvents outcome b
  | .finished outcome b => .finish :: .decrement :: .idle :: resultEvents outcome b

abbrev Edge := Nat × Action × Nat
abbrev Certificate := List (Nat × Phase)

def check (graph : List Edge) (states : Certificate) : Bool :=
  states.contains (0,.waiting) && states.all (fun st =>
    st.2 != .bad && graph.all (fun e => e.1 != st.1 || states.contains (e.2.2,next st.2 e.2.1)))

inductive Walk (graph : List Edge) : Nat → Phase → List Action → Prop where
  | start : Walk graph 0 .waiting []
  | step {pc p hist a dest} : Walk graph pc p hist → (pc,a,dest)∈graph →
      Walk graph dest (next p a) (a::hist)

private theorem events_after (p : Phase) (a : Action) (good : next p a ≠ .bad) :
    (if a != .other then a :: events p else events p) = events (next p a) := by
  cases p <;> cases a <;> first | rfl | exact (good rfl).elim

theorem all_paths {graph states} (valid : check graph states=true) {pc p hist}
    (path : Walk graph pc p hist) :
    (pc,p)∈states ∧ p≠.bad ∧ hist.filter (· != .other)=events p := by
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at valid
  induction path with
  | start => exact ⟨valid.1,by decide,rfl⟩
  | @step q prior trace a dest _ edge ih =>
    have member : (dest,next prior a)∈states := by simpa using (valid.2 _ ih.1).2 _ edge
    have good : next prior a≠.bad := by simpa using (valid.2 _ member).1
    refine ⟨member,good,?_⟩
    rw [List.filter_cons, ih.2.2]
    exact events_after prior a good

/-- Check the callback and cleanup history at the decrement itself. The
caller can join after this release, even while the helper is still notifying. -/
theorem retire_order {graph states} (valid : check graph states=true) {pc p hist dest}
    (path : Walk graph pc p hist) (retireEdge : (pc,.decrement,dest)∈graph) :
    ∃ cleanup scrubbed, hist.filter (· != .other)=.idle :: resultEvents cleanup scrubbed := by
  have allowed := (all_paths valid (.step path retireEdge)).2.1
  have order := (all_paths valid path).2.2
  cases p <;> first | exact (allowed rfl).elim | exact ⟨_,_,order⟩

/-- Returning workers complete their caught callback and any panic-payload
cleanup. The selected scrub call returns before the Release idle store,
which precedes the SeqCst decrement. -/
theorem finish_order {graph states} (valid : check graph states=true) {pc p hist dest}
    (path : Walk graph pc p hist) (exitEdge : (pc,.finish,dest)∈graph) :
    ∃ cleanup scrubbed, hist.filter (· != .other)=.decrement :: .idle :: resultEvents cleanup scrubbed := by
  have allowed := (all_paths valid (.step path exitEdge)).2.1
  have order := (all_paths valid path).2.2
  cases p <;> first | exact (allowed rfl).elim | exact ⟨_,_,order⟩

end ParallelPool.Lease.Worker
