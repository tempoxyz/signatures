import Parallel.Pool

namespace ParallelPool.Publication

open Worker Sender

abbrev State := Worker × Sender

/-- A worker can see spurious wakes, and the scheduler may leave the same
state visible for arbitrarily many observation instants. -/
def Schedule (trace : Nat → State) : Prop :=
  trace 0=(spinning,beforeSwap) ∧
    ∀ i, trace (i+1)=trace i ∨ Step (trace i) (trace (i+1))

def Recurs (P : Nat → Prop) : Prop := ∀ start, ∃ i, start≤i ∧ P i

/-- The publication, mutex admission, pending-state observation, and notify
actions for this dispatch. Fairness imposes no obligation to produce a
spurious wake, to park an idle worker, or to read a stale value. -/
inductive Progress : State → State → Prop
  | publishSpin : Progress (spinning,beforeSwap) (spinning,done)
  | publishPark {w} : w≠spinning → w≠reading → Progress (w,beforeSwap) (w,needsLock)
  | observe : Progress (spinning,done) (reading,done)
  | lock {s} : s≠notifying → Progress (waitingForLock,s) (checking,s)
  | recheck {s} : s≠beforeSwap → Progress (checking,s) (reading,s)
  | notifyLock {w} : w≠checking → Progress (w,needsLock) (w,notifying)
  | wake : Progress (sleeping,notifying) (waitingForLock,done)
  | finish {w} : w≠sleeping → Progress (w,notifying) (w,done)

theorem Progress.step {s t} (p : Progress s t) : Step s t := by
  cases p with
  | publishSpin => exact .publishSpin
  | publishPark h n => exact .publishPark h n
  | observe => exact .observe
  | lock h => exact .workerLock h
  | recheck h => exact .recheck h
  | notifyLock h => exact .senderLock h
  | wake => exact .wake
  | finish h => exact .finish h

/-- Strong fairness for progress edges. This permits arbitrary finite delays
and arbitrarily many spurious wakes during a dispatch. -/
def Fair (trace : Nat → State) : Prop := ∀ s t, Progress s t →
  Recurs (fun i => trace i=s) → Recurs (fun i => trace i=s ∧ trace (i+1)=t)

private theorem recurring_state {A : Type} (xs : List A) (trace : Nat → A) :
    (∀ i, trace i∈xs) → ∃ s∈xs, Recurs (fun i => trace i=s) := by
  induction xs generalizing trace with
  | nil => intro cover; exact False.elim (by simpa using cover 0)
  | cons a xs ih =>
    intro cover
    by_cases often : Recurs (fun i => trace i=a)
    · exact ⟨a,by simp,often⟩
    · simp only [Recurs,Classical.not_forall,not_exists,not_and] at often
      obtain ⟨n,absent⟩ := often
      have tail (i : Nat) : trace (n+i)∈xs := (List.mem_cons.mp (cover _)).resolve_left (absent _ (by omega))
      obtain ⟨s,member,again⟩ := ih _ tail
      refine ⟨s,List.mem_cons_of_mem a member,?_⟩
      intro j
      obtain ⟨k,b,h⟩ := again j
      exact ⟨n+k,by omega,h⟩

private theorem follows {trace : Nat → State} (fair : Fair trace) {s t}
    (r : Recurs (fun i => trace i=s)) (e : Progress s t) : Recurs (fun i => trace i=t) := by
  intro n
  obtain ⟨k,above,_,got⟩ := fair s t e r n
  exact ⟨k+1,by omega,got⟩

private theorem reachable {trace : Nat → State} (run : Schedule trace) (n : Nat) : Reach (trace n) := by
  induction n with
  | zero => rw [run.1];exact .init
  | succ n ih =>
    rcases run.2 n with same|step
    · rw [same];exact ih
    · exact .step ih step

/-- Every fair run of the publication protocol reaches the helper's read
section, including runs with initially parked helpers and spurious wakes. -/
theorem fair_reader {trace : Nat → State} (run : Schedule trace) (fair : Fair trace) :
    Recurs (fun i => (trace i).1=reading) := by
  let states := [spinning,waitingForLock,checking,sleeping,reading].flatMap
    (fun w => [beforeSwap,needsLock,notifying,done].map (fun s => (w,s)))
  have cover (i) : trace i∈states := by cases e : trace i with | mk w s => cases w <;> cases s <;> decide
  obtain ⟨⟨w,s⟩,_,again⟩ := recurring_state states trace cover
  have seen {s : Sender} (h : Recurs (fun i => trace i=(reading,s))) : Recurs (fun i => (trace i).1=reading) := by
    intro n;obtain ⟨k,b,e⟩ := h n;exact ⟨k,b,congrArg Prod.fst e⟩
  have doneLock (h : Recurs (fun i => trace i=(waitingForLock,done))) :=
    seen (follows fair (follows fair h (.lock (by decide))) (.recheck (by decide)))
  have woke (h : Recurs (fun i => trace i=(sleeping,notifying))) := doneLock (follows fair h .wake)
  cases w with
  | reading => exact seen again
  | spinning =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair again .publishSpin) .observe)
    | needsLock => exact seen (follows fair (follows fair (follows fair again (.notifyLock (by decide))) (.finish (by decide))) .observe)
    | notifying => exact seen (follows fair (follows fair again (.finish (by decide))) .observe)
    | done => exact seen (follows fair again .observe)
  | checking =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.recheck (by decide)))
    | needsLock | notifying | done => exact seen (follows fair again (.recheck (by decide)))
  | waitingForLock =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.lock (by decide))) (.recheck (by decide)))
    | needsLock => exact seen (follows fair (follows fair again (.lock (by decide))) (.recheck (by decide)))
    | notifying => exact doneLock (follows fair again (.finish (by decide)))
    | done => exact doneLock again
  | sleeping =>
    cases s with
    | beforeSwap => exact woke (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.notifyLock (by decide)))
    | needsLock => exact woke (follows fair again (.notifyLock (by decide)))
    | notifying => exact woke again
    | done =>
      obtain ⟨k,_,eq⟩ := again 0
      have reached := reachable run k
      rw [eq] at reached
      exact False.elim ((published reached).1 rfl rfl)

private theorem stays_reading {s t : State} (step : Step s t) (read : s.1=reading) : t.1=reading := by
  cases step <;> simp_all

private theorem after_read {trace : Nat → State} (run : Schedule trace) {n : Nat}
    (read : (trace n).1=reading) (m : Nat) (le : n≤m) : (trace m).1=reading := by
  induction le with
  | refl => exact read
  | @step m _ previous =>
    rcases run.2 m with same|step
    · rw [same];exact previous
    · exact stays_reading step previous

theorem finite_common_instant {P : Nat → Nat → Prop} (n : Nat)
    (each : ∀ w<n, ∃ k, ∀ j≥k, P w j) : ∃ k, ∀ j≥k, ∀ w<n, P w j := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨earlier,h⟩ := ih (fun w hw => each w (by omega))
    obtain ⟨last,found⟩ := each n (by omega)
    refine ⟨max earlier last,?_⟩
    intro j hj w hw
    by_cases prev : w<n
    · exact h j (by omega) w prev
    · exact (show w=n by omega) ▸ found j (by omega)

/-- A finite pool has a common instant after which every helper has passed
its publication check, even if different helpers have arbitrarily different
delays. Each trace is the projection for the same one-shot invocation. -/
theorem all_fair_readers (n : Nat) (trace : Nat → Nat → State)
    (runs : ∀ w<n, Schedule (trace w)) (fair : ∀ w<n, Fair (trace w)) :
    ∃ k, ∀ j≥k, ∀ w<n, (trace w j).1=reading := by
  apply finite_common_instant
  intro w live
  obtain ⟨k,_,read⟩ := fair_reader (runs w live) (fair w live) 0
  exact ⟨k,after_read (runs w live) read⟩

private theorem sender_done {a b : State} (step : Step a b) (doneAt : a.2 = done) : b.2 = done := by
  cases step <;> simp_all

private theorem stays_done {trace : Nat → State} (run : Schedule trace) {t : Nat}
    (sent : (trace t).2 = done) {u : Nat} (later : t ≤ u) : (trace u).2 = done := by
  induction later with
  | refl => exact sent
  | @step u _ ih =>
    rcases run.2 u with same | step
    · exact same ▸ ih
    · exact sender_done step ih

private def readerStages : Worker → Nat
  | waitingForLock => 2
  | spinning | checking => 1
  | sleeping | reading => 0

private theorem reader_decreases {a b : State} (step : Step a b) (sent : a.2 = done)
    (awake : a.1 ≠ sleeping) : readerStages b.1 < readerStages a.1 := by
  cases step <;> simp_all [readerStages]

/-- Once the swap and any required notification finish, weak progress of
this helper suffices. It has at most two more non-stuttering transitions. -/
theorem reader_after_publication {trace : Nat → State} (run : Schedule trace)
    (t : Nat) (sent : (trace t).2 = done)
    (progress : ∀ u ≥ t, (trace u).1 ≠ reading →
      ∃ v ≥ u, trace (v+1) ≠ trace v) :
    ∃ k ≥ t, ∀ u ≥ k, (trace u).1 = reading := by
  suffices reach : ∀ u ≥ t, ∃ k ≥ u, (trace k).1 = reading by
    obtain ⟨k,after,read⟩ := reach t (Nat.le_refl _)
    exact ⟨k,after,fun _ later => after_read run read _ later⟩
  let rank := fun i => readerStages (trace i).1
  have smaller {i} (later : t ≤ i) (step : Step (trace i) (trace (i+1))) : rank (i+1) < rank i := by
    have doneAt := stays_done run sent later
    have reached := reachable run i
    have awake := (published (w := (trace i).1) (s := (trace i).2) reached).1 doneAt
    exact reader_decreases step doneAt awake
  have down (u : Nat) (after : t ≤ u) (v : Nat) (later : u ≤ v) : rank v ≤ rank u := by
    induction later with
    | refl => exact Nat.le_refl _
    | @step v h ih =>
      rcases run.2 v with same | step
      · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : State => readerStages s.1) same)) ih
      · exact Nat.le_trans (Nat.le_of_lt (smaller (Nat.le_trans after h) step)) ih
  intro u
  induction bound : rank u using Nat.strongRecOn generalizing u with
  | ind n ih =>
    intro later
    by_cases read : (trace u).1 = reading
    · exact ⟨u,Nat.le_refl _,read⟩
    obtain ⟨v,after,changed⟩ := progress u later read
    have step := (run.2 v).resolve_left changed
    have dec := Nat.lt_of_lt_of_le (smaller (Nat.le_trans later after) step) (down u later v after)
    obtain ⟨k,atK,reads⟩ := ih _ (bound ▸ dec) (v+1) rfl (by omega)
    exact ⟨k,by omega,reads⟩

/-- The dispatcher can publish to a spinning helper and the helper can then
remain unscheduled. Publication alone gives no unconditional reader progress. -/
theorem published_without_reader : ∃ trace : Nat → State, Schedule trace ∧
    (∀ i, trace (i+1) = (spinning,done)) ∧
    (∀ i, (trace i).1 ≠ reading) ∧ ¬ Fair trace := by
  let trace : Nat → State
    | 0 => (spinning,beforeSwap)
    | _+1 => (spinning,done)
  have run : Schedule trace := by
    refine ⟨rfl,?_⟩
    intro i
    cases i with
    | zero => exact Or.inr Step.publishSpin
    | succ => exact Or.inl rfl
  have never (i : Nat) : (trace i).1 ≠ reading := by cases i <;> simp [trace]
  refine ⟨trace,run,fun _ => rfl,never,?_⟩
  intro fair
  obtain ⟨i,_,reads⟩ := fair_reader run fair 0
  exact never i reads

/-- Concrete fair execution through sleep, notification and locked recheck. -/
theorem fair_parked_run : ∃ trace, Schedule trace ∧ Fair trace ∧
    trace 3=(sleeping,beforeSwap) ∧ trace 8=(reading,done) := by
  let trace : Nat → State
    | 0 => (spinning,beforeSwap)
    | 1 => (waitingForLock,beforeSwap)
    | 2 => (checking,beforeSwap)
    | 3 => (sleeping,beforeSwap)
    | 4 => (sleeping,needsLock)
    | 5 => (sleeping,notifying)
    | 6 => (waitingForLock,done)
    | 7 => (checking,done)
    | _+8 => (reading,done)
  refine ⟨trace,⟨rfl,?_⟩,?_,rfl,rfl⟩
  · intro i
    match i with
    | 0 => exact .inr .park
    | 1 => exact .inr (.workerLock (by decide))
    | 2 => exact .inr .wait
    | 3 => exact .inr (.publishPark (by decide) (by decide))
    | 4 => exact .inr (.senderLock (by decide))
    | 5 => exact .inr .wake
    | 6 => exact .inr (.workerLock (by decide))
    | 7 => exact .inr (.recheck (by decide))
    | _+8 => exact .inl rfl
  · intro s t action again
    obtain ⟨k,h,e⟩ := again 8
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : (reading,done)=s := by simpa only [Nat.add_comm 8 n,trace] using e
    rw [←eq] at action
    cases action

end ParallelPool.Publication
