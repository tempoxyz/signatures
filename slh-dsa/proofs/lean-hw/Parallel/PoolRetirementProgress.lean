import Parallel.PoolRetirement
import Parallel.PoolProgress

namespace ParallelPool.Lease.Worker
open Borrow

/-- The normal callback's remaining protocol stages, through idle release
and the retirement decrement. The notifier may still run afterward. -/
private def remaining : Phase → Nat
  | .waiting => 7
  | .copied => 6
  | .caught => 5
  | .normal => 4
  | .mustScrub none => 3
  | .ready none _ => 2
  | .idle none _ => 1
  | _ => 0

private def normalPhase : Phase → Prop
  | .waiting | .copied | .caught | .normal => True
  | .mustScrub outcome | .ready outcome _ | .idle outcome _
  | .retired outcome _ | .finished outcome _ => outcome = none
  | _ => False

private theorem normal_next (h : normalPhase p) (legal : next p a ≠ .bad) (noPanic : a ≠ .panic) :
    normalPhase (next p a) := by
  cases p <;> cases a <;> simp_all [normalPhase,next]

private theorem remaining_le (h : normalPhase p) (legal : next p a ≠ .bad) :
    remaining (next p a) ≤ remaining p := by
  cases p <;> cases a <;> simp_all [normalPhase,next,remaining]

private theorem remaining_lt (h : normalPhase p) (legal : next p a ≠ .bad)
    (work : 0 < remaining p) (moved : a ≠ .other) :
    remaining (next p a) < remaining p := by
  cases p <;> cases a <;> simp_all [normalPhase,next,remaining]

private theorem phase_done (h : normalPhase p) (done : remaining p = 0) :
    ∃ scrubbed, p = .retired none scrubbed ∨ p = .finished none scrubbed := by
  cases p <;> simp_all [normalPhase,remaining]

private theorem after_done (h : normalPhase p) (done : remaining p = 0) (legal : next p a ≠ .bad) :
    a ≠ .markFailed ∧ a ≠ .decrement := by
  obtain ⟨scrubbed,rfl | rfl⟩ := phase_done h done <;> cases a <;> simp_all [next]

/-- A clock shared with helper admission and callback execution. A worker
copies its closure after admission and passes the wrapper's return after its
callback has completed. A panic branch records a callback that has not returned normally.
After admission and callback completion, a pending worker eventually
performs a productive control edge. Spin or unselected steps can stutter. -/
structure RetirementSchedule (graph : List Edge) (trace : Nat → Snapshot workers)
    (admitted returned : Fin workers → Nat → Prop) : Prop where
  starts : trace 0 = Snapshot.start workers
  steps : ∀ t, trace (t+1) = trace t ∨
    ∃ w a, SnapshotStep graph (trace t) w a (trace (t+1)) ∧
      (a = .copy → admitted w t) ∧ (a = .catchReturn → returned w t) ∧ (a = .panic → ¬returned w t)
  progress : ∀ t w, admitted w t → returned w t → 0 < remaining ((trace t).control w).2 →
    ∃ u ≥ t, ∃ a ≠ .other, SnapshotStep graph (trace u) w a (trace (u+1))

variable {workers : Nat} {trace : Nat → Snapshot workers}
  {admitted returned : Fin workers → Nat → Prop}

/-- Worker control and counter observations, with no progress or callback-outcome premise. -/
structure WorkerClock (graph : List Edge) (trace : Nat → Snapshot workers) : Prop where
  starts : trace 0 = Snapshot.start workers
  steps : ∀ t, trace (t+1) = trace t ∨
    ∃ w a, SnapshotStep graph (trace t) w a (trace (t+1))

theorem RetirementSchedule.clock (schedule : RetirementSchedule graph trace admitted returned) :
    WorkerClock graph trace := by
  refine ⟨schedule.starts, fun t => (schedule.steps t).imp_right ?_⟩
  rintro ⟨w,a,step,_⟩
  exact ⟨w,a,step⟩

theorem WorkerClock.history (schedule : WorkerClock graph trace) (t : Nat) :
    Interleaving graph workers (trace t).control (trace t).word (trace t).modifications := by
  induction t with
  | zero => rw [schedule.starts]; exact .start
  | succ t ih =>
    rcases schedule.steps t with same | ⟨_,_,step⟩
    · rwa [same]
    · exact step.extend ih

/-- Longest remaining sequence of productive wrapper actions through the
final notification path, allowing the panic payload's destructor to panic a second time. -/
private def stages : Phase → Nat
  | .waiting => 12
  | .copied => 11
  | .caught => 10
  | .panicked => 9
  | .flagged => 8
  | .payloadCaught => 7
  | .secondPending => 6
  | .normal | .cleaned _ => 5
  | .mustScrub _ => 4
  | .ready .. => 3
  | .idle .. => 2
  | .retired .. => 1
  | .finished .. | .bad => 0

private theorem stages_le (valid : next p a ≠ .bad) : stages (next p a) ≤ stages p := by
  cases p <;> cases a <;> simp_all [next,stages]

private theorem stages_lt (valid : next p a ≠ .bad) (move : a ≠ .other) :
    stages (next p a) < stages p := by
  cases p <;> cases a <;> simp_all [next,stages]

private theorem clock_stages_le (clock : WorkerClock graph trace) (checked : check graph cert = true)
    (w : Fin workers) (t u : Nat) (later : t ≤ u) :
    stages ((trace u).control w).2 ≤ stages ((trace t).control w).2 := by
  induction later with
  | refl => exact Nat.le_refl _
  | @step u _ ih =>
    rcases clock.steps u with same | ⟨actor,a,step⟩
    · rwa [same]
    · by_cases who : w = actor
      · subst actor
        rw [step.actor]
        exact Nat.le_trans (stages_le (step.legal checked (clock.history u))) ih
      · rwa [step.other who]

private theorem stable_nat (f : Nat → Nat) (down : ∀ t u, t ≤ u → f u ≤ f t) (t : Nat) :
    ∃ k ≥ t, ∀ u ≥ k, f u = f k := by
  by_cases fixed : ∀ u ≥ t, f u = f t
  · exact ⟨t,Nat.le_refl _,fixed⟩
  · simp only [Classical.not_forall] at fixed
    obtain ⟨u,later,changed⟩ := fixed
    obtain ⟨k,after,stable⟩ := stable_nat f down u
    exact ⟨k,Nat.le_trans later after,stable⟩
termination_by f t
decreasing_by have := down t u later; omega

/-- System-wide progress suffices for a finite dispatch: while anyone is
outstanding, some helper eventually takes a productive edge.
Individual fairness, normal callback returns and a time bound are unnecessary. -/
theorem WorkerClock.eventually_low (clock : WorkerClock graph trace)
    (checked : check graph cert = true)
    (progress : ∀ t, 2 ≤ (trace t).word → ∃ u ≥ t, ∃ w a,
      a ≠ .other ∧ SnapshotStep graph (trace u) w a (trace (u+1))) :
    ∃ k, ∀ t ≥ k, (trace t).word < 2 := by
  let rank := fun (w : Fin workers) t => stages ((trace t).control w).2
  let P := fun (i t : Nat) => ∀ w : Fin workers, w.val = i → rank w (t+1) = rank w t
  have each : ∀ i < workers, ∃ k, ∀ t ≥ k, P i t := by
    intro i live
    let w : Fin workers := ⟨i,live⟩
    obtain ⟨k,_,fixed⟩ := stable_nat (rank w) (clock_stages_le clock checked w) 0
    refine ⟨k,?_⟩
    intro t later v same
    have eq : v = w := Fin.ext same
    subst v
    exact (fixed _ (by omega)).trans (fixed _ later).symm
  obtain ⟨k,fixed⟩ := ParallelPool.Publication.finite_common_instant workers each
  refine ⟨k,?_⟩
  intro t later
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨u,after,w,a,move,step⟩ := progress t (by omega)
  have less := stages_lt (step.legal checked (clock.history u)) move
  rw [←step.actor] at less
  have same := fixed u (by omega) w.val w.isLt w rfl
  exact (Nat.ne_of_lt less) same

private theorem legal_step (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (step : SnapshotStep graph (trace t) w a (trace (t+1))) :
    next ((trace t).control w).2 a ≠ .bad :=
  step.legal checked (schedule.clock.history t)

private def pastCatch : Phase → Prop
  | .waiting | .copied | .bad => False
  | _ => True

private theorem next_past_catch (arrives : pastCatch (next phase action)) :
    action = .catchReturn ∨ pastCatch phase := by
  cases phase <;> cases action <;> simp_all [next,pastCatch]

private theorem panic_expected (legal : next phase .panic ≠ .bad) : phase = .caught := by
  cases phase <;> simp_all [next]

private theorem callback_returned (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (w : Fin workers) (t : Nat) (caught : pastCatch ((trace t).control w).2) : returned w t := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start,pastCatch] at caught
  | succ t ih =>
    rcases schedule.steps t with same | ⟨actor,a,step,_,didReturn,_⟩
    · exact persists w t (ih (same ▸ caught))
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor] at caught
        rcases next_past_catch caught with arrival | before
        · exact persists w t (didReturn arrival)
        · exact persists w t (ih before)
      · rw [step.other assigned] at caught
        exact persists w t (ih caught)

private theorem normal_at (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (t : Nat) (w : Fin workers) :
    normalPhase ((trace t).control w).2 := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start,normalPhase]
  | succ t ih =>
    rcases schedule.steps t with same | ⟨actor,a,step,_,_,noPanic⟩
    · rwa [same]
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor]
        have legal := legal_step checked schedule step
        apply normal_next ih legal
        intro panic
        subst a
        exact noPanic rfl (callback_returned schedule persists w t (by rw [panic_expected legal]; trivial))
      · rwa [step.other assigned]

private theorem monotone (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (w : Fin workers) (t d : Nat) :
    remaining ((trace (t+d)).control w).2 ≤ remaining ((trace t).control w).2 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change remaining ((trace (t+d+1)).control w).2 ≤ remaining ((trace t).control w).2
    rcases schedule.steps (t+d) with same | ⟨actor,a,step,_⟩
    · rwa [same]
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor]
        exact Nat.le_trans (remaining_le (normal_at checked schedule persists _ w)
          (legal_step checked schedule step)) ih
      · rwa [step.other assigned]

private theorem eventually (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (w : Fin workers)
    (ready : Nat) (admit : ∀ t ≥ ready, admitted w t) (returns : ∀ t ≥ ready, returned w t)
    (t : Nat) (after : ready ≤ t) : ∃ u ≥ t, remaining ((trace u).control w).2 = 0 := by
  by_cases done : remaining ((trace t).control w).2 = 0
  · exact ⟨t,Nat.le_refl _,done⟩
  obtain ⟨u,later,a,productive,step⟩ := schedule.progress t w (admit t after) (returns t after) (by omega)
  have bound : remaining ((trace u).control w).2 ≤ remaining ((trace t).control w).2 := by
    simpa only [show t+(u-t)=u by omega] using monotone checked schedule persists w t (u-t)
  by_cases finished : remaining ((trace u).control w).2 = 0
  · exact ⟨u,later,finished⟩
  have decreases : remaining ((trace (u+1)).control w).2 < remaining ((trace u).control w).2 := by
    rw [step.actor]
    exact remaining_lt (normal_at checked schedule persists u w) (legal_step checked schedule step)
      (by omega) productive
  obtain ⟨v,afterMove,terminal⟩ := eventually checked schedule persists w ready admit returns (u+1) (by omega)
  exact ⟨v,by omega,terminal⟩
termination_by remaining ((trace t).control w).2
decreasing_by exact Nat.lt_of_lt_of_le decreases bound

private theorem terminal_counter (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (t : Nat)
    (done : ∀ u ≥ t, ∀ w, remaining ((trace u).control w).2 = 0) :
    ∀ u ≥ t, (trace u).word = (trace t).word ∧ (trace u).modifications = (trace t).modifications := by
  intro u later
  induction later with
  | refl => exact ⟨rfl,rfl⟩
  | @step u after ih =>
    rcases schedule.steps u with same | ⟨w,a,step,_⟩
    · rwa [same]
    · have stays := after_done (normal_at checked schedule persists u w) (done u after w) (legal_step checked schedule step)
      have fixed := step.keeps_counter stays.1 stays.2
      exact ⟨fixed.1.trans ih.1,fixed.2.trans ih.2⟩

/-- The counter's recorded modification order and the worker clock agree
on the actor and operation at each observed write. The reset is outside
this list and precedes every recorded write in the dispatch. -/
def WritesMatch (trace : Nat → Snapshot workers) (recorded : List Modification) : Prop :=
  ∀ t modification, (trace (t+1)).modifications = modification :: (trace t).modifications →
    recorded.reverse[(trace t).modifications.length]? = some modification

theorem WorkerClock.history_suffix (schedule : WorkerClock graph trace)
    (writes : WritesMatch trace recorded) (t : Nat) : (trace t).modifications <:+ recorded := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start]
  | succ t ih =>
    rcases schedule.steps t with same | ⟨_,_,step⟩
    · rwa [same]
    rcases step.counter_history with same | ⟨modification,added⟩
    · rwa [same]
    have atNext := writes t modification added
    obtain ⟨later,parts⟩ := ih.reverse
    rw [←parts,List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self] at atNext
    cases later with
    | nil => simp at atNext
    | cons next rest =>
      have same : next = modification := by simpa using atNext
      subst next
      rw [added,← List.reverse_prefix, List.reverse_cons,←parts]
      exact ⟨rest,by simp [List.append_assoc]⟩

theorem RetirementSchedule.history_suffix (schedule : RetirementSchedule graph trace admitted returned)
    (writes : WritesMatch trace recorded) (t : Nat) : (trace t).modifications <:+ recorded :=
  schedule.clock.history_suffix writes t

/-- Fair post-callback execution reaches a common retired state, after
which the packed counter and its modification history remain fixed. -/
theorem RetirementSchedule.normal_snapshot (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u) :
    ∃ t, NormalRetirement workers (trace t).word (trace t).modifications ∧
      ∀ u ≥ t, (trace u).word = (trace t).word ∧ (trace u).modifications = (trace t).modifications := by
  obtain ⟨first,allReady⟩ := ready
  let P := fun (i : Nat) (u : Nat) => ∀ w : Fin workers, w.val = i → remaining ((trace u).control w).2 = 0
  have each : ∀ i < workers, ∃ t, ∀ u ≥ t, P i u := by
    intro i fits
    let w : Fin workers := ⟨i,fits⟩
    obtain ⟨t,_,finished⟩ := eventually checked schedule persists w first
      (fun u later => (allReady u later w).1) (fun u later => (allReady u later w).2) first (Nat.le_refl _)
    refine ⟨t,fun u later v equal => ?_⟩
    have same : v = w := Fin.ext equal
    subst v
    have bounded := monotone checked schedule persists w t (u-t)
    rw [show t+(u-t)=u by omega,finished] at bounded
    exact Nat.eq_zero_of_le_zero bounded
  obtain ⟨t,allDone⟩ := ParallelPool.Publication.finite_common_instant workers each
  have done : ∀ u ≥ t, ∀ w, remaining ((trace u).control w).2 = 0 :=
    fun u later w => allDone u later w.val w.isLt w rfl
  refine ⟨t,⟨⟨graph,certificate,(trace t).control,checked,schedule.clock.history t,?_⟩⟩,
    terminal_counter checked schedule persists t done⟩
  intro w
  exact phase_done (normal_at checked schedule persists t w) (done t (Nat.le_refl _) w)

/-- A completed worker snapshot is a terminal sample in the recorded
counter window, so it determines the word and the full write history. -/
theorem RetirementSchedule.normal_retirement (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u)
    (writes : WritesMatch trace mods) (legal : Trace workers left word mods) :
    NormalRetirement workers word mods := by
  obtain ⟨t,finished,_⟩ := schedule.normal_snapshot checked persists ready
  have sample := finished.exact_history.1
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have inside := window.subset sample.sample_in_window
  have low : (trace t).word < 2 := by have count := sample.count_workers; simp at count; omega
  obtain ⟨_,count,history⟩ := terminal_sample legal _ inside low
  rw [←count,←history]
  exact finished

/-- Resolve an acquire against the worker-clock prefix that already exists
at its observation time. A low read identifies that exact prefix. -/
theorem WorkerClock.low_read_at (checked : check graph certificate = true)
    (schedule : WorkerClock graph trace) (writes : WritesMatch trace mods)
    (t : Nat) (read : ReadWindow (counterWindow workers mods))
    (lower : read.older.length ≤ read.source)
    (available : read.source < read.older.length + (counterWindow workers (trace t).modifications).length)
    (low : read.seen.count < 2) :
    read.seen = ⟨(trace t).word,(trace t).modifications⟩ ∧
      Trace workers [] (trace t).word (trace t).modifications := by
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have upper := window.length_le
  have source := read.rf
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right lower] at source
  obtain ⟨extra,eq⟩ := window
  have index : read.source - read.older.length < (counterWindow workers (trace t).modifications).length := by omega
  have localSource : (counterWindow workers (trace t).modifications)[read.source - read.older.length]? =
      some read.seen :=
    (List.getElem?_append_left (l₂ := extra) index).symm.trans
      ((congrArg (fun ws : List Sample => ws[read.source - read.older.length]?) eq).trans source)
  obtain ⟨left,legal,_⟩ := (schedule.history t).counter_trace checked
  obtain ⟨complete,count,log⟩ := terminal_sample legal _ (List.mem_iff_getElem?.mpr ⟨_,localSource⟩) low
  refine ⟨?_,complete ▸ legal⟩
  calc
    read.seen = ⟨read.seen.count,read.seen.mods⟩ := by cases read.seen; rfl
    _ = _ := by rw [count,log]

/-- A guard that actually observes a low count has acquired all releases,
and its panic bit describes the outcomes at that clock instant. This also
covers a guard in an execution that will never take another step. -/
theorem WorkerClock.guard_outcomes (clock : WorkerClock graph trace)
    (checked : check graph cert = true) (writes : WritesMatch trace mods)
    (t : Nat) (read : ReadWindow (counterWindow workers mods))
    (lower : read.older.length ≤ read.source)
    (available : read.source < read.older.length + (counterWindow workers (trace t).modifications).length)
    (low : read.seen.count < 2) :
    read.seen = ⟨(trace t).word,(trace t).modifications⟩ ∧
    (∀ w : Fin workers, ReleaseSequence w.val read.seen.mods) ∧
    ∃ cleanup : Fin workers → Option Bool,
      (∀ w, ∃ s, ((trace t).control w).2 = .retired (cleanup w) s ∨
        ((trace t).control w).2 = .finished (cleanup w) s) ∧
      (∀ w, .flagPanic w.val ∈ read.seen.mods ↔ (cleanup w).isSome = true) ∧
      (read.seen.count = 1 ↔ ∃ w, (cleanup w).isSome = true) := by
  obtain ⟨sample,terminal⟩ := clock.low_read_at checked writes t read lower available low
  rw [sample] at low ⊢
  exact ⟨rfl,fun w => Borrow.joined terminal low w.val w.isLt,
    (clock.history t).low_outcomes checked low⟩

/-- Every retired helper has a copy edge strictly before the guard can
observe its retirement. This includes workers whose callbacks panicked. -/
theorem WorkerClock.copied_before_retirement (clock : WorkerClock graph trace)
    (t : Nat) (w : Fin workers)
    (done : ∃ c s, ((trace t).control w).2 = .retired c s ∨ ((trace t).control w).2 = .finished c s) :
    ∃ u < t, SnapshotStep graph (trace u) w .copy (trace (u+1)) := by
  let copied := fun p : Phase => p ≠ .waiting ∧ p ≠ .bad
  have previous {p a} (h : copied (next p a)) : a = .copy ∨ copied p := by
    cases p <;> cases a <;> simp_all [copied,next]
  suffices h : ∀ t, copied ((trace t).control w).2 →
      ∃ u < t, SnapshotStep graph (trace u) w .copy (trace (u+1)) by
    obtain ⟨c,s,eq | eq⟩ := done <;> exact h t (by simp [copied,eq])
  intro u
  induction u with
  | zero => simp [clock.starts,Snapshot.start,copied]
  | succ u ih =>
    intro past
    have earlier (was : copied ((trace u).control w).2) : ∃ v < u+1,
        SnapshotStep graph (trace v) w .copy (trace (v+1)) := by
      obtain ⟨v,before,step⟩ := ih was
      exact ⟨v,by omega,step⟩
    rcases clock.steps u with same | ⟨actor,a,step⟩
    · exact earlier (same ▸ past)
    · by_cases who : w = actor
      · subst actor
        rw [step.actor] at past
        rcases previous past with rfl | was
        · exact ⟨u,by omega,step⟩
        · exact earlier was
      · rw [step.other who] at past
        exact earlier past

/-- A legal worker graph copies the dispatched job exactly once before
retirement, even when the guard is observed after the last notification. -/
theorem WorkerClock.unique_copy (clock : WorkerClock graph trace) (checked : check graph cert = true)
    (t : Nat) (w : Fin workers)
    (done : ∃ c s, ((trace t).control w).2 = .retired c s ∨ ((trace t).control w).2 = .finished c s) :
    ∃ u < t, SnapshotStep graph (trace u) w .copy (trace (u+1)) ∧
      ∀ v, SnapshotStep graph (trace v) w .copy (trace (v+1)) → v = u := by
  have waiting {u} (copy : SnapshotStep graph (trace u) w .copy (trace (u+1))) :
      ((trace u).control w).2 = .waiting := by
    have legal := copy.legal checked (clock.history u)
    cases phase : ((trace u).control w).2 <;> simp_all [next]
  have separate {u v} (order : u < v)
      (first : SnapshotStep graph (trace u) w .copy (trace (u+1)))
      (second : SnapshotStep graph (trace v) w .copy (trace (v+1))) : False := by
    have down := clock_stages_le clock checked w (u+1) v order
    rw [first.actor,waiting first,waiting second] at down
    exact (by decide : ¬ stages .waiting ≤ stages (next .waiting .copy)) down
  obtain ⟨u,before,copy⟩ := clock.copied_before_retirement t w done
  refine ⟨u,before,copy,?_⟩
  intro v other
  have a : ¬ v < u := fun earlier => separate earlier other copy
  have b : ¬ u < v := fun later => separate later copy other
  omega

private def pastOk : Phase → Prop
  | .normal => True
  | .mustScrub c | .ready c _ | .idle c _ | .retired c _ | .finished c _ => c = none
  | _ => False

private theorem past_ok_step (h : pastOk (next p a)) : a = .ok ∨ pastOk p := by
  cases p <;> cases a <;> simp_all [next,pastOk]

/-- A normal outcome is linked at the ok arm of the catch. Panic and payload
cleanup on other helpers may interleave arbitrarily. -/
theorem WorkerClock.normal_returned (clock : WorkerClock graph trace)
    (onOk : ∀ u w, SnapshotStep graph (trace u) w .ok (trace (u+1)) → returned w u)
    (persists : ∀ w u, returned w u → returned w (u+1))
    (t : Nat) (w : Fin workers)
    (done : ∃ s, ((trace t).control w).2 = .retired none s ∨
      ((trace t).control w).2 = .finished none s) : returned w t := by
  suffices h : ∀ u, pastOk ((trace u).control w).2 → returned w u by
    obtain ⟨s,eq | eq⟩ := done <;> exact h t (eq ▸ rfl)
  intro u
  induction u with
  | zero => simp [clock.starts,Snapshot.start,pastOk]
  | succ u ih =>
    intro passed
    apply persists
    rcases clock.steps u with same | ⟨actor,a,step⟩
    · exact ih (same ▸ passed)
    · by_cases who : w = actor
      · subst actor
        rw [step.actor] at passed
        rcases past_ok_step passed with rfl | earlier
        · exact onOk u w step
        · exact ih earlier
      · rw [step.other who] at passed
        exact ih passed

theorem WorkerClock.zero_guard_returned (clock : WorkerClock graph trace)
    (checked : check graph cert = true) (writes : WritesMatch trace mods)
    (onOk : ∀ u w, SnapshotStep graph (trace u) w .ok (trace (u+1)) → returned w u)
    (persists : ∀ w u, returned w u → returned w (u+1))
    (t : Nat) (read : ReadWindow (counterWindow workers mods))
    (lower : read.older.length ≤ read.source)
    (available : read.source < read.older.length + (counterWindow workers (trace t).modifications).length)
    (zero : read.seen.count = 0) : ∀ w, returned w t := by
  obtain ⟨_,_,cleanup,done,_,failed⟩ := clock.guard_outcomes checked writes t read lower available (by omega)
  intro w
  have normal : cleanup w = none := by
    cases eq : cleanup w with
    | none => rfl
    | some b =>
      have one := failed.mpr ⟨w,by simp [eq]⟩
      omega
  exact clock.normal_returned onOk persists t w (normal ▸ done w)

theorem RetirementSchedule.low_read_at (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned) (writes : WritesMatch trace mods)
    (t : Nat) (read : ReadWindow (counterWindow workers mods))
    (lower : read.older.length ≤ read.source)
    (available : read.source < read.older.length + (counterWindow workers (trace t).modifications).length)
    (low : read.seen.count < 2) :
    read.seen = ⟨(trace t).word,(trace t).modifications⟩ ∧
      Trace workers [] (trace t).word (trace t).modifications :=
  schedule.clock.low_read_at checked writes t read lower available low

/-- The cached signing boundary uses the observed worker clock and the
recorded counter writes from the same dispatch. The acquire is projected
at the clock instant at which its reads-from source must already exist. -/
structure ObservedRetirement {workers : Nat} (admitted returned : Fin workers → Nat → Prop)
    (mods : List Modification) (acquires : Nat → Option (ReadWindow (counterWindow workers mods))) : Prop where
  clock : ∃ graph certificate trace, check graph certificate = true ∧
    RetirementSchedule graph trace admitted returned ∧ WritesMatch trace mods ∧
    ∀ t read, acquires t = some read →
      read.source < read.older.length + (counterWindow workers (trace t).modifications).length

theorem ObservedRetirement.normal (obs : ObservedRetirement admitted returned mods acquires)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u)
    (legal : Trace workers left word mods) : NormalRetirement workers word mods := by
  obtain ⟨_,_,_,checked,schedule,writes,_⟩ := obs.clock
  exact schedule.normal_retirement checked persists ready writes legal

theorem ObservedRetirement.joined (obs : ObservedRetirement admitted returned mods acquires)
    (persists : ∀ w u, returned w u → returned w (u+1))
    (read : ReadWindow (counterWindow workers mods))
    (seenAt : acquires t = some read) (lower : read.older.length ≤ read.source)
    (low : read.seen.count < 2) (legal : Trace workers left word mods) :
    read.seen = ⟨word,mods⟩ ∧ Trace workers [] word mods ∧ ∀ w, returned w t := by
  obtain ⟨_,_,trace,checked,schedule,writes,source⟩ := obs.clock
  obtain ⟨observed,retired⟩ := schedule.low_read_at checked writes t read lower (source t read seenAt) low
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have inside := window.subset retired.sample_in_window
  have terminal : (trace t).word < 2 := by rw [observed] at low; exact low
  obtain ⟨_,count,log⟩ := terminal_sample legal _ inside terminal
  have sameWord : (trace t).word = word := count
  have sameLog : (trace t).modifications = mods := log
  refine ⟨by rw [observed,sameWord,sameLog],sameWord ▸ sameLog ▸ retired,?_⟩
  intro w
  obtain ⟨cleanup,scrubbed,done | done⟩ := (schedule.clock.history t).retired_at checked terminal w
  all_goals exact callback_returned schedule persists w t (by rw [done]; trivial)

end ParallelPool.Lease.Worker
