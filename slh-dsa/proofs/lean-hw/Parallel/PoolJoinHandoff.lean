import Parallel.PoolRetirementProgress
import Parallel.PoolJoinProgress
import Parallel.PoolJoinSC

namespace ParallelPool.JoinWake
open Borrow

/-- A positive number of sequence increments smaller than the futex modulus
changes the expected word, even when the increment crosses zero. The kernel
compare-and-enqueue contract can therefore reject an obsolete wait value. -/
theorem futex_sequence_changed (before : BitVec 32) {updates : Nat}
    (positive : 0 < updates) (fits : updates < 2^32) :
    before + BitVec.ofNat 32 updates ≠ before := by
  intro same
  have zero : BitVec.ofNat 32 updates = 0 := by
    have cancel := congrArg (fun v : BitVec 32 => v - before) same
    change before + BitVec.ofNat 32 updates - before = before - before at cancel
    rwa [BitVec.add_comm before, BitVec.add_sub_cancel, BitVec.sub_self] at cancel
  have value := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
  exact Nat.ne_of_gt positive value

structure HighCheck (workers : Nat) (history : List Modification) where
  observed : EpochRead workers history
  high : 2 ≤ observed.read.seen.count

theorem HighCheck.notifier_armed (checked : HighCheck workers history)
    (handshake : SCHandshake checked.observed)
    (legal : Trace workers left count history) (positive : 0 < workers)
    (retired : left = [])
    (beforeWithdrawal : handshake.poll.observed.source < handshake.poll.observed.older.length + 1) :
    handshake.poll.observed.seen = true :=
  handshake.final_poll_armed legal positive retired (by rw [handshake.checkRead]; exact checked.high) beforeWithdrawal

/-- A projection of the last join iteration. Spinning and high spurious
rechecks may stutter. Mutex acquisition, notification and retirement remain
distinct events where their relative order affects the counter observation. -/
inductive Guard (workers : Nat) (history : List Modification) where
  | start
  | race (a : HighCheck workers history)
  | locked (a : HighCheck workers history)
  | queued (a : HighCheck workers history)
  | notifierLocked (a : HighCheck workers history)
  | notifierReleased (a : HighCheck workers history)
  | lockedAfterNotifier
  | tail (tail : Tail workers history)

def Guard.outerRead : Guard workers history → Option (ReadWindow (counterWindow workers history))
  | .tail (.joined outer) => some outer.read
  | _ => none

inductive GuardStep {workers : Nat} {history : List Modification} :
    Guard workers history → Guard workers history → Prop where
  | outerLow (outer : EpochRead workers history) (low : outer.read.seen.count < 2) :
      GuardStep .start (.tail (.joined outer))
  | announceLow (inner : EpochRead workers history) (low : inner.read.seen.count < 2) :
      GuardStep .start (.tail (.withdrawing inner))
  | announceHigh (a : HighCheck workers history) : GuardStep .start (.race a)
  | callerLock (a) : GuardStep (.race a) (.locked a)
  | lockedLow (a) (inner : EpochRead workers history) (low : inner.read.seen.count < 2) :
      GuardStep (.locked a) (.tail (.dropping inner))
  | enqueue (a) (inner : EpochRead workers history) (high : 2 ≤ inner.read.seen.count) :
      GuardStep (.locked a) (.queued a)
  | spuriousLow (a) (inner : EpochRead workers history) (low : inner.read.seen.count < 2) :
      GuardStep (.queued a) (.tail (.dropping inner))
  | notifierLock (a) (handshake : SCHandshake a.observed)
      (beforeWithdrawal : handshake.poll.observed.source < handshake.poll.observed.older.length + 1) : GuardStep (.race a) (.notifierLocked a)
  | notifyWithoutWait (a) : GuardStep (.notifierLocked a) (.notifierReleased a)
  | lockAfterNotifier (a) : GuardStep (.notifierReleased a) .lockedAfterNotifier
  | handoffRecheck (inner : EpochRead workers history)
      (handoff : LockedObservation inner) :
      GuardStep .lockedAfterNotifier (.tail (.dropping inner))
  | notifyQueued (a) (handshake : SCHandshake a.observed)
      (beforeWithdrawal : handshake.poll.observed.source < handshake.poll.observed.older.length + 1) : GuardStep (.queued a) (.tail (.notifying false false))
  | tail {a b} (step : TailStep a b) : GuardStep (.tail a) (.tail b)

private def prefixStages : Guard workers history → Nat
  | .start => 5
  | .race _ => 4
  | .notifierLocked _ => 3
  | .locked _ | .notifierReleased _ => 2
  | .queued _ | .lockedAfterNotifier => 1
  | .tail _ => 0

private def unfinished : Guard workers history → Prop
  | .tail t => remainingStages t ≠ 0
  | _ => True

/-- Each abstract stage that is still unfinished eventually takes a step.
For the prefix this includes mutex service and the last notifier's scheduled
operations. In the tail it includes dispatch of an issued notification. -/
def GuardSchedule (trace : Nat → Guard workers history) : Prop :=
  (∀ t, trace (t+1) = trace t ∨ GuardStep (trace t) (trace (t+1))) ∧
  (∀ t, unfinished (trace t) → ∃ u ≥ t, GuardStep (trace u) (trace (u+1)))

private theorem prefix_le {a b : Guard workers history} (move : GuardStep a b) :
    prefixStages b ≤ prefixStages a := by
  cases move <;> simp [prefixStages]

private theorem prefix_lt {a b : Guard workers history} (move : GuardStep a b)
    (before : prefixStages a ≠ 0) : prefixStages b < prefixStages a := by
  cases move <;> simp_all [prefixStages]

private theorem prefix_unfinished {state : Guard workers history} (pending : prefixStages state ≠ 0) :
    unfinished state := by
  cases state <;> simp_all [prefixStages,unfinished]

private theorem prefix_mono {trace : Nat → Guard workers history} (run : GuardSchedule trace)
    (t d : Nat) : prefixStages (trace (t+d)) ≤ prefixStages (trace t) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rcases run.1 (t+d) with same | moved
    · exact same.symm ▸ ih
    · exact Nat.le_trans (prefix_le moved) ih

private theorem enters_tail {trace : Nat → Guard workers history} (run : GuardSchedule trace)
    (t : Nat) : ∃ u ≥ t, prefixStages (trace u) = 0 := by
  by_cases ready : prefixStages (trace t) = 0
  · exact ⟨t,Nat.le_refl _,ready⟩
  obtain ⟨u,after,move⟩ := run.2 t (prefix_unfinished ready)
  have bound : prefixStages (trace u) ≤ prefixStages (trace t) := by
    simpa only [show t+(u-t)=u by omega] using prefix_mono run t (u-t)
  by_cases already : prefixStages (trace u) = 0
  · exact ⟨u,after,already⟩
  obtain ⟨v,later,entered⟩ := enters_tail run (u+1)
  exact ⟨v,by omega,entered⟩
termination_by prefixStages (trace t)
decreasing_by exact Nat.lt_of_lt_of_le (prefix_lt move already) bound

private theorem entered {workers left count history}
    (legal : Trace workers left count history) (positive : 0 < workers) (retired : left = [])
    {a : Guard workers history} {b : Tail workers history}
    (move : GuardStep a (.tail b)) (previous : prefixStages a ≠ 0) : TailEntry b := by
  cases move with
  | outerLow outer low => exact .outerLow outer low
  | announceLow inner low => exact .scShortcut inner low
  | lockedLow _ inner low | spuriousLow _ inner low => exact .alreadyLocked inner low
  | handoffRecheck inner handoff => exact .alreadyLocked inner (handoff.low legal positive retired)
  | notifyQueued _ _ _ => exact .notification
  | tail _ => exact False.elim (previous rfl)

private theorem first_entry (legal : Trace workers left count history) (positive : 0 < workers)
    (retired : left = []) {trace : Nat → Guard workers history}
    (starts : trace 0 = .start) (run : GuardSchedule trace) :
    ∃ t tail, trace t = .tail tail ∧ TailEntry tail := by
  have existsEntry : ∃ u, prefixStages (trace u) = 0 := by
    obtain ⟨u,_,finished⟩ := enters_tail run 0
    exact ⟨u,finished⟩
  obtain ⟨t,hit⟩ := existsEntry
  induction t with
  | zero => simp [starts,prefixStages] at hit
  | succ u ih =>
    by_cases earlier : prefixStages (trace u) = 0
    · exact ih earlier
    rcases run.1 u with same | move
    · exact False.elim (earlier (same ▸ hit))
    · cases eq : trace (u+1) with
      | tail tail => exact ⟨u+1,tail,eq,entered legal positive retired (eq ▸ move) earlier⟩
      | start | race | locked | queued | notifierLocked | notifierReleased | lockedAfterNotifier =>
        simp [eq,prefixStages] at hit

private def tailAt : Guard workers history → Tail workers history
  | .tail tail => tail
  | _ => .notifying false false

private theorem tail_step {a : Tail workers history} {b : Guard workers history}
    (move : GuardStep (.tail a) b) : b = .tail (tailAt b) ∧ TailStep a (tailAt b) := by
  cases move with | tail step => exact ⟨rfl,step⟩

private theorem tail_suffix {trace : Nat → Guard workers history} (run : GuardSchedule trace)
    {t : Nat} {tail : Tail workers history} (hit : trace t = .tail tail) :
    ∃ suffix : Nat → Tail workers history, suffix 0 = tail ∧
      (∀ u, trace (t+u) = .tail (suffix u)) ∧ TailSchedule suffix := by
  let suffix := fun u => tailAt (trace (t+u))
  have link (u : Nat) : trace (t+u) = .tail (suffix u) := by
    induction u with
    | zero => simp [suffix,hit,tailAt]
    | succ u ih =>
      rcases run.1 (t+u) with same | move
      · change trace (t+u+1) = .tail (tailAt (trace (t+u+1)))
        rw [same]
        exact ih
      · rw [ih] at move
        exact (tail_step move).1
  refine ⟨suffix,by simp [suffix,hit,tailAt],link,?_,?_⟩
  · intro u
    rcases run.1 (t+u) with same | move
    · exact .inl (congrArg tailAt same)
    · rw [link u] at move
      exact .inr (tail_step move).2
  · intro u pending
    have unfinishedNow : unfinished (trace (t+u)) := by rw [link]; exact pending
    obtain ⟨v,later,move⟩ := run.2 (t+u) unfinishedNow
    refine ⟨v-t,by omega,?_⟩
    have index : t+(v-t) = v := by omega
    rw [← index] at move
    rw [link (v-t)] at move
    exact (tail_step move).2

/-- A fair last iteration supplies the guard tail and its matching time
shift. The caller need not present a pre-existing low check or notification. -/
theorem fair_guard_tail (legal : Trace workers left count history) (positive : 0 < workers)
    (retired : left = []) (trace : Nat → Guard workers history)
    (starts : trace 0 = .start) (run : GuardSchedule trace) :
    ∃ (t : Nat) (suffix : Nat → Tail workers history), TailEntry (suffix 0) ∧ TailSchedule suffix ∧
      ∀ u, trace (t+u) = .tail (suffix u) := by
  obtain ⟨t,tail,hit,entry⟩ := first_entry legal positive retired starts run
  obtain ⟨suffix,initial,link,scheduled⟩ := tail_suffix run hit
  exact ⟨t,suffix,initial.symm ▸ entry,scheduled,link⟩

theorem fair_guard_completion (legal : Trace workers left count history) (positive : 0 < workers)
    (retired : left = []) (trace : Nat → Guard workers history)
    (starts : trace 0 = .start) (run : GuardSchedule trace) :
    ∃ (t : Nat) (outer : EpochRead workers history), (∀ u ≥ t, trace u = .tail (.joined outer)) ∧
      outer.read.seen = ⟨count,history⟩ ∧ outer.read.seen.count < 2 ∧
      ∀ w < workers, ReleaseSequence w outer.read.seen.mods := by
  obtain ⟨t,suffix,entry,scheduled,link⟩ := fair_guard_tail legal positive retired trace starts run
  obtain ⟨v,outer,stable,word,low,seq⟩ := fair_guard_acquire legal positive retired suffix entry scheduled
  refine ⟨t+v,outer,?_,word,low,seq⟩
  intro u later
  have eq : t+(u-t)=u := by omega
  simpa only [eq,stable (u-t) (by omega)] using link (u-t)

open ParallelPool.Lease.Worker in
/-- Derive the guard's final acquire from system-wide worker progress, even
when a worker panics. The source is constrained to writes that have occurred
on this dispatch's clock by the time of the guard observation. -/
theorem fair_worker_guard_completion (legal : Trace workers left word mods) (positive : 0 < workers)
    {worker : Nat → Snapshot workers} (clock : WorkerClock graph worker)
    (checked : check graph cert = true) (writes : WritesMatch worker mods)
    (progress : ∀ t, 2 ≤ (worker t).word → ∃ u ≥ t, ∃ w a, a ≠ .other ∧
      SnapshotStep graph (worker u) w a (worker (u+1)))
    (guard : Nat → Guard workers mods) (starts : guard 0 = .start) (schedule : GuardSchedule guard)
    (available : ∀ t read, (guard t).outerRead = some read →
      read.source < read.older.length + (counterWindow workers (worker t).modifications).length) :
    ∃ t outer, (∀ u ≥ t, guard u = .tail (.joined outer)) ∧
      outer.read.seen = ⟨word,mods⟩ ∧
      (∀ w : Fin workers, ReleaseSequence w.val outer.read.seen.mods) ∧
      ∃ cleanup : Fin workers → Option Bool,
        (∀ w, ∃ s, ((worker t).control w).2 = .retired (cleanup w) s ∨
          ((worker t).control w).2 = .finished (cleanup w) s) ∧
        (∀ w, .flagPanic w.val ∈ outer.read.seen.mods ↔ (cleanup w).isSome = true) ∧
        (outer.read.seen.count = 1 ↔ ∃ w, (cleanup w).isSome = true) := by
  obtain ⟨k,low⟩ := clock.eventually_low checked progress
  obtain ⟨_,historyAt,_⟩ := (clock.history k).counter_trace checked
  have window := counterWindow_prefix (n := workers) (clock.history_suffix writes k)
  have retired := (terminal_sample legal _ (window.subset historyAt.sample_in_window) (low k (Nat.le_refl _))).1
  obtain ⟨t,outer,stable,sample,joined,_⟩ := fair_guard_completion legal positive retired guard starts schedule
  have readAt : (guard t).outerRead = some outer.read := by rw [stable t (Nat.le_refl _)]; rfl
  exact ⟨t,outer,stable,sample,(clock.guard_outcomes checked writes t outer.read outer.lower
    (available t _ readAt) joined).2⟩

end ParallelPool.JoinWake
