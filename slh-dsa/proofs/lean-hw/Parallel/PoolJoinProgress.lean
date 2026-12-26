import Parallel.PoolJoinOrder

namespace ParallelPool.JoinWake
open Borrow

/-- The last notifier has issued its notification on an installed wait.
Delivery and the notifier's mutex release may happen in either order.
The remaining caller stages follow the normal destructor path. -/
inductive Tail (workers : Nat) (history : List Modification) where
  | notifying (released delivered : Bool)
  | reacquired
  | dropping (inner : EpochRead workers history)
  | withdrawing (inner : EpochRead workers history)
  | acquiring (inner : EpochRead workers history)
  | joined (outer : EpochRead workers history)

inductive TailStep {workers : Nat} {history : List Modification} :
    Tail workers history → Tail workers history → Prop where
  | deliver (released) : TailStep (.notifying released false) (.notifying released true)
  | release (delivered) : TailStep (.notifying false delivered) (.notifying true delivered)
  | reacquire : TailStep (.notifying true true) .reacquired
  | recheck (obs : EpochRead workers history)
      (handoff : LockedObservation obs) :
      TailStep .reacquired (.dropping obs)
  | dropGuard (inner) : TailStep (.dropping inner) (.withdrawing inner)
  | withdraw (inner) : TailStep (.withdrawing inner) (.acquiring inner)
  | outerAcquire (inner outer : EpochRead workers history)
      (ordered : OuterObservation inner outer) :
      TailStep (.acquiring inner) (.joined outer)

def remainingStages : Tail workers history → Nat
  | .notifying released delivered => 7 - released.toNat - delivered.toNat
  | .reacquired => 4
  | .dropping _ => 3
  | .withdrawing _ => 2
  | .acquiring _ => 1
  | .joined _ => 0

private theorem decreases {a b : Tail workers history} (step : TailStep a b) :
    remainingStages b < remainingStages a := by
  cases step with
  | deliver released => cases released <;> simp [remainingStages]
  | release delivered => cases delivered <;> simp [remainingStages]
  | reacquire | recheck | dropGuard | withdraw | outerAcquire => simp [remainingStages]

/-- During the tail, stuttering is allowed. Progress requires delivery of
the issued notification, release and reacquisition of its mutex, and
scheduling the finite caller operations once the guard is acquired. -/
def TailSchedule (trace : Nat → Tail workers history) : Prop :=
  (∀ t, trace (t+1) = trace t ∨ TailStep (trace t) (trace (t+1))) ∧
  (∀ t, remainingStages (trace t) ≠ 0 → ∃ u ≥ t, TailStep (trace u) (trace (u+1)))

inductive TailEntry : Tail workers history → Prop where
  | notification : TailEntry (.notifying released delivered)
  | scShortcut (inner) (low : inner.read.seen.count < 2) : TailEntry (.withdrawing inner)
  | alreadyLocked (inner) (low : inner.read.seen.count < 2) : TailEntry (.dropping inner)
  | outerLow (outer) (low : outer.read.seen.count < 2) : TailEntry (.joined outer)

private def SoundTail (count : Nat) : Tail workers history → Prop
  | .notifying _ _ | .reacquired => True
  | .dropping inner | .withdrawing inner | .acquiring inner => inner.read.seen.count < 2
  | .joined outer => outer.read.seen = ⟨count,history⟩ ∧ outer.read.seen.count < 2 ∧
      ∀ w < workers, ReleaseSequence w outer.read.seen.mods

private theorem sound_step (legal : Trace workers left count history) (positive : 0 < workers)
    (done : left = []) {a b : Tail workers history} (sound : SoundTail count a)
    (step : TailStep a b) : SoundTail count b := by
  cases step with
  | deliver | release | reacquire => trivial
  | recheck _ handoff => exact handoff.low legal positive done
  | dropGuard | withdraw => exact sound
  | outerAcquire inner outer ordered =>
    exact outer_acquire_after_low legal positive inner.read outer.read ordered.same_reset
      inner.lower inner.upper outer.upper ordered.read_order sound

private theorem rank_monotone {trace : Nat → Tail workers history} (run : TailSchedule trace)
    (t d : Nat) : remainingStages (trace (t+d)) ≤ remainingStages (trace t) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rcases run.1 (t+d) with same | step
    · exact same.symm ▸ ih
    · exact Nat.le_trans (Nat.le_of_lt (decreases step)) ih

private theorem eventually_joined {trace : Nat → Tail workers history} (run : TailSchedule trace)
    (t : Nat) : ∃ u ≥ t, remainingStages (trace u) = 0 := by
  by_cases final : remainingStages (trace t) = 0
  · exact ⟨t,Nat.le_refl _,final⟩
  obtain ⟨u,after,move⟩ := run.2 t final
  have bounded : remainingStages (trace u) ≤ remainingStages (trace t) := by
    simpa only [show t+(u-t)=u by omega] using rank_monotone run t (u-t)
  obtain ⟨v,later,joined⟩ := eventually_joined run (u+1)
  exact ⟨v,by omega,joined⟩
termination_by remainingStages (trace t)
decreasing_by exact Nat.lt_of_lt_of_le (decreases move) bounded

/-- A fair trace from the SC shortcut, a sufficient locked recheck, or an
issued final notification reaches the outer acquire with the exact terminal
word and every helper's release sequence. -/
theorem fair_guard_acquire (legal : Trace workers left count history) (positive : 0 < workers)
    (done : left = []) (trace : Nat → Tail workers history) (entry : TailEntry (trace 0))
    (run : TailSchedule trace) :
    ∃ (t : Nat) (outer : EpochRead workers history), (∀ u ≥ t, trace u = .joined outer) ∧
      outer.read.seen = ⟨count,history⟩ ∧ outer.read.seen.count < 2 ∧
      ∀ w < workers, ReleaseSequence w outer.read.seen.mods := by
  have sound (t : Nat) : SoundTail count (trace t) := by
    induction t with
    | zero =>
      generalize eq : trace 0 = s at entry ⊢
      cases entry with
      | notification => trivial
      | scShortcut _ low | alreadyLocked _ low => exact low
      | outerLow outer low =>
        exact outer_acquire_after_low legal positive outer.read outer.read rfl outer.lower
          outer.upper outer.upper (Nat.le_refl _) low
    | succ t ih =>
      rcases run.1 t with same | step
      · exact same.symm ▸ ih
      · exact sound_step legal positive done ih step
  obtain ⟨t,_,finished⟩ := eventually_joined run 0
  have final : ∃ outer, trace t = .joined outer := by
    cases atT : trace t with
    | joined outer => exact ⟨outer,rfl⟩
    | notifying released delivered =>
      cases released <;> cases delivered <;> simp [atT,remainingStages] at finished
    | reacquired | dropping | withdrawing | acquiring =>
      simp [atT,remainingStages] at finished
  obtain ⟨outer,eq⟩ := final
  have fixed (d : Nat) : trace (t+d) = .joined outer := by
    induction d with
    | zero => exact eq
    | succ d ih =>
      rcases run.1 (t+d) with same | step
      · exact same.trans ih
      · rw [ih] at step
        cases step
  refine ⟨t,outer,fun u later => ?_,?_⟩
  · simpa only [show t+(u-t)=u by omega] using fixed (u-t)
  · have checked := sound t
    rw [eq] at checked
    exact checked

end ParallelPool.JoinWake
