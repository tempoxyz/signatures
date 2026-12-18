import Parallel.WorkerPoolRuntime
import Parallel.KeygenProgram
import Parallel.PoolJoinProgress

namespace ParallelWorkerPool
open Aeneas Aeneas.Std Aeneas.Data.Coinductive ParallelWorkerInterleave
open ParallelPool.Borrow ParallelPool.Lease
open slhdsa.ParallelKeygenHost (PoolOutcome)

/-- A caught helper panic commits a flag modification before retirement. -/
inductive Exit (w : Nat) (mods : List Modification) : Program H Unit → Prop
  | returned : Exit w mods (pure ())
  | panicked (e : Error) (flag : Modification.flagPanic w∈mods) :
      Exit w mods (.vis (.fail e) PEmpty.elim)

theorem Exit.normal {w mods} {p : Program H Unit} (ret : Exit w mods p)
    (clear : Modification.flagPanic w∉mods) : p=pure () := by
  cases ret with
  | returned => rfl
  | panicked _ flagged => exact False.elim (clear flagged)

/-- Successful return from the source pool. A busy or unavailable pool runs
the caller synchronously. A claimed epoch uses the borrowed callbacks, every
helper's exit and the guard's acquire read of the packed retirement counter. -/
inductive Returned (pool : PoolOutcome) (limit : Nat) (cb : Program H Unit)
    (initial final : H) : Prop
  | direct (serial : pool.claimed=false ∨ limit≤1 ∨ pool.spawned=0)
      (ran : Steps initial [cb] final [pure ()]) : Returned pool limit cb initial final
  | claimed (epochs : (e : Nat) → Epoch e) (co : Coherent epochs) (e : Nat)
      (acquired : pool.claimed=true) (nonempty : 0<(epochs e).workers)
      (helpers : (epochs e).workers=min (limit-1) pool.spawned)
      (object : Nat → Object) (source : Fin (epochs e).workers → Option Write)
      (visible : ∀ w : Fin (epochs e).workers,Visible epochs (.copyJob e w) (source w))
      (start : List (Program H Unit)) (resolved : participants object e (epochs e).workers cb source=some start)
      (exit : Fin (epochs e).workers → Program H Unit)
      (ran : Steps initial start final (pure () :: List.ofFn exit))
      (retired : ∀ w : Fin (epochs e).workers, Exit w (epochs e).modifications (exit w)) (joined : (epochs e).counter.seen.count=0) :
      Returned pool limit cb initial final

theorem Returned.callbacks {pool limit} {cb : Program H Unit} {initial final}
    (r : Returned pool limit cb initial final) :
    ∃ out, Steps initial (List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) cb) final out ∧
      ∀ x∈out,x=pure () := by
  cases r with
  | direct solo ran =>
    have size : slhdsa.ParallelKeygenHost.participants pool limit=1 := by
      unfold slhdsa.ParallelKeygenHost.participants
      split <;> rcases solo with h|h|h <;> simp_all <;> omega
    exact ⟨[pure ()],by simpa [size] using ran,by simp⟩
  | claimed epochs co e acquired _ helpers object source visible start resolved exit ran retired joined =>
    have clear (w : Nat) (flag : Modification.flagPanic w∈(epochs e).modifications) : False := by
      have guard := ((guard_panic_iff epochs co e false).2).2 ⟨⟨w,flag⟩,rfl⟩
      simp [joined] at guard
    have normal (w) : exit w=pure () := (retired w).normal (clear w)
    rw [exact_callbacks epochs co object e cb source visible] at resolved
    cases Option.some.inj resolved
    have num : slhdsa.ParallelKeygenHost.participants pool limit=(epochs e).workers+1 := by
      simp [slhdsa.ParallelKeygenHost.participants,acquired,helpers,Nat.add_comm]
    refine ⟨_,num ▸ ran,?_⟩
    intro x member
    rcases List.mem_cons.mp member with same|later
    · exact same
    · obtain ⟨w,rfl⟩ := List.mem_ofFn.mp later
      exact normal w

/-- Connect a terminal acquire and a normal callback history to the same
claimed epoch. The observed acquire selects its exact counter history. -/
theorem Returned.of_observed_counter {pool limit} {cb : Program H Unit} {initial final : H}
    (epochs : (e : Nat) → Epoch e) (co : Coherent epochs) (e : Nat)
    (claimed : pool.claimed=true) (positive : 0 < (epochs e).workers)
    (helpers : (epochs e).workers = min (limit-1) pool.spawned)
    (object : Nat → Object) (source : Fin (epochs e).workers → Option Write)
    (visible : ∀ w : Fin (epochs e).workers, Visible epochs (.copyJob e w) (source w))
    (ran : Steps initial (List.replicate ((epochs e).workers+1) cb)
      final (List.replicate ((epochs e).workers+1) (pure ())))
    (retired : (epochs e).left = [])
    (normal : ¬∃ w, Modification.flagPanic w ∈ (epochs e).modifications)
    (terminal : (epochs e).counter.seen = ⟨(epochs e).count,(epochs e).modifications⟩) :
    Returned pool limit cb initial final := by
  have lowCount : (epochs e).count < 2 := by simpa only [terminal] using (epochs e).low
  have clearBit : (epochs e).count % 2 ≠ 1 := fun set => normal ((panic_bit (epochs e).legal).mp set)
  have zero : (epochs e).count = 0 := by omega
  have joined : (epochs e).counter.seen.count = 0 := by
    rw [terminal]
    exact zero
  refine Returned.claimed epochs co e claimed positive helpers object source visible _
    (exact_callbacks epochs co object e cb source visible) (fun _ => pure ()) ?_ (fun _ => .returned) joined
  simpa [List.ofFn_const,List.replicate_succ] using ran

/-- A fair guard tail supplies the observed terminal acquire. -/
theorem Returned.of_observed_guard {pool limit} {cb : Program H Unit} {initial final : H}
    (epochs : (e : Nat) → Epoch e) (co : Coherent epochs) (e : Nat)
    (claimed : pool.claimed=true) (positive : 0 < (epochs e).workers)
    (helpers : (epochs e).workers = min (limit-1) pool.spawned)
    (object : Nat → Object) (source : Fin (epochs e).workers → Option Write)
    (visible : ∀ w : Fin (epochs e).workers, Visible epochs (.copyJob e w) (source w))
    (ran : Steps initial (List.replicate ((epochs e).workers+1) cb)
      final (List.replicate ((epochs e).workers+1) (pure ())))
    (retired : (epochs e).left = [])
    (normal : ¬∃ w, Modification.flagPanic w ∈ (epochs e).modifications)
    (guard : Nat → ParallelPool.JoinWake.Tail (epochs e).workers (epochs e).modifications)
    (entry : ParallelPool.JoinWake.TailEntry (guard 0))
    (fair : ParallelPool.JoinWake.TailSchedule guard)
    (sameLoad : ∀ t outer, guard t = .joined outer → (epochs e).counter = outer.read) :
    Returned pool limit cb initial final := by
  obtain ⟨t,outer,stable,terminal,_,_⟩ :=
    ParallelPool.JoinWake.fair_guard_acquire (epochs e).legal positive retired guard entry fair
  apply Returned.of_observed_counter epochs co e claimed positive helpers object source visible ran retired normal
  rw [sameLoad t outer (stable t (Nat.le_refl _))]
  exact terminal

/-- Realize a normally completed callback schedule through the corresponding
pool branch. A claimed pool installs a fresh closure object in each epoch,
and its final acquire sees all assigned helpers retire without a panic. -/
theorem Returned.of_steps {pool : PoolOutcome} {limit : Nat} {cb : Program H Unit} {initial final : H}
    (ran : Steps initial (List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) cb)
       final (List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) (pure ()))) :
    Returned pool limit cb initial final := by
  by_cases direct : pool.claimed=false ∨ limit≤1 ∨ pool.spawned=0
  · apply Returned.direct direct
    have num : slhdsa.ParallelKeygenHost.participants pool limit=1 := by
      unfold slhdsa.ParallelKeygenHost.participants
      split <;> rcases direct with h|h|h <;> simp_all <;> omega
    simpa [num] using ran
  · have claimed : pool.claimed=true := by cases h : pool.claimed <;> simp_all
    let helpers := min (limit-1) pool.spawned
    obtain ⟨epochs,⟨co⟩,normal⟩ := normal_epochs helpers
    let object (e : Nat) : Object := ⟨e,e,0,0,0⟩
    let source (_ : Fin (epochs 0).workers) : Option Write := some (.install 0)
    have visible (w : Fin (epochs 0).workers) := install_visible epochs co 0 w w.isLt
    have num : slhdsa.ParallelKeygenHost.participants pool limit=(epochs 0).workers+1 := by
      simp [slhdsa.ParallelKeygenHost.participants,claimed,(normal 0).1,helpers,Nat.add_comm]
    have positive : 0<(epochs 0).workers := by
      rw [(normal 0).1]
      unfold helpers
      omega
    refine Returned.claimed epochs co 0 claimed positive (normal 0).1 object source visible _
      (exact_callbacks epochs co object 0 cb source visible) (fun _ => pure ()) ?_ (fun _ => .returned) (normal 0).2
    simpa [num,List.ofFn_const,List.replicate_succ] using ran

end ParallelWorkerPool
