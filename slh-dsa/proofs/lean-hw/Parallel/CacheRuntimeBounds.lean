import Parallel.CacheRuntime

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign
open ParallelCached.Tickets

/-- A projected runtime trace with the ticket progress property supplies a
terminal join receipt for the same participants. This separates the OS
projection obligation from finite ticket scheduling. -/
theorem fair_runtime_receipt {N : Usize} (jobs : TypedPlan N) (trace : Nat → TypedHeap N)
    (workers limit : Nat) (positive : 0<workers) (bounded : workers≤limit)
    (initial : Reach jobs workers (trace 0)) (fair : FairSchedule jobs trace) :
    ∃ t, ∀ u≥t, ∃ count, 0<count ∧ count≤limit ∧
      Reach jobs count (trace u) ∧ ¬∃ next, Step jobs (trace u) next := by
  have reachable (t : Nat) : Reach jobs workers (trace t) := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rcases fair.1 t with same|step
      · rwa [same]
      · exact .next ih step
  obtain ⟨t,stopped,stable⟩ := fair_maximal fair
  refine ⟨t,fun u later => ⟨workers,positive,bounded,reachable u,?_⟩⟩
  simpa only [stable u later] using stopped

/-- Each nonempty ticket owns at least one cell. With the full cached
allocation bound, even the final failed claim by every participant fits
the smallest modeled machine word. -/
theorem cached_counter_fits {N : Usize} (jobs : TypedPlan N)
    (nonempty : ∀ ticket∈jobs, ticket≠[]) (slots : jobs.flatten.length≤723)
    (reported : Usize) (workers : Nat) (participates : workers≤requestedWorkers reported jobs.length) :
    jobs.length+workers<Usize.max := by
  exact (Nat.add_le_add_left participates _).trans_lt (bounded_counter jobs ⟨nonempty,slots⟩ reported)

end CacheopsRust.cache.parallelSign
