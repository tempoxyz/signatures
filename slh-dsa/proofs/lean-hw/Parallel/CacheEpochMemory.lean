import Parallel.CacheRC11
import Parallel.CachePoolJoin

namespace CacheopsRust.cache.parallelSign
open ParallelCached.RC11 ParallelPool.Borrow CachePoolHeap

/-- The hardware events for this dispatch. The modification list is the
    exact prefix selected by the recorded guard read, with the initial reset
    appended at its oldest end. -/
inductive EpochMemory {E : Type} (g : Candidate E) : PostJoin.Dispatch → Type where
  | direct : EpochMemory g .direct
  | claimed (epochs : (e : Nat) → Epoch e) (e : Nat) (event : Modification → E)
      (reset final join : E)
      (retired : Retirement g (((epochs e).counter.seen.mods.map event) ++ [reset]) final)
      (atomic : ∀ w : Fin (epochs e).workers, g.atomicWrite (event (.decrement w)))
      (release : ∀ w : Fin (epochs e).workers, g.release (event (.decrement w)))
      (loaded : g.rf final join) (acquire : g.acquireRead join) : EpochMemory g (.claimed epochs e)

def EpochMemory.guard {g : Candidate E} (binding : EpochMemory g dispatch) (co : dispatch.Coherence) :
    Guard g dispatch.workers := by
  cases binding with
  | direct => exact .direct
  | claimed epochs e event reset final join retired atomic rel loaded acquire =>
    refine .joined (fun w => event (.decrement w)) _ final join retired ?_ atomic rel loaded acquire
    intro w
    have seq := coherent_counter_source epochs co e w w.isLt
    have member {w : Nat} {history} (s : ReleaseSequence w history) : Modification.decrement w ∈ history := by
      induction s with
      | head => simp
      | rmw _ _ ih => exact List.mem_cons_of_mem _ ih
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,member seq,rfl⟩)

end CacheopsRust.cache.parallelSign
