import Parallel.PoolBorrow
import Parallel.CacheRC11

namespace ParallelPool.Borrow

/-- Busy-byte actions in modification order. A successful CAS produces a guard
    for its invocation. Dropping a guard requires that invocation's token. The
    release rule does not assume that the byte is set or that the token is unique. -/
inductive BusyMachine {Call : Type} : Nat → Bool → List Call → List BusyWrite → Prop where
  | initial : BusyMachine 0 false [] [.init]
  | claim (prior : BusyMachine epoch false live history) (call : Call) :
      BusyMachine epoch true (call::live) (.claim epoch::history)
  | failed (prior : BusyMachine epoch true live history) (call : Call) :
      BusyMachine epoch true live history
  | release (prior : BusyMachine epoch byte (left ++ call :: right) history) :
      BusyMachine (epoch+1) false (left ++ right) (.release epoch::history)

/-- Local consumption of guard tokens and atomicity of a successful byte CAS
    suffice for exclusive ownership and the busy history used by the borrow proof. -/
theorem BusyMachine.exclusive {live : List Call} (run : BusyMachine epoch byte live history) :
    BusyMO epoch byte history ∧ live.length = (if byte then 1 else 0) := by
  induction run with
  | initial => exact ⟨.init,rfl⟩
  | claim _ _ ih =>
    exact ⟨.claim ih.1,by simp [ih.2]⟩
  | failed _ _ ih => exact ih
  | @release epoch byte left call right history prior ih =>
    have len := ih.2
    simp only [List.length_append,List.length_cons] at len
    cases byte with
    | false => simp at len
    | true =>
      change left.length + (right.length+1) = 1 at len
      exact ⟨.release ih.1,by change (left ++ right).length = 0; rw [List.length_append]; omega⟩

/-- While a caller retains a guard, every CAS on the same byte at that
    coherence point takes the busy branch, including a reentrant invocation. -/
theorem BusyMachine.held {live : List Call} (run : BusyMachine epoch byte live history)
    (owned : owner ∈ live) :
    byte = true ∧ live = [owner] := by
  obtain ⟨_,len⟩ := run.exclusive
  cases live with
  | nil => simp at owned
  | cons x xs =>
    cases byte with
    | false => simp at len
    | true =>
      simp at len
      subst xs
      exact ⟨rfl,congrArg (fun z => [z]) (List.mem_singleton.mp owned).symm⟩

/-- At a claim following any completed epoch the preceding modification
    was that epoch's release. Failed CAS observations do not change its identity. -/
theorem BusyMachine.next_claim {live : List Call}
    (prior : BusyMachine (epoch+1) false live history) :
    live=[] ∧ history.head?=some (.release epoch) := by
  obtain ⟨order,len⟩ := prior.exclusive
  exact ⟨List.length_eq_zero_iff.mp (by simpa using len),busy_predecessor order⟩

/-- The read half of a successful CAS takes its value from the immediately
    preceding modification. The release head of the derived history therefore
    synchronizes with the next successful acquire, even with intervening failures. -/
theorem BusyMachine.synchronizes {live : List Call} (g : ParallelCached.RC11.Candidate E)
    (write : BusyWrite → E) (prior : BusyMachine (epoch+1) false live history)
    (atomic : g.atomicWrite (write (.release epoch))) (release : g.release (write (.release epoch)))
    (acquire : g.acquireRead claimRead)
    (previous : ∀ w, history.head? = some w → g.rf (write w) claimRead) :
    ParallelCached.RC11.Synchronizes g (write (.release epoch)) claimRead := by
  exact ⟨atomic,release,acquire,_,.refl,previous _ prior.next_claim.2⟩

end ParallelPool.Borrow
