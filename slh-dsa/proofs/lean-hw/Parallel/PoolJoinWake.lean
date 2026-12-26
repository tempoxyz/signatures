import Parallel.PoolBorrow

namespace ParallelPool.JoinWake
open Borrow

/-- One wait announcement and the last helper's flag test in the
sequentially consistent order. The caller keeps the flag set throughout
the locked waiting loop. Observations are supplied by the atomic model. -/
structure Announcement (workers : Nat) (history : List Modification) where
  publish : Nat
  check : Nat
  retire : Nat
  poll : Nat
  checked : ReadWindow (counterWindow workers history)
  observedFlag : Bool
  callerOrder : publish < check
  workerOrder : retire < poll
  checkingEpoch : checked.source < checked.older.length + (counterWindow workers history).length
  seesRetirement : retire < check →
    checked.older.length + (counterWindow workers history).length - 1 ≤ checked.source
  seesArmedFlag : publish < poll → observedFlag = true

/-- If the SC recheck enters the mutex path, the last worker takes the
notification branch. This includes retirement with the panic bit set. -/
theorem final_notifier {workers left count history} (legal : Trace workers left count history)
    (positive : 0 < workers) (done : left = []) (a : Announcement workers history)
    (parks : 2 ≤ a.checked.seen.count) :
    ∃ w prior before, history = .decrement w :: prior ∧ Trace workers [w] before prior ∧
      (decide (before < 4) && a.observedFlag) = true := by
  obtain ⟨w,prior,before,historyEq,last,oldLo,small,packed⟩ := last_decrement legal positive done
  have flag : a.observedFlag = true := by
    rcases join_wakeup_order a.callerOrder a.workerOrder with late | armed
    · have fresh := observes_final_decrement legal positive done a.checked
        (a.seesRetirement late) a.checkingEpoch
      rw [fresh] at parks
      change 2 ≤ count at parks
      omega
    · exact a.seesArmedFlag armed
  exact ⟨w,prior,before,historyEq,last,by simp [small,flag]⟩

/-- Positions in the mutex execution, independent of the SC coordinates.
The waiter may only release the mutex into condvar wait on a high check.
A prior notifier unlock carries the final retirement to that check. -/
structure LockedWait (workers : Nat) (history : List Modification) where
  notifyLock : Nat
  notify : Nat
  notifyUnlock : Nat
  waitLock : Nat
  recheck : Nat
  enqueue : Nat
  observed : ReadWindow (counterWindow workers history)
  notifierOrder : notifyLock < notify ∧ notify < notifyUnlock
  waiterOrder : waitLock < recheck ∧ recheck < enqueue
  serialized : notifyUnlock < waitLock ∨ enqueue < notifyLock
  checkingEpoch : observed.source < observed.older.length + (counterWindow workers history).length
  seesUnderLock : notifyUnlock < recheck →
    observed.older.length + (counterWindow workers history).length - 1 ≤ observed.source

/-- A high locked recheck queues before the last notification. If the
notifier wins the mutex, the recheck sees a terminal word instead. -/
theorem no_missed_notification {workers left count history} (legal : Trace workers left count history)
    (positive : 0 < workers) (done : left = []) (a : LockedWait workers history) :
    a.observed.seen.count < 2 ∨ a.enqueue < a.notify := by
  rcases a.serialized with notifierFirst | queuedFirst
  · left
    rw [observes_final_decrement legal positive done a.observed
      (a.seesUnderLock (Nat.lt_trans notifierFirst a.waiterOrder.1)) a.checkingEpoch]
    obtain ⟨_,_,before,_,_,_,small,packed⟩ := last_decrement legal positive done
    change count < 2
    omega
  · exact .inr (Nat.lt_trans queuedFirst a.notifierOrder.1)

/-- On the SC high-word branch, either the locked recheck observes
retirement or the final worker notifies after the wait is installed. -/
theorem blocking_join {workers left count history} (legal : Trace workers left count history)
    (positive : 0 < workers) (done : left = []) (a : Announcement workers history)
    (parks : 2 ≤ a.checked.seen.count) (wait : LockedWait workers history) :
    wait.observed.seen.count < 2 ∨
      (∃ w prior before, history = .decrement w :: prior ∧ Trace workers [w] before prior ∧
        (decide (before < 4) && a.observedFlag) = true ∧ wait.enqueue < wait.notify) := by
  rcases no_missed_notification legal positive done wait with drained | wake
  · exact .inl drained
  obtain ⟨w,prior,before,historyEq,last,notifies⟩ :=
    final_notifier legal positive done a parks
  exact .inr ⟨w,prior,before,historyEq,last,notifies,wake⟩

/-- After either recheck has observed a low word, the outer acquire that
actually exits the loop observes the same terminal modification. Reads use
one epoch's reset index and satisfy same-thread read-read coherence. -/
theorem outer_acquire_after_low {workers left count history}
    (legal : Trace workers left count history) (positive : 0 < workers)
    (recheck outer : ReadWindow (counterWindow workers history))
    (sameReset : outer.older.length = recheck.older.length)
    (recheckLower : recheck.older.length ≤ recheck.source)
    (recheckUpper : recheck.source < recheck.older.length + (counterWindow workers history).length)
    (outerUpper : outer.source < outer.older.length + (counterWindow workers history).length)
    (coherent : recheck.source ≤ outer.source) (low : recheck.seen.count < 2) :
    outer.seen = ⟨count,history⟩ ∧ outer.seen.count < 2 ∧
      ∀ w < workers, ReleaseSequence w outer.seen.mods := by
  have terminal := terminal_sample legal recheck.seen (recheck.origin recheckLower recheckUpper) low
  have source := terminal_source_index legal positive recheck recheckLower recheckUpper low
  have saw := observes_final_decrement legal positive terminal.1 outer (by rw [sameReset,←source]; exact coherent)
    outerUpper
  have countLow : count < 2 := terminal.2.1 ▸ low
  exact ⟨saw,by simpa only [saw] using countLow,fun w issued => by
    simpa only [saw] using joined legal countLow w issued⟩

end ParallelPool.JoinWake
