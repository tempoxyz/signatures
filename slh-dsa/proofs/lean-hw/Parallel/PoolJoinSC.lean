import Parallel.PoolJoinOrder

namespace ParallelPool.JoinWake
open Borrow

/-- An SC load and the writes at its own location. SC positions at both
locations refer to one total order. From-read to an SC write must be
forward in the SC order. -/
structure SCLoad {α : Type} (during : List α) where
  observed : ReadWindow during
  time : Nat
  scWrite : Nat → Option Nat
  fromReadSC : ∀ index stamp, observed.source < index → scWrite index = some stamp → time < stamp

theorem SCLoad.respects {during : List α} (load : SCLoad during) {index stamp : Nat}
    (write : load.scWrite index = some stamp) (earlier : stamp < load.time) :
    index ≤ load.observed.source := by
  by_cases ordered : index ≤ load.observed.source
  · exact ordered
  · have opposite := load.fromReadSC index stamp (by omega) write
    omega

/-- The four SC operations of the wait handshake. The counter range is one
dispatch. The flag range contains the single store arming this attempt.
The raw poll may read before, during, or after this attempt. -/
structure SCHandshake (epochCheck : EpochRead workers history) where
  check : SCLoad (counterWindow workers history)
  checkRead : check.observed = epochCheck.read
  poll : SCLoad [true]
  armTime : Nat
  retireTime : Nat
  armBeforeCheck : armTime < check.time
  retireBeforePoll : retireTime < poll.time
  retireWrite : check.scWrite
    (check.observed.older.length + (counterWindow workers history).length - 1) = some retireTime
  armWrite : poll.scWrite poll.observed.older.length = some armTime

/-- A flag history ending at the current announcement excludes future
withdrawals without making any assumption about the value the poll reads. -/
theorem pending_flag_upper (read : ReadWindow [true]) (noLater : read.later = []) :
    read.source < read.older.length + 1 := by
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp read.rf
  simpa [noLater] using inside

/-- A high SC check rules out the final worker polling before the arm in
the SC order. Its source is the arm or a later modification, regardless of
whether the caller had withdrawn by the time the worker polled. -/
theorem SCHandshake.flag_source_after_arm {epochCheck : EpochRead workers history}
    (run : SCHandshake epochCheck)
    (legal : Trace workers left count history) (positive : 0 < workers) (retired : left = [])
    (high : 2 ≤ run.check.observed.seen.count) :
    run.poll.observed.older.length ≤ run.poll.observed.source := by
  rcases join_wakeup_order run.armBeforeCheck run.retireBeforePoll with retiredFirst | armedFirst
  · have lower := run.check.respects run.retireWrite retiredFirst
    have final := observes_final_decrement legal positive retired run.check.observed
      lower (by rw [run.checkRead]; exact epochCheck.upper)
    rw [final] at high
    obtain ⟨_,_,_,_,_,_,small,packed⟩ := last_decrement legal positive retired
    change 2 ≤ count at high
    omega
  · exact run.poll.respects run.armWrite armedFirst

/-- If the caller's SC check stays high and its wait is still armed, the
final helper's poll must read true. This includes a panic flag in the
completion word. -/
theorem SCHandshake.final_poll_armed {epochCheck : EpochRead workers history}
    (run : SCHandshake epochCheck)
    (legal : Trace workers left count history) (positive : 0 < workers) (retired : left = [])
    (high : 2 ≤ run.check.observed.seen.count)
    (beforeWithdrawal : run.poll.observed.source < run.poll.observed.older.length + 1) :
    run.poll.observed.seen = true := by
  have lower := run.flag_source_after_arm legal positive retired high
  simpa using run.poll.observed.origin lower beforeWithdrawal

/-- A false poll following a high check can source only a later flag write.
For this wait the first later flag write is the caller's withdrawal. -/
theorem SCHandshake.false_poll_after_withdrawal {epochCheck : EpochRead workers history}
    (run : SCHandshake epochCheck)
    (legal : Trace workers left count history) (positive : 0 < workers) (retired : left = [])
    (high : 2 ≤ run.check.observed.seen.count) (noFlag : run.poll.observed.seen = false) :
    run.poll.observed.older.length + 1 ≤ run.poll.observed.source := by
  by_cases inside : run.poll.observed.source < run.poll.observed.older.length + 1
  · rw [run.final_poll_armed legal positive retired high inside] at noFlag
    contradiction
  · omega

end ParallelPool.JoinWake
