import Parallel.PoolJoinWake

namespace ParallelPool.JoinWake
open Borrow

variable {Ev : Type}

inductive CounterAccess where
  | write (index : Nat)
  | read (source : Nat)

/-- Event projection for the one completion counter. Coordinates of reads
are their reads-from indices. Mutex edges are tagged with the mutex
identity. All three coherence rules concern this same counter. -/
structure CounterOrder (Ev : Type) where
  access : Ev → Option CounterAccess
  hb : Ev → Ev → Prop
  sequenced : Ev → Ev → Prop
  mutexEdge : Nat → Ev → Ev → Prop
  busyEdge : Nat → Ev → Ev → Prop
  seqHB : ∀ {a b}, sequenced a b → hb a b
  mutexHB : ∀ {lock a b}, mutexEdge lock a b → hb a b
  busyHB : ∀ {busy a b}, busyEdge busy a b → hb a b
  trans : ∀ {a b c}, hb a b → hb b c → hb a c
  writeRead : ∀ {a b i j}, access a = some (.write i) → access b = some (.read j) →
    hb a b → i ≤ j
  readWrite : ∀ {a b i j}, access a = some (.read i) → access b = some (.write j) →
    hb a b → i < j
  readRead : ∀ {a b i j}, access a = some (.read i) → access b = some (.read j) →
    hb a b → i ≤ j

/-- A sequence of successful handoffs of the same mutex. Each intervening
holder unlocks after it acquired the mutex. -/
inductive MutexChain (order : CounterOrder Ev) (lock : Nat) : Ev → Ev → Prop where
  | direct (edge : order.mutexEdge lock release acquire) : MutexChain order lock release acquire
  | through (take : order.mutexEdge lock release acquire) (hold : order.sequenced acquire next) :
      MutexChain order lock next endAcquire → MutexChain order lock release endAcquire

theorem MutexChain.ordered {order : CounterOrder Ev} (chain : MutexChain order lock release acquire) :
    order.hb release acquire := by
  induction chain with
  | direct edge => exact order.mutexHB edge
  | through take hold _ later => exact order.trans (order.trans (order.mutexHB take) (order.seqHB hold)) later

/-- The next owner reads the release of this dispatch's busy flag with its
successful acquire CAS before issuing the next counter reset. -/
structure NextCounterReset (order : CounterOrder Ev) (load : Ev) (index : Nat) where
  busy : Nat
  release : Ev
  claim : Ev
  reset : Ev
  resetAt : order.access reset = some (.write index)
  priorOwner : order.sequenced load release
  handoff : order.busyEdge busy release claim
  nextOwner : order.sequenced claim reset

theorem NextCounterReset.ordered {order : CounterOrder Ev} (next : NextCounterReset order load index) :
    order.hb load next.reset :=
  order.trans (order.seqHB next.priorOwner)
    (order.trans (order.busyHB next.handoff) (order.seqHB next.nextOwner))

/-- The dispatch's own reset precedes its read. The next owner resets
the counter after this caller's read, or this dispatch ends the history. -/
structure EpochRead (workers : Nat) (history : List Modification) where
  read : ReadWindow (counterWindow workers history)
  TraceEvent : Type
  order : CounterOrder TraceEvent
  reset : TraceEvent
  load : TraceEvent
  resetAt : order.access reset = some (.write read.older.length)
  readAt : order.access load = some (.read read.source)
  afterReset : order.sequenced reset load
  ends : read.later = [] ∨ Nonempty
    (NextCounterReset order load (read.older.length + (counterWindow workers history).length))

theorem EpochRead.lower (obs : EpochRead workers history) : obs.read.older.length ≤ obs.read.source :=
  obs.order.writeRead obs.resetAt obs.readAt (obs.order.seqHB obs.afterReset)

theorem EpochRead.upper (obs : EpochRead workers history) :
    obs.read.source < obs.read.older.length + (counterWindow workers history).length := by
  rcases obs.ends with last | witness
  · have ⟨valid,_⟩ := List.getElem?_eq_some_iff.mp obs.read.rf
    simpa [last] using valid
  · obtain ⟨next⟩ := witness
    exact obs.order.readWrite obs.readAt next.resetAt next.ordered

/-- The final decrement and releasing the notifier's guard are sequenced
on its thread. The caller's acquisition of that mutex precedes its
counter load. The mutex history may include intermediate holders. -/
structure LockedObservation (observation : EpochRead workers history) where
  doneLock : Nat
  retire : observation.TraceEvent
  unlock : observation.TraceEvent
  acquire : observation.TraceEvent
  retiredAt : observation.order.access retire =
    some (.write (observation.read.older.length + (counterWindow workers history).length - 1))
  notifySequence : observation.order.sequenced retire unlock
  handoff : MutexChain observation.order doneLock unlock acquire
  callerSequence : observation.order.sequenced acquire observation.load

theorem LockedObservation.source_after_retirement {observation : EpochRead workers history}
    (obs : LockedObservation observation) :
    observation.read.older.length + (counterWindow workers history).length - 1 ≤ observation.read.source :=
  observation.order.writeRead obs.retiredAt observation.readAt
    (observation.order.trans (observation.order.seqHB obs.notifySequence)
      (observation.order.trans obs.handoff.ordered (observation.order.seqHB obs.callerSequence)))

theorem LockedObservation.observes_retirement {observation : EpochRead workers history}
    (obs : LockedObservation observation)
    (legal : Trace workers left count history) (positive : 0 < workers) (done : left = []) :
    observation.read.seen = ⟨count,history⟩ :=
  observes_final_decrement legal positive done observation.read
    obs.source_after_retirement observation.upper

theorem LockedObservation.low {observation : EpochRead workers history}
    (obs : LockedObservation observation)
    (legal : Trace workers left count history) (positive : 0 < workers) (done : left = []) :
    observation.read.seen.count < 2 := by
  rw [obs.observes_retirement legal positive done]
  obtain ⟨_,_,_,_,_,_,small,packed⟩ := last_decrement legal positive done
  change count < 2
  omega

/-- The inner recheck and the outer acquire belong to the same reset and
are sequenced on the caller through withdrawal of the wait flag. -/
structure OuterObservation (inner outer : EpochRead workers history) where
  withdraw : inner.TraceEvent
  acquire : inner.TraceEvent
  resetOuter : inner.order.access inner.reset = some (.write outer.read.older.length)
  outerAt : inner.order.access acquire = some (.read outer.read.source)
  innerSequence : inner.order.sequenced inner.load withdraw
  outerSequence : inner.order.sequenced withdraw acquire

theorem OuterObservation.same_reset {inner outer : EpochRead workers history}
    (obs : OuterObservation inner outer) : outer.read.older.length = inner.read.older.length :=
  CounterAccess.write.inj (Option.some.inj (obs.resetOuter.symm.trans inner.resetAt))

theorem OuterObservation.read_order {inner outer : EpochRead workers history}
    (obs : OuterObservation inner outer) : inner.read.source ≤ outer.read.source :=
  inner.order.readRead inner.readAt obs.outerAt
    (inner.order.trans (inner.order.seqHB obs.innerSequence) (inner.order.seqHB obs.outerSequence))

end ParallelPool.JoinWake
