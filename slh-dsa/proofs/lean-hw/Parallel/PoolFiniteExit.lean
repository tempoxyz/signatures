import Parallel.PoolGuardExit
import Parallel.PoolPackedLog

namespace ParallelPool.Lease.Worker
open Borrow

/-- No helper can change the packed counter after the first low sample,
including a failed dispatch with a pending notification. -/
theorem WorkerClock.stable_after_low {trace : Nat → Snapshot workers} (clock : WorkerClock graph trace) (checked : check graph cert = true)
    (low : (trace t).word < 2) (later : t ≤ u) :
    (trace u).word = (trace t).word ∧ (trace u).modifications = (trace t).modifications := by
  obtain ⟨_,first,_⟩ := (clock.history t).counter_trace checked
  obtain ⟨_,last,_⟩ := (clock.history u).counter_trace checked
  have window := counterWindow_prefix (n := workers) (clock.modifications_suffix later)
  have terminal := terminal_sample last _ (window.subset first.sample_in_window) low
  exact ⟨terminal.2.1.symm,terminal.2.2.symm⟩

/-- A single comparison at a low snapshot suffices for every per-write
observation, both before the join and on its stuttering or notifying suffix. -/
theorem WorkerClock.writes_at_low {trace : Nat → Snapshot workers} (clock : WorkerClock graph trace)
    (checked : check graph cert = true) (low : (trace t).word < 2) :
    WritesMatch trace (trace t).modifications := by
  intro u m added
  by_cases after : t ≤ u
  · have fixed := (clock.stable_after_low checked low after).2
    have nextFixed := (clock.stable_after_low checked low (Nat.le_trans after (Nat.le_succ _))).2
    rw [fixed,nextFixed] at added
    have absurd := congrArg List.length added
    simp at absurd
  · obtain ⟨rest,eq⟩ := clock.modifications_suffix (show u+1 ≤ t by omega)
    rw [←eq,added,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp

/-- A completed non-unwinding guard supplies the zero branch. Matching the
finite list of emitted RMWs to the observed epoch at this one cut supplies
the worker-clock write history and the bound on the acquire's source. -/
theorem WorkerClock.finite_exit {epochs : (e : Nat) → Epoch e} (co : Coherent epochs)
    {trace : Nat → Snapshot (epochs e).workers} (clock : WorkerClock graph trace)
    (checked : check graph cert = true) (t : Nat)
    (record : (trace t).modifications = (epochs e).modifications)
    (exit : ParallelPool.GuardExit.NormalExit (epochs e).counter.seen.count) :
    WritesMatch trace (epochs e).modifications ∧
    (epochs e).counter.source < (epochs e).counter.older.length +
      (counterWindow (epochs e).workers (trace t).modifications).length ∧
    (epochs e).counter.seen.count = 0 := by
  obtain ⟨lo,hi⟩ := coherent_counter_bounds epochs co e
  have zero := exit.zero
  have inside := (epochs e).counter.origin lo hi
  have localRead : (epochs e).counter.seen ∈ counterWindow (epochs e).workers (trace t).modifications := by
    simpa only [record] using inside
  obtain ⟨_,legal,_⟩ := (clock.history t).counter_trace checked
  have eq := (terminal_sample legal _ localRead (by omega)).2.1
  exact ⟨record ▸ clock.writes_at_low checked (by omega : (trace t).word < 2),
    by simpa [record] using hi,zero⟩

end ParallelPool.Lease.Worker

namespace ParallelPool.Lease.Worker
open Borrow

/-- The counter history is computed from this dispatch's worker blocks. The
caller supplies its physical read source, slot observations and busy history.
No second counter execution or terminal counter value is supplied. -/
structure DispatchRecord (e : Nat) where
  workers : Nat
  graph : List Edge
  cert : Certificate
  checked : check graph cert = true
  labels : labelsExact graph = true
  blocks : BlockLog workers
  path : blocks.Follows graph
  time : Nat
  widthMinusOne : Nat
  slotBytes : Nat
  workersFit : workers ≤ slotBytes
  allocationFits : slotBytes < 2^widthMinusOne
  sourceTime : Nat
  sourceBeforeExit : sourceTime ≤ time
  older : List Sample
  later : List Sample
  guardGraph : List ParallelPool.GuardExit.Edge
  retPC : Nat
  panicPC : Nat
  exits : ParallelPool.GuardExit.Exits guardGraph retPC panicPC
  unwinding : Bool
  exitPC : Nat
  guardPath : ParallelPool.GuardExit.Path guardGraph
    (((blocks.decode graph).packed (widthMinusOne+1) sourceTime).toNat) unwinding exitPC
  completed : exitPC = retPC ∨ exitPC = panicPC
  parks : Nat → Bool
  slot : ∀ w, w < workers → ReadWindow (slotWindow e (parks w))
  ready : ∀ w (h : w < workers), if parks w then (slot w h).seen.word ≠ 1 else (slot w h).seen.word = 2
  busy : List BusyWrite
  unlocked : BusyMO e false busy

def DispatchRecord.read (r : DispatchRecord e) :
    ReadWindow (counterWindow r.workers ((r.blocks.decode r.graph).snapshot r.time).modifications) :=
  let fit : 2*r.workers+1 < 2^(r.widthMinusOne+1) := by
    have := r.workersFit
    have := r.allocationFits
    rw [Nat.pow_succ]
    omega
  (r.blocks.decode r.graph).readAt (r.blocks.decoded_path r.path r.labels) r.checked
    (r.widthMinusOne+1) fit r.time r.sourceTime r.sourceBeforeExit r.older r.later

theorem DispatchRecord.low (r : DispatchRecord e) : r.read.seen.count < 2 := by
  change ((r.blocks.decode r.graph).packed (r.widthMinusOne+1) r.sourceTime).toNat < 2
  rcases r.completed with ret | panicExit
  · have path := ret ▸ r.guardPath
    rcases r.exits.normal path with zero | ⟨one,_⟩ <;> omega
  · have one := (r.exits.panic_exit (panicExit ▸ r.guardPath)).1
    omega

noncomputable def DispatchRecord.epoch (r : DispatchRecord e) : Epoch e :=
  let history := ((r.blocks.decode r.graph).clock (r.blocks.decoded_path r.path r.labels)).history r.time
  let evidence := history.counter_trace r.checked
  { workers := r.workers, left := evidence.choose, count := ((r.blocks.decode r.graph).snapshot r.time).word,
    modifications := ((r.blocks.decode r.graph).snapshot r.time).modifications,
    legal := evidence.choose_spec.1, counter := r.read, low := r.low, parks := r.parks,
    slot := r.slot, ready := r.ready, busy := r.busy, unlocked := r.unlocked }

theorem DispatchRecord.success (r : DispatchRecord e) (ret : r.exitPC = r.retPC)
    (running : r.unwinding = false) : ParallelPool.GuardExit.NormalExit r.epoch.counter.seen.count :=
  ⟨⟨_,_,_,r.exits,running ▸ ret ▸ r.guardPath⟩⟩

end ParallelPool.Lease.Worker
