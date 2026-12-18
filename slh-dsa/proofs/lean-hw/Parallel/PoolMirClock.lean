import Parallel.PoolRetirementProgress
import Parallel.PoolCallerLease

namespace ParallelPool.Lease.Worker

/-- Each nonempty entry identifies a scheduled helper, the label from the
compiled control graph, and the destination block. Other threads may run
between any two entries. -/
abbrev MirLog (workers : Nat) := Nat → Option (Fin workers × Action × Nat)

def MirLog.pc (log : MirLog workers) : Nat → Fin workers → Nat
  | 0 => fun _ => 0
  | t+1 => fun w => match log t with
    | none => log.pc t w
    | some (actor,_,dest) => if w = actor then dest else log.pc t w

def MirLog.Follows (log : MirLog workers) (graph : List Edge) : Prop :=
  ∀ t w a dest, log t = some (w,a,dest) → (log.pc t w,a,dest) ∈ graph

def MirLog.snapshot (log : MirLog workers) : Nat → Snapshot workers
  | 0 => Snapshot.start workers
  | t+1 => match log t with
    | none => log.snapshot t
    | some (w,a,dest) => (log.snapshot t).advance w a dest

theorem MirLog.block (log : MirLog workers) (t : Nat) (w : Fin workers) :
    ((log.snapshot t).control w).1 = log.pc t w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases e : log t with
    | none => simpa [MirLog.snapshot,MirLog.pc,e] using ih
    | some ev =>
      obtain ⟨actor,a,dest⟩ := ev
      by_cases same : w = actor
      · subst actor
        simp [MirLog.snapshot,MirLog.pc,e,Snapshot.advance_block]
      · simpa [MirLog.snapshot,MirLog.pc,e,Snapshot.advance_block,same] using ih

theorem MirLog.edge (log : MirLog workers) (path : log.Follows graph)
    (atTime : log t = some (w,a,dest)) :
    SnapshotStep graph (log.snapshot t) w a (log.snapshot (t+1)) := by
  have inGraph := path t w a dest atTime
  rw [← log.block] at inGraph
  simpa [MirLog.snapshot,atTime,Snapshot.advance] using (SnapshotStep.edge inGraph :
    SnapshotStep graph (log.snapshot t) w a ((log.snapshot t).advance w a dest))

theorem MirLog.clock (log : MirLog workers) (path : log.Follows graph) :
    WorkerClock graph log.snapshot := by
  refine ⟨rfl,?_⟩
  intro t
  cases e : log t with
  | none => exact Or.inl (by simp [MirLog.snapshot,e])
  | some ev =>
    obtain ⟨w,a,dest⟩ := ev
    exact Or.inr ⟨w,a,log.edge path e⟩

/-- A copy or successful return in the projected clock comes from the
same actor and label in the original log. Stuttering cannot create one. -/
theorem MirLog.callback_edge (log : MirLog workers) (path : log.Follows graph)
    (checked : check graph cert = true) (kind : a = .copy ∨ a = .ok)
    (step : SnapshotStep graph (log.snapshot t) w a (log.snapshot (t+1))) :
    ∃ dest, log t = some (w,a,dest) := by
  have legal := step.legal checked ((log.clock path).history t)
  have moved : next ((log.snapshot t).control w).2 a ≠ ((log.snapshot t).control w).2 := by
    rcases kind with rfl | rfl <;> cases ph : ((log.snapshot t).control w).2 <;> simp_all [next]
  have actual := step.actor
  cases eq : log t with
  | none => exact False.elim (moved (by simpa [MirLog.snapshot,eq] using actual.symm))
  | some ev =>
    obtain ⟨actor,b,dest⟩ := ev
    have raw := log.edge path eq
    by_cases same : w = actor
    · subst actor
      have equal := actual.symm.trans raw.actor
      have label : a = b := by
        rcases kind with rfl | rfl <;> cases ph : ((log.snapshot t).control w).2 <;>
          cases b <;> simp_all [next]
      exact ⟨dest,by rw [label]⟩
    · exact False.elim (moved (actual.symm.trans (congrArg Prod.snd (raw.other same))))

end ParallelPool.Lease.Worker

namespace ParallelPool.Lease.Caller

abbrev MirLog := Nat → Option (Action × Nat)

def MirLog.state (log : MirLog) (start : Nat) : Nat → Nat × Phase
  | 0 => (start,.owns)
  | t+1 => match log t with
    | none => log.state start t
    | some (a,dest) => (dest,next (log.state start t).2 a)

theorem MirLog.clock (log : MirLog) (start : Nat) (graph : List Edge)
    (path : ∀ t a dest, log t = some (a,dest) → ((log.state start t).1,a,dest) ∈ graph)
    (onCall : ∀ t dest, log t = some (.call,dest) → returned t) :
    Clock start graph (log.state start) returned := by
  refine ⟨rfl,?_⟩
  intro t
  cases eq : log t with
  | none => exact Or.inl (by simp [MirLog.state,eq])
  | some ev =>
    obtain ⟨a,dest⟩ := ev
    refine Or.inr ⟨a,dest,path _ _ _ eq,by simp [MirLog.state,eq],?_⟩
    rintro rfl
    exact onCall _ _ eq

end ParallelPool.Lease.Caller
