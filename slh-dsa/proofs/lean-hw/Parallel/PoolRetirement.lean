import Parallel.PoolWorkerLease
import Parallel.PoolBorrow

namespace ParallelPool.Lease.Worker
open Borrow

private def emit (worker : Nat) : Action → Option Modification
  | .markFailed => some (.flagPanic worker)
  | .decrement => some (.decrement worker)
  | _ => none

private def workerOf : Modification → Nat
  | .flagPanic worker | .decrement worker => worker

private def updateWord (word : Nat) : Action → Nat
  | .markFailed => word ||| 1
  | .decrement => word - 2
  | _ => word

abbrev WorkerState := Nat × Phase

private def move {n : Nat} (workers : Fin n → WorkerState) (who : Fin n) (action : Action)
    (dest : Nat) (w : Fin n) : WorkerState :=
  if w = who then (dest,next (workers w).2 action) else workers w

structure Snapshot (workers : Nat) where
  control : Fin workers → WorkerState
  word : Nat
  modifications : List Modification

def Snapshot.start (workers : Nat) : Snapshot workers := ⟨fun _ => (0,.waiting),2*workers,[]⟩

/-- Apply the effects of one MIR control-flow edge to the dispatched pool. -/
def Snapshot.advance (s : Snapshot workers) (w : Fin workers) (a : Action) (dest : Nat) :
    Snapshot workers := ⟨move s.control w a dest,updateWord s.word a,
      (emit w.val a).toList ++ s.modifications⟩

theorem Snapshot.advance_block (s : Snapshot workers) (w actor : Fin workers) (a : Action) (dest : Nat) :
    ((s.advance actor a dest).control w).1 = if w = actor then dest else (s.control w).1 := by
  by_cases same : w = actor <;> simp [advance,move,same]

/-- A single tagged edge in the checked worker control graph. -/
inductive SnapshotStep (graph : List Edge) {workers : Nat} :
    Snapshot workers → Fin workers → Action → Snapshot workers → Prop where
  | edge (edge : ((state.control who).1,action,dest) ∈ graph) :
      SnapshotStep graph state who action
        ⟨move state.control who action dest,updateWord state.word action,
          (emit who.val action).toList ++ state.modifications⟩

theorem SnapshotStep.actor {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after) :
    (after.control who).2 = next (before.control who).2 action := by
  cases step; simp [move]

theorem SnapshotStep.other {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after) (different : w ≠ who) :
    after.control w = before.control w := by
  cases step; simp [move,different]

theorem SnapshotStep.keeps_counter {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after)
    (noFlag : action ≠ .markFailed) (noDecrement : action ≠ .decrement) :
    after.word = before.word ∧ after.modifications = before.modifications := by
  cases step; cases action <;> simp_all [updateWord,emit]

theorem SnapshotStep.counter_history {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after) :
    after.modifications = before.modifications ∨
      ∃ modification, after.modifications = modification :: before.modifications := by
  cases step
  cases action <;> simp [emit]

/-- An epoch contains one invocation per issued slot. Its global event
order projects to each invocation's MIR control flow and to the packed
counter's modification order, with the newest modification first. -/
inductive Interleaving (graph : List Edge) (workers : Nat) :
    (Fin workers → WorkerState) → Nat → List Modification → Prop where
  | start : Interleaving graph workers (fun _ => (0,.waiting)) (2*workers) []
  | step (run : Interleaving graph workers state word mods) (who : Fin workers)
      (edge : ((state who).1,action,dest) ∈ graph) :
      Interleaving graph workers (move state who action dest) (updateWord word action)
        ((emit who.val action).toList ++ mods)

theorem SnapshotStep.extend {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after)
    (run : Interleaving graph workers before.control before.word before.modifications) :
    Interleaving graph workers after.control after.word after.modifications := by
  cases step with | edge which => exact .step run who which

theorem Interleaving.local_history (run : Interleaving graph workers state word mods) (w : Fin workers) :
    ∃ hist, Walk graph (state w).1 (state w).2 hist ∧
      mods.filter (fun m => workerOf m == w.val) = hist.filterMap (emit w.val) := by
  induction run with
  | start => exact ⟨[],.start,rfl⟩
  | @step state word mods action dest run who edge ih =>
    obtain ⟨hist,path,same⟩ := ih
    by_cases acts : w = who
    · subst who
      refine ⟨action::hist,by simpa [move] using Walk.step path edge,?_⟩
      rw [List.filter_append,same,List.filterMap_cons]
      cases action <;> simp [emit,workerOf]
    · refine ⟨hist,by simpa [move,acts] using path,?_⟩
      have other : who.val ≠ w.val := fun eq => acts (Fin.ext eq.symm)
      rw [List.filter_append,same]
      cases action <;> simp [emit,workerOf,other]

theorem SnapshotStep.legal {before after : Snapshot workers}
    (step : SnapshotStep graph before who action after) (checked : check graph certificate = true)
    (run : Interleaving graph workers before.control before.word before.modifications) :
    next (before.control who).2 action ≠ .bad := by
  obtain ⟨_,path,_⟩ := run.local_history who
  cases step with | edge edge => exact (all_paths checked (.step path edge)).2.1

private def active : Phase → Bool
  | .retired .. | .finished .. => false
  | _ => true

private theorem failure_active {p : Phase} (valid : next p .markFailed ≠ .bad) :
    active p = true := by cases p <;> simp_all [next,active]

private theorem before_decrement {p : Phase} (valid : next p .decrement ≠ .bad) :
    active p = true := by cases p <;> simp_all [next,active]

private theorem after_decrement {p : Phase} (valid : next p .decrement ≠ .bad) :
    active (next p .decrement) = false := by cases p <;> simp_all [next,active]

private theorem stays_active {p : Phase} {action : Action} (valid : next p action ≠ .bad)
    (other : action ≠ .decrement) : active (next p action) = active p := by
  cases p <;> cases action <;> simp_all [next,active]

private theorem erase_split {xs : List Nat} {w : Nat} (unique : xs.Nodup) (live : w ∈ xs) :
    ∃ p q, xs = p ++ w :: q ∧ xs.erase w = p ++ q := by
  obtain ⟨p,q,eq⟩ := List.append_of_mem live
  have absent : w ∉ p := by
    rw [eq,List.nodup_append] at unique
    exact fun mem => unique.2.2 w mem w (by simp) rfl
  exact ⟨p,q,eq,by rw [eq,List.erase_append_right _ absent,List.erase_cons_head]⟩

/-- The checked worker control paths imply a legal packed-counter trace.
Every outstanding entry corresponds to a particular live issued slot. -/
theorem Interleaving.counter_trace (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) :
    ∃ left, Trace workers left word mods ∧ left.Nodup ∧
      (∀ w ∈ left, w < workers) ∧
      ∀ w : Fin workers, w.val ∈ left ↔ active (state w).2 = true := by
  induction run with
  | start => exact ⟨List.range workers,.reset,List.nodup_range,
      fun w member => List.mem_range.mp member,fun w => by simp [active,w.isLt]⟩
  | @step state word mods action dest run who edge ih =>
    obtain ⟨left,trace,unique,bounds,live⟩ := ih
    obtain ⟨hist,path,_⟩ := run.local_history who
    have valid := (all_paths checked (.step path edge)).2.1
    have unchanged : action ≠ .decrement →
        ∀ w : Fin workers, w.val ∈ left ↔ active (move state who action dest w).2 = true := by
      intro different w
      by_cases actor : w = who
      · subst w
        rw [live who,show move state who action dest who = (dest,next (state who).2 action) by simp [move]]
        rw [stays_active valid different]
      · simpa [move,actor] using live w
    by_cases decrement : action = .decrement
    · subst action
      have wasLive := (live who).mpr (before_decrement valid)
      obtain ⟨p,q,split,erased⟩ := erase_split unique wasLive
      refine ⟨left.erase who.val,?_,unique.erase _,fun w member => bounds w (List.mem_of_mem_erase member),?_⟩
      · rw [erased]
        exact .retire (split ▸ trace)
      · intro w
        by_cases actor : w = who
        · subst w
          simp [unique.not_mem_erase,move,after_decrement valid]
        · have diff : w.val ≠ who.val := fun eq => actor (Fin.ext eq)
          simpa [List.mem_erase_of_ne diff,move,actor] using live w
    · refine ⟨left,?_,unique,bounds,unchanged decrement⟩
      by_cases flagged : action = .markFailed
      · subst action
        have member := (live who).mpr (failure_active valid)
        obtain ⟨p,q,split⟩ := List.append_of_mem member
        rw [split]
        exact .flag (split ▸ trace)
      · cases action <;> simp_all [emit,updateWord]

private theorem Interleaving.assigned (run : Interleaving graph workers state word mods)
    (member : modification ∈ mods) : workerOf modification < workers := by
  induction run with
  | start => simp at member
  | @step state word mods action dest run who edge ih =>
    rcases List.mem_append.mp member with emitted | older
    · cases action <;> simp [emit] at emitted
      all_goals subst modification; exact who.isLt
    · exact ih older

private theorem trace_word_bound (trace : Trace workers left word mods) : word ≤ 2*workers+1 := by
  induction trace with
  | reset => omega
  | @flag _ _ _ count _ _ ih =>
    have half := Nat.or_div_two (a := count) (b := 1)
    simp only [Nat.reduceDiv, Nat.or_zero] at half
    omega
  | retire _ ih => omega

/-- The modeled word fits any target whose reset plus failure bit fits. -/
theorem Interleaving.word_fits (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods)
    (fit : 2*workers+1 < 2^bits) : word < 2^bits := by
  obtain ⟨_,legal,_⟩ := run.counter_trace checked
  exact Nat.lt_of_le_of_lt (trace_word_bound legal) fit

theorem Interleaving.decrement_safe (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (who : Fin workers)
    (edge : ((state who).1,.decrement,dest) ∈ graph) : 2 ≤ word := by
  obtain ⟨hist,path,_⟩ := run.local_history who
  have valid := (all_paths checked (.step path edge)).2.1
  obtain ⟨left,legal,_,_,live⟩ := run.counter_trace checked
  have nonempty := List.length_pos_of_mem ((live who).mpr (before_decrement valid))
  have packing := legal.count_workers
  omega

/-- The successful worker RMW on either scalar target preserves the panic bit,
and the old-word comparison selects precisely the last worker. A failed
PowerPC64 reservation attempt does not linearize this edge. -/
theorem Interleaving.native_decrement (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (who : Fin workers)
    (edge : ((state who).1,.decrement,dest) ∈ graph)
    (fit : 2*workers+1 < 2^bits) :
    let old : BitVec bits := BitVec.ofNat bits word
    let intel := old + -(2 : BitVec bits)
    let power := old - (2 : BitVec bits)
    intel = power ∧ power.toNat = word - 2 ∧ power.toNat % 2 = word % 2 ∧
      (old.toNat < 4 ↔ word / 2 = 1) := by
  have bound := run.word_fits checked fit
  have positive := run.decrement_safe checked who edge
  have old : (BitVec.ofNat bits word).toNat = word := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have two : (2 : BitVec bits).toNat = 2 := by
    change 2 % 2^bits = 2
    exact Nat.mod_eq_of_lt (by omega)
  have ordered : (2 : BitVec bits) ≤ BitVec.ofNat bits word := by
    rwa [BitVec.le_def, two, old]
  have nextWord : (BitVec.ofNat bits word - (2 : BitVec bits)).toNat = word - 2 := by
    rw [BitVec.toNat_sub_of_le ordered, old, two]
  dsimp only
  refine ⟨BitVec.add_neg_eq_sub .., nextWord, ?_, ?_⟩
  · rw [nextWord]
    omega
  · rw [old]
    omega

/-- Both native panic-report RMWs set exactly the sticky bit. The count is
unchanged even if another worker has already reported a panic. -/
theorem Interleaving.native_mark_failed (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (fit : 2*workers+1 < 2^bits) :
    let flagged := BitVec.ofNat bits word ||| (1 : BitVec bits)
    flagged.toNat = word ||| 1 ∧ flagged.toNat / 2 = word / 2 ∧ flagged.toNat % 2 = 1 := by
  have bound := run.word_fits checked fit
  have one : (1 : BitVec bits).toNat = 1 := by
    change 1 % 2^bits = 1
    exact Nat.mod_eq_of_lt (by omega)
  have old : (BitVec.ofNat bits word).toNat = word := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have flagged : (BitVec.ofNat bits word ||| (1 : BitVec bits)).toNat = word ||| 1 := by
    rw [BitVec.toNat_or, old, one]
  dsimp only
  rw [flagged]
  exact ⟨rfl, by simp only [Nat.or_div_two, Nat.reduceDiv, Nat.or_zero],
    Nat.or_mod_two_eq_one.mpr (.inr (by decide))⟩

/-- A low counter at this snapshot already accounts for every helper. -/
theorem Interleaving.retired_at (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (low : word < 2) (w : Fin workers) :
    ∃ cleanup scrubbed, (state w).2 = .retired cleanup scrubbed ∨ (state w).2 = .finished cleanup scrubbed := by
  obtain ⟨left,legal,_,_,live⟩ := run.counter_trace checked
  have packing := legal.count_workers
  have empty : left = [] := List.length_eq_zero_iff.mp (by omega)
  have noWork : active (state w).2 ≠ true := by
    intro active
    simpa [empty] using (live w).mpr active
  cases phase : (state w).2 <;> simp_all [active]

/-- Once every issued invocation has retired, the projected history is
terminal. Its panic markers are exactly the workers that caught a panic,
irrespective of how their payload cleanup completed. -/
theorem Interleaving.completed (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (cleanup : Fin workers → Option Bool)
    (finished : ∀ w, ∃ scrubbed, (state w).2 = .retired (cleanup w) scrubbed ∨
      (state w).2 = .finished (cleanup w) scrubbed) :
    Trace workers [] word mods ∧
      ∀ w : Fin workers, .flagPanic w.val ∈ mods ↔ (cleanup w).isSome = true := by
  obtain ⟨left,trace,_,bounds,live⟩ := run.counter_trace checked
  have noLive : left = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w member
    let index : Fin workers := ⟨w,bounds w member⟩
    have still := (live index).mp member
    obtain ⟨scrubbed,retired | returned⟩ := finished index
    · simp [retired,active] at still
    · simp [returned,active] at still
  refine ⟨noLive ▸ trace,?_⟩
  intro w
  obtain ⟨hist,path,localLog⟩ := run.local_history w
  have flags : .flagPanic w.val ∈ mods ↔ .markFailed ∈ hist := by
    have selected : .flagPanic w.val ∈ mods ↔
        .flagPanic w.val ∈ mods.filter (fun m => workerOf m == w.val) := by simp [workerOf]
    rw [selected,localLog,List.mem_filterMap]
    constructor
    · rintro ⟨a,member,flag⟩
      cases a <;> simp_all [emit]
    · intro member
      exact ⟨.markFailed,member,rfl⟩
  have order := (all_paths checked path).2.2
  rw [flags,← show Action.markFailed ∈ hist.filter (· != .other) ↔ .markFailed ∈ hist by simp,order]
  obtain ⟨scrubbed,retired | returned⟩ := finished w
  · cases outcome : cleanup w with
    | none => cases scrubbed <;> simp [retired,outcome,events,resultEvents,callbackEvents]
    | some second => cases second <;> cases scrubbed <;> simp [retired,outcome,events,resultEvents,callbackEvents]
  · cases outcome : cleanup w with
    | none => cases scrubbed <;> simp [returned,outcome,events,resultEvents,callbackEvents]
    | some second => cases second <;> cases scrubbed <;> simp [returned,outcome,events,resultEvents,callbackEvents]

/-- Decode a completed dispatch at its first low observation, including
which helpers panicked and whether payload cleanup itself panicked. -/
theorem Interleaving.low_outcomes (checked : check graph certificate = true)
    (run : Interleaving graph workers state word mods) (low : word < 2) :
    ∃ cleanup : Fin workers → Option Bool,
      (∀ w, ∃ scrubbed, (state w).2 = .retired (cleanup w) scrubbed ∨
        (state w).2 = .finished (cleanup w) scrubbed) ∧
      (∀ w, .flagPanic w.val ∈ mods ↔ (cleanup w).isSome = true) ∧
      (word = 1 ↔ ∃ w, (cleanup w).isSome = true) := by
  classical
  let outcome := fun w => (run.retired_at checked low w).choose
  have done := fun w => (run.retired_at checked low w).choose_spec
  obtain ⟨legal,flags⟩ := run.completed checked outcome done
  refine ⟨outcome,done,flags,?_⟩
  constructor
  · intro failed
    obtain ⟨i,flag⟩ := (panic_bit legal).mp (by omega)
    let w : Fin workers := ⟨i,run.assigned flag⟩
    exact ⟨w,(flags w).mp flag⟩
  · rintro ⟨w,failed⟩
    have odd := (panic_bit legal).mpr ⟨w.val,(flags w).mpr failed⟩
    omega

/-- The current dispatch's normal retirement history obtained from the
worker-event projection. Stop a helper at its decrement or its return:
a caller can join before the last worker finishes notifying. -/
structure NormalRetirement (workers word : Nat) (mods : List Modification) : Prop where
  observed : ∃ graph certificate state, check graph certificate = true ∧
    Interleaving graph workers state word mods ∧
    ∀ w, ∃ scrubbed, (state w).2 = .retired none scrubbed ∨ (state w).2 = .finished none scrubbed

theorem NormalRetirement.exact_history (observed : NormalRetirement workers word mods) :
    Trace workers [] word mods ∧ ¬∃ w, .flagPanic w ∈ mods := by
  obtain ⟨graph,certificate,state,checked,run,finished⟩ := observed.observed
  obtain ⟨legal,flags⟩ := run.completed checked (fun _ => none) finished
  refine ⟨legal,?_⟩
  rintro ⟨w,failed⟩
  let index : Fin workers := ⟨w,run.assigned failed⟩
  exact Bool.noConfusion ((flags index).mp failed)

end ParallelPool.Lease.Worker
