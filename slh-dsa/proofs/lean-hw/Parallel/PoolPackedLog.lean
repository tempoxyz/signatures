import Parallel.PoolBlockLog
import Parallel.PoolSlotRouting

namespace ParallelPool.Lease.Worker

/-- Machine counter replay of the actor's decoded modification, from the
relaxed reset of this generation through any number of worker steps. -/
def MirLog.packed (log : MirLog n) (bits : Nat) : Nat → BitVec bits
  | 0 => BitVec.ofNat bits n * 2
  | t+1 => match log t with
    | some (_, .decrement, _) => log.packed bits t - 2
    | some (_, .markFailed, _) => log.packed bits t ||| 1
    | _ => log.packed bits t

theorem MirLog.packed_exact (log : MirLog n) (path : log.Follows graph)
    (checked : check graph cert = true) (fit : 2*n+1 < 2^bits) (t : Nat) :
    (log.packed bits t).toNat = (log.snapshot t).word := by
  induction t with
  | zero =>
    change (BitVec.ofNat bits n * 2).toNat = 2*n
    by_cases empty : n = 0
    · simp [empty]
    · have two : (2 : BitVec bits).toNat = 2 := by
        change 2 % 2^bits = 2
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_mul,two,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^bits),
        Nat.mod_eq_of_lt (by omega : n*2 < 2^bits)]
      omega
  | succ t ih =>
    cases eq : log t with
    | none => simpa [packed,snapshot,eq] using ih
    | some ev =>
      obtain ⟨w,a,dest⟩ := ev
      have edge := path _ _ _ _ eq
      rw [←log.block] at edge
      have history := (log.clock path).history t
      have old : log.packed bits t = BitVec.ofNat bits (log.snapshot t).word := by
        simp [←ih]
      have step := log.edge path eq
      cases a with
      | markFailed =>
        have arithmetic := (history.native_mark_failed checked fit).1
        simp only [packed,snapshot,eq,old]
        exact arithmetic
      | decrement =>
        have arithmetic := (history.native_decrement checked w edge fit).2.1
        simp only [packed,snapshot,eq,old]
        exact arithmetic
      | _ =>
        have same := (step.keeps_counter (by decide) (by decide)).1
        simpa only [packed,eq,same] using ih

/-- A nonzero-size slot handle in a Vec with at most isize::MAX bytes
bounds the packed reset, including its failure bit. Covers spawn failure
and any smaller thread limit selected by the caller. -/
theorem issued_packed_bound (slots : List Slot) (canSpawn : Slot → Bool) (limit width bytes : Nat)
    (nonzero : 0 < bytes) (allocation : slots.length * bytes < 2^width) :
    2*(ParallelPool.SlotRouting.issuedSlots limit slots
      (ParallelPool.SlotRouting.spawnedSlots canSpawn slots)).length+1 < 2^(width+1) := by
  have strict := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right slots.length nonzero) allocation
  simp only [ParallelPool.SlotRouting.issuedSlots,List.length_take,Nat.pow_succ]
  omega

private theorem sample_length {s : Borrow.Sample} (mem : s ∈ Borrow.counterWindow n mods) :
    s.mods.length ≤ mods.length := by
  induction mods with
  | nil => simp [Borrow.counterWindow] at mem; subst s; simp
  | cons m ms ih =>
    simp only [Borrow.counterWindow,List.mem_append,List.mem_singleton] at mem
    rcases mem with earlier | rfl
    · exact Nat.le_trans (ih earlier) (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Every candidate reads-from sample in this generation is the counter
state of an actual prefix of the supplied execution, including the reset.
The guard may read an older value. -/
theorem WorkerClock.sample_origin {trace : Nat → Snapshot n} (clock : WorkerClock graph trace)
    (checked : check graph cert = true) (t : Nat) (s : Borrow.Sample)
    (mem : s ∈ Borrow.counterWindow n (trace t).modifications) :
    ∃ u ≤ t, s = ⟨(trace u).word,(trace u).modifications⟩ := by
  induction t with
  | zero =>
    simp [clock.starts,Snapshot.start,Borrow.counterWindow] at mem
    exact ⟨0,Nat.le_refl _,by simp [clock.starts,Snapshot.start,mem]⟩
  | succ t ih =>
    have earlier (h : s ∈ Borrow.counterWindow n (trace t).modifications) :
        ∃ u ≤ t+1, s = ⟨(trace u).word,(trace u).modifications⟩ := by
      obtain ⟨u,le,eq⟩ := ih h
      exact ⟨u,by omega,eq⟩
    rcases clock.steps t with same | ⟨_,_,step⟩
    · exact earlier (same ▸ mem)
    rcases step.counter_history with same | ⟨m,added⟩
    · exact earlier (same ▸ mem)
    obtain ⟨_,legal,_⟩ := (clock.history (t+1)).counter_trace checked
    have last := legal.sample_in_window
    have absent : (⟨(trace (t+1)).word,(trace (t+1)).modifications⟩ : Borrow.Sample) ∉
        Borrow.counterWindow n (trace t).modifications := by
      intro inside
      have bound := sample_length inside
      simp [added] at bound
      omega
    rw [added,Borrow.counterWindow,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev | eq
    · exact earlier prev
    · rw [added,Borrow.counterWindow,List.mem_append,List.mem_singleton] at last
      rw [←added] at last
      rw [←added] at eq
      exact ⟨t+1,Nat.le_refl _,eq.trans (last.resolve_left absent).symm⟩

theorem MirLog.packed_read_source (log : MirLog n) (path : log.Follows graph)
    (checked : check graph cert = true) (fit : 2*n+1 < 2^bits)
    (t : Nat) (read : Borrow.ReadWindow (Borrow.counterWindow n (log.snapshot t).modifications))
    (lower : read.older.length ≤ read.source)
    (upper : read.source < read.older.length + (Borrow.counterWindow n (log.snapshot t).modifications).length) :
    ∃ u ≤ t, (log.packed bits u).toNat = read.seen.count ∧
      (log.snapshot u).modifications = read.seen.mods := by
  obtain ⟨u,early,eq⟩ := (log.clock path).sample_origin checked t read.seen (read.origin lower upper)
  exact ⟨u,early,(log.packed_exact path checked fit u).trans (congrArg Borrow.Sample.count eq.symm),
    congrArg Borrow.Sample.mods eq.symm⟩

/-- Even a partial worker execution only appends counter writes, in order.
Histories store their newest modification first. -/
theorem WorkerClock.modifications_suffix (clock : WorkerClock graph trace) (before : t ≤ u) :
    (trace t).modifications <:+ (trace u).modifications := by
  induction before with
  | refl => exact List.suffix_rfl
  | @step u _ ih =>
    rcases clock.steps u with same | ⟨_,_,step⟩
    · rwa [same]
    rcases step.counter_history with same | ⟨m,added⟩
    · rwa [same]
    · rw [added]
      exact ih.trans ⟨[m],rfl⟩

private theorem window_length (mods : List Borrow.Modification) :
    (Borrow.counterWindow n mods).length = mods.length+1 := by
  induction mods with
  | nil => rfl
  | cons m ms ih => simp [Borrow.counterWindow,ih]

private theorem sample_index {s : Borrow.Sample} (mem : s ∈ Borrow.counterWindow n mods) :
    (Borrow.counterWindow n mods)[s.mods.length]? = some s := by
  induction mods with
  | nil => simp [Borrow.counterWindow] at mem; subst s; rfl
  | cons m ms ih =>
    rw [Borrow.counterWindow,List.mem_append,List.mem_singleton] at mem
    rw [Borrow.counterWindow]
    rcases mem with before | rfl
    · have bound := sample_length before
      rw [List.getElem?_append_left (by rw [window_length]; omega)]
      exact ih before
    · rw [List.getElem?_append_right (by simp [window_length])]
      simp [window_length]

/-- Construct the whole acquire observation from a selected source instant.
The source index counts counter modifications, so equal bit patterns at
different writes are distinguished. Reset is index zero. -/
def MirLog.readAt (log : MirLog n) (path : log.Follows graph) (checked : check graph cert = true)
    (bits : Nat) (fit : 2*n+1 < 2^bits) (t u : Nat) (before : u ≤ t)
    (older later : List Borrow.Sample) :
    Borrow.ReadWindow (Borrow.counterWindow n (log.snapshot t).modifications) where
  older := older
  later := later
  source := older.length + (log.snapshot u).modifications.length
  seen := ⟨(log.packed bits u).toNat,(log.snapshot u).modifications⟩
  rf := by
    have clock := log.clock path
    obtain ⟨_,legal,_⟩ := (clock.history u).counter_trace checked
    have window := Borrow.counterWindow_prefix (n := n) (clock.modifications_suffix before)
    have seen := window.subset legal.sample_in_window
    have bound : (log.snapshot u).modifications.length ≤ (log.snapshot t).modifications.length := sample_length seen
    rw [List.getElem?_append_left (by simp only [List.length_append,window_length]; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      log.packed_exact path checked fit]
    exact sample_index seen

private theorem index_length {s : Borrow.Sample} {i : Nat}
    (atIndex : (Borrow.counterWindow n mods)[i]? = some s) : s.mods.length = i := by
  induction mods with
  | nil =>
    cases i <;> simp [Borrow.counterWindow] at atIndex
    subst s
    rfl
  | cons m ms ih =>
    rw [Borrow.counterWindow] at atIndex
    by_cases earlier : i < (Borrow.counterWindow n ms).length
    · rw [List.getElem?_append_left earlier] at atIndex
      exact ih atIndex
    have lo := Nat.le_of_not_gt earlier
    have len := (List.getElem?_eq_some_iff.mp atIndex).1
    simp [window_length] at lo len
    have eq : i = ms.length+1 := by omega
    subst i
    rw [List.getElem?_append_right (by simp [window_length])] at atIndex
    simp [window_length] at atIndex
    subst s
    rfl

/-- Reconstruction from a source instant covers every in-window acquire,
including its original modification-order index and its complete sample. -/
theorem MirLog.readAt_complete (log : MirLog n) (path : log.Follows graph)
    (checked : check graph cert = true) (fit : 2*n+1 < 2^bits) (t : Nat)
    (read : Borrow.ReadWindow (Borrow.counterWindow n (log.snapshot t).modifications))
    (lower : read.older.length ≤ read.source)
    (upper : read.source < read.older.length + (Borrow.counterWindow n (log.snapshot t).modifications).length) :
    ∃ u, ∃ before : u ≤ t, log.readAt path checked bits fit t u before read.older read.later = read := by
  obtain ⟨u,before,value,history⟩ := log.packed_read_source path checked fit t read lower upper
  have idx := read.rf
  rw [List.getElem?_append_left (by simpa using upper),List.getElem?_append_right lower] at idx
  have offset := index_length idx
  refine ⟨u,before,?_⟩
  cases read with
  | mk older later source seen rf =>
    cases seen with
    | mk count mods =>
      simp only at value history offset lower
      have pos : older.length + (log.snapshot u).modifications.length = source := by rw [history,offset]; omega
      simpa [readAt,value,history] using (show older.length + mods.length = source by simpa [history] using pos)

end ParallelPool.Lease.Worker
