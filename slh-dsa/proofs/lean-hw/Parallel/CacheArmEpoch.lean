import Parallel.CacheArmGuardWindow
import Parallel.CacheArmTickets
import Parallel.CacheArmReadback
import Parallel.CacheEpochMemory
import Parallel.PoolSlotRouting

namespace CacheopsRust.cache.parallelSign
open ParallelCached.RC11 ParallelCached.ArmReadback ParallelPool.Borrow CachePoolHeap

private theorem remaining_bound (h : Trace n left count history) : ∀ w∈left, w<n := by
  induction h with
  | reset => exact fun _ => List.mem_range.mp
  | flag _ ih => exact ih
  | retire _ ih =>
    intro w hw
    exact ih w (by simpa only [List.mem_append, List.mem_cons] using
      (List.mem_append.mp hw).imp id Or.inr)

private theorem final_head {g : Candidate E} (run : Retirement g history final) :
    history.head?=some final := by cases run <;> rfl

/-- For a positive claimed epoch the word with fewer than two remaining
    units came from a particular assigned helper's decrement. -/
theorem epoch_final_helper (epochs : (e : Nat) → Epoch e) (e : Nat)
    (co : Coherent epochs) (positive : 0<(epochs e).workers) (event : Modification → E)
    {g : Candidate E}
    (run : Retirement g (((epochs e).counter.seen.mods.map event) ++ [reset]) final) :
    ∃ w : Fin (epochs e).workers, final=event (.decrement w) := by
  obtain ⟨lo,hi⟩ := coherent_counter_bounds epochs co e
  obtain ⟨done,_,history⟩ := terminal_sample (epochs e).legal _ ((epochs e).counter.origin lo hi) (epochs e).low
  obtain ⟨w,prior,_,eq,legal,_⟩ := last_decrement (epochs e).legal positive done
  have bound := remaining_bound legal w (List.mem_singleton_self w)
  have head := final_head run
  rw [history,eq] at head
  exact ⟨⟨w,bound⟩,(Option.some.inj head).symm⟩

/-- Supply a native modification order for the counter, distinct helper
    threads, their decoded release instructions and the guard acquire.
    The final slot and each helper's position then follow from the epoch. -/
theorem epoch_arm_guard {src : ParallelCached.RC11.Events E} (p : Projection src)
    (epochs : (e : Nat) → Epoch e) (e : Nat) (event : Modification → E) (reset final join : E)
    (run : Retirement src.candidate (((epochs e).counter.seen.mods.map event) ++ [reset]) final)
    (atomic rel loaded acq) (co : Coherent epochs) (positive : 0<(epochs e).workers)
    (order : (((epochs e).counter.seen.mods.map event) ++ [reset]).Pairwise (fun newer older => p.co older newer))
    (threads : Function.Injective (fun w : Fin (epochs e).workers => p.thread (event (.decrement w))))
    (helpers : ∀ w : Fin (epochs e).workers, p.mem (event (.decrement w)) ∧
      p.release (event (.decrement w)) ∧ p.thread (event (.decrement w))≠p.thread join)
    (guard : p.acquire join ∧ p.mem join) :
    GuardEvents p ((EpochMemory.claimed epochs e event reset final join run atomic rel loaded acq).guard co) := by
  obtain ⟨last,eq⟩ := epoch_final_helper epochs e co positive event run
  subst final
  obtain ⟨fm,fl,other⟩ := helpers last
  refine ⟨fm,fl,other,guard.1,guard.2,?_⟩
  intro w
  obtain ⟨wm,wl,external⟩ := helpers w
  refine ⟨wm,wl,external,?_⟩
  by_cases same : w=last
  · exact .inl (congrArg (fun i : Fin (epochs e).workers => event (.decrement i)) same)
  have different : p.thread (event (.decrement w))≠p.thread (event (.decrement last)) :=
    fun eq => same (threads eq)
  apply Or.inr ∘ Or.inr
  refine ⟨?_,different⟩
  have seq := coherent_counter_source epochs co e w w.isLt
  have member {k h} (s : ReleaseSequence k h) : Modification.decrement k ∈ h := by
    induction s with
    | head => simp
    | rmw _ _ ih => exact List.mem_cons_of_mem _ ih
  have mem := List.mem_append_left [reset] (List.mem_map.mpr ⟨_,member seq,rfl⟩ :
    event (.decrement w) ∈ (epochs e).counter.seen.mods.map event)
  generalize hist : ((epochs e).counter.seen.mods.map event ++ [reset]) = xs at run order mem
  cases xs with
  | nil => simp at mem
  | cons a xs =>
    have heq := Option.some.inj (final_head run)
    subst a
    rcases List.mem_cons.mp mem with eq|tail
    · exact False.elim (different (congrArg p.thread eq))
    · exact (List.pairwise_cons.mp order).1 _ tail

/-- Bind retirement thread identities to the ordered prefix of successful thread
    launches. An OS thread has one worker capture for this pool. The guard
    caller may itself have a capture if that slot is outside the issued prefix. -/
theorem epoch_arm_guard_routed {src : ParallelCached.RC11.Events E} (p : Projection src)
    (epochs : (e : Nat) → Epoch e) (e : Nat) (event : Modification → E) (reset final join : E)
    (run : Retirement src.candidate (((epochs e).counter.seen.mods.map event) ++ [reset]) final)
    (atomic rel loaded acq) (co : Coherent epochs) (positive : 0<(epochs e).workers)
    (order : (((epochs e).counter.seen.mods.map event) ++ [reset]).Pairwise (fun newer older => p.co older newer))
    (slots : List S) (success : S → Bool) (limit : Nat) (fresh : slots.Nodup)
    (capture : Nat → Option S)
    (count : (epochs e).workers = (ParallelPool.SlotRouting.issuedSlots limit slots
      (ParallelPool.SlotRouting.spawnedSlots success slots)).length)
    (assigned : ∀ w : Fin (epochs e).workers, capture (p.thread (event (.decrement w))) =
      some ((ParallelPool.SlotRouting.issuedSlots limit slots
        (ParallelPool.SlotRouting.spawnedSlots success slots)).get (w.cast count)))
    (caller : ∀ s ∈ ParallelPool.SlotRouting.issuedSlots limit slots
      (ParallelPool.SlotRouting.spawnedSlots success slots), capture (p.thread join) ≠ some s)
    (helpers : ∀ w : Fin (epochs e).workers, p.mem (event (.decrement w)) ∧ p.release (event (.decrement w)))
    (guard : p.acquire join ∧ p.mem join) :
    GuardEvents p ((EpochMemory.claimed epochs e event reset final join run atomic rel loaded acq).guard co) := by
  have unique := (ParallelPool.SlotRouting.issued_identities success slots limit fresh).1
  apply epoch_arm_guard p epochs e event reset final join run atomic rel loaded acq co positive order _ _ guard
  · intro i j eq
    have same := (assigned i).symm.trans ((congrArg capture eq).trans (assigned j))
    have indices := unique.get_inj_iff.mp (Option.some.inj same)
    exact Fin.ext (congrArg (fun k : Fin _ => k.val) indices : (i.cast count).val = (j.cast count).val)
  · intro w
    refine ⟨(helpers w).1,(helpers w).2,?_⟩
    intro eq
    exact caller _ (List.get_mem _ _) ((congrArg capture eq).symm.trans (assigned w))

/-- Derive the routed guard directly from a coherence enumeration of the
    epoch's single-instruction atomic updates and their actual read sources. -/
theorem epoch_arm_guard_lse {src : ParallelCached.RC11.Events E} (p : Projection src)
    (epochs : (e : Nat) → Epoch e) (e : Nat) (event : Modification → E) (reset join : E)
    (counter : ParallelCached.ArmTickets.Counter n) (rules : ParallelCached.ArmTickets.ArmRules counter)
    (write : Fin (n+1) → E) (read : Fin n → E)
    (rf : ∀ i, src.rf (write (counter.source i)) (read i))
    (pairs : ∀ i, src.candidate.rmw (read i) (write i.succ))
    (ordered : ∀ i j, i < j → p.co (write i) (write j))
    (binding : ParallelCached.ArmTickets.writePrefix write n (Nat.le_refl _) =
      (epochs e).counter.seen.mods.map event ++ [reset])
    (atomic rel loaded acq) (co : Coherent epochs) (positive : 0<(epochs e).workers)
    (slots : List S) (success : S → Bool) (limit : Nat) (fresh : slots.Nodup)
    (capture : Nat → Option S)
    (count : (epochs e).workers = (ParallelPool.SlotRouting.issuedSlots limit slots
      (ParallelPool.SlotRouting.spawnedSlots success slots)).length)
    (assigned : ∀ w : Fin (epochs e).workers, capture (p.thread (event (.decrement w))) =
      some ((ParallelPool.SlotRouting.issuedSlots limit slots
        (ParallelPool.SlotRouting.spawnedSlots success slots)).get (w.cast count)))
    (caller : ∀ s ∈ ParallelPool.SlotRouting.issuedSlots limit slots
      (ParallelPool.SlotRouting.spawnedSlots success slots), capture (p.thread join) ≠ some s)
    (helpers : ∀ w : Fin (epochs e).workers, p.mem (event (.decrement w)) ∧ p.release (event (.decrement w)))
    (guard : p.acquire join ∧ p.mem join) :
    ∃ run : Retirement src.candidate (((epochs e).counter.seen.mods.map event) ++ [reset])
        (write (Fin.last n)),
      GuardEvents p ((EpochMemory.claimed epochs e event reset (write (Fin.last n)) join
        run atomic rel loaded acq).guard co) := by
  have chain := ParallelCached.ArmTickets.retirement counter rules src.candidate write read rf pairs n (Nat.le_refl _)
  have order := ParallelCached.ArmTickets.prefix_order write p.co ordered n (Nat.le_refl _)
  rw [binding] at chain order
  exact ⟨chain,epoch_arm_guard_routed p epochs e event reset _ join chain atomic rel loaded acq co
    positive order slots success limit fresh capture count assigned caller helpers guard⟩

/-- Build the post-join memory witness from the guard's unconstrained rf
    choice in the entire counter history, the busy handoff and the LSE
    instructions in this invocation. The final write is selected by proof. -/
def epoch_memory_of_arm_load {src : ParallelCached.RC11.Events E} (p : Projection src)
    (epochs : (e : Nat) → Epoch e) (e : Nat) (join : E) (event : Modification → E)
    (write : Nat → E) (order : CounterOrderFacts p.toEvents join)
    (rf : p.rf (write (epochs e).counter.source) join)
    (co : ∀ i j, i < j → j < ((epochs e).counter.older ++
      counterWindow (epochs e).workers (epochs e).modifications ++ (epochs e).counter.later).length →
      p.co (write i) (write j))
    (reset : p.write (write (epochs e).counter.older.length))
    (po : p.po (write (epochs e).counter.older.length) join)
    (loc : p.sameLoc (write (epochs e).counter.older.length) join) (read : p.read join)
    (owner : p.thread join = p.thread (write (epochs e).counter.older.length))
    (distinct : join ≠ write (epochs e).counter.older.length)
    (ends : (epochs e).counter.later = [] ∨ ResetOrder p.toEvents join
      (write ((epochs e).counter.older.length + (counterWindow (epochs e).workers (epochs e).modifications).length)))
    (jm : p.mem join) (acq : p.acquire join) (writesMem : ∀ i, i < ((epochs e).counter.older ++
      counterWindow (epochs e).workers (epochs e).modifications ++ (epochs e).counter.later).length → p.mem (write i))
    (counter : ParallelCached.ArmTickets.Counter (epochs e).modifications.length)
    (rules : ParallelCached.ArmTickets.ArmRules counter)
    (half : Fin (epochs e).modifications.length → E)
    (updateRF : ∀ i, p.rf (write ((epochs e).counter.older.length + (counter.source i).val)) (half i))
    (pairs : ∀ i, src.candidate.rmw (half i) (write ((epochs e).counter.older.length + i.succ.val)))
    (binding : ParallelCached.ArmTickets.writePrefix (fun i => write ((epochs e).counter.older.length + i.val))
      (epochs e).modifications.length (Nat.le_refl _) =
      (epochs e).modifications.map event ++ [write (epochs e).counter.older.length])
    (atomic : ∀ w : Fin (epochs e).workers, src.candidate.atomicWrite (event (.decrement w)))
    (rel : ∀ w : Fin (epochs e).workers, src.candidate.release (event (.decrement w)))
    (acquired : src.candidate.acquireRead join) : EpochMemory src.candidate (.claimed epochs e) := by
  obtain ⟨_,all,_,lastRF⟩ := guard_final_source p.toEvents p.legal order (epochs e).legal
    (epochs e).counter write rf co reset po loc read owner distinct ends jm acq writesMem (epochs e).low
  have chain := ParallelCached.ArmTickets.retirement counter rules src.candidate
    (fun i => write ((epochs e).counter.older.length + i.val)) half
    (fun i => by change src.rf _ _; rw [← p.rf_eq]; exact updateRF i) pairs (epochs e).modifications.length (Nat.le_refl _)
  rw [binding] at chain
  apply EpochMemory.claimed epochs e event (write (epochs e).counter.older.length)
    (write ((epochs e).counter.older.length + (epochs e).modifications.length)) join _ atomic rel _ acquired
  · rw [all]
    exact chain
  · change src.rf _ _
    rw [← p.rf_eq]
    exact lastRF

/-- For Power, project the consecutive successful reservation/store pairs
    in the observed modification prefix, excluding the epoch reset. -/
theorem epoch_power_guard {src : ParallelCached.RC11.Events E} (p : ParallelCached.PowerReadback.Projection src)
    (epochs : (e : Nat) → Epoch e) (e : Nat) (event : Modification → E) (reset final join : E)
    (run : Retirement src.candidate (((epochs e).counter.seen.mods.map event) ++ [reset]) final)
    (atomic rel loaded acq) (co : Coherent epochs) (positive : 0<(epochs e).workers)
    (ordered : List.IsChain (ParallelCached.PowerReadback.Adjacent p.toEvents) ((epochs e).counter.seen.mods.map event))
    (helpers : ∀ w : Fin (epochs e).workers, p.thread (event (.decrement w))≠p.thread join)
    (read : p.read join) :
    ParallelCached.PowerReadback.GuardEvents p
      ((EpochMemory.claimed epochs e event reset final join run atomic rel loaded acq).guard co) := by
  obtain ⟨last,eq⟩ := epoch_final_helper epochs e co positive event run
  refine ⟨eq ▸ helpers last,read,?_⟩
  intro w
  have seq := coherent_counter_source epochs co e w w.isLt
  have member {k h} (s : ReleaseSequence k h) : Modification.decrement k ∈ h := by
    induction s with
    | head => simp
    | rmw _ _ ih => exact List.mem_cons_of_mem _ ih
  have mem : event (.decrement w) ∈ (epochs e).counter.seen.mods.map event :=
    List.mem_map.mpr ⟨_,member seq,rfl⟩
  generalize hist : (epochs e).counter.seen.mods.map event = xs at run ordered mem
  cases xs with
  | nil => simp at mem
  | cons a xs =>
    have heq := Option.some.inj (final_head run)
    subst a
    exact ParallelCached.PowerReadback.handoff_of_history p.toEvents ordered mem

end CacheopsRust.cache.parallelSign
