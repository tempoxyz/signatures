import Parallel.CacheArmEpochRouting
import Parallel.PoolSlotRouting

namespace ParallelCached.ArmCoherence
open ParallelPool.SlotRouting

abbrev Word := BitVec 64

/-- One committed SWPAL instruction from the dispatcher's publication loop.
    A suspended dispatch can have any prefix of the issued swaps. -/
inductive SwapRun {E : Type} (vector : Word → Word) (address : E → Word)
    (base : Word) (helpers : Nat) : Word → Word → List E → Prop where
  | start : SwapRun vector address base helpers base (BitVec.ofNat 64 (helpers*8)) []
  | step (prior : SwapRun vector address base helpers cursor remaining log)
      (live : remaining ≠ 0) (target : address event = vector cursor + 128) :
      SwapRun vector address base helpers (cursor+8) (remaining-8) (log++[event])

variable {E : Type} {vector : Word → Word} {address : E → Word} {base cursor remaining : Word}
    {helpers : Nat} {log : List E}

private theorem cursor_next (base : Word) (j : Nat) :
    (base + BitVec.ofNat 64 (j*8)) + 8 = base + BitVec.ofNat 64 ((j+1)*8) := by
  simp [Nat.succ_mul,BitVec.ofNat_add,BitVec.add_assoc]

theorem SwapRun.registers (run : SwapRun vector address base helpers cursor remaining log) :
    log.length ≤ helpers ∧ cursor = base + BitVec.ofNat 64 (log.length*8) ∧
      remaining = BitVec.ofNat 64 ((helpers-log.length)*8) := by
  induction run with
  | start => simp
  | @step prev bytes seen ev _ live _ ih =>
    obtain ⟨bound,ptr,left⟩ := ih
    have used : seen.length < helpers := lt_of_le_of_ne bound (fun eq => live (by simp [left,eq]))
    have sub : (helpers-seen.length)*8 = (helpers-(seen.length+1))*8+8 := by omega
    simp only [List.length_append,List.length_singleton]
    refine ⟨used,ptr ▸ cursor_next base _,?_⟩
    rw [left,sub,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

theorem SwapRun.swap_address (run : SwapRun vector address base helpers cursor remaining log)
    (i : Nat) (hi : i < log.length) : address log[i] = vector (base + BitVec.ofNat 64 (i*8)) + 128 := by
  induction run with
  | start => simp at hi
  | @step prev bytes seen ev prior live target ih =>
    by_cases early : i < seen.length
    · simpa [List.getElem_append_left early] using ih early
    · have last : i = seen.length := by simp at hi; omega
      subst i
      simpa [prior.registers.2.1] using target

theorem SwapRun.done (run : SwapRun vector address base helpers cursor remaining log)
    (fit : helpers*8 < 2^64) : remaining = 0 ↔ log.length = helpers := by
  obtain ⟨bound,_,left⟩ := run.registers
  constructor
  · intro zero
    rw [left] at zero
    have eq := congrArg BitVec.toNat zero
    change ((helpers-log.length)*8) % 2^64 = 0 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · intro eq
    simp [left,eq]

/-- The handle array read by the dispatcher is the same one used for
    spawning. Distinct Arc addresses remain distinct after adding the
    state-field offset modulo the native word size. -/
theorem SwapRun.helper_index (run : SwapRun vector address base helpers cursor remaining log)
    (slots : List Word) (success : Word → Bool) (limit : Nat) (unique : slots.Nodup)
    (size : helpers = (issuedSlots limit slots (spawnedSlots success slots)).length)
    (handles : ∀ (i : Nat) (hi : i < helpers),
      vector (base + BitVec.ofNat 64 (i*8)) =
        (issuedSlots limit slots (spawnedSlots success slots))[i]'(size ▸ hi))
    (i : Fin log.length) :
    ∃! w : Fin helpers, address (log.get i) =
      (issuedSlots limit slots (spawnedSlots success slots))[w.val]'(size ▸ w.isLt) + 128 := by
  let index : Fin helpers := ⟨i.val,lt_of_lt_of_le i.isLt run.registers.1⟩
  have atIndex := (run.swap_address i.val i.isLt).trans (congrArg (· + 128) (handles i.val index.isLt))
  refine ⟨index,atIndex,?_⟩
  intro w same
  have eq := congrArg (fun x : Word => x - 128) (same.symm.trans atIndex)
  simp only [BitVec.add_sub_cancel] at eq
  have distinct := (issued_identities success slots limit unique).1
  have ranks := distinct.get_inj_iff.mp (show _ = _ from eq)
  exact Fin.ext (congrArg (fun v : Fin (issuedSlots limit slots (spawnedSlots success slots)).length => v.val) ranks)

/-- Given the observed SWPAL event and the slot address captured by the
    worker, recover the event's index in this dispatch's actual log.
    Unissued positions in a suspended frame have no publication event. -/
theorem SwapRun.observed_event (run : SwapRun vector address base helpers cursor remaining log)
    (slots : List Word) (success : Word → Bool) (limit : Nat) (unique : slots.Nodup)
    (size : helpers = (issuedSlots limit slots (spawnedSlots success slots)).length)
    (handles : ∀ (i : Nat) (hi : i < helpers),
      vector (base + BitVec.ofNat 64 (i*8)) =
        (issuedSlots limit slots (spawnedSlots success slots))[i]'(size ▸ hi))
    (w : Fin helpers) (mem : ev ∈ log)
    (observed : address ev = (issuedSlots limit slots (spawnedSlots success slots))[w.val]'(size ▸ w.isLt) + 128) :
    log[w.val]? = some ev := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨hi,value⟩ := List.getElem?_eq_some_iff.mp hit
  let idx : Fin helpers := ⟨i,lt_of_lt_of_le hi run.registers.1⟩
  have atI := (run.swap_address i hi).trans (congrArg (· + 128) (handles i idx.isLt))
  obtain ⟨x,_,only⟩ := run.helper_index slots success limit unique size handles ⟨i,hi⟩
  have eq := (only w ((congrArg address value).trans observed)).trans (only idx atI).symm
  have rank : w.val = i := congrArg Fin.val eq
  rwa [rank]

end ParallelCached.ArmCoherence
