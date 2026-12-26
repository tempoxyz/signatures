import Parallel.CacheArmCoherence

namespace ParallelCached.ArmCoherence
open ParallelPool.Borrow

variable {E A : Type} (g : Execution E A) {a : A} {n : Nat} (ns : Numbering g a n)

def updates (op : Fin k → Modification) (j : Nat) (le : j ≤ k) : List Modification :=
  match j with
  | 0 => []
  | x+1 => op ⟨x,by omega⟩ :: updates op x (by omega)

theorem update_origin (op : Fin k → Modification) (j : Nat) (le : j ≤ k)
    (mem : m ∈ updates op j le) : ∃ i : Fin k, i.val < j ∧ m = op i := by
  induction j with
  | zero => simp [updates] at mem
  | succ j ih =>
    rcases List.mem_cons.mp mem with eq|old
    · exact ⟨⟨j,by omega⟩,Nat.lt_succ_self _,eq⟩
    · obtain ⟨i,early,eq⟩ := ih (by omega) old
      exact ⟨i,by omega,eq⟩

def modification (marked : Bool) (worker : Fin workers) : Modification :=
  if marked then .flagPanic worker.val else .decrement worker.val

/-- Reconstruct the legal counter history and its packed machine word
    directly from a coherence slice. The native callback's last decrement
    excludes subsequent updates by that invocation in instruction order.
    A helper can mark a panic while other helpers are retiring. -/
theorem Numbering.completion_trace (legal : Legal g) (offset : Nat) (bound : offset + k ≤ n)
    (worker : Fin k → Fin workers) (mark : Fin k → Bool) (value : E → BitVec 64)
    (reset : (value (ns.atOffset g offset bound 0)).toNat = 2*workers)
    (active : ∀ i : Fin k, g.lse (ns.atOffset g offset bound i.succ))
    (effect : ∀ i : Fin k, let w := ns.atOffset g offset bound i.succ
      let old := value (g.source (g.half w))
      value w = if mark i then old ||| 1 else old + -(2 : BitVec 64))
    (routed : ∀ i j, worker i = worker j →
      g.thread (ns.atOffset g offset bound i.succ) = g.thread (ns.atOffset g offset bound j.succ))
    (retired : ∀ i j, mark i = false → worker i = worker j →
      ¬g.position (ns.atOffset g offset bound i.succ) < g.position (ns.atOffset g offset bound j.succ))
    (j : Nat) (le : j ≤ k) :
    ∃ left, Trace workers left (value (ns.atOffset g offset bound ⟨j,by omega⟩)).toNat
      (updates (fun i => modification (mark i) (worker i)) j le) := by
  induction j with
  | zero => exact ⟨_,reset ▸ Trace.reset⟩
  | succ j ih =>
    let i : Fin k := ⟨j,by omega⟩
    let atWord := ns.atOffset g offset bound
    obtain ⟨left,prior⟩ := ih (by omega)
    have pending : (worker i).val ∈ left := by
      apply prior.pending_of_no_decrement
      intro found
      obtain ⟨h,early,eq⟩ := update_origin _ _ _ found
      cases marked : mark h with
      | true => simp [modification,marked] at eq
      | false =>
        have who : worker h = worker i := Fin.ext (by simpa [modification,marked,eq_comm] using eq)
        apply retired h i marked who
        apply ns.local_position g legal _ _ _ (routed h i who)
        change offset + (h.val+1) < offset + (j+1)
        omega
    obtain ⟨p,q,layout⟩ := List.append_of_mem pending
    subst left
    have step := effect i
    dsimp only at step
    rw [ns.slice_source g legal offset bound i (active i)] at step
    change value (atWord i.succ) = _ at step
    change ∃ _, Trace _ _ (value (atWord i.succ)).toNat (modification (mark i) (worker i) :: _)
    cases tagged : mark i with
    | true =>
      simp only [tagged,ite_true] at step
      rw [step,BitVec.toNat_or]
      exact ⟨_,.flag prior⟩
    | false =>
      have packing := prior.count_workers
      simp only [List.length_append,List.length_cons] at packing
      have safe : (2 : BitVec 64) ≤ value (atWord i.castSucc) := by
        change 2 ≤ (value (ns.atOffset g offset bound ⟨j,_⟩)).toNat
        omega
      simp only [tagged,Bool.false_eq_true,ite_false,BitVec.add_neg_eq_sub] at step
      rw [step,BitVec.toNat_sub_of_le safe]
      exact ⟨_,.retire prior⟩

private theorem updates_length (op : Fin k → Modification) (j : Nat) (le : j ≤ k) :
    (updates op j le).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [updates,ih (by omega)]

private theorem updates_suffix (op : Fin k → Modification) (j m : Nat) (jm : j ≤ m) (mk : m ≤ k) :
    updates op j (by omega) <:+ updates op m mk := by
  induction jm with
  | refl => exact List.suffix_rfl
  | step earlier ih =>
    obtain ⟨xs,eq⟩ := ih (by omega)
    exact ⟨_::xs,congrArg (_ :: ·) eq⟩

/-- The reads-from rank of a guard is within its own reset interval,
    independently of the count value and the identities of its helpers. -/
theorem Numbering.guard_range (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (order : ArmReadback.CounterOrderFacts m join) (sameCO : m.co = g.co)
    (offset : Nat) (bound : offset+k ≤ n)
    (src : Fin (n+1)) (reads : m.rf (ns.event g src) join)
    (reset : m.write (ns.atOffset g offset bound 0))
    (before : m.po (ns.atOffset g offset bound 0) join)
    (loc : m.sameLoc (ns.atOffset g offset bound 0) join)
    (owner : m.thread join = m.thread (ns.atOffset g offset bound 0))
    (different : join ≠ ns.atOffset g offset bound 0)
    (read : m.read join) (mem : m.mem join) (acq : m.acquire join)
    (writesMem : ∀ i, m.mem (ns.event g i))
    (ends : ∀ h : offset+k < n,
      ArmReadback.ResetOrder m join (ns.event g ⟨offset+k+1,by omega⟩)) :
    offset ≤ src.val ∧ src.val ≤ offset+k := by
  have lower : offset ≤ src.val := by
    apply Nat.le_of_not_gt
    intro stale
    apply ArmReadback.caller_fresh m legal reset before loc read owner different reads
    rw [sameCO]
    exact (ns.before src _).mp (by change src.val < offset + 0; omega)
  have upper : src.val ≤ offset+k := by
    apply Nat.le_of_not_gt
    intro later
    have hx := src.isLt
    let next : Fin (n+1) := ⟨offset+k+1,by omega⟩
    have deny := ArmReadback.guard_before_reset m legal order (ends (by omega)) reads mem acq (writesMem next) (writesMem src)
    rcases Nat.eq_or_lt_of_le (show next.val ≤ src.val by dsimp [next]; omega) with eq|lt
    · exact deny (.inl (congrArg (ns.event g) (Fin.ext eq.symm : src = next)))
    · apply deny ∘ Or.inr
      rw [sameCO]
      exact (ns.before next src).mp lt
  exact ⟨lower,upper⟩

/-- Locate the guard load's *actual* source among all writes to the word.
    A low sample inside this invocation forces every issued helper to have
    decremented and selects the very last write, even across counter reuse. -/
theorem Numbering.guard_readback (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (order : ArmReadback.CounterOrderFacts m join) (sameCO : m.co = g.co)
    (offset : Nat) (bound : offset+k ≤ n) (op : Fin k → Modification) (value : E → BitVec 64)
    (trace : ∀ j (le : j ≤ k), ∃ left, Trace workers left
      (value (ns.atOffset g offset bound ⟨j,by omega⟩)).toNat (updates op j le))
    (src : Fin (n+1)) (reads : m.rf (ns.event g src) join)
    (low : (value (ns.event g src)).toNat < 2)
    (reset : m.write (ns.atOffset g offset bound 0))
    (before : m.po (ns.atOffset g offset bound 0) join)
    (loc : m.sameLoc (ns.atOffset g offset bound 0) join)
    (owner : m.thread join = m.thread (ns.atOffset g offset bound 0))
    (different : join ≠ ns.atOffset g offset bound 0)
    (read : m.read join) (mem : m.mem join) (acq : m.acquire join)
    (writesMem : ∀ i, m.mem (ns.event g i))
    (ends : ∀ h : offset+k < n,
      ArmReadback.ResetOrder m join (ns.event g ⟨offset+k+1,by omega⟩)) :
    src.val = offset+k ∧ Trace workers [] (value (ns.event g src)).toNat (updates op k le_rfl) := by
  obtain ⟨lower,upper⟩ := ns.guard_range g m legal order sameCO offset bound src reads reset before loc owner
    different read mem acq writesMem ends
  let j := src.val-offset
  have le : j ≤ k := by dsimp [j]; omega
  have source : ns.atOffset g offset bound ⟨j,by omega⟩ = ns.event g src :=
    congrArg (ns.event g) (Fin.ext (by dsimp [j]; omega))
  obtain ⟨left,partialRun⟩ := trace j le
  rw [source] at partialRun
  obtain ⟨rest,full⟩ := trace k le_rfl
  have included := counterWindow_prefix (n:=workers) (updates_suffix op j k le le_rfl)
  obtain ⟨done,word,hist⟩ := terminal_sample full _ (included.subset partialRun.sample_in_window) low
  dsimp only at word hist
  have lengthEq := congrArg List.length hist
  simp only [updates_length] at lengthEq
  exact ⟨by dsimp [j] at lengthEq; omega,by rw [← done,word]; exact full⟩

/-- From the decoded 64-bit updates and the chosen guard source in the
    global Arm graph, recover a release-sequence head for each assigned slot. -/
theorem Numbering.guard_release_sequences (legal : Legal g) (offset : Nat) (bound : offset + k ≤ n)
    (worker : Fin k → Fin workers) (mark : Fin k → Bool) (value : E → BitVec 64)
    (packed : (value (ns.atOffset g offset bound 0)).toNat = 2*workers)
    (active : ∀ i : Fin k, g.lse (ns.atOffset g offset bound i.succ))
    (effect : ∀ i : Fin k, let w := ns.atOffset g offset bound i.succ
      let old := value (g.source (g.half w))
      value w = if mark i then old ||| 1 else old + -(2 : BitVec 64))
    (routed : ∀ i j, worker i = worker j →
      g.thread (ns.atOffset g offset bound i.succ) = g.thread (ns.atOffset g offset bound j.succ))
    (retired : ∀ i j, mark i = false → worker i = worker j →
      ¬g.position (ns.atOffset g offset bound i.succ) < g.position (ns.atOffset g offset bound j.succ))
    (m : ArmReadback.Events E) (visibility : ArmReadback.Legal m)
    (order : ArmReadback.CounterOrderFacts m join) (sameCO : m.co = g.co)
    (src : Fin (n+1)) (reads : m.rf (ns.event g src) join)
    (low : (value (ns.event g src)).toNat < 2)
    (reset : m.write (ns.atOffset g offset bound 0))
    (before : m.po (ns.atOffset g offset bound 0) join)
    (loc : m.sameLoc (ns.atOffset g offset bound 0) join)
    (owner : m.thread join = m.thread (ns.atOffset g offset bound 0))
    (different : join ≠ ns.atOffset g offset bound 0)
    (read : m.read join) (mem : m.mem join) (acq : m.acquire join)
    (writesMem : ∀ i, m.mem (ns.event g i))
    (ends : ∀ h : offset+k < n,
      ArmReadback.ResetOrder m join (ns.event g ⟨offset+k+1,by omega⟩)) :
    src.val = offset+k ∧ ∀ w : Fin workers,
      ReleaseSequence w.val (updates (fun i => modification (mark i) (worker i)) k le_rfl) := by
  have traces := ns.completion_trace g legal offset bound worker mark value packed active effect routed retired
  obtain ⟨last,full⟩ := ns.guard_readback g m visibility order sameCO offset bound _ value traces src reads
    low reset before loc owner different read mem acq writesMem ends
  exact ⟨last,fun w => joined full low w w.isLt⟩

end ParallelCached.ArmCoherence
