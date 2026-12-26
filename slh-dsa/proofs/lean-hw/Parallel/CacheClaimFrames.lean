module

public import Parallel.CacheClaimMachine
public import Mathlib.Data.Fintype.Sum

public section

namespace ParallelCached.ClaimOrder

inductive Frame (w : Nat) where
  | ready
  | compare (ticket : BitVec w)
  | job
  | returned (ticket : BitVec w)
  deriving DecidableEq

/-- A callback may pause between its increment and the bounds comparison.
    Reservations and unit additions use the same counter and actor clock. -/
inductive Dispatch (w workers jobs : Nat) : BitVec w → Reservations w →
    (Nat → Frame w) → List (Claim w) → Prop where
  | init : Dispatch w workers jobs 0 (fun _ => none) (fun _ => .ready) []
  | reserve (prior : Dispatch w workers jobs word r f log) (a : Fin workers) (atClaim : f a = .ready) :
    Dispatch w workers jobs word (Function.update r a.val (some word)) f log
  | lose (prior : Dispatch w workers jobs word r f log) (a : Nat) :
    Dispatch w workers jobs word (Function.update r a none) f log
  | exclusive (prior : Dispatch w workers jobs word r f log) (a : Fin workers) (atClaim : f a = .ready)
      (held : r a = some old) :
    Dispatch w workers jobs (old+1) (fun _ => none) (Function.update f a.val (.compare old))
      (log ++ [⟨a,old,old+1⟩])
  | atomicAdd (prior : Dispatch w workers jobs word r f log) (a : Fin workers) (atClaim : f a = .ready) :
    Dispatch w workers jobs (word+1) (fun _ => none) (Function.update f a.val (.compare word))
      (log ++ [⟨a,word,word+1⟩])
  | branch (prior : Dispatch w workers jobs word r f log) (atTest : f a = .compare t) :
    Dispatch w workers jobs word r (Function.update f a (if t.toNat < jobs then .job else .returned t)) log
  | backedge (prior : Dispatch w workers jobs word r f log) (finished : f a = .job) :
    Dispatch w workers jobs word r (Function.update f a .ready) log

theorem Dispatch.machine (d : Dispatch w workers jobs word r f log) : Run w word r log := by
  induction d with
  | init => exact .init
  | reserve _ a _ ih => exact .reserve ih a
  | lose _ a ih => exact .lose ih a
  | exclusive _ _ _ held ih => exact .exclusive ih held
  | atomicAdd _ a _ ih => exact .atomicAdd ih a
  | branch _ _ ih | backedge _ _ ih => exact ih

private def sealed (jobs : Nat) : Frame w → Prop
  | .compare t | .returned t => jobs ≤ t.toNat
  | _ => False

private structure Valid (jobs workers : Nat) (f : Nat → Frame w) (log : List (Claim w)) : Prop where
  issued : ∀ c ∈ log, c.actor < workers
  order : log.Pairwise fun c b => jobs ≤ c.old.toNat → c.actor ≠ b.actor
  blocked : ∀ c ∈ log, jobs ≤ c.old.toNat → sealed jobs (f c.actor)
  origin : ∀ a t, f a = .compare t ∨ f a = .returned t →
    ∃ c ∈ log, c.actor = a ∧ c.old = t

private theorem Valid.fetch {log : List (Claim w)} (v : Valid jobs workers f log) (a : Fin workers)
    (ready : f a = .ready) (t : BitVec w) :
    Valid jobs workers (Function.update f a.val (.compare t)) (log ++ [⟨a,t,t+1⟩]) := by
  have distinct : ∀ c ∈ log, jobs ≤ c.old.toNat → c.actor ≠ a.val := by
    intro c hc stop eq
    have := v.blocked c hc stop
    simp [eq,ready,sealed] at this
  constructor
  · intro c hc
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with prior | rfl
    · exact v.issued _ prior
    · exact a.isLt
  · simpa [List.pairwise_append, v.order] using distinct
  · intro c hc stop
    simp only [List.mem_append,List.mem_singleton] at hc
    rcases hc with prior | rfl
    · simpa [Function.update,distinct c prior stop] using v.blocked c prior stop
    · simpa [sealed] using stop
  · intro b ticket active
    by_cases eq : b = a.val
    · subst b
      simp at active
      exact ⟨⟨a,t,t+1⟩, by simp, rfl, by simpa using active⟩
    · simp [Function.update,eq] at active
      obtain ⟨c,hc,who,old⟩ := v.origin b ticket active
      exact ⟨c,by simp [hc],who,old⟩

private theorem Dispatch.valid (d : Dispatch w workers jobs word r f log) : Valid jobs workers f log := by
  induction d with
  | init => constructor <;> simp
  | reserve _ _ _ ih | lose _ _ ih => exact ih
  | exclusive _ a ready _ ih | atomicAdd _ a ready ih => exact ih.fetch a ready _
  | @branch _ _ f _ a t _ test ih =>
    refine ⟨ih.issued, ih.order, ?_, ?_⟩
    · intro c hc stop
      have was := ih.blocked c hc stop
      by_cases same : c.actor = a
      · simp [same,test,sealed] at was
        simp [same, Nat.not_lt_of_le was, sealed, was]
      · simpa [Function.update,same] using was
    · intro b word active
      by_cases same : b = a
      · subst b
        by_cases bound : t.toNat < jobs <;> simp_all
        exact ih.origin a word (Or.inl (by simp_all))
      · exact ih.origin b word (by simpa [Function.update,same] using active)
  | @backedge _ _ f _ a _ done ih =>
    refine ⟨ih.issued, ih.order, ?_, ?_⟩
    · intro c hc stop
      have was := ih.blocked c hc stop
      by_cases same : c.actor = a <;> simp_all [sealed,Function.update]
    · intro b t active
      by_cases same : b = a <;> simp_all [Function.update]
      exact ih.origin b t active

private theorem Dispatch.returned_bound (d : Dispatch w workers jobs word r f log)
    {ticket : BitVec w} (atExit : f a = .returned ticket) : jobs ≤ ticket.toNat := by
  induction d with
  | init => contradiction
  | lose _ _ ih | reserve _ _ _ ih => exact ih atExit
  | @exclusive _ _ _ _ _ _ who _ _ ih | @atomicAdd _ _ _ _ _ who _ ih =>
    by_cases same : a = who.val <;> simp_all [Function.update]
  | @branch _ _ _ _ b t _ _ ih =>
    by_cases equal : a = b
    · subst a
      by_cases bound : t.toNat < jobs <;> simp_all
    · exact ih (by simpa [Function.update,equal] using atExit)
  | @backedge _ _ _ _ b _ _ ih =>
    by_cases same : a = b <;> simp_all [Function.update]

/-- For an invocation actually at its exhausted return, identify its fetch
    in the machine log and the unique earlier fetch for each queue entry. -/
theorem Dispatch.returned_queue (d : Dispatch w workers jobs word r f log)
    {ticket : BitVec w} (atExit : f a = .returned ticket) (capacity : jobs + workers < 2 ^ w) :
    ∃ stop : Fin log.length, log[stop.val].actor = a ∧ log[stop.val].old = ticket ∧
      ∀ k : Fin jobs, ∃ i : Fin log.length, i.val < stop.val ∧ log[i.val].old.toNat = k.val ∧
        ∀ j : Fin log.length, log[j.val].old.toNat = k.val → j = i := by
  obtain ⟨c,mem,actor,old⟩ := d.valid.origin a ticket (Or.inr atExit)
  obtain ⟨i,hi,found⟩ := List.mem_iff_getElem.mp mem
  let stop : Fin log.length := ⟨i,hi⟩
  have hit : log[stop.val] = c := found
  refine ⟨stop, hit ▸ actor, hit ▸ old, ?_⟩
  apply d.machine.returned_queue (workers := workers)
  · intro j
    exact d.valid.issued _ (List.getElem_mem j.isLt)
  · intro i j exhausted before
    exact (List.pairwise_iff_getElem.mp d.valid.order) i.val j.val i.isLt j.isLt before exhausted
  · exact capacity
  · rw [hit,old]
    exact d.returned_bound atExit

/-- If every issued frame returned, every job contributed one increment
    and every invocation contributed its own final out-of-range increment. -/
theorem Dispatch.joined_count (d : Dispatch w workers jobs word r f log)
    (first : Fin workers) (joined : ∀ a : Fin workers, ∃ t, f a = .returned t)
    (capacity : jobs + workers < 2 ^ w) :
    log.length = jobs + workers ∧ word.toNat = jobs + workers := by
  classical
  let h := d.machine.history
  let calls : Invocations h jobs workers :=
    { actor := fun i => ⟨log[i.val].actor, d.valid.issued _ (List.getElem_mem i.isLt)⟩
      retired := fun i j exhausted before same =>
        List.pairwise_iff_getElem.mp d.valid.order i.val j.val i.isLt j.isLt before exhausted
          (congrArg Fin.val same) }
  have upper : log.length ≤ jobs + workers := count_le h calls capacity
  have ends (a : Fin workers) : ∃ i : Fin log.length,
      log[i.val].actor = a.val ∧ jobs ≤ log[i.val].old.toNat := by
    obtain ⟨t,ret⟩ := joined a
    obtain ⟨stop,actor,old,_⟩ := d.returned_queue ret capacity
    exact ⟨stop,actor,old ▸ d.returned_bound ret⟩
  choose stop actor exhausted using ends
  obtain ⟨_,ret⟩ := joined first
  obtain ⟨_,_,_,allJobs⟩ := d.returned_queue ret capacity
  choose claim _ numbered _ using allJobs
  let index : Fin jobs ⊕ Fin workers → Fin log.length := Sum.elim claim stop
  have injective : Function.Injective index := by
    intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change claim i = claim j at eq
        exact congrArg Sum.inl (Fin.ext ((numbered i).symm.trans (eq ▸ numbered j)))
      | inr b =>
        change claim i = stop b at eq
        have bad := exhausted b
        rw [← eq, numbered] at bad
        exact False.elim (Nat.not_le_of_lt i.isLt bad)
    | inr a =>
      cases y with
      | inl j =>
        change stop a = claim j at eq
        have bad := exhausted a
        rw [eq, numbered] at bad
        exact False.elim (Nat.not_le_of_lt j.isLt bad)
      | inr b =>
        change stop a = stop b at eq
        exact congrArg Sum.inr (Fin.ext ((actor a).symm.trans (eq ▸ actor b)))
  have lower := Fintype.card_le_of_injective index injective
  simp only [Fintype.card_sum,Fintype.card_fin] at lower
  have length := Nat.le_antisymm upper lower
  exact ⟨length, by rw [d.machine.counter_word, length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt capacity]⟩

end ParallelCached.ClaimOrder
