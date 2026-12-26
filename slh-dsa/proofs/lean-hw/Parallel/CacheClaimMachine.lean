module

public import Parallel.CacheClaimOrder

public section

namespace ParallelCached.ClaimOrder

/-- A successful fetch records the value actually returned to the invocation
    and the value written to the one shared counter word. -/
structure Claim (width : Nat) where
  actor : Nat
  old : BitVec width
  newWord : BitVec width

abbrev Reservations (w : Nat) := Nat → Option (BitVec w)

/-- Single-location machine semantics. An exclusive load records the value in
    the actor's register. A write invalidates competing reservations. A failed
    attempt or spontaneous monitor loss can clear a reservation at any time. -/
inductive Run (w : Nat) : BitVec w → Reservations w → List (Claim w) → Prop where
  | init : Run w 0 (fun _ => none) []
  | reserve (prior : Run w word r log) (actor : Nat) :
    Run w word (Function.update r actor (some word)) log
  | lose (prior : Run w word r log) (actor : Nat) :
    Run w word (Function.update r actor none) log
  | exclusive (prior : Run w word r log) (held : r actor = some old) :
    Run w (old+1) (fun _ => none) (log ++ [⟨actor,old,old+1⟩])
  | atomicAdd (prior : Run w word r log) (actor : Nat) :
    Run w (word+1) (fun _ => none) (log ++ [⟨actor,word,word+1⟩])

theorem Run.holds_current (run : Run w word r log) (held : r actor = some old) :
    old = word := by
  induction run with
  | init | exclusive | atomicAdd => contradiction
  | reserve prior who ih =>
    by_cases eq : actor = who <;> simp_all [Function.update]
  | lose prior who ih =>
    by_cases eq : actor = who <;> simp_all [Function.update]

private def Ranked (log : List (Claim w)) :=
  ∀ (i : Nat) (h : i < log.length),
    (log[i]).old = BitVec.ofNat w i ∧ (log[i]).newWord = (log[i]).old + 1

private theorem extend_ranked {log : List (Claim w)} (prior : Ranked log) (actor : Nat)
    (word : BitVec w) (counter : word = BitVec.ofNat w log.length) :
    Ranked (log ++ [⟨actor,word,word+1⟩]) := by
  intro i hi
  by_cases before : i < log.length
  · simpa [List.getElem_append_left before] using prior i before
  · have last : i = log.length := by simp at hi; omega
    subst i
    simp [counter]

private theorem Run.ranks (run : Run w word r log) :
    word = BitVec.ofNat w log.length ∧ Ranked log := by
  induction run with
  | init => exact ⟨rfl, by simp [Ranked]⟩
  | reserve _ _ ih | lose _ _ ih => exact ih
  | exclusive prior held ih =>
    obtain rfl := prior.holds_current held
    exact ⟨by simp [ih.1, BitVec.ofNat_add], extend_ranked ih.2 _ _ ih.1⟩
  | atomicAdd prior actor ih =>
    exact ⟨by simp [ih.1, BitVec.ofNat_add], extend_ranked ih.2 _ _ ih.1⟩

theorem Run.counter_word (run : Run w word r log) : word = BitVec.ofNat w log.length :=
  run.ranks.1

/-- Build a modification-order witness from successful machine operations.
    The output and input words come from the machine's log. -/
@[expose] def Run.history (run : Run w word r log) : History w where
  count := log.length
  returned i := log[i.val].old.toNat
  written i := log[i.val].newWord.toNat
  initial i zero := by rw [(run.ranks.2 _ i.isLt).1, zero]; simp
  predecessor i j next := by
    rw [(run.ranks.2 _ j.isLt).1, (run.ranks.2 _ i.isLt).2, (run.ranks.2 _ i.isLt).1, ← next]
    simp [BitVec.ofNat_add]
  increment i := by rw [(run.ranks.2 _ i.isLt).2]; simp [BitVec.toNat_add, Nat.add_mod_mod]

/-- At a normal exhausted return the preceding claim for each job is
    unique even when other actors have arbitrarily many failed attempts. -/
theorem Run.returned_queue (run : Run w word r log)
    (issued : ∀ (i : Fin log.length), log[i.val].actor < workers)
    (exitLast : ∀ (i j : Fin log.length), jobs ≤ log[i.val].old.toNat →
      i.val < j.val → log[i.val].actor ≠ log[j.val].actor)
    (capacity : jobs + workers < 2 ^ w) (stop : Fin log.length)
    (exit : jobs ≤ log[stop.val].old.toNat) (k : Fin jobs) :
    ∃ i : Fin log.length, i.val < stop.val ∧ log[i.val].old.toNat = k.val ∧
      ∀ j : Fin log.length, log[j.val].old.toNat = k.val → j = i := by
  let calls : Invocations run.history jobs workers :=
    { actor := fun i => ⟨log[i.val].actor, issued i⟩
      retired := fun i j exhausted before eq =>
        exitLast i j exhausted before (congrArg Fin.val eq) }
  exact returned_exhausts_once run.history calls capacity stop exit k

end ParallelCached.ClaimOrder
