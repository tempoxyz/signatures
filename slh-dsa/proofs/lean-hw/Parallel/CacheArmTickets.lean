import Parallel.CacheClaimOrder
import Parallel.CacheRC11

namespace ParallelCached.ArmTickets

/-- Finite projection of one aligned word. Writes are numbered in coherence
    order, starting with initialization. For a successful single-instruction
    RMW, both halves have the same instruction position. The source field
    is unused at indices occupied by ordinary stores. -/
structure Counter (n : Nat) where
  thread : Fin (n+1) → Nat
  position : Fin (n+1) → Nat
  source : Fin n → Fin (n+1)
  uniquePosition : ∀ a b, thread a = thread b → position a = position b → a = b

variable {n : Nat} (c : Counter n)

/-- herdtools7 7.58 aarch64.cat restricted to the explicit accesses of this
    word. External rf, rmw (aob), and external co are included in ob. The
    atomic exception is relational subtraction: its internal witness may
    differ from the original intervening write. -/
structure MixedRules (isRmw : Fin n → Prop) where
  ob : Sum (Fin n) (Fin (n+1)) → Sum (Fin n) (Fin (n+1)) → Prop
  trans : IsTrans _ ob
  irrefl : ∀ a, ¬ ob a a
  rfExternal : ∀ i, isRmw i → c.thread (c.source i) ≠ c.thread i.succ →
    ob (.inr (c.source i)) (.inl i)
  rmw : ∀ i, isRmw i → ob (.inl i) (.inr i.succ)
  coExternal : ∀ a b, a < b → c.thread a ≠ c.thread b → ob (.inr a) (.inr b)
  /-- coRW1-Exp, with the rmw or po-loc alternative respectively. -/
  rw : ∀ i, isRmw i → c.thread (c.source i) = c.thread i.succ →
    c.source i ≠ i.succ ∧ ¬ c.position i.succ < c.position (c.source i)
  /-- coWW-Exp and coWR-Exp. -/
  ww : ∀ a b, c.thread a = c.thread b → c.position a < c.position b → ¬ b < a
  wr : ∀ i a, isRmw i → c.thread a = c.thread i.succ → c.position a < c.position i.succ →
    ¬ c.source i < a
  atomic : ∀ i a, isRmw i → c.source i < a → a < i.succ →
    ∃ b, c.source i < b ∧ b < i.succ ∧ c.thread b = c.thread i.succ

theorem MixedRules.precedes {isRmw} (h : MixedRules c isRmw) (i : Fin n) (active : isRmw i) : c.source i < i.succ := by
  by_cases localThread : c.thread (c.source i) = c.thread i.succ
  · obtain ⟨different,after⟩ := h.rw i active localThread
    have before : c.position (c.source i) < c.position i.succ :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt after)
        (fun eq => different (c.uniquePosition _ _ localThread eq))
    exact lt_of_le_of_ne (le_of_not_gt (h.ww _ _ localThread before)) different
  · by_contra! later
    have different : i.succ ≠ c.source i := fun eq => localThread (congrArg c.thread eq.symm)
    have co := h.coExternal _ _ (lt_of_le_of_ne later different) (Ne.symm localThread)
    exact h.irrefl _ (h.trans.trans _ _ _ (h.rfExternal i active localThread)
      (h.trans.trans _ _ _ (h.rmw i active) co))

theorem MixedRules.predecessor {isRmw} (h : MixedRules c isRmw) (i : Fin n) (active : isRmw i) : c.source i = i.castSucc := by
  have lt := h.precedes c i active
  apply Fin.ext
  change (c.source i).val = i.val
  by_contra ne
  have skipped : c.source i < i.castSucc := by
    change (c.source i).val < i.val
    change (c.source i).val < i.val + 1 at lt
    omega
  obtain ⟨b,after,before,same⟩ := h.atomic i i.castSucc active skipped Fin.castSucc_lt_succ
  rcases lt_trichotomy (c.position b) (c.position i.succ) with earlier|eq|later
  · exact h.wr i b active same earlier after
  · exact (ne_of_lt before) (c.uniquePosition _ _ same eq)
  · exact h.ww _ _ same.symm later before

abbrev ArmRules := MixedRules c (fun _ => True)

theorem source_precedes (h : ArmRules c) (i : Fin n) : c.source i < i.succ :=
  h.precedes c i trivial

theorem source_index (h : ArmRules c) (i : Fin n) : c.source i = i.castSucc :=
  h.predecessor c i trivial

/-- Bind the actual read and write values of LDADD to the queue proof. -/
def history (h : ArmRules c) (value : Fin (n+1) → BitVec width)
    (returned : Fin n → BitVec width) (reset : value 0 = 0)
    (rfValue : ∀ i, returned i = value (c.source i))
    (add : ∀ i, value i.succ = returned i + 1) : ClaimOrder.History width where
  count := n
  returned i := (returned i).toNat
  written i := (value i.succ).toNat
  initial i zero := by
    have eq : i.castSucc = 0 := Fin.ext zero
    simp [rfValue, source_index c h, eq, reset]
  predecessor i j next := by
    have eq : j.castSucc = i.succ := Fin.ext next.symm
    rw [rfValue, source_index c h, eq]
  increment i := by simp [add, BitVec.toNat_add, Nat.add_mod_mod]

/-- Once a callback takes its exhausted branch, it has no later fetch in
    instruction order. Internal write coherence transfers that property to the
    modification order required by the queue theorem. -/
theorem returned_queue (h : ArmRules c) (value : Fin (n+1) → BitVec width)
    (returned : Fin n → BitVec width) (reset : value 0 = 0)
    (rfValue : ∀ i, returned i = value (c.source i))
    (add : ∀ i, value i.succ = returned i + 1)
    (actor : Fin n → Fin workers)
    (sameThread : ∀ i j, actor i = actor j → c.thread i.succ = c.thread j.succ)
    (exitBranch : ∀ i j, jobs ≤ (returned i).toNat → actor i = actor j →
      ¬ c.position i.succ < c.position j.succ)
    (capacity : jobs + workers < 2 ^ width) (stop : Fin n)
    (exit : jobs ≤ (returned stop).toNat) (k : Fin jobs) :
    ∃ claim : Fin n, claim.val < stop.val ∧ (returned claim).toNat = k.val ∧
      ∀ other, (returned other).toNat = k.val → other = claim := by
  let log := history c h value returned reset rfValue add
  apply ClaimOrder.returned_exhausts_once log ⟨actor,?_⟩ capacity stop exit k
  intro i j done before same
  have order : i.succ < j.succ := by simpa using before
  have thread := sameThread i j same
  rcases lt_trichotomy (c.position i.succ) (c.position j.succ) with early|eq|late
  · exact exitBranch i j done same early
  · exact (ne_of_lt order) (c.uniquePosition _ _ thread eq)
  · exact h.ww _ _ thread.symm late order

/-- Write events in the newest-first order consumed by the guard proof. -/
def writePrefix (write : Fin (n+1) → E) (k : Nat) (bound : k ≤ n) : List E :=
  match k with
  | 0 => [write 0]
  | j+1 => write ⟨j+1,by omega⟩ :: writePrefix write j (by omega)

private theorem prefix_member (write : Fin (n+1) → E) (k : Nat) (bound : k ≤ n)
    (hw : w ∈ writePrefix write k bound) :
    ∃ i : Fin (n+1), i.val ≤ k ∧ w = write i := by
  induction k with
  | zero => exact ⟨0,by simp,List.mem_singleton.mp hw⟩
  | succ j ih =>
    rcases List.mem_cons.mp hw with eq|older
    · exact ⟨⟨j+1,by omega⟩,Nat.le_refl _,eq⟩
    · obtain ⟨i,le,eq⟩ := ih (by omega) older
      exact ⟨i,by omega,eq⟩

theorem prefix_order (write : Fin (n+1) → E) (co : E → E → Prop)
    (ordered : ∀ i j, i < j → co (write i) (write j)) (k : Nat) (bound : k ≤ n) :
    (writePrefix write k bound).Pairwise (fun newer older => co older newer) := by
  induction k with
  | zero => simp [writePrefix]
  | succ j ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (by omega)⟩
    intro w hw
    obtain ⟨i,le,rfl⟩ := prefix_member write j (by omega) hw
    exact ordered i _ (Nat.lt_succ_of_le le)

/-- For an epoch reset followed by successful LSE flag updates and
    decrements, the guard's retirement chain follows from native rf and
    instruction pairing for the coherence enumeration. -/
theorem retirement (h : ArmRules c) (g : RC11.Candidate E)
    (write : Fin (n+1) → E) (read : Fin n → E)
    (rf : ∀ i, g.rf (write (c.source i)) (read i))
    (pairs : ∀ i, g.rmw (read i) (write i.succ))
    (k : Nat) (bound : k ≤ n) :
    RC11.Retirement g (writePrefix write k bound) (write ⟨k,by omega⟩) := by
  induction k with
  | zero => exact .first _
  | succ j ih =>
    let i : Fin n := ⟨j,by omega⟩
    have source := rf i
    rw [source_index c h i] at source
    exact .next (ih (by omega)) ⟨read i,source,pairs i⟩

end ParallelCached.ArmTickets
