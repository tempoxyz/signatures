import Parallel.CacheArmTickets
import Parallel.CacheArmGuardWindow
import Parallel.PoolBusyProjection

namespace ParallelCached.ArmBusy
open ArmTickets ParallelPool.Borrow

/-- The two instructions that modify a published pool's busy byte. A failed
    compare-and-swap has no write in the coherence enumeration. -/
inductive Change where
  | claim | unlock
  deriving DecidableEq

def Change.action : Change → FlagAction
  | .claim => .win
  | .unlock => .release

def Change.byte : Change → Bool
  | .claim => true
  | .unlock => false

structure Writes (n : Nat) (Call : Type) where
  counter : Counter n
  change : Fin n → Change
  actor : Fin n → Call
  byte : Fin (n+1) → Bool
  initial : byte 0 = false
  store : ∀ i, byte i.succ = (change i).byte
  success : ∀ i, change i = .claim → byte (counter.source i) = false
  arm : MixedRules counter (fun i => change i = .claim)

variable {n : Nat} {Call : Type} (w : Writes n Call)

def Writes.log (w : Writes n Call) (k : Nat) (bound : k ≤ n) : List (Call × FlagAction) :=
  match k with
  | 0 => []
  | j+1 => (w.actor ⟨j,by omega⟩,(w.change ⟨j,by omega⟩).action) :: w.log j (by omega)

/-- Project all writes, in coherence order, to the shared flag machine.
    An ordinary unlock store may overwrite either value at this stage. -/
theorem Writes.flagTrace (k : Nat) (bound : k ≤ n) :
    FlagTrace (w.byte ⟨k,by omega⟩) (w.log k bound) := by
  induction k with
  | zero => simpa [Writes.log,w.initial] using (FlagTrace.init (Call := Call))
  | succ j ih =>
    let i : Fin n := ⟨j,by omega⟩
    have prior := ih (by omega)
    change FlagTrace (w.byte i.succ) ((w.actor i,(w.change i).action) :: _)
    rw [w.store]
    cases op : w.change i with
    | unlock => exact .release prior _
    | claim =>
      have old := w.success i op
      rw [w.arm.predecessor w.counter i op] at old
      change FlagTrace (w.byte i.castSucc) _ at prior
      rw [old] at prior
      exact .win prior _

/-- Replay the independently certified dispatcher walks against coherence
    order. Losing CAS instructions occur only in the local control paths. -/
theorem Writes.ownership [DecidableEq Call] (k : Nat) (bound : k ≤ n)
    (graph : Call → List DispatchEdge) (states : Call → List DispatchState)
    (checked : ∀ id, dispatchCertificate (graph id) (states id) = true)
    (walks : ∀ id, ∃ pc ops, DispatchWalk (graph id) pc ops ∧
      invocation id (w.log k bound) = ops.filter (· != .lose)) :
    ∃ epoch live history, BusyMachine epoch (w.byte ⟨k,by omega⟩) live history ∧
      ∀ id, id ∈ live ↔ invocation id (w.log k bound) = [.win] := by
  apply (w.flagTrace k bound).project
  intro id
  obtain ⟨pc,ops,walk,eq⟩ := walks id
  rw [eq]
  rcases walk.localGuard (checked id) with h|h|h|h <;> rw [h] <;> unfold LocalGuard <;> decide

/-- Every successful busy CAS after the initial write reads the release
    store immediately preceding it, including in a history with many owners. -/
theorem Writes.previous_unlock (i : Fin n) (win : w.change i = .claim) (prior : 0 < i.val) :
    ∃ j : Fin n, j.succ = i.castSucc ∧ w.change j = .unlock ∧ w.counter.source i = j.succ := by
  let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  have prev : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
  have source := w.arm.predecessor w.counter i win
  have old := w.success i win
  rw [source,← prev,w.store] at old
  exact ⟨j,prev,by cases op : w.change j <;> simp_all [Change.byte],source.trans prev.symm⟩

/-- Construct the reset-order witness consumed by the returning guard. The
    previous owner's identity is taken from the modification that supplied
    the successful CAS, not from the bit pattern of its read result. -/
theorem Writes.reset_order (m : ArmReadback.Events E) (i : Fin n)
    (win : w.change i = .claim) (prior : 0 < i.val)
    (write : Fin (n+1) → E) (read : Fin n → E) (join reset : Call → E)
    (rf : m.rf (write (w.counter.source i)) (read i))
    (issued : m.po (read i) (reset (w.actor i)))
    (acquire : m.acquire (read i)) (rm : m.mem (read i))
    (dropped : ∀ j, w.change j = .unlock → m.po (join (w.actor j)) (write j.succ) ∧
      m.release (write j.succ) ∧ m.mem (write j.succ))
    (wt : ∀ j, m.thread (write j) = w.counter.thread j)
    (rt : m.thread (read i) = w.counter.thread i.succ)
    (localOrder : ∀ j, w.counter.thread j = w.counter.thread i.succ →
      w.counter.position j < w.counter.position i.succ → m.po (write j) (read i))
    (poThread : ∀ {a b}, m.po a b → m.thread a = m.thread b)
    (trans : ∀ {a b c}, m.po a b → m.po b c → m.po a c) :
    ∃ j : Fin n, j.succ = i.castSucc ∧ w.change j = .unlock ∧
      ArmReadback.ResetOrder m (join (w.actor j)) (reset (w.actor i)) := by
  obtain ⟨j,prev,unlock,source⟩ := w.previous_unlock i win prior
  obtain ⟨dropped,release,wm⟩ := dropped j unlock
  rw [source] at rf
  refine ⟨j,prev,unlock,?_⟩
  by_cases localThread : w.counter.thread j.succ = w.counter.thread i.succ
  · have earlier : j.succ < i.succ := prev ▸ Fin.castSucc_lt_succ
    have before : w.counter.position j.succ < w.counter.position i.succ :=
      lt_of_le_of_ne (le_of_not_gt (fun after => w.arm.ww _ _ localThread.symm after earlier))
        (fun eq => (ne_of_lt earlier) (w.counter.uniquePosition _ _ localThread eq))
    have ordered := trans dropped (trans (localOrder _ localThread before) issued)
    exact .same (poThread ordered) ordered
  · exact .handoff _ _ dropped release wm rf (by simpa [wt,rt] using localThread) acquire rm issued

end ParallelCached.ArmBusy
