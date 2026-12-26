import Parallel.CacheArmBusy
import Mathlib.Data.List.Sort

namespace ParallelCached.ArmBusy
open ParallelPool.Borrow

variable {n : Nat} {Call : Type} (w : Writes n Call)

/-- A dispatcher's decoded edges on one thread. `next` is a lower bound on
    the next instruction position. The write index labels the actual busy
    instruction, which may lie inside the guard destructor. -/
inductive FrameWalk (id : Call) (thread : Nat) (graph : List DispatchEdge) :
    Nat → Nat → List (Fin n) → Prop where
  | start : FrameWalk id thread graph 0 0 []
  | quiet (prior : FrameWalk id thread graph pc next xs)
      (edge : (pc,tag,dest) ∈ graph) (silent : tag = none ∨ tag = some .lose) :
      FrameWalk id thread graph dest next xs
  | store (prior : FrameWalk id thread graph pc next xs) (i : Fin n)
      (edge : (pc,some (w.change i).action,dest) ∈ graph)
      (actor : w.actor i = id) (same : w.counter.thread i.succ = thread)
      (after : next ≤ w.counter.position i.succ) :
      FrameWalk id thread graph dest (w.counter.position i.succ + 1) (i::xs)

theorem FrameWalk.decode {id : Call} (walk : FrameWalk w id thread graph pc next xs) :
    ∃ ops, DispatchWalk graph pc ops ∧ ops.filter (· != .lose) = xs.map (fun i => (w.change i).action) := by
  induction walk with
  | start => exact ⟨[],.start,rfl⟩
  | quiet _ edge silent ih =>
    obtain ⟨ops,path,eq⟩ := ih
    rcases silent with rfl|rfl <;> exact ⟨_,path.step edge,by simpa using eq⟩
  | store _ i edge _ _ _ ih =>
    obtain ⟨ops,path,eq⟩ := ih
    refine ⟨_,path.step edge,?_⟩
    cases tag : w.change i <;> simp [tag,Change.action,eq]

theorem FrameWalk.positions {id : Call} (walk : FrameWalk w id thread graph pc next xs) :
    xs.Pairwise (· > ·) ∧ ∀ i ∈ xs, w.actor i = id ∧
      w.counter.thread i.succ = thread ∧ w.counter.position i.succ < next := by
  induction walk with
  | start => simp
  | quiet _ _ _ ih => exact ih
  | store _ i _ actor same after ih =>
    obtain ⟨sorted,bounds⟩ := ih
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro j mem
      obtain ⟨_,tj,pj⟩ := bounds j mem
      have pos := Nat.lt_of_lt_of_le pj after
      have distinct : i ≠ j := fun eq => (Nat.lt_irrefl _) (eq ▸ pos)
      exact lt_of_le_of_ne (le_of_not_gt (fun rev => w.arm.ww _ _ (tj.trans same.symm) pos
        (show i.succ < j.succ by simpa using rev))) distinct.symm
    · intro j mem
      rcases List.mem_cons.mp mem with rfl|older
      · exact ⟨actor,same,Nat.lt_succ_self _⟩
      · obtain ⟨a,t,p⟩ := bounds j older
        exact ⟨a,t,by omega⟩

private def indices (n k : Nat) (bound : k ≤ n) : List (Fin n) :=
  match k with
  | 0 => []
  | j+1 => ⟨j,by omega⟩ :: indices n j (by omega)

private theorem indices_mem (i : Fin n) (k : Nat) (bound : k ≤ n) :
    i ∈ indices n k bound ↔ i.val < k := by
  induction k with
  | zero => simp [indices]
  | succ j ih =>
    simp only [indices,List.mem_cons,Fin.ext_iff,ih (by omega)]
    omega

private theorem indices_sorted (k : Nat) (bound : k ≤ n) : (indices n k bound).Pairwise (· > ·) := by
  induction k with
  | zero => simp [indices]
  | succ j ih =>
    exact List.pairwise_cons.mpr ⟨fun i mem => (indices_mem i j (by omega)).mp mem, ih (by omega)⟩

private theorem invocation_indices [DecidableEq Call] (id : Call) (k : Nat) (bound : k ≤ n) :
    invocation id (w.log k bound) =
      ((indices n k bound).filter (fun i => w.actor i == id)).map (fun i => (w.change i).action) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    by_cases same : w.actor ⟨j,by omega⟩ = id <;> simp [Writes.log,indices,invocation,same,ih]

/-- Cover each busy write by a decoded frame. The lists may be supplied
    independently in thread order. Arm write coherence determines their
    order in the global busy history. -/
theorem Writes.frame_ownership [DecidableEq Call] (graph : Call → List DispatchEdge)
    (states : Call → List DispatchState) (checked : ∀ id, dispatchCertificate (graph id) (states id) = true)
    (paths : ∀ id, ∃ thread pc next xs, FrameWalk w id thread (graph id) pc next xs ∧
      ∀ i, w.actor i = id → i ∈ xs) :
    ∃ epoch live history, BusyMachine epoch (w.byte (Fin.last n)) live history ∧
      ∀ id, id ∈ live ↔ invocation id (w.log n (Nat.le_refl _)) = [.win] := by
  apply w.ownership n (Nat.le_refl _) graph states checked
  intro id
  obtain ⟨thread,pc,next,xs,walk,cover⟩ := paths id
  obtain ⟨ops,path,eq⟩ := walk.decode w
  refine ⟨pc,ops,path,?_⟩
  rw [eq,invocation_indices]
  congr 1
  obtain ⟨sorted,bounds⟩ := walk.positions w
  exact List.Pairwise.eq_of_mem_iff ((indices_sorted n (Nat.le_refl _)).filter _) sorted (fun i => by
    simp only [List.mem_filter,indices_mem,beq_iff_eq]
    exact ⟨fun h => cover i h.2,fun h => ⟨i.isLt,(bounds i h).1⟩⟩)

end ParallelCached.ArmBusy
