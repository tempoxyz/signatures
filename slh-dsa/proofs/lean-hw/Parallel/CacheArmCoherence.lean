import Parallel.CacheArmBusy
import Mathlib.Data.Fintype.Sort

namespace ParallelCached.ArmCoherence
open ArmTickets

/-- A single finite execution with a coherence order for the writes at each
    exact aligned footprint. The read and write halves of a single-instruction
    LSE share an instruction position. Unrelated events stay in the graph. -/
structure Execution (E Address : Type) where
  footprint : E → Option Address
  co : E → E → Prop
  thread : E → Nat
  position : E → Nat
  lse : E → Prop
  half : E → E
  source : E → E
  ordered : ∀ a, IsStrictTotalOrder {e // footprint e = some a} (fun x y => co x.val y.val)
  coLocation : ∀ {a x y}, footprint x = some a → co x y → footprint y = some a
  sourceLocation : ∀ {a w}, footprint w = some a → lse w → footprint (source (half w)) = some a
  uniquePosition : ∀ {a x y}, footprint x = some a → footprint y = some a →
    thread x = thread y → position x = position y → x = y

variable {E A : Type} (g : Execution E A)
abbrev WritesAt (a : A) := {e // g.footprint e = some a}

/-- All writes to this footprint in increasing coherence order. -/
structure Numbering (a : A) (n : Nat) where
  index : Fin (n+1) ≃ WritesAt g a
  before : ∀ i j, i < j ↔ g.co (index i).val (index j).val

theorem number [Finite E] (a : A) (init : WritesAt g a) :
    ∃ n, Nonempty (Numbering g a n) := by
  classical
  letI := Fintype.ofFinite (WritesAt g a)
  letI : Nonempty (WritesAt g a) := ⟨init⟩
  letI := g.ordered a
  letI := linearOrderOfSTO (fun x y : WritesAt g a => g.co x.val y.val)
  have positive := Fintype.card_pos (α := WritesAt g a)
  let n := Fintype.card (WritesAt g a) - 1
  have size : Fintype.card (WritesAt g a) = n+1 := by dsimp [n]; omega
  let iso := monoEquivOfFin (WritesAt g a) size
  exact ⟨n,⟨⟨iso.toEquiv,fun i j => iso.lt_iff_lt.symm⟩⟩⟩

/-- The base Arm constraints on the original events, restricted to LSE
    and full-footprint stores. The atomic exception supplies an internal
    intervening store anywhere in the original execution. -/
structure Legal : Prop where
  orderedBefore : ∃ ob : E → E → Prop, IsTrans _ ob ∧ (∀ e, ¬ob e e) ∧
    (∀ w, g.lse w → g.thread (g.source (g.half w)) ≠ g.thread w →
      ob (g.source (g.half w)) (g.half w)) ∧
    (∀ w, g.lse w → ob (g.half w) w) ∧
    (∀ x y, g.co x y → g.thread x ≠ g.thread y → ob x y)
  rw : ∀ w, g.lse w → g.thread (g.source (g.half w)) = g.thread w →
    g.source (g.half w) ≠ w ∧ ¬g.position w < g.position (g.source (g.half w))
  ww : ∀ x y, g.thread x = g.thread y → g.position x < g.position y → ¬g.co y x
  wr : ∀ w x, g.lse w → g.thread x = g.thread w → g.position x < g.position w →
    ¬g.co (g.source (g.half w)) x
  atomic : ∀ w x, g.lse w → g.co (g.source (g.half w)) x → g.co x w →
    ∃ b, g.co (g.source (g.half w)) b ∧ g.co b w ∧ g.thread b = g.thread w

variable {a : A} {n : Nat} (ns : Numbering g a n)
abbrev Numbering.event (i : Fin (n+1)) := (ns.index i).val
abbrev Numbering.active (i : Fin n) := g.lse (ns.event g i.succ)

noncomputable def Numbering.counter : Counter n := by
  classical
  exact {
    thread := fun i => g.thread (ns.event g i)
    position := fun i => g.position (ns.event g i)
    source := fun i => if h : ns.active g i then
      ns.index.symm ⟨_,g.sourceLocation (ns.index i.succ).property h⟩ else i.succ
    uniquePosition := fun i j t pos => ns.index.injective (Subtype.ext
      (g.uniquePosition (ns.index i).property (ns.index j).property t pos)) }

theorem Numbering.source_event (active : ns.active g i) :
    ns.event g ((ns.counter g).source i) = g.source (g.half (ns.event g i.succ)) := by
  classical
  simp [Numbering.counter,Numbering.event,active]

/-- Transfer the architecture rules to the numbered word. Completeness of
    the enumeration locates the witness in the Arm atomicity exception. -/
theorem Numbering.rules (legal : Legal g) :
    Nonempty (MixedRules (ns.counter g) (ns.active g)) := by
  classical
  obtain ⟨ob,trans,irrefl,rf,rmw,co⟩ := legal.orderedBefore
  let event : Sum (Fin n) (Fin (n+1)) → E :=
    Sum.elim (fun i => g.half (ns.event g i.succ)) (ns.event g)
  refine ⟨{
    ob := fun i j => ob (event i) (event j)
    trans := ⟨fun _ _ _ => trans.trans _ _ _⟩
    irrefl := fun i => irrefl (event i)
    rfExternal := ?_
    rmw := fun i hi => rmw _ hi
    coExternal := fun i j lt t => co _ _ ((ns.before i j).mp lt) t
    rw := ?_
    ww := fun i j t pos back => legal.ww _ _ t pos ((ns.before _ _).mp back)
    wr := ?_
    atomic := ?_ }⟩
  · intro i act t
    change ob (ns.event g ((ns.counter g).source i)) _
    rw [ns.source_event g act]
    apply rf _ act
    rw [← ns.source_event g act]
    exact t
  · intro i act t
    have raw := legal.rw _ act (by rw [← ns.source_event g act]; exact t)
    refine ⟨fun eq => raw.1 ?_,?_⟩
    · exact (ns.source_event g act).symm.trans (congrArg (ns.event g) eq)
    · change ¬g.position _ < g.position (ns.event g ((ns.counter g).source i))
      rw [ns.source_event g act]
      exact raw.2
  · intro i j act t pos lt
    apply legal.wr _ _ act t pos
    rw [← ns.source_event g act]
    exact (ns.before _ _).mp lt
  · intro i j act left right
    have first := (ns.before _ _).mp left
    change g.co (ns.event g ((ns.counter g).source i)) (ns.event g j) at first
    rw [ns.source_event g act] at first
    obtain ⟨b,lb,rb,t⟩ := legal.atomic _ _ act first ((ns.before _ _).mp right)
    let entry : WritesAt g a := ⟨b,g.coLocation (g.sourceLocation (ns.index i.succ).property act) lb⟩
    let k := ns.index.symm entry
    have hit : ns.event g k = b := congrArg Subtype.val (ns.index.apply_symm_apply entry)
    refine ⟨k,(ns.before _ _).mpr ?_,(ns.before _ _).mpr ?_,?_⟩
    · change g.co (ns.event g ((ns.counter g).source i)) (ns.event g k)
      rwa [ns.source_event g act,hit]
    · change g.co (ns.event g k) (ns.event g i.succ)
      rwa [hit]
    · change g.thread (ns.event g k) = _
      rwa [hit]

theorem Numbering.lse_source (legal : Legal g) (active : ns.active g i) :
    g.source (g.half (ns.event g i.succ)) = ns.event g i.castSucc := by
  obtain ⟨rules⟩ := ns.rules g legal
  rw [← ns.source_event g active, rules.predecessor _ i active]

theorem Numbering.first (init : WritesAt g a) (least : ∀ x : WritesAt g a, ¬g.co x.val init.val) :
    ns.index 0 = init := by
  let j := ns.index.symm init
  have eq : ns.index j = init := ns.index.apply_symm_apply init
  by_contra ne
  have positive : (0 : Fin (n+1)) < j := lt_of_le_of_ne (Fin.zero_le _) (fun h => ne (h ▸ eq))
  exact least _ (eq ▸ (ns.before 0 j).mp positive)

/-- Build the busy-byte model from the shared graph and the two decoded
    store classes. Ordinary releases impose no read-half constraints. -/
noncomputable def Numbering.busy (legal : Legal g) (change : Fin n → ArmBusy.Change)
    (decoded : ∀ i, change i = .claim ↔ ns.active g i)
    (actor : Fin n → Call) (value : E → Bool) (initial : value (ns.event g 0) = false)
    (store : ∀ i, value (ns.event g i.succ) = (change i).byte)
    (success : ∀ i, change i = .claim → value (g.source (g.half (ns.event g i.succ))) = false) :
    ArmBusy.Writes n Call where
  counter := ns.counter g
  change := change
  actor := actor
  byte i := value (ns.event g i)
  initial := initial
  store := store
  success i win := by rw [ns.source_event g ((decoded i).mp win)]; exact success i win
  arm := by
    have same : (fun i => change i = .claim) = ns.active g := funext fun i => propext (decoded i)
    rw [same]
    exact (ns.rules g legal).some

/-- Consecutive writes between two resets can be indexed without discarding
    the rest of the graph. In particular the rf source initially ranges over
    every write, including those of older and younger owners. -/
def Numbering.atOffset (offset : Nat) (bound : offset + k ≤ n) (i : Fin (k+1)) : E :=
  ns.event g ⟨offset+i.val,by have := i.isLt; omega⟩

theorem Numbering.slice_source (legal : Legal g) (offset : Nat) (bound : offset + k ≤ n)
    (i : Fin k) (active : g.lse (ns.atOffset g offset bound i.succ)) :
    g.source (g.half (ns.atOffset g offset bound i.succ)) = ns.atOffset g offset bound i.castSucc := by
  let j : Fin n := ⟨offset+i.val,by have := i.isLt; omega⟩
  exact ns.lse_source g legal (i := j) active

def Numbering.ticketHistory (legal : Legal g) (offset : Nat) (bound : offset + k ≤ n)
    (active : ∀ i : Fin k, g.lse (ns.atOffset g offset bound i.succ))
    (value : E → BitVec width) (returned : Fin k → BitVec width)
    (reset : value (ns.atOffset g offset bound 0) = 0)
    (fromRead : ∀ i, returned i = value (g.source (g.half (ns.atOffset g offset bound i.succ))))
    (add : ∀ i, value (ns.atOffset g offset bound i.succ) = returned i + 1) : ClaimOrder.History width where
  count := k
  returned i := (returned i).toNat
  written i := (value (ns.atOffset g offset bound i.succ)).toNat
  initial i zero := by
    have eq : i.castSucc = 0 := Fin.ext zero
    simp [fromRead,ns.slice_source g legal offset bound i (active i),eq,reset]
  predecessor i j next := by
    have eq : j.castSucc = i.succ := Fin.ext next.symm
    rw [fromRead,ns.slice_source g legal offset bound j (active j),eq]
  increment i := by simp [add,BitVec.toNat_add,Nat.add_mod_mod]

/-- In the coherent sequence, writes by the same helper appear in
    instruction order even when unrelated helpers interleave. -/
theorem Numbering.local_position (legal : Legal g) (i j : Fin (n+1)) (before : i < j)
    (same : g.thread (ns.event g i) = g.thread (ns.event g j)) :
    g.position (ns.event g i) < g.position (ns.event g j) := by
  have co := (ns.before i j).mp before
  apply lt_of_le_of_ne (le_of_not_gt (fun later => legal.ww _ _ same.symm later co))
  intro eq
  exact (ne_of_lt before) (ns.index.injective (Subtype.ext
    (g.uniquePosition (ns.index i).property (ns.index j).property same eq)))

structure TicketIndices (returned : Fin k → Nat) (jobs workers : Nat) : Prop where
  bound : k ≤ jobs + workers
  numbered : ∀ i, returned i = i.val

/-- A destination in the row selected by a fetch cannot occur in a row
    selected by any other fetch, including one issued by the same worker. -/
theorem TicketIndices.cell_exclusive {returned : Fin k → Nat}
    (tickets : TicketIndices returned jobs workers) (rows : List (List Nat)) (unique : rows.flatten.Nodup)
    {i j : Fin k} (left : rows[returned i]? = some xs) (right : rows[returned j]? = some ys)
    (first : slot ∈ xs) (second : slot ∈ ys) : i = j := by
  rw [tickets.numbered] at left right
  obtain ⟨hi,hx⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj,hy⟩ := List.getElem?_eq_some_iff.mp right
  subst xs
  subst ys
  have across := List.pairwise_iff_getElem.mp (List.pairwise_flatten.mp unique).2
  rcases lt_trichotomy i.val j.val with before | eq | after
  · exact False.elim (across _ _ hi hj before slot first slot second rfl)
  · exact Fin.ext eq
  · exact False.elim (across _ _ hj hi after slot second slot first rfl)

/-- The old word observed by each linked LDADD is its queue index within
    this dispatch. Older owners of the address may precede the reset.
    The number of actual fetches is bounded by finite worker returns. -/
theorem Numbering.ticket_indices (legal : Legal g) (offset : Nat) (bound : offset + k ≤ n)
    (value : E → BitVec width) (reset : value (ns.atOffset g offset bound 0) = 0)
    (active : ∀ i : Fin k, g.lse (ns.atOffset g offset bound i.succ))
    (add : ∀ i : Fin k, let w := ns.atOffset g offset bound i.succ
      value w = value (g.source (g.half w)) + 1)
    (actor : Fin k → Fin workers)
    (thread : ∀ i j, actor i = actor j →
      g.thread (ns.atOffset g offset bound i.succ) = g.thread (ns.atOffset g offset bound j.succ))
    (exhaust : ∀ i j, let w := ns.atOffset g offset bound i.succ
      jobs ≤ (value (g.source (g.half w))).toNat → actor i = actor j →
      ¬ g.position w < g.position (ns.atOffset g offset bound j.succ))
    (capacity : jobs + workers < 2^width) :
    TicketIndices (fun i : Fin k => (value (g.source (g.half (ns.atOffset g offset bound i.succ)))).toNat) jobs workers := by
  let old := fun i : Fin k => value (g.source (g.half (ns.atOffset g offset bound i.succ)))
  let h := ns.ticketHistory g legal offset bound active value old reset (fun _ => rfl) add
  have calls : ClaimOrder.Invocations h jobs workers := by
    refine ⟨actor,?_⟩
    intro i j done earlier same
    apply exhaust i j done same
    apply ns.local_position g legal _ _ _ (thread i j same)
    change offset + (i.val+1) < offset + (j.val+1)
    omega
  have room := ClaimOrder.count_le h calls capacity
  refine ⟨room,?_⟩
  intro i
  have small : i.val < 2^width := lt_of_lt_of_le i.isLt (le_trans room capacity.le)
  change h.returned i = i.val
  exact (ClaimOrder.ticket h i).trans (Nat.mod_eq_of_lt small)

/-- Construct the completion chain in the RC11 event view of the same
    finite run. Only the decoded instruction pairs and their actual read
    sources are supplied, with no epoch-local modification-order premise. -/
theorem Numbering.retirement (legal : Legal g) (graph : RC11.Candidate E)
    (offset : Nat) (bound : offset + k ≤ n)
    (active : ∀ i : Fin k, g.lse (ns.atOffset g offset bound i.succ))
    (rf : ∀ i : Fin k, let r := g.half (ns.atOffset g offset bound i.succ); graph.rf (g.source r) r)
    (pairs : ∀ i : Fin k, let w := ns.atOffset g offset bound i.succ; graph.rmw (g.half w) w)
    (j : Nat) (le : j ≤ k) :
    RC11.Retirement graph (writePrefix (ns.atOffset g offset bound) j le)
      (ns.atOffset g offset bound ⟨j,by omega⟩) := by
  induction j with
  | zero => exact .first _
  | succ j ih =>
    let i : Fin k := ⟨j,by omega⟩
    have read := rf i
    dsimp only at read
    rw [ns.slice_source g legal offset bound i (active i)] at read
    exact .next (ih (by omega)) ⟨_,read,pairs i⟩

end ParallelCached.ArmCoherence
