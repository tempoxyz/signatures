import Parallel.CacheArmEpochRouting
import Parallel.CacheJobCollect
import Mathlib.Order.Preorder.Finite

namespace ParallelCached.ArmCoherence

/- Reset instructions selected from the coherence numbering of a single
    completion counter. The initial pool allocation need not be a dispatch. -/
variable {n : Nat} (resets : Finset (Fin (n+1)))

abbrev resetAt (e : Fin resets.card) : Fin (n+1) := (resets.orderIsoOfFin rfl e).val

def stopAt (e : Fin resets.card) : Nat :=
  if h : e.val+1 < resets.card then (resetAt resets ⟨e.val+1,h⟩).val else n+1

def updateCount (e : Fin resets.card) := stopAt resets e - (resetAt resets e).val - 1

theorem reset_mono {d e : Fin resets.card} (lt : d < e) : resetAt resets d < resetAt resets e :=
  (resets.orderIsoOfFin rfl).strictMono lt

theorem stop_bounds (e : Fin resets.card) : (resetAt resets e).val < stopAt resets e ∧ stopAt resets e ≤ n+1 := by
  unfold stopAt
  split
  · exact ⟨reset_mono resets (Fin.lt_def.mpr (Nat.lt_succ_self _)),(resetAt resets _).isLt.le⟩
  · exact ⟨(resetAt resets e).isLt,le_rfl⟩

theorem stop_separates {d e : Fin resets.card} (lt : d < e) : stopAt resets d ≤ (resetAt resets e).val := by
  have next : d.val+1 < resets.card := lt_of_le_of_lt (show d.val+1 ≤ e.val from lt) e.isLt
  rw [stopAt,dite_eq_left next]
  exact (resets.orderIsoOfFin rfl).monotone (show (⟨d.val+1,next⟩ : Fin _) ≤ e from lt)

def layoutIndex (e : Fin resets.card) (i : Fin (updateCount resets e)) : Fin (n+1) :=
  ⟨(resetAt resets e).val + (i.val+1),by
    have := i.isLt
    have := stop_bounds resets e
    unfold updateCount at *
    omega⟩

theorem layout_bounds (e : Fin resets.card) (i : Fin (updateCount resets e)) :
    resetAt resets e < layoutIndex resets e i ∧ (layoutIndex resets e i).val < stopAt resets e := by
  have := i.isLt
  have := stop_bounds resets e
  change (resetAt resets e).val < _ ∧ _ < _
  dsimp only [layoutIndex,updateCount] at *
  omega

theorem layout_not_reset (e : Fin resets.card) (i : Fin (updateCount resets e)) :
    layoutIndex resets e i ∉ resets := by
  intro mem
  let hit := (resets.orderIsoOfFin rfl).symm ⟨_,mem⟩
  have eq : resetAt resets hit = layoutIndex resets e i :=
    congrArg Subtype.val ((resets.orderIsoOfFin rfl).apply_symm_apply ⟨_,mem⟩)
  obtain ⟨later,within⟩ := layout_bounds resets e i
  rw [← eq] at later within
  exact (Nat.not_lt_of_ge (stop_separates resets ((resets.orderIsoOfFin rfl).lt_iff_lt.mp later))) within

/-- Every non-reset write after a reset belongs to exactly one interval.
    This includes adjacent resets, the last interval, and unfinished jobs. -/
theorem layout_covers (w : Fin (n+1)) (update : w ∉ resets)
    (prior : ∃ r ∈ resets, r < w) :
    ∃! e : Fin resets.card, ∃ i, layoutIndex resets e i = w := by
  classical
  let prev := resets.filter (· < w)
  have nonempty : prev.Nonempty := by
    obtain ⟨r,mem,lt⟩ := prior
    exact ⟨r,Finset.mem_filter.mpr ⟨mem,lt⟩⟩
  let r := prev.max' nonempty
  obtain ⟨member,before⟩ := Finset.mem_filter.mp (prev.max'_mem nonempty)
  let e := (resets.orderIsoOfFin rfl).symm ⟨r,member⟩
  have eq : resetAt resets e = r :=
    congrArg Subtype.val ((resets.orderIsoOfFin rfl).apply_symm_apply ⟨_,member⟩)
  have within : w.val < stopAt resets e := by
    unfold stopAt
    split
    next h =>
      let next : Fin resets.card := ⟨e.val+1,h⟩
      have greater : r < resetAt resets next := eq ▸ reset_mono resets (show e < next from Nat.lt_succ_self _)
      by_contra! late
      have ne : resetAt resets next ≠ w := fun same => update (same ▸ (resets.orderIsoOfFin rfl next).property)
      have smaller : resetAt resets next < w := lt_of_le_of_ne late ne
      exact (not_lt_of_ge (prev.le_max' _ (Finset.mem_filter.mpr ⟨(resets.orderIsoOfFin rfl next).property,smaller⟩))) greater
    next => exact w.isLt
  have lower : (resetAt resets e).val < w.val := eq ▸ before
  let i : Fin (updateCount resets e) := ⟨w.val - (resetAt resets e).val - 1,by unfold updateCount; omega⟩
  refine ⟨e,⟨i,Fin.ext (by change (resetAt resets e).val + (w.val - (resetAt resets e).val - 1 + 1) = w.val; omega)⟩,?_⟩
  rintro d ⟨j,hit⟩
  obtain ⟨lo,hi⟩ := layout_bounds resets d j
  rw [hit] at lo hi
  rcases lt_trichotomy d e with lt|same|gt
  · have := stop_separates resets lt
    omega
  · exact same
  · have := stop_separates resets gt
    change (resetAt resets d).val < w.val at lo
    omega

/-- The next interval begins at the very next write after this one ends,
    or the end of the numbered execution is reached. -/
theorem layout_next (e : Fin resets.card) :
    let endIndex := (resetAt resets e).val + updateCount resets e
    endIndex = n ∨ ∃ next : Fin resets.card, next.val = e.val+1 ∧
      (resetAt resets next).val = endIndex+1 := by
  have bounds := stop_bounds resets e
  dsimp only
  by_cases later : e.val+1 < resets.card
  · right
    refine ⟨⟨e.val+1,later⟩,rfl,?_⟩
    simp only [updateCount,stopAt,dite_eq_left later] at *
    omega
  · left
    simp only [updateCount,stopAt,dite_eq_right later] at *
    omega

/-- Classification of a decoded helper RMW by the publication it saw. The
    owner's reset is a write selected from the same execution. -/
structure HelperUpdate (workers : resets → Nat) where
  dispatch : resets
  worker : Fin (workers dispatch)
  mark : Bool

def layoutSlices (workers : resets → Nat)
    (helper : ∀ w : Fin (n+1), w ≠ 0 → w ∉ resets → HelperUpdate resets workers) :
    EpochSlices n resets.card := by
  let job (e : Fin resets.card) (i : Fin (updateCount resets e)) :=
    helper (layoutIndex resets e i) (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (layout_bounds resets e i).1))
      (layout_not_reset resets e i)
  exact {
    offset := fun e => (resetAt resets e).val
    count := updateCount resets
    fits := fun e => by have := stop_bounds resets e; unfold updateCount; omega
    separate := fun d e lt => by
      have := stop_separates resets lt
      have := stop_bounds resets d
      unfold updateCount
      omega
    workers := fun e => workers (resets.orderIsoOfFin rfl e)
    origin := fun e i => (resets.orderIsoOfFin rfl).symm (job e i).dispatch
    slot := fun e i => (job e i).worker.val
    assigned := fun e i => by simp
    flag := fun e i => (job e i).mark }

/-- Lift interval routing back to an arbitrary raw counter write. Publication
    causality supplies a preceding reset; the slot-routing theorem for the
    generated slices then identifies exactly which one it was. -/
theorem write_origin (workers : resets → Nat)
    (helper : ∀ w : Fin (n+1), w ≠ 0 → w ∉ resets → HelperUpdate resets workers)
    (routed : ∀ e i, (layoutSlices resets workers helper).origin e i = e)
    (w : Fin (n+1)) (live : w ≠ 0) (update : w ∉ resets)
    (causal : (helper w live update).dispatch.val < w) :
    ∃! e : Fin resets.card, resetAt resets e = (helper w live update).dispatch.val ∧
      ∃ i, layoutIndex resets e i = w := by
  obtain ⟨e,⟨i,eq⟩,only⟩ := layout_covers resets w update
    ⟨_,(helper w live update).dispatch.property,causal⟩
  refine ⟨e,⟨?_,i,eq⟩,fun d h => only d h.2⟩
  subst w
  let h := helper (layoutIndex resets e i) live update
  have rank : (resets.orderIsoOfFin rfl).symm h.dispatch = e := routed e i
  exact congrArg Subtype.val ((congrArg (resets.orderIsoOfFin rfl) rank).symm.trans
    ((resets.orderIsoOfFin rfl).apply_symm_apply _))

variable {E A : Type} (g : Execution E A) {a : A} (ns : Numbering g a n)

theorem Numbering.ordered_resets (arm : Legal g) (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (threads : m.thread = g.thread)
    (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y)
    (position : ∀ {x y}, m.po x y → g.position x < g.position y)
    (first next : Fin (n+1)) (wm : ∀ i, m.mem (ns.event g i))
    (handoff : ArmReadback.ResetOrder m (ns.event g first) (ns.event g next)) : first < next := by
  cases handoff with
  | same sameThread po =>
    rw [threads] at sameThread
    have lt := position po
    apply lt_of_le_of_ne (le_of_not_gt (fun back => arm.ww _ _ sameThread lt ((ns.before _ _).mp back)))
    intro eq
    rw [eq] at lt
    exact (lt_irrefl _) lt
  | handoff _ _ before release sm rf other acquire rm used =>
    exact ns.published_after_reset g m legal sameCO _ _ _ _ (wm _) (wm _) before release sm rf
      other acquire rm used poThread

private theorem increasing_of_adjacent {f : Fin k → Fin k}
    (adjacent : ∀ d e, d.val+1 = e.val → f d < f e) : StrictMono f := by
  cases k with
  | zero => intro d; exact Fin.elim0 d
  | succ k => exact Fin.strictMono_iff_lt_succ.mpr (fun i => adjacent _ _ rfl)

/-- The reset numbering obtained by sorting raw writes agrees with busy
    ownership order. Only consecutive handoffs and the reset occurring
    in each claimed frame have to be identified. -/
theorem owner_reset_rank (arm : Legal g) (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (threads : m.thread = g.thread)
    (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y)
    (position : ∀ {x y}, m.po x y → g.position x < g.position y)
    (wm : ∀ i, m.mem (ns.event g i)) (ownerReset : Fin resets.card → resets)
    (handoff : ∀ d e, d.val+1 = e.val → ArmReadback.ResetOrder m
      (ns.event g (ownerReset d).val) (ns.event g (ownerReset e).val)) :
    ∀ e, (ownerReset e).val = resetAt resets e := by
  let iso := resets.orderIsoOfFin rfl
  have mono : StrictMono (fun d => iso.symm (ownerReset d)) := by
    apply increasing_of_adjacent
    intro d e adj
    apply iso.symm.strictMono
    exact ns.ordered_resets g arm m legal sameCO threads poThread position _ _ wm (handoff d e adj)
  intro e
  have rank := congrArg iso (mono.apply_eq (x := e))
  simpa [iso,resetAt] using congrArg Subtype.val rank

/-- Every write at the counter footprint except the two worker fetch sites
    ends the previous ticket sequence. The stack address may be reused. -/
def Numbering.ticketBreaks (pc : E → Option Nat) (first back : Nat) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => pc (ns.event g i) ≠ some first ∧ pc (ns.event g i) ≠ some back

/-- Number the worker fetches immediately following a particular physical
    reset. The full coherence order determines the extent of the interval. -/
theorem Numbering.tickets_after_reset (legal : Legal g) (pc : E → Option Nat) (first back : Nat)
    (reset : WritesAt g a) (value : E → BitVec width) (zero : value reset = 0)
    (separate : pc reset ≠ some first ∧ pc reset ≠ some back)
    (effect : ∀ w, g.footprint w = some a → (pc w = some first ∨ pc w = some back) →
      g.lse w ∧ value w = value (g.source (g.half w)) + 1)
    (capacity : jobs+workers < 2^width) :
    let breaks := ns.ticketBreaks g pc first back
    let r := ns.index.symm reset
    ∃ e : Fin breaks.card, resetAt breaks e = r ∧
      let w := fun i => ns.event g (layoutIndex breaks e i)
      ∀ actor : Fin (updateCount breaks e) → Fin workers,
        (∀ i j, actor i = actor j → g.thread (w i) = g.thread (w j)) →
        (∀ i j, jobs ≤ (value (g.source (g.half (w i)))).toNat → actor i = actor j →
          ¬ g.position (w i) < g.position (w j)) →
        TicketIndices (fun i => (value (g.source (g.half (w i)))).toNat) jobs workers := by
  classical
  let breaks := ns.ticketBreaks g pc first back
  let r := ns.index.symm reset
  have actual : ns.event g r = reset.val := congrArg Subtype.val (ns.index.apply_symm_apply reset)
  have mem : r ∈ breaks := by simpa [breaks,Numbering.ticketBreaks,actual] using separate
  let e := (breaks.orderIsoOfFin rfl).symm ⟨r,mem⟩
  have atReset : resetAt breaks e = r := congrArg Subtype.val ((breaks.orderIsoOfFin rfl).apply_symm_apply ⟨r,mem⟩)
  have bound : (resetAt breaks e).val + updateCount breaks e ≤ n := by
    have := stop_bounds breaks e
    unfold updateCount
    omega
  let w := fun i => ns.event g (layoutIndex breaks e i)
  have site (i) : pc (w i) = some first ∨ pc (w i) = some back := by
    have non := layout_not_reset breaks e i
    by_cases yes : pc (w i) = some first
    · exact .inl yes
    · exact .inr ((by simpa [breaks,Numbering.ticketBreaks,w] using non :
          ¬ pc (w i) = some first → pc (w i) = some back) yes)
  have address (i) : g.footprint (w i) = some a := (ns.index _).property
  have start : value (ns.atOffset g (resetAt breaks e).val bound 0) = 0 := by
    change value (ns.event g _) = 0
    convert zero using 2
    exact (congrArg (ns.event g) (show _ = r from (Fin.ext (by simp)).trans atReset)).trans actual
  refine ⟨e,atReset,?_⟩
  dsimp only
  intro actor thread exhaust
  exact ns.ticket_indices g legal _ bound value start (fun i => (effect _ (address i) (site i)).1)
    (fun i => (effect _ (address i) (site i)).2) actor thread exhaust capacity

/-- For a valid native ticket, each byte of the packed row is at its
    nonwrapping Arm address and comes from the corresponding weighted row.
    Successful realloc may move the whole packed buffer to a new base. -/
theorem TicketIndices.packed_row {returned : Fin count → Nat} (tickets : TicketIndices returned jobs workers)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*jobs ≤ 2^64)
    (allocation : ∀ offset < 24*jobs, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 jobs offset)
    (i : Fin count) (used : returned i < jobs) (b : Fin 24) :
    let addr := base + BitVec.ofNat 64 (returned i) * 24 + BitVec.ofNat 64 b.val
    addr.toNat = base.toNat + i.val*24 + b.val ∧ heap addr.toNat = sorted (i.val*32 + 8 + b.val) := by
  rw [tickets.numbered] at used ⊢
  have inside : i.val*24 + b.val < 24*jobs := by have := b.isLt; omega
  have bound : base.toNat + i.val*24 + b.val < 2^64 := by omega
  have addr : (base + BitVec.ofNat 64 i.val * 24 + BitVec.ofNat 64 b.val).toNat =
      base.toNat + i.val*24 + b.val := by
    have repr : BitVec.ofNat 64 base.toNat = base := by simp
    conv_lhs => rw [← repr]
    change (BitVec.ofNat 64 base.toNat + BitVec.ofNat 64 i.val * BitVec.ofNat 64 24 + _).toNat = _
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  refine ⟨addr,?_⟩
  rw [addr,Nat.add_assoc,allocation _ inside]
  exact JobCollect.collect_bytes sorted 24 jobs i.val b.val used b.isLt

/-- Physical destinations decoded at the packed address selected by a fetch. -/
def packedTargets (returned : Fin count → Nat) (heap : JobCollect.Memory α) (base : BitVec 64)
    (decode : (Fin 24 → α) → List Nat) (i : Fin count) : List Nat :=
  decode (fun b => heap (base + BitVec.ofNat 64 (returned i)*24 + BitVec.ofNat 64 b.val).toNat)

/-- The row physically read by this fetch decodes to the source destinations. -/
theorem TicketIndices.packed_targets {returned : Fin count → Nat} {rows : List (List Nat)}
    (tickets : TicketIndices returned rows.length workers)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*rows.length ≤ 2^64)
    (allocation : ∀ offset < 24*rows.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 rows.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin rows.length, decode (fun b => sorted (i.val*32+8+b.val)) = rows[i.val])
    (f : Fin count) (valid : returned f < rows.length) :
    rows[returned f]? = some (packedTargets returned heap base decode f) := by
  have within : f.val < rows.length := tickets.numbered f ▸ valid
  have bytes := funext fun b => (tickets.packed_row sorted heap base fits allocation f valid b).2
  have decoded := (congrArg decode bytes).trans (source ⟨f.val,within⟩)
  rw [tickets.numbered, List.getElem?_eq_getElem within]
  exact congrArg some decoded.symm

/-- If two workers select the same destination from physical queue bytes,
    they used the same fetch. The source plan may include packed jobs
    publishing several cells per row. -/
theorem TicketIndices.packed_cell_exclusive {returned : Fin count → Nat} {rows : List (List Nat)}
    (tickets : TicketIndices returned rows.length workers) (unique : rows.flatten.Nodup)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*rows.length ≤ 2^64)
    (allocation : ∀ offset < 24*rows.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 rows.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin rows.length, decode (fun b => sorted (i.val*32+8+b.val)) = rows[i.val])
    (i j : Fin count) (hi : returned i < rows.length) (hj : returned j < rows.length) :
    ∀ slot ∈ packedTargets returned heap base decode i, slot ∈ packedTargets returned heap base decode j → i = j := by
  intro slot left right
  exact tickets.cell_exclusive rows unique
    (tickets.packed_targets sorted heap base fits allocation decode source i hi)
    (tickets.packed_targets sorted heap base fits allocation decode source j hj) left right

/-- Once a real callback observes exhaustion, every destination in the
    source plan has exactly one in-range fetch in this reset interval,
    including every active lane of a batched job. -/
theorem TicketIndices.packed_cell_owner {returned : Fin count → Nat} {rows : List (List Nat)}
    (tickets : TicketIndices returned rows.length workers) (unique : rows.flatten.Nodup)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*rows.length ≤ 2^64)
    (allocation : ∀ offset < 24*rows.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 rows.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin rows.length, decode (fun b => sorted (i.val*32+8+b.val)) = rows[i.val])
    (stop : Fin count) (exhausted : rows.length ≤ returned stop) (required : slot ∈ rows.flatten) :
    ∃! i, returned i < rows.length ∧ slot ∈ packedTargets returned heap base decode i := by
  obtain ⟨row,listed,member⟩ := List.mem_flatten.mp required
  obtain ⟨j,bound,atRow⟩ := List.mem_iff_getElem.mp listed
  rw [tickets.numbered] at exhausted
  let i : Fin count := ⟨j,lt_trans (lt_of_lt_of_le bound exhausted) stop.isLt⟩
  have index : returned i = j := tickets.numbered i
  have valid : returned i < rows.length := index ▸ bound
  have physical := tickets.packed_targets sorted heap base fits allocation decode source i valid
  rw [index,List.getElem?_eq_getElem bound,atRow] at physical
  have owns : slot ∈ packedTargets returned heap base decode i := Option.some.inj physical ▸ member
  refine ⟨i,⟨valid,owns⟩,?_⟩
  intro other h
  exact tickets.packed_cell_exclusive unique sorted heap base fits allocation decode source other i h.1 valid slot h.2 owns

/-- At the first acquire of a target flag, the only possible source in this
    allocation lifetime is its initializer. Every worker store is assigned
    to a decoded ticket and follows that ticket's acquire for the cell.
    Internal same-location read/write order excludes a later local store. -/
theorem TicketIndices.packed_flag_source {returned : Fin count → Nat} {rows : List (List Nat)}
    (tickets : TicketIndices returned rows.length workers) (unique : rows.flatten.Nodup)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*rows.length ≤ 2^64)
    (allocation : ∀ offset < 24*rows.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 rows.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin rows.length, decode (fun b => sorted (i.val*32+8+b.val)) = rows[i.val])
    (m : ArmReadback.Events E) (load : Fin count → Nat → E) (init : Nat → E) (store : E → Nat → Prop)
    (routed : ∀ w slot, store w slot → w = init slot ∨
      ∃ j, returned j < rows.length ∧ slot ∈ packedTargets returned heap base decode j ∧ m.po (load j slot) w)
    (sameThread : ∀ {r w}, m.po r w → m.thread r = m.thread w)
    (rw : ∀ {r w}, m.rf w r → m.thread w = m.thread r → ¬ m.po r w)
    (i : Fin count) (used : returned i < rows.length) (target : slot ∈ packedTargets returned heap base decode i)
    (rf : m.rf w (load i slot)) (live : store w slot) : w = init slot := by
  rcases routed w slot live with initial | ⟨j,hj,other,later⟩
  · exact initial
  · have same := tickets.packed_cell_exclusive unique sorted heap base fits allocation decode source i j used hj slot target other
    subst j
    exact False.elim (rw rf (sameThread later).symm later)

/-- The read half of the subsequent fresh-cell CAS must also observe the
    initializer. Only modifications strictly between initialization and
    claim need classification, allowing other lifetimes at this address. -/
theorem TicketIndices.packed_claim_source {returned : Fin count → Nat} {rows : List (List Nat)}
    (tickets : TicketIndices returned rows.length workers) (unique : rows.flatten.Nodup)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*rows.length ≤ 2^64)
    (allocation : ∀ offset < 24*rows.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 rows.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin rows.length, decode (fun b => sorted (i.val*32+8+b.val)) = rows[i.val])
    (g : Execution E A) (legal : Legal g) (claim : Fin count → Nat → E)
    (ns : Numbering g addr n) (init : Fin (n+1)) (cas : Fin n) (before : init < cas.succ)
    (routed : ∀ k, init < k → k < cas.succ →
      ∃ j, returned j < rows.length ∧ slot ∈ packedTargets returned heap base decode j ∧
        g.thread (ns.event g k) = g.thread (claim j slot) ∧
        g.position (claim j slot) ≤ g.position (ns.event g k))
    (i : Fin count) (used : returned i < rows.length) (target : slot ∈ packedTargets returned heap base decode i)
    (atClaim : ns.event g cas.succ = claim i slot) (active : ns.active g cas) :
    g.source (g.half (claim i slot)) = ns.event g init := by
  rw [← atClaim,ns.lse_source g legal active]
  by_cases eq : cas.castSucc = init
  · rw [eq]
  have lt : init < cas.castSucc := by
    have diff : init.val ≠ cas.val := fun h => eq (Fin.ext h.symm)
    change init.val < cas.val+1 at before
    change init.val < cas.val
    omega
  have next : cas.castSucc < cas.succ := Fin.castSucc_lt_succ
  obtain ⟨j,hj,other,thread,pos⟩ := routed cas.castSucc lt next
  have same := tickets.packed_cell_exclusive unique sorted heap base fits allocation decode source i j used hj slot target other
  subst j
  rw [← atClaim] at thread pos
  exact False.elim (Nat.not_lt_of_ge pos (ns.local_position g legal _ _ next thread))

end ParallelCached.ArmCoherence
