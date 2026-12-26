import Parallel.CacheArmSlot

namespace ParallelCached.ArmCoherence
open ParallelPool.Borrow ArmReadback

variable {E A : Type} (g : Execution E A) {a : A} {n epochs : Nat} (ns : Numbering g a n)

/-- The reset and later counter modifications occupy consecutive coherence
    indices. Each update names the slot publication observed by its worker.
    Its publication's invocation may initially differ from its reset's. -/
structure EpochSlices (n epochs : Nat) where
  offset : Fin epochs → Nat
  count : Fin epochs → Nat
  fits : ∀ e, offset e + count e ≤ n
  separate : ∀ d e, d < e → offset d + count d < offset e
  workers : Fin epochs → Nat
  origin : ∀ e, Fin (count e) → Fin epochs
  slot : ∀ e, Fin (count e) → Nat
  assigned : ∀ e i, slot e i < workers (origin e i)
  flag : ∀ e, Fin (count e) → Bool

variable (s : EpochSlices n epochs)

def EpochSlices.resetIndex (e : Fin epochs) : Fin (n+1) := ⟨s.offset e,by have := s.fits e; omega⟩
def EpochSlices.updateIndex (e : Fin epochs) (i : Fin (s.count e)) : Fin (n+1) :=
  ⟨s.offset e + (i.val+1),by have := s.fits e; have := i.isLt; omega⟩

/-- If the reset precedes a slot publication whose acquire precedes a
    counter update on the helper, the reset is strictly earlier in counter
    coherence order, even before any invocation intervals are constructed. -/
theorem Numbering.published_after_reset (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (reset update : Fin (n+1)) (swap read : E)
    (resetMem : m.mem (ns.event g reset)) (updateMem : m.mem (ns.event g update))
    (issued : m.po (ns.event g reset) swap) (release : m.release swap) (sm : m.mem swap)
    (rf : m.rf swap read) (other : m.thread swap ≠ m.thread read)
    (acquire : m.acquire read) (rm : m.mem read) (used : m.po read (ns.event g update))
    (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y) : reset < update := by
  have different : m.thread (ns.event g update) ≠ m.thread (ns.event g reset) := fun eq =>
    other ((poThread issued).symm.trans (eq.symm.trans (poThread used).symm))
  apply lt_of_le_of_ne _ (fun eq => different (congrArg (fun i => m.thread (ns.event g i)) eq.symm))
  apply le_of_not_gt
  intro back
  have path := ((Relation.TransGen.single (ArmReadback.Edge.toRelease resetMem issued release)).tail
    (.observedRF sm rf other rm)).tail (.fromAcquire acquire used updateMem)
  exact legal.externalOrder _ (path.tail (.observedCA updateMem
    (.inr (sameCO ▸ (ns.before _ _).mp back)) different resetMem))

/-- The observed release of a pending slot places its owner's reset before
    the worker's counter update. This prevents a future invocation from
    contributing to an earlier counter, independently of the guard load. -/
theorem EpochSlices.not_future {swap read : E} (m : ArmReadback.Events E) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (e : Fin epochs) (i : Fin (s.count e))
    (reset : m.mem (ns.event g (s.resetIndex (s.origin e i))))
    (store : m.mem (ns.event g (s.updateIndex e i)))
    (issued : m.po (ns.event g (s.resetIndex (s.origin e i))) swap) (release : m.release swap)
    (sm : m.mem swap) (observed : m.rf swap read) (other : m.thread swap ≠ m.thread read)
    (acquire : m.acquire read) (rm : m.mem read) (used : m.po read (ns.event g (s.updateIndex e i)))
    (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y) : s.origin e i ≤ e := by
  have causal := ns.published_after_reset g m legal sameCO _ _ _ _ reset store issued release sm observed other
    acquire rm used poThread
  apply le_of_not_gt
  intro future
  have bound := s.separate _ _ future
  change s.offset (s.origin e i) < s.offset e + (i.val+1) at causal
  have := i.isLt
  omega

/-- Every dispatch before the observed one finished with a low guard
    sample. Once its own updates are identified, that sample accounts for
    every slot. No subsequent update can come from the same publication. -/
theorem EpochSlices.route (noFuture : ∀ e i, s.origin e i ≤ e)
    (terminal : ∀ d, (∃ later, d < later) → (∀ i, s.origin d i = d) → ∀ w : Fin (s.workers d),
      ∃ j, s.slot d j = w.val ∧ s.flag d j = false)
    (noLater : ∀ d e, d < e → ∀ j i, s.flag d j = false → s.origin d j = s.origin e i →
      s.slot d j = s.slot e i → False) : ∀ e i, s.origin e i = e := by
  intro e
  induction e using Fin.strong_induction_on with
  | h e prior =>
    intro i
    apply eq_of_le_of_not_lt (noFuture e i)
    intro older
    let d := s.origin e i
    have assigned := s.assigned e i
    obtain ⟨j,slot,dec⟩ := terminal d ⟨e,older⟩ (prior d older) ⟨_,assigned⟩
    exact noLater d e older j i dec (prior d older j) slot

/-- Transfer the helper's final-in-instruction-order decrement to coherence
    order across reset boundaries, for the same slot and publication. -/
theorem EpochSlices.no_later (legal : Legal g) (d e : Fin epochs) (earlier : d < e)
    (j : Fin (s.count d)) (i : Fin (s.count e))
    (same : g.thread (ns.event g (s.updateIndex d j)) = g.thread (ns.event g (s.updateIndex e i)))
    (last : ¬g.position (ns.event g (s.updateIndex d j)) < g.position (ns.event g (s.updateIndex e i))) : False := by
  apply last
  apply ns.local_position g legal _ _ _ same
  change s.offset d + (j.val+1) < s.offset e + (i.val+1)
  have := s.separate d e earlier
  have := j.isLt
  omega

/-- A previous guard may have read any low word in the interval. Construct
    the corresponding decrement index for each helper directly from the raw
    64-bit counter operations. The last interval can still be in flight. -/
theorem EpochSlices.terminal_slot (legal : Legal g) (e : Fin epochs) (value : E → BitVec 64)
    (aligned : ∀ i, s.origin e i = e)
    (packed : (value (ns.event g (s.resetIndex e))).toNat = 2*s.workers e)
    (active : ∀ i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ i, let w := ns.event g (s.updateIndex e i)
      let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64))
    (routed : ∀ i j, s.slot e i = s.slot e j →
      g.thread (ns.event g (s.updateIndex e i)) = g.thread (ns.event g (s.updateIndex e j)))
    (retired : ∀ i j, s.flag e i = false → s.slot e i = s.slot e j →
      ¬g.position (ns.event g (s.updateIndex e i)) < g.position (ns.event g (s.updateIndex e j)))
    (sample : Fin (s.count e + 1))
    (low : (value (ns.atOffset g (s.offset e) (s.fits e) sample)).toNat < 2) (w : Fin (s.workers e)) :
    ∃ j, s.slot e j = w.val ∧ s.flag e j = false := by
  let worker (i : Fin (s.count e)) : Fin (s.workers e) :=
    ⟨s.slot e i,by simpa [aligned] using s.assigned e i⟩
  have base : (value (ns.atOffset g (s.offset e) (s.fits e) 0)).toNat = 2*s.workers e := by
    simpa [Numbering.atOffset,EpochSlices.resetIndex] using packed
  obtain ⟨left,trace⟩ := ns.completion_trace g legal _ (s.fits e) worker (s.flag e) value base
    active effect (fun i j eq => routed i j (congrArg Fin.val eq))
    (fun i j dec eq => retired i j dec (congrArg Fin.val eq)) sample.val (by have := sample.isLt; omega)
  have seq := joined trace low w w.isLt
  have member {hist} (h : ReleaseSequence w.val hist) : Modification.decrement w.val ∈ hist := by
    induction h with
    | head => simp
    | rmw _ _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨j,_,eq⟩ := update_origin _ _ _ (member seq)
  cases flag : s.flag e j with
  | true => simp [modification,flag] at eq
  | false => exact ⟨j,by simpa [modification,flag,worker] using eq.symm,flag⟩

/-- An earlier, closed dispatch supplies an actual guard read. No position
    in its own reset window is assumed for the source. -/
structure ClosedGuard (m : ArmReadback.Events E) (value : E → BitVec 64) (e : Fin epochs) where
  join : E
  order : CounterOrderFacts m join
  src : Fin (n+1)
  rf : m.rf (ns.event g src) join
  low : (value (ns.event g src)).toNat < 2
  reset : m.write (ns.event g (s.resetIndex e))
  before : m.po (ns.event g (s.resetIndex e)) join
  loc : m.sameLoc (ns.event g (s.resetIndex e)) join
  owner : m.thread join = m.thread (ns.event g (s.resetIndex e))
  distinct : join ≠ ns.event g (s.resetIndex e)
  read : m.read join
  mem : m.mem join
  acquire : m.acquire join
  next : ∀ h : s.offset e+s.count e < n, ResetOrder m join
    (ns.event g ⟨s.offset e+s.count e+1,by omega⟩)

structure Publication (m : ArmReadback.Events E) (e : Fin epochs) (i : Fin (s.count e)) where
  swap : E
  observe : E
  issued : m.po (ns.event g (s.resetIndex (s.origin e i))) swap
  release : m.release swap
  swapMem : m.mem swap
  rf : m.rf swap observe
  other : m.thread swap ≠ m.thread observe
  acquire : m.acquire observe
  obsMem : m.mem observe
  used : m.po observe (ns.event g (s.updateIndex e i))

/-- After a helper's decrement, its next observed job passes through an
    idle store on that worker's own slot. The two arbitrary rf sources are
    coordinates in the same slot coherence enumeration. -/
structure NextJob (m : ArmReadback.Events E) (p firstRead q secondRead : E) where
  address : A
  length : Nat
  slotMO : Numbering g address length
  first : Fin (length+1)
  second : Fin (length+1)
  cleared : Fin (length+1)
  firstSource : slotMO.event g first = p
  secondSource : slotMO.event g second = q
  seen : SlotRead g slotMO m first firstRead
  nextSeen : SlotRead g slotMO m second secondRead
  order : CounterOrderFacts m firstRead
  write : m.write (slotMO.event g cleared)
  before : m.po firstRead (slotMO.event g cleared)
  after : m.po (slotMO.event g cleared) secondRead
  own : m.thread firstRead = m.thread (slotMO.event g cleared)
  ownNext : m.thread secondRead = m.thread (slotMO.event g cleared)
  loc : m.sameLoc (slotMO.event g cleared) secondRead
  distinct : secondRead ≠ slotMO.event g cleared
  wm : ∀ i, m.mem (slotMO.event g i)

theorem NextJob.distinct_publication {m : ArmReadback.Events E} (path : NextJob g m p firstRead q secondRead)
    (legal : ArmReadback.Legal m) (sameCO : m.co = g.co) : p ≠ q := by
  intro same
  have lt := path.seen.fresh_after_clear g path.slotMO m path.nextSeen legal path.order sameCO path.cleared
    path.write path.before path.after path.own path.ownNext path.loc path.distinct path.wm
  exact (ne_of_lt lt) (path.slotMO.index.injective (Subtype.ext
    (path.firstSource.trans (same.trans path.secondSource.symm))))

/-- Resolve the origin of every update across all invocations, including
    the live final invocation. Slot publication identifies its source
    invocation; release/acquire, counter arithmetic and previous guard
    loads show that it coincides with the surrounding reset. -/
theorem EpochSlices.route_from_graph (legal : Legal g) (m : ArmReadback.Events E)
    (visibility : ArmReadback.Legal m) (sameCO : m.co = g.co) (value : E → BitVec 64)
    (writesMem : ∀ i, m.mem (ns.event g i)) (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y)
    (publication : ∀ e i, Publication g ns s m e i)
    (closed : ∀ e, (∃ later, e < later) → ClosedGuard g ns s m value e)
    (packed : ∀ e, (value (ns.event g (s.resetIndex e))).toNat = 2*s.workers e)
    (active : ∀ e i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ e i, let w := ns.event g (s.updateIndex e i)
      let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64))
    (routed : ∀ d e j i, s.slot d j = s.slot e i → s.origin d j = s.origin e i →
      g.thread (ns.event g (s.updateIndex d j)) = g.thread (ns.event g (s.updateIndex e i)))
    (published : Fin epochs → List E)
    (source : ∀ e i, (published (s.origin e i))[s.slot e i]? = some (publication e i).swap)
    (newJob : ∀ d e j i, s.flag d j = false → s.slot d j = s.slot e i →
      g.thread (ns.event g (s.updateIndex d j)) = g.thread (ns.event g (s.updateIndex e i)) →
      g.position (ns.event g (s.updateIndex d j)) < g.position (ns.event g (s.updateIndex e i)) →
      Nonempty (NextJob g m (publication d j).swap (publication d j).observe
        (publication e i).swap (publication e i).observe)) :
    ∀ e i, s.origin e i = e := by
  have retired d e j i (dec : s.flag d j = false) (slot : s.slot d j = s.slot e i)
      (origin : s.origin d j = s.origin e i) (later : g.position (ns.event g (s.updateIndex d j)) <
        g.position (ns.event g (s.updateIndex e i))) : False := by
    obtain ⟨path⟩ := newJob d e j i dec slot (routed d e j i slot origin) later
    apply path.distinct_publication g visibility sameCO
    have first := source d j
    rw [slot,origin] at first
    exact Option.some.inj (first.symm.trans (source e i))
  apply s.route
  · intro e i
    let p := publication e i
    exact s.not_future g ns m visibility sameCO e i (writesMem _) (writesMem _) p.issued p.release
      p.swapMem p.rf p.other p.acquire p.obsMem p.used poThread
  · intro e prior aligned w
    let c := closed e prior
    obtain ⟨lo,hi⟩ := ns.guard_range g m visibility c.order sameCO _ (s.fits e) c.src c.rf
      (by simpa [Numbering.atOffset,EpochSlices.resetIndex] using c.reset)
      (by simpa [Numbering.atOffset,EpochSlices.resetIndex] using c.before)
      (by simpa [Numbering.atOffset,EpochSlices.resetIndex] using c.loc)
      (by simpa [Numbering.atOffset,EpochSlices.resetIndex] using c.owner)
      (by simpa [Numbering.atOffset,EpochSlices.resetIndex] using c.distinct)
      c.read c.mem c.acquire writesMem c.next
    let sample : Fin (s.count e+1) := ⟨c.src.val - s.offset e,by omega⟩
    have eq : ns.atOffset g (s.offset e) (s.fits e) sample = ns.event g c.src :=
      congrArg (ns.event g) (Fin.ext (by dsimp [sample]; omega))
    exact s.terminal_slot g ns legal e value aligned (packed e) (active e) (effect e)
      (fun i j slot => routed e e i j slot ((aligned i).trans (aligned j).symm))
      (fun i j dec slot => retired e e i j dec slot ((aligned i).trans (aligned j).symm))
      sample (eq ▸ c.low) w
  · intro d e earlier j i dec origin slot
    exact s.no_later g ns legal d e earlier j i (routed d e j i slot origin) (retired d e j i dec slot origin)

end ParallelCached.ArmCoherence
