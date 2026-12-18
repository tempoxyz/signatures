import Parallel.CacheArmWorkerPath
import Parallel.CacheArmEpochRouting

namespace ParallelCached.ArmWorkerPath

open ArmCoherence ParallelPool.Borrow ArmReadback

variable {E A : Type} (g : Execution E A) (m : ArmReadback.Events E)

/-- The finite instruction path of one helper and the coherence enumeration
    of its slot. Only actual idle stores require a write event. -/
structure WorkerSlot (tid : Nat) (edges : List Edge) where
  pc : Nat → Nat
  last : Nat
  run : Follows edges pc 0 last
  address : A
  length : Nat
  mo : Numbering g address length
  idle : ∀ t, t < last → pc t = 81 → ∃ k, g.thread (mo.event g k) = tid ∧
    g.position (mo.event g k) = t ∧ m.write (mo.event g k)
  mem : ∀ k, m.mem (mo.event g k)

/-- Per-update projection. The grant read and descriptor copy recovered
    from the linked instruction path refer to this concrete counter RMW. -/
structure WorkerSlot.Observed {tid edges} (w : WorkerSlot g m tid edges)
    (update swap observe : E) : Prop where
  bounded : g.position update ≤ w.last
  assigned : ∃ d c, Assignment w.pc (g.position update) (g.position observe) d c
  worker : g.thread observe = tid
  source : g.footprint swap = some w.address
  read : m.read observe
  location : ∀ k, m.sameLoc (w.mo.event g k) observe

/-- Recover the grant read of a counter update from worker entry. The
    decoder supplies read events at instruction positions, with arbitrary
    rf sources numbered in slot coherence order. No update-to-read mapping
    is an input. -/
theorem WorkerSlot.project_update {tid edges} (w : WorkerSlot g m tid edges)
    (update : E) (ownUpdate : g.thread update = tid) (bounded : g.position update ≤ w.last)
    (site : w.pc (g.position update) = 83 ∨ w.pc (g.position update) = 127) (root : w.pc 0 = 0)
    (resume : edges.all (fun e => e.1 != 83 || e.2 == 84) = true) (preds : predCheck edges = true)
    (copies : closed edges [(77,78)] jobs = true) (jobEntry : 0 ∈ jobs ∧ 84 ∈ jobs)
    (jobEnd : 83 ∉ jobs ∧ 127 ∉ jobs) (reads : closed edges grants polls = true)
    (pollEntry : 0 ∈ polls ∧ 84 ∈ polls) (pollEnd : 77 ∉ polls)
    (decode : ∀ r d, d < w.last → Observation w.pc r d →
      ∃ observe i, g.thread observe = tid ∧ g.position observe = r ∧
        SlotRead g w.mo m i observe ∧ ∀ k, m.sameLoc (w.mo.event g k) observe)
    (po : ∀ u v, g.thread u = g.thread v → g.position u < g.position v → m.po u v) :
    ∃ observe i, w.Observed g m update (w.mo.event g i) observe ∧
      SlotRead g w.mo m i observe ∧ m.po observe update := by
  have path : Follows edges w.pc 0 (g.position update) := fun t lo hi => w.run t lo (lt_of_lt_of_le hi bounded)
  obtain ⟨r,d,c,rd,dc,cu,obs,copy,call,fresh⟩ :=
    update_assignment path root site resume preds copies jobEntry jobEnd reads pollEntry pollEnd
  obtain ⟨ev,i,own,atTime,seen,loc⟩ := decode r d (by omega) obs
  have assignment : Assignment w.pc (g.position update) r d c := ⟨rd,dc,cu,obs,copy,call,fresh⟩
  refine ⟨ev,i,⟨bounded,⟨d,c,atTime ▸ assignment⟩,own,(w.mo.index i).property,seen.read,loc⟩,
    seen,po _ _ (own.trans ownUpdate.symm) ?_⟩
  omega

/-- Construct the epoch router's clear witness from two single-update
    projections. The caller supplies neither the clear nor its order. -/
theorem WorkerSlot.nextJob {tid edges} (w : WorkerSlot g m tid edges)
    (a : w.Observed g m x p r) (b : w.Observed g m y q s)
    (dec : w.pc (g.position x) = 83) (later : g.position x < g.position y)
    (clearCut : closed edges [(81,82)] region = true) (entry : 78 ∈ region)
    (excluded : 22 ∉ region ∧ 29 ∉ region ∧ 36 ∉ region ∧ 50 ∉ region)
    (thread : m.thread = g.thread)
    (po : ∀ u v, g.thread u = g.thread v → g.position u < g.position v → m.po u v)
    (rf1 : m.rf p r) (rf2 : m.rf q s)
    (mem1 : m.mem r) (mem2 : m.mem s) (acq1 : m.acquire r) (acq2 : m.acquire s)
    (order : CounterOrderFacts m r) : Nonempty (NextJob g m p r q s) := by
  obtain ⟨d,c,first⟩ := a.assigned
  obtain ⟨e,k,second⟩ := b.assigned
  have past := second.fresh _ later dec
  have early := first.decided.trans first.copied
  have between := first.used.trans past
  have limit := (second.decided.trans (second.copied.trans second.used)).le.trans b.bounded
  have path : Follows edges w.pc (c+1) (g.position s) := fun t _ hi => w.run t (by omega) (by omega)
  obtain ⟨t,lo,hi,site⟩ := clear_between path between first.call second.seen clearCut entry excluded
  obtain ⟨idle,owner,atTime,write⟩ := w.idle t (by omega) site
  let pi := w.mo.index.symm ⟨p,a.source⟩
  let qi := w.mo.index.symm ⟨q,b.source⟩
  have hp : w.mo.event g pi = p := congrArg Subtype.val (w.mo.index.apply_symm_apply _)
  have hq : w.mo.event g qi = q := congrArg Subtype.val (w.mo.index.apply_symm_apply _)
  have left := a.worker.trans owner.symm
  have right := b.worker.trans owner.symm
  refine ⟨⟨w.address,w.length,w.mo,pi,qi,idle,hp,hq,
    ⟨hp ▸ rf1,a.read,mem1,acq1⟩,⟨hq ▸ rf2,b.read,mem2,acq2⟩,order,write,
    po _ _ left (by rw [atTime]; omega),po _ _ right.symm (by rwa [atTime]),
    thread ▸ left,thread ▸ right,b.location idle,?_,w.mem⟩⟩
  intro eq
  have same := congrArg g.position eq
  omega

variable {a : A} {n epochs : Nat} (ns : Numbering g a n) (s : EpochSlices n epochs)

abbrev updatingThread (e : Fin epochs) (i : Fin (s.count e)) :=
  g.thread (ns.event g (s.updateIndex e i))

abbrev Helper := {t : Nat // ∃ e i, updatingThread g ns s e i = t}

def helperAt (e : Fin epochs) (i : Fin (s.count e)) : Helper g ns s :=
  ⟨updatingThread g ns s e i,e,i,rfl⟩

/-- Identities in the global counter enumeration for a reached low guard. -/
structure JoinedSlice (e : Fin epochs) (src : Fin (n+1)) : Prop where
  last : src.val = s.offset e + s.count e
  uniqueRetire : ∀ w : Fin (s.workers e), ∃! i, s.slot e i = w.val ∧ s.flag e i = false
  finalRetire : 0 < s.workers e → ∃ i, s.updateIndex e i = src ∧ s.flag e i = false

/-- Route updates to the reset of the invocation that published their job.
    The worker inputs describe one update at a time. Equality of the source
    swap identifies the slot and its worker; the linked path supplies any
    clear needed between two observations by that worker. -/
theorem route_workers (legal : ArmCoherence.Legal g) (visibility : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (threads : m.thread = g.thread) (value : E → BitVec 64)
    (writesMem : ∀ i, m.mem (ns.event g i)) (poThread : ∀ {x y}, m.po x y → m.thread x = m.thread y)
    (po : ∀ u v, g.thread u = g.thread v → g.position u < g.position v → m.po u v)
    (publication : ∀ e i, Publication g ns s m e i)
    (guard : ∀ e, (∃ later, e < later) → ClosedGuard g ns s m value e)
    (packed : ∀ e, (value (ns.event g (s.resetIndex e))).toNat = 2*s.workers e)
    (active : ∀ e i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ e i, let w := ns.event g (s.updateIndex e i)
      let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64))
    (published : Fin epochs → List E)
    (source : ∀ e i, (published (s.origin e i))[s.slot e i]? = some (publication e i).swap)
    (edges : List Edge) (walk : ∀ t : Helper g ns s, WorkerSlot g m t.val edges)
    (owner : A → Nat) (owns : ∀ t, owner (walk t).address = t.val)
    (observed : ∀ e i, (walk (helperAt g ns s e i)).Observed g m (ns.event g (s.updateIndex e i))
      (publication e i).swap (publication e i).observe)
    (retire : ∀ e i, s.flag e i = false →
      (walk (helperAt g ns s e i)).pc (g.position (ns.event g (s.updateIndex e i))) = 83)
    (order : ∀ e i, CounterOrderFacts m (publication e i).observe)
    (clearCut : closed edges [(81,82)] region = true) (entry : 78 ∈ region)
    (excluded : 22 ∉ region ∧ 29 ∉ region ∧ 36 ∉ region ∧ 50 ∉ region) :
    (∀ e i, s.origin e i = e) ∧ ∀ e (c : ClosedGuard g ns s m value e),
      JoinedSlice s e c.src := by
  have routed d e j i (slot : s.slot d j = s.slot e i) (origin : s.origin d j = s.origin e i) :
      updatingThread g ns s d j = updatingThread g ns s e i := by
    have src := source d j
    rw [slot,origin] at src
    have eq := Option.some.inj (src.symm.trans (source e i))
    have foot := (observed d j).source
    rw [eq] at foot
    have addr := Option.some.inj (foot.symm.trans (observed e i).source)
    exact (owns _).symm.trans ((congrArg owner addr).trans (owns _))
  have nextJob d e j i (dec : s.flag d j = false)
      (same : updatingThread g ns s d j = updatingThread g ns s e i)
      (later : g.position (ns.event g (s.updateIndex d j)) < g.position (ns.event g (s.updateIndex e i))) :
      Nonempty (NextJob g m (publication d j).swap (publication d j).observe
        (publication e i).swap (publication e i).observe) := by
    have helperEq : helperAt g ns s d j = helperAt g ns s e i := Subtype.ext same
    have first := observed d j
    have decremented := retire d j dec
    rw [helperEq] at first decremented
    exact (walk _).nextJob g m first (observed e i) decremented later clearCut entry excluded threads po
      (publication d j).rf (publication e i).rf (publication d j).obsMem (publication e i).obsMem
      (publication d j).acquire (publication e i).acquire (order d j)

  have aligned := s.route_from_graph g ns legal m visibility sameCO value writesMem poThread publication guard
    packed active effect routed published source (fun d e j i dec _ => nextJob d e j i dec)
  refine ⟨aligned,?_⟩
  intro e c
  have sameOwner i j (slot : s.slot e i = s.slot e j) :=
    routed e e i j slot ((aligned e i).trans (aligned e j).symm)
  have retired i j (dec : s.flag e i = false) (slot : s.slot e i = s.slot e j)
      (lt : g.position (ns.event g (s.updateIndex e i)) < g.position (ns.event g (s.updateIndex e j))) : False := by
    obtain ⟨path⟩ := nextJob e e i j dec (sameOwner i j slot) lt
    apply path.distinct_publication g visibility sameCO
    have l := source e i
    have r := source e j
    rw [aligned e i,slot] at l
    rw [aligned e j] at r
    exact Option.some.inj (l.symm.trans r)
  let worker (i : Fin (s.count e)) : Fin (s.workers e) :=
    ⟨s.slot e i,by simpa only [aligned e i] using s.assigned e i⟩
  have joined := ns.guard_release_sequences g legal _ (s.fits e) worker (s.flag e) value
    (packed e) (active e) (effect e)
    (fun i j eq => sameOwner i j (congrArg Fin.val eq))
    (fun i j dec eq => retired i j dec (congrArg Fin.val eq))
    m visibility c.order sameCO c.src c.rf c.low c.reset c.before c.loc c.owner c.distinct c.read c.mem c.acquire
    writesMem c.next
  have noLater {x y : Fin (s.count e)} (lt : x < y) (flag : s.flag e x = false)
      (same : s.slot e x = s.slot e y) : False := by
    apply retired x y flag same
    apply ns.local_position g legal _ _ _ (sameOwner x y same)
    change s.offset e + (x.val+1) < s.offset e + (y.val+1)
    exact Nat.add_lt_add_left (Nat.succ_lt_succ lt) _
  have exactly (w : Fin (s.workers e)) : ∃! i, s.slot e i = w.val ∧ s.flag e i = false := by
    let last : Fin (s.count e + 1) := ⟨s.count e,Nat.lt_succ_self _⟩
    have eq : ns.atOffset g (s.offset e) (s.fits e) last = ns.event g c.src :=
      congrArg (ns.event g) (Fin.ext joined.1.symm)
    obtain ⟨i,slot,dec⟩ := s.terminal_slot g ns legal e value (aligned e) (packed e) (active e) (effect e)
      sameOwner retired last (eq ▸ c.low) w
    refine ⟨i,⟨slot,dec⟩,?_⟩
    intro j ⟨other,done⟩
    rcases lt_trichotomy j i with lt|eq|gt
    · exact False.elim (noLater lt done (other.trans slot.symm))
    · exact eq
    · exact False.elim (noLater gt dec (slot.trans other.symm))
  refine ⟨joined.1,exactly,?_⟩
  intro positive
  obtain ⟨someIndex,_,_⟩ := exactly ⟨0,positive⟩
  have nonempty := someIndex.isLt
  let final : Fin (s.count e) := ⟨s.count e - 1,by omega⟩
  obtain ⟨j,⟨slot,flag⟩,_⟩ := exactly (worker final)
  change s.slot e j = s.slot e final at slot
  have same : j = final := by
    apply Fin.ext
    have bounds := j.isLt
    have lastVal : final.val = s.count e - 1 := rfl
    by_contra different
    exact noLater (show j < final from by change j.val < final.val; omega) flag slot
  refine ⟨final,Fin.ext ?_,same ▸ flag⟩
  change s.offset e + (final.val + 1) = c.src.val
  rw [joined.1]
  dsimp [final]
  omega

end ParallelCached.ArmWorkerPath
