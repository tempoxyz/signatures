import Parallel.CacheArmCompletionWord

namespace ParallelCached.ArmCoherence
open ParallelPool.Borrow ArmReadback

variable {E A : Type} (g : Execution E A) {a : A} {n : Nat} (ns : Numbering g a n)
    (m : ArmReadback.Events E)

/-- A helper's acquire, including a failed acquire CAS that returns pending.
    The chosen source ranges over every write to this slot. -/
structure SlotRead (src : Fin (n+1)) (r : E) : Prop where
  rf : m.rf (ns.event g src) r
  read : m.read r
  mem : m.mem r
  acquire : m.acquire r

theorem SlotRead.after_write (obs : SlotRead g ns m src r) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (prior : Fin (n+1)) (write : m.write (ns.event g prior))
    (po : m.po (ns.event g prior) r) (loc : m.sameLoc (ns.event g prior) r)
    (owner : m.thread r = m.thread (ns.event g prior)) (distinct : r ≠ ns.event g prior) :
    prior ≤ src := by
  apply le_of_not_gt
  intro stale
  exact caller_fresh m legal write po loc obs.read owner distinct obs.rf
    (sameCO ▸ (ns.before _ _).mp stale)

theorem SlotRead.before_clear (obs : SlotRead g ns m src r) (legal : ArmReadback.Legal m)
    (order : CounterOrderFacts m r) (sameCO : m.co = g.co) (clear : Fin (n+1))
    (po : m.po r (ns.event g clear)) (thread : m.thread r = m.thread (ns.event g clear))
    (wm : ∀ i, m.mem (ns.event g i)) : src < clear := by
  apply lt_of_not_ge
  intro future
  have deny := guard_before_reset m legal order (.same thread po) obs.rf obs.mem obs.acquire (wm clear) (wm src)
  rcases eq_or_lt_of_le future with eq|lt
  · exact deny (.inl (congrArg (ns.event g) eq.symm))
  · exact deny (.inr (sameCO ▸ (ns.before _ _).mp lt))

/-- A parked worker exits on a value other than one. A later idle store
    would have to be by this same worker, between its park CAS and its
    exiting acquire. No pending write is assumed to be in that interval. -/
theorem SlotRead.parked_publication (obs : SlotRead g ns m src r)
    (arm : Legal g) (legal : ArmReadback.Legal m) (order : CounterOrderFacts m r)
    (sameCO : m.co = g.co) (threads : m.thread = g.thread)
    (kind : Fin (n+1) → SlotWrite) (park : Fin (n+1))
    (parked : kind park = .parked)
    (pw : m.write (ns.event g park)) (prior : m.po (ns.event g park) r)
    (loc : m.sameLoc (ns.event g park) r) (owner : m.thread r = m.thread (ns.event g park))
    (distinct : r ≠ ns.event g park) (wake : (kind src).word ≠ 1)
    (idleOwner : ∀ i, i ≠ 0 → kind i = .idle → m.thread (ns.event g i) = m.thread r)
    (noClear : ∀ i, kind i = .idle →
      g.position (ns.event g park) < g.position (ns.event g i) → ¬m.po (ns.event g i) r) :
    ∃ e, kind src = .pending e := by
  have lower := obs.after_write g ns m legal sameCO park pw prior loc owner distinct
  cases seen : kind src with
  | pending e => exact ⟨e,rfl⟩
  | parked => simp [seen,SlotWrite.word] at wake
  | idle =>
    have lt := lt_of_le_of_ne lower (fun eq => by simp_all)
    have onThread := idleOwner src (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) lt)) seen
    have same := owner.symm.trans onThread.symm
    rw [threads] at same
    exact False.elim (noClear src seen (ns.local_position g arm park src lt same) (order.localRF obs.rf onThread))

theorem SlotRead.polled_publication (kind : Fin (n+1) → SlotWrite) (hot : (kind src).word = 2) :
    ∃ e, kind src = .pending e := by
  cases seen : kind src <;> simp_all [SlotWrite.word]

/-- A clear between two observations prevents a worker from consuming one
    publication twice. The first read must precede the clear in coherence
    rank and the second must read the clear or a later write. -/
theorem SlotRead.fresh_after_clear (first : SlotRead g ns m i r) (later : SlotRead g ns m j s)
    (legal : ArmReadback.Legal m) (order : CounterOrderFacts m r) (sameCO : m.co = g.co)
    (clear : Fin (n+1)) (write : m.write (ns.event g clear))
    (before : m.po r (ns.event g clear)) (after : m.po (ns.event g clear) s)
    (owner : m.thread r = m.thread (ns.event g clear)) (next : m.thread s = m.thread (ns.event g clear))
    (loc : m.sameLoc (ns.event g clear) s) (distinct : s ≠ ns.event g clear)
    (wm : ∀ k, m.mem (ns.event g k)) : i < j :=
  lt_of_lt_of_le (first.before_clear g ns m legal order sameCO clear before owner wm)
    (later.after_write g ns m legal sameCO clear write after loc next distinct)

/-- The helper copies a field, retires, and the owner joins before reusing
    the shared job descriptor. A different final retiree and a different
    next owner are both allowed. -/
structure Reuse (load overwrite : E) where
  retire : E
  final : E
  join : E
  used : m.po load retire
  release : m.release retire
  retireMem : m.mem retire
  last : retire = final ∨ (m.co retire final ∧ m.thread retire ≠ m.thread final)
  finalMem : m.mem final
  joined : m.rf final join
  other : m.thread final ≠ m.thread join
  joinMem : m.mem join
  acquire : m.acquire join
  reuse : ResetOrder m join overwrite

theorem Reuse.before_overwrite (endUse : Reuse m r overwrite) (order : CounterOrderFacts m r)
    (legal : ArmReadback.Legal m) (source : m.rf s r) (read : m.mem r) (wm : m.mem overwrite)
    (sm : m.mem s) : ¬(s = overwrite ∨ m.co overwrite s) := by
  apply read_before_overwrite m legal order source read wm sm
  intro a b pre post am bm
  have early := pre.elim (fun eq => eq ▸ endUse.used) (fun before => order.trans before endUse.used)
  have untilRetire : Ordered m a endUse.retire := .single (.toRelease am early endUse.release)
  have untilFinal : Ordered m a endUse.final := by
    rcases endUse.last with eq|⟨co,other⟩
    · rwa [← eq]
    · exact untilRetire.tail (.observedCA endUse.retireMem (.inr co) other endUse.finalMem)
  have joined := untilFinal.tail (.observedRF endUse.finalMem endUse.joined endUse.other endUse.joinMem)
  cases endUse.reuse with
  | same _ before =>
    have later := post.elim (fun eq => eq ▸ before) (fun after => order.trans before after)
    exact joined.tail (.fromAcquire endUse.acquire later bm)
  | handoff unlock claim before rel um rf other acquire cm reset =>
    have later := post.elim (fun eq => eq ▸ reset) (fun after => order.trans reset after)
    exact ((joined.tail (.toRelease endUse.joinMem before rel)).tail (.observedRF um rf other cm)).tail
      (.fromAcquire acquire later bm)

/-- Identify the exact write read by a helper copying a job field. A
    publication swap releases the field, the slot acquire selects that swap,
    and any next write is past the guard handoff. Applies separately to the
    function pointer, closure pointer and scrub flag. -/
theorem Numbering.copied_field (legal : ArmReadback.Legal m) (sameCO : m.co = g.co)
    (order : CounterOrderFacts m load) (src installed : Fin (n+1))
    (rf : m.rf (ns.event g src) load) (wm : ∀ i, m.mem (ns.event g i)) (lm : m.mem load)
    (publish : m.po (ns.event g installed) swap) (release : m.release swap) (sm : m.mem swap)
    (seen : m.rf swap observe) (cross : m.thread swap ≠ m.thread observe)
    (obs : m.mem observe) (acquire : m.acquire observe) (copy : m.po observe load)
    (externalRead : m.thread load ≠ m.thread (ns.event g installed))
    (reuse : ∀ h : installed.val < n, Reuse m load (ns.event g ⟨installed.val+1,by omega⟩)) :
    src = installed := by
  have lower : installed ≤ src := by
    apply le_of_not_gt
    intro stale
    have toSwap := Relation.TransGen.single (Edge.toRelease (wm installed) publish release)
    have toLoad := (toSwap.tail (.observedRF sm seen cross obs)).tail (.fromAcquire acquire copy lm)
    have different : load ≠ ns.event g installed := fun eq => externalRead (congrArg m.thread eq)
    exact legal.externalOrder _ (toLoad.tail (.observedCA lm
      (.inl ⟨different,_,rf,sameCO ▸ (ns.before _ _).mp stale⟩) externalRead (wm installed)))
  apply le_antisymm _ lower
  apply le_of_not_gt
  intro later
  have h : installed.val < n := by have := src.isLt; change installed.val < src.val at later; omega
  let next : Fin (n+1) := ⟨installed.val+1,by omega⟩
  have exclude := (reuse h).before_overwrite m order legal rf lm (wm next) (wm src)
  rcases eq_or_lt_of_le (show next ≤ src from later) with eq|lt
  · exact exclude (.inl (congrArg (ns.event g) eq.symm))
  · exact exclude (.inr (sameCO ▸ (ns.before _ _).mp lt))

end ParallelCached.ArmCoherence
