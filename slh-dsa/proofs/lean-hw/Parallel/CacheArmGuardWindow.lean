import Parallel.CacheArmReadback
import Parallel.PoolBorrow

namespace ParallelCached.ArmReadback
open ParallelPool.Borrow

variable {E : Type} (m : Events E)

/-- For the ordinary guard load and the full-word counter stores, coRW1-Exp
    places a local rf source before the load. coWW-Exp places same-thread
    coherence edges in instruction order. These are distinct instructions. -/
structure CounterOrderFacts (join : E) : Prop where
  localRF : ∀ {s}, m.rf s join → m.thread s = m.thread join → m.po s join
  localCO : ∀ {a b}, m.rf b join → m.co a b → m.thread a = m.thread b → m.po a b
  trans : ∀ {a b c}, m.po a b → m.po b c → m.po a c
  irrefl : ∀ a, ¬m.po a a

/-- Construct the local ordering facts using the coRW1-Exp and coWW-Exp
    prohibitions. The instruction decoder supplies distinct, comparable
    positions for the guard load and the writes to its word. -/
theorem CounterOrderFacts.of_internal
    (rfOrder : ∀ {s}, m.rf s join → m.thread s = m.thread join → m.po s join ∨ m.po join s)
    (coOrder : ∀ {a b}, m.rf b join → m.co a b → m.thread a = m.thread b → m.po a b ∨ m.po b a)
    (rw : ∀ {s}, m.rf s join → m.thread s = m.thread join → ¬m.po join s)
    (ww : ∀ {a b}, m.rf b join → m.co a b → m.thread a = m.thread b → ¬m.po b a)
    (trans : ∀ {a b c}, m.po a b → m.po b c → m.po a c) (irrefl : ∀ a, ¬m.po a a) :
    CounterOrderFacts m join where
  localRF rf t := (rfOrder rf t).resolve_right (rw rf t)
  localCO rf co t := (coOrder rf co t).resolve_right (ww rf co t)
  trans := trans
  irrefl := irrefl

/-- The guard acquire precedes the next owner's reset in the same thread,
    or different threads hand off busy by release and successful acquire. -/
inductive ResetOrder (join reset : E) : Prop where
  | same : m.thread join = m.thread reset → m.po join reset → ResetOrder join reset
  | handoff (unlock claim : E) :
    m.po join unlock → m.release unlock → m.mem unlock → m.rf unlock claim →
    m.thread unlock ≠ m.thread claim → m.acquire claim → m.mem claim →
    m.po claim reset → ResetOrder join reset

private theorem external_path {join reset unlock claim a b : E}
    (order : CounterOrderFacts m join) (pre : a = join ∨ m.po a join) (post : b = reset ∨ m.po reset b)
    (aMem : m.mem a) (bMem : m.mem b)
    (ju : m.po join unlock) (rel : m.release unlock) (um : m.mem unlock)
    (rf : m.rf unlock claim) (ext : m.thread unlock ≠ m.thread claim)
    (acq : m.acquire claim) (cm : m.mem claim) (cr : m.po claim reset) : Ordered m a b := by
  have au := pre.elim (fun eq => eq ▸ ju) (fun aj => order.trans aj ju)
  have cb := post.elim (fun eq => eq ▸ cr) (fun rb => order.trans cr rb)
  exact ((Relation.TransGen.single (Edge.toRelease aMem au rel)).tail
    (.observedRF um rf ext cm)).tail (.fromAcquire acq cb bMem)

/-- A payload read cannot see a subsequent overwrite across an ordered
    handoff. Internal rf or co endpoints extend the path in program order. -/
theorem read_before_overwrite (legal : Legal m) (order : CounterOrderFacts m join)
    (source : m.rf s join) (jm : m.mem join) (rm : m.mem reset) (sm : m.mem s)
    (path : ∀ {a b}, (a = join ∨ m.po a join) → (b = reset ∨ m.po reset b) →
      m.mem a → m.mem b → Ordered m a b) : ¬(s = reset ∨ m.co reset s) := by
  intro future
  by_cases localSource : m.thread s = m.thread join
  · have pre := order.localRF source localSource
    rcases future with rfl|later
    · exact legal.externalOrder _ (path (.inr pre) (.inl rfl) rm rm)
    · by_cases same : m.thread reset = m.thread s
      · exact legal.externalOrder _ (path (.inr pre) (.inr (order.localCO source later same)) sm sm)
      · exact legal.externalOrder _ ((path (.inr pre) (.inl rfl) sm rm).tail
          (.observedCA rm (.inr later) same sm))
  · have back := Edge.observedRF sm source localSource jm
    rcases future with rfl|later
    · exact legal.externalOrder _ ((path (.inl rfl) (.inl rfl) jm rm).tail back)
    · by_cases same : m.thread reset = m.thread s
      · exact legal.externalOrder _ ((path (.inl rfl) (.inr (order.localCO source later same)) jm sm).tail back)
      · exact legal.externalOrder _ (((path (.inl rfl) (.inl rfl) jm rm).tail
          (.observedCA rm (.inr later) same sm)).tail back)


/-- A source at or after the next reset would close an Arm ordering cycle.
    The local-source cases use instruction order instead of external rf/co. -/
theorem guard_before_reset (legal : Legal m) (order : CounterOrderFacts m join)
    (boundary : ResetOrder m join reset) (source : m.rf s join)
    (jm : m.mem join) (acq : m.acquire join) (rm : m.mem reset) (sm : m.mem s) :
    ¬ (s = reset ∨ m.co reset s) := by
  intro future
  cases boundary with
  | same owners before =>
    by_cases localSource : m.thread s = m.thread join
    · have earlier := order.localRF source localSource
      have precedes := order.trans earlier before
      rcases future with rfl|later
      · exact order.irrefl _ precedes
      · exact order.irrefl _ (order.trans precedes (order.localCO source later (owners.symm.trans localSource.symm)))
    · have path : Ordered m join reset := .single (.fromAcquire acq before rm)
      rcases future with rfl|later
      · exact localSource owners.symm
      · exact legal.externalOrder join ((path.tail (.observedCA rm (.inr later)
          (fun eq => localSource (eq.symm.trans owners.symm)) sm)).tail (.observedRF sm source localSource jm))
  | handoff u c ju rel um rf ext claim cm cr =>
    have path {a b : E} (pre : a = join ∨ m.po a join) (post : b = reset ∨ m.po reset b)
        (am : m.mem a) (bm : m.mem b) :=
      external_path m order pre post am bm ju rel um rf ext claim cm cr
    exact read_before_overwrite m legal order source jm rm sm (@path) future

/-- In the completion counter window, the number of updates carried by
    a sample identifies its index even if multiple stores wrote equal bits. -/
private theorem sample_index {i : Nat} {sample : Sample} {mods : List Modification} (atIndex : (counterWindow n mods)[i]? = some sample) :
    sample.mods.length = i := by
  induction mods with
  | nil =>
    cases i with
    | zero => simpa [counterWindow] using (congrArg Sample.mods (Option.some.inj atIndex)).symm
    | succ j => simp [counterWindow] at atIndex
  | cons m ms ih =>
    have size (xs : List Modification) : (counterWindow n xs).length = xs.length+1 := by
      induction xs <;> simp_all [counterWindow, Nat.add_assoc]
    simp only [counterWindow] at atIndex
    by_cases early : i < (counterWindow n ms).length
    · rw [List.getElem?_append_left early] at atIndex
      exact ih atIndex
    · have valid := (List.getElem?_eq_some_iff.mp atIndex).1
      simp only [List.length_append,List.length_singleton] at valid
      have last : i = (counterWindow n ms).length := by omega
      rw [last, List.getElem?_append_right (by omega), Nat.sub_self] at atIndex
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst sample
      simp [last,size]

/-- Extract the precise rf event of a returning guard. The enumeration
    includes older and later owners, including a possible final owner
    with no following reset. Its entries are related to actual Arm co. -/
theorem guard_final_source (legal : Legal m) (order : CounterOrderFacts m join)
    (trace : Trace workers left count mods) (r : ReadWindow (counterWindow workers mods))
    (write : Nat → E) (rf : m.rf (write r.source) join)
    (co : ∀ i j, i < j → j < (r.older ++ counterWindow workers mods ++ r.later).length →
      m.co (write i) (write j))
    (reset : m.write (write r.older.length)) (po : m.po (write r.older.length) join)
    (loc : m.sameLoc (write r.older.length) join) (read : m.read join)
    (owner : m.thread join = m.thread (write r.older.length)) (distinct : join ≠ write r.older.length)
    (ends : r.later = [] ∨ ResetOrder m join (write (r.older.length + (counterWindow workers mods).length)))
    (jm : m.mem join) (acq : m.acquire join) (writesMem : ∀ i, i < (r.older ++ counterWindow workers mods ++ r.later).length → m.mem (write i))
    (low : r.seen.count < 2) :
    left = [] ∧ r.seen.mods = mods ∧ r.source = r.older.length + mods.length ∧
      m.rf (write (r.older.length + mods.length)) join := by
  have valid := (List.getElem?_eq_some_iff.mp r.rf).1
  have nonempty : 0 < (counterWindow workers mods).length := by
    cases mods <;> simp [counterWindow]
  have lower : r.older.length ≤ r.source := by
    apply Nat.le_of_not_gt
    intro earlier
    exact caller_fresh m legal reset po loc read owner distinct rf (co _ _ earlier (by simp; omega))
  have upper : r.source < r.older.length + (counterWindow workers mods).length := by
    rcases ends with last|boundary
    · simpa [last] using valid
    · apply Nat.lt_of_not_ge
      intro future
      have exclude := guard_before_reset m legal order boundary rf jm acq
        (writesMem _ (Nat.lt_of_le_of_lt future valid)) (writesMem _ valid)
      rcases Nat.eq_or_lt_of_le future with eq|lt
      · exact exclude (.inl (congrArg write eq.symm))
      · exact exclude (.inr (co _ _ lt valid))
  obtain ⟨done,_,all⟩ := terminal_sample trace _ (r.origin lower upper) low
  have atIndex := r.rf
  rw [List.getElem?_append_left (by simpa using upper), List.getElem?_append_right lower] at atIndex
  have idx := sample_index atIndex
  rw [all] at idx
  have pos : r.source = r.older.length + mods.length := by omega
  exact ⟨done,all,pos,pos ▸ rf⟩

end ParallelCached.ArmReadback
