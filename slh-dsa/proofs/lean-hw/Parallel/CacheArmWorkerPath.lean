import Parallel.CacheArmSlot
import Parallel.LinkedWorkerCut

namespace ParallelCached.ArmWorkerPath

abbrev Edge := Nat × Nat
def Follows (edges : List Edge) (pc : Nat → Nat) (first last : Nat) :=
  ∀ t, first ≤ t → t < last → (pc t,pc (t+1)) ∈ edges

/-- Region reachable without crossing a specified set of edges. The
    checker only needs closure, since the supplied start is in the region. -/
def closed (edges grants : List Edge) (region : List Nat) : Bool :=
  edges.all fun e => !region.contains e.1 || grants.contains e || region.contains e.2

theorem crossing (ok : closed edges grants region = true) (run : Follows edges pc first last)
    (span : first ≤ last) (inside : pc first ∈ region) (outside : pc last ∉ region) :
    ∃ t, first ≤ t ∧ t < last ∧ (pc t,pc (t+1)) ∈ grants := by
  classical
  by_contra missing
  apply outside
  have stay (k : Nat) (le : k ≤ last-first) : pc (first+k) ∈ region := by
    induction k with
    | zero => simpa using inside
    | succ k ih =>
      have past := ih (by omega)
      have edge := run (first+k) (by omega) (by omega)
      have pass := List.all_eq_true.mp ok _ edge
      have no : (pc (first+k),pc (first+k+1)) ∉ grants := fun hit =>
        missing ⟨first+k,by omega,by omega,hit⟩
      rw [← Nat.add_assoc]
      simpa [past,no] using pass
  simpa [Nat.add_sub_of_le span] using stay (last-first) le_rfl

/-- The checked immediate predecessor of a reached instruction. The
    predecessor lies inside this segment if the entry differs from it. -/
theorem previous (run : Follows edges pc first last) (inside : first ≤ t) (endAt : t ≤ last)
    (atPC : pc t = target) (entry : pc first ≠ target)
    (unique : edges.all (fun e => e.2 != target || e.1 == pred) = true) :
    first < t ∧ pc (t-1) = pred := by
  have early : first < t := lt_of_le_of_ne inside (fun eq => entry (eq ▸ atPC))
  have edge := run (t-1) (by omega) (by omega)
  have step := List.all_eq_true.mp unique _ edge
  have back : t-1+1=t := by omega
  exact ⟨early,by simpa [back,atPC] using step⟩

/-- The read that permitted entry into the callback. Hot polls return two,
    a failed CAS observes two, or the parked acquire returns non-parked. -/
inductive Observation (pc : Nat → Nat) (read decision : Nat) : Prop where
  | first : pc read = 22 → pc decision = 24 → pc (decision+1) = 74 → read+2 = decision → Observation pc read decision
  | spin : pc read = 29 → pc decision = 31 → pc (decision+1) = 74 → read+2 = decision → Observation pc read decision
  | cas : pc read = 36 → pc decision = 40 → pc (decision+1) = 41 → read+4 = decision → Observation pc read decision
  | parked : pc read = 50 → pc decision = 52 → pc (decision+1) = 68 → read+2 = decision → Observation pc read decision

def grants : List Edge := [(24,74),(31,74),(40,41),(52,68)]

def linearPreds : List Nat := [23,24,30,31,37,38,39,40,51,52]
def predCheck (edges : List Edge) : Bool :=
  linearPreds.all fun target => edges.all fun e => e.2 != target || e.1 == target-1

theorem observation (ok : predCheck edges = true) (run : Follows edges pc first last)
    (start : pc first = 0 ∨ pc first = 84) (inside : first ≤ t) (endAt : t ≤ last)
    (hit : (pc t,pc (t+1)) ∈ grants) :
    ∃ r, first ≤ r ∧ r < t ∧ Observation pc r t := by
  have back {u target : Nat} (range : first ≤ u) (limit : u ≤ t) (reached : pc u = target)
      (inSet : target ∈ linearPreds) : first ≤ u-1 ∧ 0 < u ∧ pc (u-1) = target-1 := by
    have exclude : pc first ≠ target := by
      intro eq
      rcases start with left|right <;> simp_all [linearPreds] <;> omega
    obtain ⟨early,pred⟩ := previous run range (by omega) reached exclude (List.all_eq_true.mp ok _ inSet)
    exact ⟨by omega,by omega,pred⟩
  simp only [grants,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with hot|spin|cas|park
  · obtain ⟨before,ht,p⟩ := back inside le_rfl hot.1 (by decide)
    obtain ⟨lower,positive,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.first q hot.1 hot.2 (by omega)⟩
  · obtain ⟨before,ht,p⟩ := back inside le_rfl spin.1 (by decide)
    obtain ⟨lower,positive,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.spin q spin.1 spin.2 (by omega)⟩
  · obtain ⟨b0,ht,p0⟩ := back inside le_rfl cas.1 (by decide)
    obtain ⟨b1,h1,p1⟩ := back b0 (by omega) p0 (by decide)
    obtain ⟨b2,h2,p2⟩ := back b1 (by omega) p1 (by decide)
    obtain ⟨lower,positive,q⟩ := back b2 (by omega) p2 (by decide)
    exact ⟨_,lower,by omega,.cas q cas.1 cas.2 (by omega)⟩
  · obtain ⟨before,ht,p⟩ := back inside le_rfl park.1 (by decide)
    obtain ⟨lower,positive,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.parked q park.1 park.2 (by omega)⟩

/-- Every decrement and panic mark has a preceding slot observation and job
    copy, including in a segment starting immediately after a decrement. -/
theorem worker_evidence (run : Follows edges pc first last) (span : first ≤ last)
    (start : pc first = 0 ∨ pc first = 84) (update : pc last = 83 ∨ pc last = 127)
    (preds : predCheck edges = true)
    (copies : closed edges [(77,78)] jobs = true)
    (jobEntry : 0 ∈ jobs ∧ 84 ∈ jobs) (jobEnd : 83 ∉ jobs ∧ 127 ∉ jobs)
    (reads : closed edges grants polls = true)
    (pollEntry : 0 ∈ polls ∧ 84 ∈ polls) (pollEnd : 77 ∉ polls) :
    ∃ r d c, first ≤ r ∧ r < d ∧ d < c ∧ c < last ∧ Observation pc r d ∧
      pc c = 77 ∧ pc (c+1) = 78 := by
  obtain ⟨c,lo,hi,copy⟩ := crossing copies run span
    (start.elim (fun h => h ▸ jobEntry.1) (fun h => h ▸ jobEntry.2))
    (update.elim (fun h => h ▸ jobEnd.1) (fun h => h ▸ jobEnd.2))
  simp only [List.mem_singleton,Prod.mk.injEq] at copy
  have prefixPath : Follows edges pc first c := fun t a b => run t a (by omega)
  obtain ⟨d,ld,hd,hit⟩ := crossing reads prefixPath lo
    (start.elim (fun h => h ▸ pollEntry.1) (fun h => h ▸ pollEntry.2)) (copy.1 ▸ pollEnd)
  obtain ⟨r,lr,hr,obs⟩ := observation preds run start ld (by omega) hit
  exact ⟨r,d,c,lr,hr,hd,hi,obs,copy⟩

/-- Choose the suffix following the last boundary instruction, or start at
    entry if the trace has never crossed that boundary. -/
private theorem boundary_suffix (boundary resume : Nat) (pc : Nat → Nat) (root : pc 0 = 0)
    (next : ∀ t < last, pc t = boundary → pc (t+1) = resume) :
    ∃ first ≤ last, (pc first = 0 ∨ pc first = resume) ∧
      ∀ i, first ≤ i → i < last → pc i ≠ boundary := by
  induction last with
  | zero => exact ⟨0,le_rfl,.inl root,by omega⟩
  | succ last ih =>
    by_cases idle : pc last = boundary
    · exact ⟨last+1,le_rfl,.inr (next last (by omega) idle),by omega⟩
    · obtain ⟨a,lo,start,free⟩ := ih (fun t h => next t (by omega))
      refine ⟨a,by omega,start,?_⟩
      intro i left right
      rcases Nat.lt_or_eq_of_le (show i ≤ last by omega) with earlier|rfl
      · exact free i left earlier
      · exact idle

/-- Locate the observed job of an arbitrary counter update in a trace
    from worker entry. Every preceding retirement is earlier than this
    job's read. The caller need not partition the trace into episodes. -/
theorem update_assignment {last : Nat} (run : Follows edges pc 0 last) (root : pc 0 = 0)
    (update : pc last = 83 ∨ pc last = 127)
    (resume : edges.all (fun e => e.1 != 83 || e.2 == 84) = true)
    (preds : predCheck edges = true)
    (copies : closed edges [(77,78)] jobs = true)
    (jobEntry : 0 ∈ jobs ∧ 84 ∈ jobs) (jobEnd : 83 ∉ jobs ∧ 127 ∉ jobs)
    (reads : closed edges grants polls = true)
    (pollEntry : 0 ∈ polls ∧ 84 ∈ polls) (pollEnd : 77 ∉ polls) :
    ∃ r d c, r < d ∧ d < c ∧ c < last ∧ Observation pc r d ∧
      pc c = 77 ∧ pc (c+1) = 78 ∧ ∀ t < last, pc t = 83 → t < r := by
  obtain ⟨a,lo,start,free⟩ := boundary_suffix 83 84 pc root (last := last) (by
    intro t lt retire
    simpa [retire] using List.all_eq_true.mp resume _ (run t (by omega) lt))
  have segment : Follows edges pc a last := fun t _ lt => run t (by omega) lt
  obtain ⟨r,d,c,lr,hr,hd,hi,obs,copy,call⟩ :=
    worker_evidence segment lo start update preds copies jobEntry jobEnd reads pollEntry pollEnd
  refine ⟨r,d,c,hr,hd,hi,obs,copy,call,?_⟩
  intro t ht retire
  have early : t < a := lt_of_not_ge (fun h => free t h ht retire)
  omega

/-- A job assignment is identified by its slot read, grant decision and
    descriptor copy. It stays current until the worker retires it. -/
structure Assignment (pc : Nat → Nat) (atTime r d c : Nat) : Prop where
  decided : r < d
  copied : d < c
  used : c < atTime
  seen : Observation pc r d
  copy : pc c = 77
  call : pc (c+1) = 78
  fresh : ∀ t < atTime, pc t = 83 → t < r

def decisions : List Nat := [24,31,40,52]
def destinations : List Nat := [74,41,68]

private theorem Observation.sites (h : Observation pc r d) :
    pc d ∈ decisions ∧ pc (d+1) ∈ destinations := by
  cases h <;> simp_all [decisions,destinations]

private theorem Observation.unique_read (a : Observation pc r d) (b : Observation pc s d) :
    r = s := by cases a <;> cases b <;> omega

/-- Two visits that are separated by a retirement on every linked path
    cannot both belong to the assignment current at the same update. -/
private theorem unique_visit (run : Follows edges pc 0 last)
    (cut : closed edges [(83,84)] region = true)
    (h1 : t < last) (h2 : u < last)
    (in1 : pc (t+1) ∈ region) (in2 : pc (u+1) ∈ region)
    (out1 : pc t ∉ region) (out2 : pc u ∉ region)
    (fresh1 : ∀ v < last, pc v = 83 → v < t)
    (fresh2 : ∀ v < last, pc v = 83 → v < u) : t = u := by
  have exclude {x y : Nat} (early : x < y) (hi : y < last)
      (inside : pc (x+1) ∈ region) (outside : pc y ∉ region)
      (fresh : ∀ v < last, pc v = 83 → v < x) : False := by
    have path : Follows edges pc (x+1) y := fun v _ step => run v (by omega) (by omega)
    obtain ⟨v,lo,up,hit⟩ := crossing cut path early inside outside
    simp only [List.mem_singleton,Prod.mk.injEq] at hit
    have := fresh v (by omega) hit.1
    omega
  rcases lt_trichotomy t u with lt|eq|gt
  · exact False.elim (exclude lt h2 in1 out2 fresh1)
  · exact eq
  · exact False.elim (exclude gt h1 in2 out1 fresh2)

theorem Assignment.unique (run : Follows edges pc 0 last)
    (a : Assignment pc last r d c) (b : Assignment pc last s e k)
    (copyCut : closed edges [(83,84)] copies = true) (copyIn : 78 ∈ copies) (copyOut : 77 ∉ copies)
    (grantCut : closed edges [(83,84)] granted = true)
    (grantIn : ∀ x ∈ destinations, x ∈ granted) (grantOut : ∀ x ∈ decisions, x ∉ granted) :
    r = s ∧ d = e ∧ c = k := by
  have dEq := unique_visit run grantCut (a.copied.trans a.used) (b.copied.trans b.used)
    (grantIn _ a.seen.sites.2) (grantIn _ b.seen.sites.2)
    (grantOut _ a.seen.sites.1) (grantOut _ b.seen.sites.1)
    (fun v lt h => (a.fresh v lt h).trans a.decided) (fun v lt h => (b.fresh v lt h).trans b.decided)
  have cEq := unique_visit run copyCut a.used b.used (a.call ▸ copyIn) (b.call ▸ copyIn)
    (a.copy ▸ copyOut) (b.copy ▸ copyOut)
    (fun v lt h => ((a.fresh v lt h).trans a.decided).trans a.copied)
    (fun v lt h => ((b.fresh v lt h).trans b.decided).trans b.copied)
  exact ⟨a.seen.unique_read (dEq ▸ b.seen),dEq,cEq⟩

/-- Any panic mark and its next retirement use the same assignment.
    This statement concerns a reached retirement and also allows a worker
    to unwind or stop before reaching one. -/
theorem Assignment.next_retirement (a : Assignment pc mark r d c) (later : mark < last)
    (noRetire : ∀ t, mark ≤ t → t < last → pc t ≠ 83) : Assignment pc last r d c := by
  refine ⟨a.decided,a.copied,a.used.trans later,a.seen,a.copy,a.call,?_⟩
  intro t lt dec
  by_cases before : t < mark
  · exact a.fresh t before dec
  · exact False.elim (noRetire t (by omega) lt dec)

/-- A panic mark in this assignment requires its own callback to have
    taken the LSDA unwind edge. A prior job's exception cannot supply it. -/
theorem Assignment.unwound (run : Follows edges pc 0 mark) (a : Assignment pc mark r d c)
    (panic : pc mark = 127)
    (successors : edges.all (fun e => e.1 != 78 || e.2 == 79 || e.2 == 123) = true)
    (cut : closed edges [(83,84)] normal = true) (entry : 79 ∈ normal) (outside : 127 ∉ normal) :
    pc (c+2) = 123 := by
  have used := a.used
  have call := a.call
  have step : c+1 < mark := by
    by_contra h
    have eq : c+1 = mark := by omega
    rw [eq,panic] at call
    contradiction
  have edge := List.all_eq_true.mp successors _ (run (c+1) (by omega) step)
  simp only [call, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at edge
  rcases edge with resumed|unwound
  · have path : Follows edges pc (c+2) mark := fun t _ lt => run t (by omega) lt
    obtain ⟨t,lo,hi,hit⟩ := crossing cut path (by omega) (resumed ▸ entry) (panic ▸ outside)
    simp only [List.mem_singleton,Prod.mk.injEq] at hit
    have := a.fresh t hi hit.1
    have := a.copied
    have := a.decided
    omega
  · exact unwound

/-- A parked recheck has an actual successful park CAS in the same worker,
    with no idle store between that CAS and the recheck. -/
theorem park_source (run : Follows edges pc 0 last) (root : pc 0 = 0) (read : pc last = 50)
    (idleStep : edges.all (fun e => e.1 != 81 || e.2 == 82) = true)
    (regionOK : closed edges [(38,42)] region = true)
    (entry : 0 ∈ region ∧ 82 ∈ region) (exitPC : 50 ∉ region)
    (preds : predCheck edges = true) :
    ∃ cas, cas+2 < last ∧ pc cas = 36 ∧ pc (cas+2) = 38 ∧ pc (cas+3) = 42 ∧
      ∀ i, cas < i → i < last → pc i ≠ 81 := by
  obtain ⟨a,lo,start,free⟩ := boundary_suffix 81 82 pc root (last := last) (by
    intro t lt idle
    simpa [idle] using List.all_eq_true.mp idleStep _ (run t (by omega) lt))
  have segment : Follows edges pc a last := fun t _ lt => run t (by omega) lt
  obtain ⟨d,ld,hd,hit⟩ := crossing regionOK segment lo
    (start.elim (fun h => h ▸ entry.1) (fun h => h ▸ entry.2)) (read ▸ exitPC)
  simp only [List.mem_singleton,Prod.mk.injEq] at hit
  have excluded (v : Nat) (h : v = 38 ∨ v = 37) : pc a ≠ v := by rcases start with h1|h1 <;> omega
  obtain ⟨l,p⟩ := previous segment ld (by omega) hit.1 (excluded 38 (.inl rfl))
    (List.all_eq_true.mp preds 38 (by decide))
  obtain ⟨l',q⟩ := previous segment (by omega) (by omega) p (excluded 37 (.inr rfl))
    (List.all_eq_true.mp preds 37 (by decide))
  have two : d-1-1+2 = d := by omega
  have three : d-1-1+3 = d+1 := by omega
  exact ⟨_,by omega,q,two ▸ hit.1,three ▸ hit.2,fun i h => free i (by omega)⟩

open ArmCoherence ParallelPool.Borrow ArmReadback

/-- Interpret the parked instruction trace in the slot's coherence order.
    The write projection labels successful CASes and idle stores at their
    instruction positions. The absence of an intervening clear follows
    from the worker path even when the worker has already processed jobs. -/
theorem parked_pending {E A : Type} {r : E} {a : A} {n : Nat} {src : Fin (n+1)} (g : Execution E A) (ns : Numbering g a n)
    (m : ArmReadback.Events E) (arm : ArmCoherence.Legal g) (legal : ArmReadback.Legal m)
    (sameCO : m.co = g.co) (threads : m.thread = g.thread)
    (kind : Fin (n+1) → SlotWrite) (obs : SlotRead g ns m src r)
    (order : CounterOrderFacts m r) (wake : (kind src).word ≠ 1)
    (run : Follows edges pc 0 last) (root : pc 0 = 0) (read : pc last = 50)
    (idleStep : edges.all (fun e => e.1 != 81 || e.2 == 82) = true)
    (regionOK : closed edges [(38,42)] region = true)
    (entry : 0 ∈ region ∧ 82 ∈ region) (exitPC : 50 ∉ region) (preds : predCheck edges = true)
    (casWrite : ∀ t, t+2 < last → pc t = 36 → pc (t+2) = 38 → pc (t+3) = 42 →
      ∃ i, kind i = .parked ∧ g.position (ns.event g i) = t ∧ m.write (ns.event g i) ∧
        m.po (ns.event g i) r ∧ m.sameLoc (ns.event g i) r ∧
        m.thread r = m.thread (ns.event g i) ∧ r ≠ ns.event g i)
    (idleOwner : ∀ i, i ≠ 0 → kind i = .idle → m.thread (ns.event g i) = m.thread r)
    (idleSite : ∀ i, kind i = .idle → 0 < g.position (ns.event g i) → m.po (ns.event g i) r →
      g.position (ns.event g i) < last ∧ pc (g.position (ns.event g i)) = 81) :
    ∃ e, kind src = .pending e := by
  obtain ⟨t,before,atCAS,branch,taken,free⟩ := park_source run root read idleStep regionOK entry exitPC preds
  obtain ⟨i,h,atTime,w,po,loc,thread,ne⟩ := casWrite t before atCAS branch taken
  apply obs.parked_publication g ns m arm legal order sameCO threads kind i h w po loc thread ne wake idleOwner
  intro j idle afterIt prior
  rw [atTime] at afterIt
  obtain ⟨upper,site⟩ := idleSite j idle (by omega) prior
  exact free _ afterIt upper site

/-- The worker must clear its slot after copying a descriptor and before
    every subsequent grant read, including reads after a callback unwind. -/
theorem clear_between {read copy decision : Nat} (run : Follows edges pc (copy+1) read) (time : copy < read)
    (called : pc (copy+1) = 78) (seen : Observation pc read decision)
    (cut : closed edges [(81,82)] region = true) (entry : 78 ∈ region)
    (excluded : 22 ∉ region ∧ 29 ∉ region ∧ 36 ∉ region ∧ 50 ∉ region) :
    ∃ t, copy < t ∧ t < read ∧ pc t = 81 := by
  have outside : pc read ∉ region := by
    cases seen with
    | first h _ _ _ => exact h ▸ excluded.1
    | spin h _ _ _ => exact h ▸ excluded.2.1
    | cas h _ _ _ => exact h ▸ excluded.2.2.1
    | parked h _ _ _ => exact h ▸ excluded.2.2.2
  obtain ⟨t,lo,hi,edge⟩ := crossing cut run time (called ▸ entry) outside
  simp only [List.mem_singleton,Prod.mk.injEq] at edge
  exact ⟨t,lo,hi,edge.1⟩

/-- On a worker trace, two assignments separated by a callback copy
    consume strictly increasing slot writes in Arm coherence order. -/
theorem assignment_order {first read copy decision : Nat} {E A : Type} {a : A} {n : Nat} {i j : Fin (n+1)} (g : Execution E A)
    (ns : Numbering g a n) (m : ArmReadback.Events E) (event : Nat → E)
    (legal : ArmReadback.Legal m) (sameCO : m.co = g.co)
    (early : SlotRead g ns m i (event first)) (later : SlotRead g ns m j (event read))
    (order : CounterOrderFacts m (event first)) (before : first < copy)
    (run : Follows edges pc (copy+1) read) (time : copy < read)
    (called : pc (copy+1) = 78) (seen : Observation pc read decision)
    (cut : closed edges [(81,82)] region = true) (entry : 78 ∈ region)
    (excluded : 22 ∉ region ∧ 29 ∉ region ∧ 36 ∉ region ∧ 50 ∉ region)
    (idle : ∀ t, copy < t → t < read → pc t = 81 →
      ∃ k, ns.event g k = event t ∧ m.write (event t) ∧ m.sameLoc (event t) (event read))
    (po : ∀ u v, first ≤ u → u < v → v ≤ read → m.po (event u) (event v))
    (thread : ∀ u, first ≤ u → u ≤ read → m.thread (event u) = m.thread (event first))
    (position : ∀ u, first ≤ u → u ≤ read → g.position (event u) = u)
    (wm : ∀ k, m.mem (ns.event g k)) : i < j := by
  obtain ⟨t,lo,hi,site⟩ := clear_between run time called seen cut entry excluded
  obtain ⟨k,clear,w,loc⟩ := idle t lo hi site
  apply early.fresh_after_clear g ns m later legal order sameCO k <;> try rw [clear]
  · exact w
  · exact po _ _ le_rfl (by omega) (by omega)
  · exact po _ _ (by omega) hi le_rfl
  · exact (thread t (by omega) (by omega)).symm
  · exact (thread read (by omega) le_rfl).trans (thread t (by omega) (by omega)).symm
  · exact loc
  · intro eq
    have h := congrArg g.position eq
    rw [position read (by omega) le_rfl, position t (by omega) (by omega)] at h
    omega
  · exact wm

end ParallelCached.ArmWorkerPath
