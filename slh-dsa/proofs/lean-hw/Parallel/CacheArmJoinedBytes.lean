import Parallel.CacheArmWorkerRouting
import Parallel.CacheArmCopyStores

namespace ParallelCached.ArmWorkerPath
open ArmCoherence ArmReadback ArmTickets

private theorem member_prefix (write : Fin (n+1) → E) (k : Nat) (bound : k ≤ n)
    (i : Fin (n+1)) (inside : i.val ≤ k) : write i ∈ writePrefix write k bound := by
  induction k with
  | zero =>
    have eq : i = 0 := Fin.ext (by simpa using inside)
    simp [eq,writePrefix]
  | succ k ih =>
    by_cases eq : i.val = k+1
    · exact List.mem_cons.mpr (.inl (congrArg write (Fin.ext eq)))
    · exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

variable {E A : Type} (g : Execution E A) {a : A} {n epochs : Nat}
    (ns : Numbering g a n) (s : EpochSlices n epochs)
    {rc : RC11.Events E} (p : Projection rc) {value : E → BitVec 64} {e : Fin epochs}

/-- Construct the post-join byte-read guard from the actual counter interval.
    Its history contains the decoded RMW events, including interleaved panic
    marks. Each helper's release is the unique decrement found by routing. -/
theorem JoinedSlice.byte_guard (c : ClosedGuard g ns s p.toEvents value e)
    (joined : JoinedSlice s e c.src) (positive : 0 < s.workers e)
    (aligned : ∀ i, s.origin e i = e)
    (legal : ArmCoherence.Legal g) (sameCO : p.co = g.co) (threads : p.thread = g.thread)
    (localPO : ∀ u v, g.thread u = g.thread v → g.position u < g.position v → p.po u v)
    (active : ∀ i, g.lse (ns.event g (s.updateIndex e i)))
    (rf : ∀ i, let w := ns.event g (s.updateIndex e i)
      rc.rf (g.source (g.half w)) (g.half w))
    (pairs : ∀ i, let w := ns.event g (s.updateIndex e i); rc.candidate.rmw (g.half w) w)
    (dec : ∀ i, s.flag e i = false → let w := ns.event g (s.updateIndex e i)
      p.mem w ∧ p.release w ∧ rc.candidate.atomicWrite w ∧ rc.candidate.release w ∧
        p.thread w ≠ p.thread c.join)
    (acq : rc.candidate.acquireRead c.join) :
    ∃ guard : RC11.Guard rc.candidate (s.workers e), GuardEvents p guard ∧
      ∀ store load, guard.ordered store load ↔ rc.po store load ∨
        ∃ i, s.flag e i = false ∧ rc.po store (ns.event g (s.updateIndex e i)) ∧ rc.po c.join load := by
  classical
  let idx (w : Fin (s.workers e)) := (joined.uniqueRetire w).exists.choose
  have spec w : s.slot e (idx w) = w.val ∧ s.flag e (idx w) = false :=
    (joined.uniqueRetire w).exists.choose_spec
  let emitted i := ns.event g (s.updateIndex e i)
  let atWord := ns.atOffset g (s.offset e) (s.fits e)
  let last : Fin (s.count e + 1) := Fin.last _
  have endEq : atWord last = ns.event g c.src := congrArg (ns.event g) (Fin.ext joined.last.symm)
  have chain := ns.retirement g legal rc.candidate _ (s.fits e) active rf pairs _ le_rfl
  let guard := RC11.Guard.joined (g := rc.candidate) (fun w => emitted (idx w))
    (writePrefix atWord _ le_rfl) (atWord last) c.join chain
    (fun w => member_prefix atWord _ le_rfl (idx w).succ (idx w).isLt)
    (fun w => (dec _ (spec w).2).2.2.1) (fun w => (dec _ (spec w).2).2.2.2.1)
    (show rc.rf (atWord last) c.join from p.rf_eq ▸ endEq ▸ c.rf) acq
  obtain ⟨f,feq,fflag⟩ := joined.finalRetire positive
  have final : emitted f = atWord last := (congrArg (ns.event g) feq).trans endEq.symm
  refine ⟨guard,?_,?_⟩
  · have lastFacts := dec f fflag
    change p.mem (emitted f) ∧ p.release (emitted f) ∧ _ at lastFacts
    refine ⟨final ▸ lastFacts.1,final ▸ lastFacts.2.1,final ▸ lastFacts.2.2.2.2,c.acquire,c.mem,?_⟩
    intro w
    let i := idx w
    have facts := dec i (spec w).2
    refine ⟨facts.1,facts.2.1,facts.2.2.2.2,?_⟩
    by_cases eq : i = f
    · exact .inl ((congrArg emitted eq).trans final)
    · have lt : s.updateIndex e i < s.updateIndex e f := by
        have endIndex := congrArg Fin.val feq
        change s.offset e + (f.val+1) = c.src.val at endIndex
        rw [joined.last] at endIndex
        have different : i.val ≠ f.val := fun h => eq (Fin.ext h)
        have := i.isLt
        change s.offset e + (i.val+1) < s.offset e + (f.val+1)
        omega
      rw [← final]
      by_cases same : g.thread (emitted i) = g.thread (emitted f)
      · exact .inr (.inl (localPO _ _ same (ns.local_position g legal _ _ lt same)))
      · exact .inr (.inr ⟨sameCO ▸ (ns.before _ _).mp lt,threads ▸ same⟩)
  · intro store load
    change (_ ∨ ∃ w, rc.po store (emitted (idx w)) ∧ rc.po c.join load) ↔ _
    apply or_congr_right
    constructor
    · rintro ⟨w,before,after⟩
      exact ⟨_,(spec w).2,before,after⟩
    · rintro ⟨i,flag,before,after⟩
      -- A retired update has an assigned slot in this invocation.
      let w : Fin (s.workers e) := ⟨s.slot e i,by simpa only [aligned i] using s.assigned e i⟩
      have eq := (joined.uniqueRetire w).unique (spec w) ⟨rfl,flag⟩
      exact ⟨w,eq ▸ before,after⟩

/-- Supply the overwrite boundary used by the descriptor-copy theorem.
    When the copying helper also performs the final release, local program
    order suffices. Otherwise the two retirements are linked by external co. -/
theorem JoinedSlice.field_reuse (c : ClosedGuard g ns s p.toEvents value e)
    (joined : JoinedSlice s e c.src) (positive : 0 < s.workers e)
    (legal : ArmCoherence.Legal g) (sameCO : p.co = g.co) (threads : p.thread = g.thread)
    (localPO : ∀ u v, g.thread u = g.thread v → g.position u < g.position v → p.po u v)
    (dec : ∀ i, s.flag e i = false → let w := ns.event g (s.updateIndex e i)
      p.mem w ∧ p.release w ∧ p.thread w ≠ p.thread c.join)
    (i : Fin (s.count e)) (retired : s.flag e i = false)
    (copied : p.po load (ns.event g (s.updateIndex e i)))
    (handoff : ResetOrder p.toEvents c.join overwrite) : Nonempty (Reuse p.toEvents load overwrite) := by
  obtain ⟨f,eq,flag⟩ := joined.finalRetire positive
  obtain ⟨finalMem,finalRel,external⟩ := dec f flag
  rw [eq] at finalMem finalRel external
  let final := ns.event g c.src
  let own := ns.event g (s.updateIndex e i)
  have le : s.updateIndex e i ≤ c.src := by
    change s.offset e + (i.val+1) ≤ c.src.val
    rw [joined.last]
    have := i.isLt
    omega
  have finish (po : p.po load final) : Nonempty (Reuse p.toEvents load overwrite) :=
    ⟨⟨final,final,c.join,po,finalRel,finalMem,.inl rfl,finalMem,c.rf,external,c.mem,c.acquire,handoff⟩⟩
  rcases eq_or_lt_of_le le with same|lt
  · exact finish (by simpa only [final, same] using copied)
  by_cases localThread : g.thread own = g.thread final
  · have later := ns.local_position g legal _ _ lt localThread
    exact finish (c.order.trans copied (localPO _ _ localThread later))
  · obtain ⟨om,rel,_⟩ := dec i retired
    exact ⟨⟨own,final,c.join,copied,rel,om,.inr ⟨sameCO ▸ (ns.before _ _).mp lt,threads ▸ localThread⟩,
      finalMem,c.rf,external,c.mem,c.acquire,handoff⟩⟩

/-- One projection serves all flag and byte loads for this dispatch.
    A store by the caller uses local coherence. A helper's store uses the
    concrete retirement in this interval and the guard's actual rf source. -/
theorem joined_read_source {c : ClosedGuard g ns s p.toEvents value e}
    (guard : RC11.Guard rc.candidate (s.workers e)) (binding : GuardEvents p guard)
    (ordered : ∀ store load, guard.ordered store load ↔ rc.po store load ∨
      ∃ i, s.flag e i = false ∧ rc.po store (ns.event g (s.updateIndex e i)) ∧ rc.po c.join load)
    {loc : RC11.Location rc.candidate} (read : RC11.Read rc.candidate loc)
    (modified : loc.modified stamp)
    (access : p.write (loc.event stamp) ∧ p.mem (loc.event stamp) ∧
      p.read read.event ∧ p.mem read.event ∧ p.sameLoc (loc.event stamp) read.event)
    (trans : ∀ {a b c}, rc.po a b → rc.po b c → rc.po a c)
    (before : rc.po (loc.event stamp) read.event ∨
      ∃ i, s.flag e i = false ∧ rc.po (loc.event stamp) (ns.event g (s.updateIndex e i)) ∧
        rc.po c.join read.event) :
    stamp ≤ read.source ∧ ((∀ k, loc.modified k → stamp < k → False) → loc.event read.source = loc.event stamp) := by
  obtain ⟨write,wm,rd,rm,same⟩ := access
  have lower := p.after_guard read modified write wm rd rm same guard binding trans ((ordered _ _).mpr before)
  refine ⟨lower,fun latest => congrArg loc.event (le_antisymm ?_ lower)⟩
  exact le_of_not_gt (latest _ read.valid)

/-- Read the value published by a decoded Once callback. A byte may choose
    any rf source. Its global location inventory contains initialization
    and the payload stores issued for this cell in this allocation. The
    certificate identifies the sole writing instruction and register lane. -/
theorem read_callback_lane {α : Type} {width : Nat} {writes : CopyProgram.Writes width α} {code : List (CopyProgram.Transfer width)}
    (rows : List (CopyProgram.StoreSite × Nat)) (accepted : CopyProgram.accepts code = true)
    (linked : CopyProgram.armSites code rows = true)
    (lane : Fin width) (input : Fin width → α) (regs : CopyProgram.Registers α)
    (executed : CopyProgram.transfers input code regs = some writes)
    (guard : RC11.Guard rc.candidate workers) (binding : GuardEvents p guard)
    {loc : RC11.Location rc.candidate} (read : RC11.Read rc.candidate loc)
    (tick : CopyProgram.StoreSite → Nat) (valueAt : E → α)
    (trans : ∀ {a b c}, rc.po a b → rc.po b c → rc.po a c)
    (stores : ∀ site v, (site,v) ∈ CopyProgram.laneStores (rows.map Prod.fst) writes lane →
      let k := tick site + 1
      loc.modified k ∧ p.write (loc.event k) ∧ p.mem (loc.event k) ∧ p.sameLoc (loc.event k) read.event ∧
        guard.ordered (loc.event k) read.event ∧ valueAt (loc.event k) = v)
    (inventory : ∀ k, loc.modified (k+1) →
      ∃ site v, (site,v) ∈ CopyProgram.laneStores (rows.map Prod.fst) writes lane ∧ tick site = k)
    (rd : p.read read.event) (rm : p.mem read.event) :
    ∃ site, CopyProgram.laneStores (rows.map Prod.fst) writes lane = [(site,input lane)] ∧
      read.source = tick site+1 ∧ valueAt (loc.event read.source) = input lane := by
  obtain ⟨site,all⟩ := CopyProgram.accepted_lane_site accepted (CopyProgram.armSites_sound linked).1 lane (α := α)
  obtain ⟨_,replayed,sole⟩ := all input regs
  obtain rfl := Option.some.inj (replayed.symm.trans executed)
  obtain ⟨modified,write,mem,addr,path,val⟩ := stores site (input lane) (by simp [sole])
  have lower := p.after_guard read modified write mem rd rm addr guard binding trans path
  have stamp : read.source = tick site+1 := by
    cases src : read.source with
    | zero => omega
    | succ k =>
      obtain ⟨other,v,found,atTime⟩ := inventory k (src ▸ read.valid)
      rw [sole,List.mem_singleton] at found
      have same : other = site := congrArg Prod.fst found
      subst other
      omega
  exact ⟨site,sole,stamp,stamp ▸ val⟩

end ParallelCached.ArmWorkerPath
