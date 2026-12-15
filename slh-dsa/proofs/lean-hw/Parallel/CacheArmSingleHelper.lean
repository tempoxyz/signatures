import Parallel.CacheArmJoinedBytes
import Parallel.CacheArmEpoch

namespace ParallelCached.ArmWorkerPath
open ParallelPool.Borrow ArmCoherence ArmReadback
open CacheopsRust.cache.parallelSign

private theorem unflagged_length (run : Trace n left word mods)
    (ok : ∀ w, Modification.flagPanic w ∉ mods) : left.length + mods.length = n := by
  induction run with
  | reset => simp
  | flag _ _ => exact False.elim (ok _ List.mem_cons_self)
  | retire prior ih =>
    have length := ih (fun w mem => ok w (List.mem_cons_of_mem _ mem))
    simp only [List.length_append,List.length_cons] at length ⊢
    omega

/-- For a normal call with one helper, the MIR-visible counter history is
    fixed by the zero word, even when the join races the last notification. -/
theorem single_history (epochs : (j : Nat) → Epoch j) (j : Nat) (coherent : Coherent epochs)
    (one : (epochs j).workers = 1) (normal : (epochs j).counter.seen.count = 0) :
    (epochs j).counter.seen.mods = [.decrement 0] := by
  let ep := epochs j
  obtain ⟨lo,hi⟩ := coherent_counter_bounds epochs coherent j
  obtain ⟨empty,_,hist,noFlag⟩ := zero_sample ep.legal _ (ep.counter.origin lo hi) normal
  have length := unflagged_length ep.legal noFlag
  rw [empty,List.length_nil,Nat.zero_add,one] at length
  have member : Modification.decrement 0 ∈ ep.modifications := by
    by_contra missing
    have pending := ep.legal.pending_of_no_decrement ⟨0,by change 0 < (epochs j).workers; omega⟩ missing
    simp [empty] at pending
  rw [hist]
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp length
  rw [eq] at member ⊢
  rw [← List.mem_singleton.mp member]

variable {E A : Type} (g : Execution E A) {a : A} {n count : Nat}
    (ns : Numbering g a n) (s : EpochSlices n count) {e : Fin count}

/-- The low bit stays set through every release decrement. A guard that
    actually read zero excludes every panic mark in its routed interval. -/
theorem JoinedSlice.no_marks (src : Fin (n+1)) (joined : JoinedSlice s e src)
    (legal : ArmCoherence.Legal g) (value : E → BitVec 64)
    (normal : value (ns.event g src) = 0)
    (active : ∀ i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ i, let w := ns.event g (s.updateIndex e i); let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64)) :
    ∀ i, s.flag e i = false := by
  let word (i : Fin (s.count e + 1)) := value (ns.atOffset g (s.offset e) (s.fits e) i)
  have last : word (Fin.last _) = 0 := by
    have eq : (⟨s.offset e + s.count e,s.fits e |> Nat.lt_succ_of_le⟩ : Fin (n+1)) = src :=
      Fin.ext joined.last.symm
    exact congrArg (fun i => value (ns.event g i)) eq |>.trans normal
  have step (i : Fin (s.count e)) (clear : (word i.succ).getLsbD 0 = false) :
      s.flag e i = false ∧ (word i.castSucc).getLsbD 0 = false := by
    have action := effect i
    dsimp only at action
    have pred : g.source (g.half (ns.event g (s.updateIndex e i))) =
        ns.atOffset g (s.offset e) (s.fits e) i.castSucc := ns.slice_source g legal _ (s.fits e) i (active i)
    rw [pred] at action
    change word i.succ = if s.flag e i then word i.castSucc ||| 1 else word i.castSucc + -(2 : BitVec 64) at action
    cases mark : s.flag e i <;> simp [mark] at action
    · refine ⟨rfl,?_⟩
      rw [action] at clear
      rw [BitVec.getLsbD_add (by decide : 0 < 64)] at clear
      simpa only [show (18446744073709551614#64).getLsbD 0 = false by decide,
        BitVec.carry_zero, Bool.xor_false] using clear
    · rw [action] at clear
      simp at clear
  have cleared (i : Fin (s.count e + 1)) : (word i).getLsbD 0 = false := by
    induction i using Fin.reverseInduction with
    | last => simp [last]
    | cast i ih => exact (step i ih).2
  exact fun i => (step i (cleared i.succ)).1

/-- Build the exact epoch-memory field required by the public signer's
    MemoryReadback record for its single-helper normal-return path. The
    source and target histories are reconstructed independently; both have
    one decrement, so no equality of modification lists is an input. -/
theorem JoinedSlice.epoch_memory {rc : RC11.Events E} (p : Projection rc) (value : E → BitVec 64)
    (c : ClosedGuard g ns s p.toEvents value e) (joined : JoinedSlice s e c.src)
    (legal : ArmCoherence.Legal g) (normal : value (ns.event g c.src) = 0)
    (aligned : ∀ i, s.origin e i = e) (one : s.workers e = 1)
    (epochs : (j : Nat) → Epoch j) (j : Nat) (co : Coherent epochs)
    (size : (epochs j).workers = s.workers e) (zero : (epochs j).counter.seen.count = 0)
    (active : ∀ i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ i, let w := ns.event g (s.updateIndex e i); let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64))
    (rf : ∀ i, let w := ns.event g (s.updateIndex e i); rc.rf (g.source (g.half w)) (g.half w))
    (pairs : ∀ i, let w := ns.event g (s.updateIndex e i); rc.candidate.rmw (g.half w) w)
    (dec : ∀ i, s.flag e i = false → let w := ns.event g (s.updateIndex e i)
      p.mem w ∧ p.release w ∧ rc.candidate.atomicWrite w ∧ rc.candidate.release w ∧
        p.thread w ≠ p.thread c.join)
    (acq : rc.candidate.acquireRead c.join) :
    ∃ mem : EpochMemory rc.candidate (.claimed epochs j), GuardEvents p (mem.guard co) ∧
      (∀ caller store, (mem.guard co).beforeReturn caller store ↔
        rc.po store caller ∨ rc.po store (ns.event g c.src)) ∧
      (∀ caller load, (mem.guard co).afterReturn caller load ↔ rc.po caller load ∧ rc.po c.join load) := by
  have noFlag := joined.no_marks g ns s c.src legal value normal active effect
  let worker : Fin (s.workers e) := ⟨0,by omega⟩
  obtain ⟨f,_,uniq⟩ := joined.uniqueRetire worker
  have uniqueIndex (i : Fin (s.count e)) : i = f := by
    apply uniq
    have bound := s.assigned e i
    rw [aligned i,one] at bound
    exact ⟨show s.slot e i = 0 by omega,noFlag i⟩
  have pos := f.isLt
  have countOne : s.count e = 1 := by
    by_contra different
    have a := uniqueIndex ⟨0,by omega⟩
    have b := uniqueIndex ⟨1,by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val (a.trans b.symm))
  have fzero : f.val = 0 := by omega
  obtain ⟨i,eq,_⟩ := joined.finalRetire (by omega)
  rw [uniqueIndex i] at eq
  let final := ns.event g c.src
  let reset := ns.event g (s.resetIndex e)
  have prev := ns.slice_source g legal _ (s.fits e) f (active f)
  change g.source (g.half (ns.event g (s.updateIndex e f))) =
    ns.event g ⟨s.offset e + f.val,_⟩ at prev
  have resetIdx : (⟨s.offset e + f.val,by have := s.fits e; omega⟩ : Fin (n+1)) = s.resetIndex e :=
    Fin.ext (by simp [fzero,EpochSlices.resetIndex])
  rw [eq,resetIdx] at prev
  have read := rf f
  have pair := pairs f
  have facts := dec f (noFlag f)
  dsimp only at read pair facts
  rw [eq,prev] at read
  rw [eq] at pair facts
  have history := single_history epochs j co (size.trans one) zero
  let event : Modification → E := fun _ => final
  have chain : RC11.Retirement rc.candidate (((epochs j).counter.seen.mods.map event) ++ [reset]) final := by
    rw [history]
    exact .next (.first reset) ⟨_,read,pair⟩
  let mem := EpochMemory.claimed epochs j event reset final c.join chain
    (fun _ => facts.2.2.1) (fun _ => facts.2.2.2.1) (show rc.rf final c.join from p.rf_eq ▸ c.rf) acq
  have worker0 : Fin (epochs j).workers := ⟨0,by omega⟩
  refine ⟨mem,⟨facts.1,facts.2.1,facts.2.2.2.2,c.acquire,c.mem,fun _ =>
    ⟨facts.1,facts.2.1,facts.2.2.2.2,.inl rfl⟩⟩,?_,fun _ _ => Iff.rfl⟩
  intro caller store
  change (_ ∨ ∃ _ : Fin (epochs j).workers, rc.po store final) ↔ _
  exact or_congr_right ⟨fun ⟨_,h⟩ => h,fun h => ⟨worker0,h⟩⟩

end ParallelCached.ArmWorkerPath
