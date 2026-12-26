import Parallel.CacheByteVisibility

open Aeneas Aeneas.Std ParallelOnceRead
namespace CacheopsRust.cache.parallelSign
open CachePoolHeap CachePoolHeap.Replay

def PhysicalReturn.flagAddress (out : PhysicalReturn N) (xmss i : Nat) : Nat :=
  out.cellBase xmss i + (out.layoutAt xmss i).flag

theorem ArrayGeometry.flag_inside {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out) (i : Nat) :
    out.cellBase xmss i ≤ out.flagAddress xmss i ∧
    out.flagAddress xmss i < out.cellBase xmss i + (out.arrayAt xmss i).stride := by
  have offset : (out.arrayAt xmss i).layout.flag < (out.arrayAt xmss i).stride := by
    unfold PhysicalReturn.arrayAt
    split
    · obtain ⟨_,_,bound,_,_,width,_⟩ := g.xmssValid; omega
    · obtain ⟨_,_,bound,_,_,width,_⟩ := g.forsValid; omega
  unfold PhysicalReturn.flagAddress PhysicalReturn.layoutAt
  omega

theorem ArrayGeometry.flagAddress_injective {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out)
    (hi : i<xmss+fors) (hj : j<xmss+fors) (same : out.flagAddress xmss i=out.flagAddress xmss j) : i=j := by
  have a := g.flag_inside i
  have b := g.flag_inside j
  rcases lt_trichotomy i j with h|h|h
  · rcases g.cells_disjoint h hj with before|before <;> omega
  · exact h
  · rcases g.cells_disjoint h hi with before|before <;> omega

/-- Only a changed atomic flag contributes a modification. A failed weak
    compare-exchange and an ordinary payload store leave its word unchanged. -/
def FlagStore (out : PhysicalReturn N) (xmss fors : Nat) (trace : Nat → FillState N)
    (t address word : Nat) : Prop := ∃ j<xmss+fors, out.flagAddress xmss j=address ∧
      ((trace t).1.cells j).word ≠ ((trace (t+1)).1.cells j).word ∧
      ((trace (t+1)).1.cells j).word = word

/-- The read takes its word from initialization or from a modification at
    the observed address preceding this particular load. Epoch ordering
    constrains its source by the ordinary write-read coherence rule. -/
structure AcquireFlags (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (last : Nat) where
  time : Nat → Nat
  afterJoin : ∀ i<xmss+fors, last≤time i
  source : Nat → Option Nat
  read : ∀ i<xmss+fors, let addr := out.flagAddress xmss i
    match source i with
    | none => out.flag addr=3
    | some t => t<time i ∧ FlagStore out xmss fors trace t addr (out.flag addr)
  coherence : ∀ i<xmss+fors, ∀ t<last, ∀ word, FlagStore out xmss fors trace t (out.flagAddress xmss i) word →
    FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i) → word=0 →
    ∃ u, source i=some u ∧ t≤u

theorem AcquireFlags.sample {out : PhysicalReturn N} {trace : Nat → FillState N}
    (flags : AcquireFlags jobs out xmss fors dispatch trace admitted last)
    (geometry : ArrayGeometry xmss fors out) (starts : trace 0=FillState.initial workers)
    (stable : ∀ t≥last, trace t=trace last) (hi : i<xmss+fors) :
    out.flag (out.flagAddress xmss i) =
      ((trace (min ((flags.source i).map Nat.succ |>.getD 0) last)).1.cells i).word := by
  have observed := flags.read i hi
  cases src : flags.source i with
  | none => simpa [src,starts,FillState.initial,Uncontended.word] using observed
  | some t =>
    rw [src] at observed
    obtain ⟨_,j,hj,same,_,value⟩ := observed
    have eq : j=i := geometry.flagAddress_injective hj hi same
    subst j
    by_cases early : t+1≤last
    · simpa [src,Nat.min_eq_left early] using value.symm
    · simpa [src,Nat.min_eq_right (by omega : last≤t+1),stable (t+1) (by omega)] using value.symm

private theorem release_words {a b : FillState N} (op : FillStep jobs actor (.cell i .release) a b) :
      (a.1.cells i).word=1 ∧ (b.1.cells i).word=0 := by
    cases op with
    | cell m left right slot value rest action state primitive =>
      generalize eq : m.cells i=old at primitive
      cases primitive
      simp [FillMemory.set,Uncontended.word]

theorem AcquireFlags.reads_release {out : PhysicalReturn N} {trace : Nat → FillState N}
    (flags : AcquireFlags jobs out xmss fors dispatch trace admitted last)
    (moves : FillMoves jobs trace admitted) (geometry : ArrayGeometry xmss fors out) (hi : i<xmss+fors)
    (hb : FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i))
    (early : t<last) (step : FillStep jobs actor (.cell i .release) (trace t) (trace (t+1))) :
    flags.source i = some t := by
  obtain ⟨old,new⟩ := release_words step
  have event : FlagStore out xmss fors trace t (out.flagAddress xmss i) 0 :=
    ⟨i,hi,rfl,by omega,new⟩
  obtain ⟨u,src,bound⟩ := flags.coherence i hi t early 0 event hb rfl
  have actual := flags.read i hi
  rw [src] at actual
  obtain ⟨_,j,hj,same,changed,_⟩ := actual
  have eq : j=i := geometry.flagAddress_injective hj hi same
  subst j
  by_contra wrong
  have later : t+1≤u := by
    by_contra! earlier
    exact wrong (by rwa [show u=t by omega] at src)
  have rank : ∀ q≥t+1, flagIndex ((trace q).1.cells i) = 2 := by
    intro q after
    have le := moves.flag_order after i
    generalize en : (trace (t+1)).1.cells i = lastCell at new le
    cases lastCell <;> simp [Uncontended.word,flagIndex] at new le
    exact Fin.le_antisymm (Fin.le_last _) le
  have complete {cell : Uncontended (Array U8 N)} (endRank : flagIndex cell=2) : cell.word=0 := by
    cases cell <;> simp_all [flagIndex,Uncontended.word]
  exact changed ((complete (rank u later)).trans (complete (rank (u+1) (by omega))).symm)

open ParallelPool.Borrow in
/-- The physical read of a published slot selects its actual releasing
    invocation, including a helper synchronized through the pool counter. -/
theorem AcquireFlags.writer {out : PhysicalReturn N} {trace : Nat → FillState N}
    (flags : AcquireFlags jobs out xmss fors dispatch trace admitted last)
    (moves : FillMoves jobs trace admitted) (geometry : ArrayGeometry xmss fors out)
    (starts : trace 0=FillState.initial (dispatch.workers+1)) (co : dispatch.Coherence)
    (hi : i<xmss+fors) (live : (trace last).1.heap.cells i=some v) :
    ∃ actor t, t<last ∧ admitted t actor ∧
      FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)) ∧
      flags.source i=some t ∧ out.flag (out.flagAddress xmss i)=0 := by
  obtain ⟨setter,owner⟩ := moves.release_writer dispatch trace admitted starts last i v live
  have hb : FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i) := by
    cases setter with
    | caller => exact .single (.caller owner)
    | helper w =>
      cases dispatch with
      | direct => exact Fin.elim0 w
      | claimed epochs e =>
        have seq := coherent_counter_source epochs co e w w.isLt
        exact (Relation.TransGen.single (.helper owner)).trans
          ((Relation.TransGen.single (.pool rfl (.single (.sequenceAcquire e w seq)))).trans
            (.single (.joined owner)))
  obtain ⟨t,before,allowed,released,_⟩ := owner
  have src := flags.reads_release moves geometry hi hb before released
  have observed := flags.read i hi
  rw [src] at observed
  obtain ⟨_,j,hj,same,_,value⟩ := observed
  have eq : j=i := geometry.flagAddress_injective hj hi same
  subst j
  exact ⟨_,t,before,allowed,released,src,value.symm.trans (release_words released).2⟩

end CacheopsRust.cache.parallelSign
