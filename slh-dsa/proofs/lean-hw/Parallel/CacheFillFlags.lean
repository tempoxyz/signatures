import Parallel.CacheFillMicrosteps

open Aeneas Aeneas.Std ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay

/-- Modification order index of the last write to a cell's flag.
    The payload copy leaves the flag at the claimed index. -/
def flagIndex : Uncontended α → Fin 3
  | .empty => 0
  | .running | .written _ => 1
  | .complete _ => 2

theorem flag_word (s : Uncontended α) (v : α) :
    s.word=(PostJoin.flagState (flagIndex s) v).word := by
  cases s <;> rfl

theorem FillStep.flag_order {a b : FillState N} (one : FillStep jobs actor event a b) (i : Nat) :
    flagIndex (a.1.cells i) ≤ flagIndex (b.1.cells i) ∧
    ((flagIndex (a.1.cells i)).val < (flagIndex (b.1.cells i)).val →
      ((flagIndex (a.1.cells i)).val+1=(flagIndex (b.1.cells i)).val ∧
        (event=.cell i .claim ∨ event=.cell i .release))) := by
  cases one with
  | fetch => simp
  | cell m left right slot value rest action state step =>
    by_cases h : i=slot
    · subst i
      simp only [FillMemory.set] at *
      generalize eq : m.cells slot=old at step ⊢
      cases step <;> simp [flagIndex]
    · simp [FillMemory.set,h]

theorem FillMoves.flag_order {trace : Nat → FillState N} (moves : FillMoves jobs trace admitted)
    {t u} (before : t≤u) (i : Nat) : flagIndex ((trace t).1.cells i) ≤ flagIndex ((trace u).1.cells i) := by
  induction before with
  | refl => rfl
  | step _ ih =>
    rcases moves _ with same|⟨_,_,_,one⟩
    · rwa [same]
    · exact le_trans ih (one.flag_order i).1

/-- A coherent load chooses a state on the recorded flag history.
    Coherence orders its modification index above earlier happens-before
    writes, including the actual release. -/
structure FlagLoad (trace : Nat → FillState N) (last i : Nat) where
  sourceTime : Nat
  beforeRead : sourceTime≤last
  word : Nat
  read : word=((trace sourceTime).1.cells i).word

theorem FlagLoad.after_release {trace : Nat → FillState N} (load : FlagLoad trace last i)
    (step : FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)))
    (coherent : flagIndex ((trace (t+1)).1.cells i) ≤ flagIndex ((trace load.sourceTime).1.cells i)) :
    (flagIndex ((trace load.sourceTime).1.cells i)).val=2 ∧ load.word=0 := by
  have complete {a b : FillState N} (one : FillStep jobs actor (.cell i .release) a b) :
      ∃ v,b.1.cells i=.complete v := by
    cases one with
    | cell m left right slot value rest action state primitive =>
      generalize eq : m.cells i=old at primitive
      cases primitive
      exact ⟨value,by simp [FillMemory.set]⟩
  obtain ⟨v,eq⟩ := complete step
  rw [eq] at coherent
  rw [load.read]
  generalize prev : (trace load.sourceTime).1.cells i=s at coherent ⊢
  cases s <;> simp_all [flagIndex,Uncontended.word]

/-- In a trace starting with empty slots, every observed release has a
    strictly earlier write of the exact value. -/
theorem FillMoves.copy_before_release {trace : Nat → FillState N}
    (moves : FillMoves jobs trace admitted) (starts : trace 0=FillState.initial n)
    (release : FillStep jobs actor (.cell i .release) (trace t) (trace (t+1))) :
    ∃ v, (trace (t+1)).1.cells i=.complete v ∧
      ∃ u<t, ∃ writer, admitted u writer ∧ FillStep jobs writer (.cell i .write) (trace u) (trace (u+1)) ∧
        (trace u).1.cells i=.running ∧ (trace (u+1)).1.cells i=.written v := by
  have states {a b : FillState N} (one : FillStep jobs actor (.cell i .release) a b) :
      ∃ v,a.1.cells i=.written v ∧ b.1.cells i=.complete v := by
    cases one with
    | cell m left right slot value rest action state primitive =>
      generalize eq : m.cells i=old at primitive
      cases primitive
      exact ⟨value,rfl,by simp [FillMemory.set]⟩
  obtain ⟨v,pre,post⟩ := states release
  exact ⟨v,post,moves.copy_history starts (by simp [pre,copiedPayload] : copiedPayload ((trace t).1.cells i)=some v)⟩

/-- The happens-before rules for a release and a load constrain the read
    from an actual flag history. Its final modification index is derived
    even for a helper selected by the interleaving. -/
theorem FillMoves.coherent_flag {dispatch : PostJoin.Dispatch} {trace : Nat → FillState N}
    (moves : FillMoves jobs trace admitted) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (load : FlagLoad trace last i) (v : Array U8 N) (live : (trace last).1.heap.cells i=some v)
    (coherent : ∀ t<last, ∀ actor, admitted t actor →
      FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)) →
      flagIndex ((trace (t+1)).1.cells i)≤flagIndex ((trace load.sourceTime).1.cells i)) :
    (flagIndex ((trace load.sourceTime).1.cells i)).val=2 ∧ load.word=0 := by
  obtain ⟨setter,t,early,allowed,step,_⟩ := moves.release_writer dispatch trace admitted starts last i v live
  exact load.after_release step (coherent t early setter.callbackIndex allowed step)

/-- Edges contributed by the joined pool and the uncontended cell
    protocol. The write and release edges carry actual source operations.
    A machine memory model must respect these edges for this projection. -/
inductive FillOrderEdge (jobs : TypedPlan N) (dispatch : PostJoin.Dispatch)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (last : Nat) :
    PostJoin.Event → PostJoin.Event → Prop where
  | pool (matchEpoch : dispatch=.claimed epochs e) (edge : ParallelPool.Borrow.HB epochs a b) :
      FillOrderEdge jobs dispatch trace admitted last (.pool a) (.pool b)
  | copied (before : u<t) (done : t<last) (atWrite : admitted u actor) (atRelease : admitted t setter)
      (write : FillStep jobs actor (.cell i .write) (trace u) (trace (u+1)))
      (release : FillStep jobs setter (.cell i .release) (trace t) (trace (t+1))) :
      FillOrderEdge jobs dispatch trace admitted last (.writePayload i) (.complete i)
  | caller (release : releasedBy jobs dispatch trace admitted last i v .caller) :
      FillOrderEdge jobs dispatch trace admitted last (.complete i) (.loadFlag i)
  | helper (release : releasedBy jobs dispatch trace admitted last i v (.helper w)) :
      FillOrderEdge jobs dispatch trace admitted last (.complete i) (.pool (.decrement dispatch.epoch w))
  | joined (release : releasedBy jobs dispatch trace admitted last i v (.helper w)) :
      FillOrderEdge jobs dispatch trace admitted last (.pool (.join dispatch.epoch)) (.loadFlag i)
  | read (live : (trace last).1.heap.cells i=some v) :
      FillOrderEdge jobs dispatch trace admitted last (.loadFlag i) (.readPayload i)

abbrev FillOrder (jobs : TypedPlan N) (dispatch : PostJoin.Dispatch)
    (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (last : Nat) :=
  Relation.TransGen (FillOrderEdge jobs dispatch trace admitted last)

/-- Coherence of the physical flag loads with this source order yields
    all of the joined flag observations, including the observed word and
    the modification selected for each live cell. -/
def FillMoves.flag_observation {dispatch : PostJoin.Dispatch} {trace : Nat → FillState N}
    (moves : FillMoves jobs trace admitted) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (layout : Nat → Layout) (flag : Nat → Nat → Nat) (load : ∀ i, FlagLoad trace last i)
    (loaded : ∀ i, flag i (layout i).flag=(load i).word)
    (coherence : ∀ i, FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i) →
      ∀ t<last, ∀ actor, admitted t actor →
      FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)) →
      flagIndex ((trace (t+1)).1.cells i)≤flagIndex ((trace (load i).sourceTime).1.cells i)) :
    PostJoin.FlagObservation dispatch (trace last).1.heap.cells layout flag (releasedBy jobs dispatch trace admitted last) where
  order := FillOrder jobs dispatch trace admitted last
  trans := Relation.TransGen.trans
  pool eq edge := .single (.pool eq edge)
  storeBeforeComplete := by
    intro i v live
    obtain ⟨setter,t,early,allowed,release,_⟩ := moves.release_writer dispatch trace admitted starts last i v live
    obtain ⟨_,_,u,prior,actor,took,copy,_⟩ := moves.copy_before_release starts release
    exact .single (.copied prior early took allowed copy release)
  callerBeforeRead _ _ release := .single (.caller release)
  helperBeforeDecrement _ _ _ release := .single (.helper release)
  joinBeforeRead _ _ _ release := .single (.joined release)
  source i := flagIndex ((trace (load i).sourceTime).1.cells i)
  observedFlag i v _ := (loaded i).trans ((load i).read.trans (flag_word _ v))
  writeRead i v live hb := (moves.coherent_flag starts (load i) v live (coherence i hb)).1.ge
  loadBeforePayload _ _ live _ := .single (.read live)

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay
