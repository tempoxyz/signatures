import Parallel.CacheFillOwner

open Aeneas Aeneas.Std ParallelWorkerInterleave ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay

private def beforeRelease : OwnedCell α → Nat
  | .empty => 2
  | .running .. => 1
  | _ => 0

private def frameCost (cells : Nat → OwnedCell (Array U8 N)) : Frame N → Nat
  | .running ((i,_)::_) => beforeRelease (cells i)
  | _ => 0

private def remaining (s : OwnedState N) := (s.frames.map (frameCost s.cells)).sum

private theorem frame_le (a b : Nat → OwnedCell (Array U8 N))
    (improve : ∀ i, beforeRelease (b i) ≤ beforeRelease (a i)) (f : Frame N) :
    frameCost b f ≤ frameCost a f := by
  cases f with
  | returned | panicked => rfl
  | running pending =>
    cases pending with
    | nil => rfl
    | cons w ws => exact improve w.1

private theorem costs_le (a b : Nat → OwnedCell (Array U8 N))
    (improve : ∀ i, beforeRelease (b i) ≤ beforeRelease (a i)) (frames : List (Frame N)) :
    (frames.map (frameCost b)).sum ≤ (frames.map (frameCost a)).sum := by
  induction frames with
  | nil => rfl
  | cons f fs ih => exact Nat.add_le_add (frame_le a b improve f) ih

private theorem smaller (cells : Nat → OwnedCell (Array U8 N)) (left right : List (Frame N))
    (slot : Nat) (v : Array U8 N) (tail : Writes N) (next : OwnedCell (Array U8 N))
    (better : beforeRelease next<beforeRelease (cells slot)) :
    let frames := left++(.running ((slot,v)::tail))::right
    let changed := fun i => if i=slot then next else cells i
    (frames.map (frameCost changed)).sum < (frames.map (frameCost cells)).sum := by
  intro frames changed
  have improve (i : Nat) : beforeRelease (changed i) ≤ beforeRelease (cells i) := by
    by_cases h : i=slot
    · simpa [changed,h] using better.le
    · simp [changed,h]
  have lhs := costs_le cells changed improve left
  have rhs := costs_le cells changed improve right
  have head : frameCost changed (.running ((slot,v)::tail)) < frameCost cells (.running ((slot,v)::tail)) := by
    simpa [frameCost,changed] using better
  simp only [frames,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

/-- A change invisible at the callback boundary must consume a reservation
    or a payload copy at a waiting worker's head. This finite measure also
    accounts for any other frames at that slot. -/
private theorem silent_cost (run : Writes N → Worker N) {a b : OwnedState N}
    (tick : OwnedTick jobs actor event a b)
    (silent : b.erase.project run=a.erase.project run) :
    b=a ∨ remaining b<remaining a := by
  have heap := congrArg Prod.fst silent
  cases tick with
  | fetch ctr cells left right =>
    have eq := congrArg CachePoolHeap.counter heap
    change (ctr.wrapping_add 1#usize).val=ctr.val at eq
    change (UScalar.wrapping_add ctr 1#usize).val=ctr.val at eq
    simp only [UScalar.wrapping_add_val_eq] at eq
    have normalized : (ctr.val+1) % (2^System.Platform.numBits)=ctr.val := by simpa [UScalar.size_def] using eq
    clear eq
    have bound : ctr.val < 2^System.Platform.numBits := ctr.hBounds
    have big := slhdsa.cache.endtoend.usize_max_ge
    rw [Usize.max,Usize.numBits] at big
    change 4294967295 ≤ 2^System.Platform.numBits-1 at big
    by_cases below : ctr.val+1 < 2^System.Platform.numBits
    · rw [Nat.mod_eq_of_lt below] at normalized
      omega
    · have wrap : ctr.val+1=2^System.Platform.numBits := by omega
      rw [wrap,Nat.mod_self] at normalized
      omega
  | cell ctr cells left right i v tail op next one =>
    generalize eq : cells i=old at one
    cases one with
    | retry =>
      left
      have same : (fun j => if j=i then OwnedCell.empty else cells j)=cells := by
        funext j; by_cases h : j=i <;> simp [h,eq]
      simp [same]
    | claim | write =>
      right
      apply smaller
      simp [eq,beforeRelease]
    | release =>
      have same := congrArg (fun h : CachePoolHeap _ => h.cells i) heap
      simp [OwnedState.erase,FillState.project,FillMemory.heap,OwnedCell.erase,eq,Uncontended.published] at same

/-- Only raw progress is required. Any enabled callback must eventually
    see a change to the setter state, which can be just a reservation or
    a payload copy by any worker. -/
theorem OwnedMoves.fair_callbacks (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (n : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup) (capacity : jobs.length+n<Usize.max)
    (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop)
    (starts : (trace 0).erase=FillState.initial n) (moves : OwnedMoves jobs trace admitted)
    (progress : ∀ t, (∃ next, Move ((trace t).erase.project run) next) → ∃ u≥t, trace (u+1)≠trace u) :
    FairCallbacks (fun t => (trace t).erase.project run) := by
  classical
  let src := fun t => (trace t).erase.project run
  obtain ⟨_,steps⟩ := moves.erase.project run localSteps n owns capacity _ _ starts
  have edges (t : Nat) : src (t+1)=src t ∨ Move (src t) (src (t+1)) := (steps t).imp id AdmittedMove.move
  refine ⟨edges,?_⟩
  intro t enabled
  change ∃ u≥t, Move (src u) (src (u+1))
  by_contra never
  push Not at never
  have stays (u : Nat) (hu : t≤u) : src (u+1)=src u := (edges u).resolve_right (never u hu)
  have fixed (u : Nat) (hu : t≤u) : src u=src t := by
    induction hu with
    | refl => rfl
    | step h ih => exact (stays _ h).trans ih
  have cost (u : Nat) (hu : t≤u) : trace (u+1)=trace u ∨ remaining (trace (u+1))<remaining (trace u) := by
    rcases moves u with same|⟨_,_,_,tick⟩
    · exact .inl same
    · exact silent_cost run tick (stays u hu)
  have existsRank : ∃ k, ∃ u≥t, remaining (trace u)=k := ⟨_,t,by omega,rfl⟩
  obtain ⟨m,late,minimal⟩ := Nat.find_spec existsRank
  have lower (u : Nat) (hu : t≤u) : remaining (trace m)≤remaining (trace u) := by
    rw [minimal]
    exact Nat.find_min' existsRank ⟨u,hu,rfl⟩
  have stable (d : Nat) : trace (m+d)=trace m := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rcases cost (m+d) (Nat.le_trans late (Nat.le_add_right _ _)) with same|less
      · exact same.trans ih
      · rw [ih] at less
        exact False.elim ((Nat.not_lt_of_le (lower (m+d+1) (by omega))) less)
  have freeze (u : Nat) (hu : m≤u) : trace u=trace m := by
    simpa only [Nat.add_sub_of_le hu] using stable (u-m)
  have active : ∃ next, Move (src m) next := by rw [fixed m late]; exact enabled
  obtain ⟨u,above,changed⟩ := progress m active
  exact changed ((freeze (u+1) (by omega)).trans (freeze u above).symm)

/-- Exact progress boundary for a concrete source-setter history.
    An enabled trace eventually changes some setter state iff the
    extracted callbacks eventually all return and stay returned. -/
theorem OwnedMoves.progress_iff_return (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop)
    (starts : (trace 0).erase=FillState.initial (slhdsa.ParallelKeygenHost.participants pool limit))
    (moves : OwnedMoves jobs trace admitted) :
    let src := fun t => (trace t).erase.project run
    (∀ t, (∃ next, Move (src t) next) → ∃ u≥t, trace (u+1)≠trace u) ↔
      ∃ t, ParallelWorkerPool.Returned pool limit (run []) start (src t).1 ∧
        (src t).2=List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) (pure ()) ∧
        ∀ u≥t, src u=src t := by
  intro src
  constructor
  · intro change
    have fair := moves.fair_callbacks run localSteps _ owns capacity trace admitted starts change
    have initial := (moves.erase.project run localSteps _ owns capacity _ _ starts).1
    exact fair_return jobs run localSteps pool limit owns capacity src initial fair
  · rintro ⟨last,_,done,stable⟩ t ⟨next,enabled⟩
    by_contra unchanged
    push Not at unchanged
    have fixed (d : Nat) : trace (t+d)=trace t := by
      induction d with
      | zero => rfl
      | succ d ih => exact (unchanged (t+d) (by omega)).trans ih
    have atExit : src t=src last :=
      (congrArg (fun state : OwnedState _ => state.erase.project run) (fixed last)).symm.trans
        (stable (t+last) (by omega))
    rw [atExit] at enabled
    exact enabled.not_after_all_returns (value:=()) (by intro worker member; rw [done] at member; exact (List.mem_replicate.mp member).2)

/-- The concrete stack frames have all retired at the stable source
    return. No setter or fetch transition can then alter the raw state. -/
theorem OwnedMoves.retire (run : Writes N → Worker N) (localSteps : EachInstruction jobs run)
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit : Nat) (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (trace : Nat → OwnedState N) (admitted : Nat → Nat → Prop)
    (starts : (trace 0).erase=FillState.initial (slhdsa.ParallelKeygenHost.participants pool limit))
    (moves : OwnedMoves jobs trace admitted)
    (progress : ∀ t, (∃ next, Move ((trace t).erase.project run) next) → ∃ u≥t, trace (u+1)≠trace u) :
    ∃ t, (trace t).frames=List.replicate (slhdsa.ParallelKeygenHost.participants pool limit) .returned ∧
      ParallelWorkerPool.Returned pool limit (run []) start (trace t).erase.1.heap ∧ ∀ u≥t, trace u=trace t := by
  obtain ⟨t,ret,done,_⟩ := (moves.progress_iff_return run localSteps pool limit owns capacity trace admitted starts).mp progress
  change (trace t).frames.map (codeFor run)=_ at done
  have allDone := List.eq_replicate_iff.mp done
  have frameDone (f : Frame N) (mem : f∈(trace t).frames) : f=.returned := by
    have eq := allDone.2 _ (List.mem_map_of_mem (f:=codeFor run) mem)
    cases f with
    | returned => rfl
    | panicked => exact False.elim (Aeneas.Data.Coinductive.not_vis_ret eq.symm)
    | running ws =>
      have big := slhdsa.cache.endtoend.usize_max_ge
      have room : (start (N:=N)).counter<Usize.max := by change 0<Usize.max; omega
      obtain ⟨_,_,active,_,_⟩ := (localSteps start ws room).single_view
      exact False.elim (Aeneas.Data.Coinductive.not_vis_ret (eq.symm.trans active))
  have noTick {a b : OwnedState N} {actor event} (one : OwnedTick jobs actor event a b) :
      ∃ ws, Frame.running ws∈a.frames := by
    cases one with
    | fetch => exact ⟨[],by simp⟩
    | cell _ _ _ _ slot v tail _ _ _ => exact ⟨(slot,v)::tail,by simp⟩
  refine ⟨t,List.eq_replicate_iff.mpr ⟨by simpa using allDone.1,frameDone⟩,ret,?_⟩
  intro u hu
  induction hu with
  | refl => rfl
  | step h ih =>
    rcases moves _ with same|⟨_,_,_,one⟩
    · exact same.trans ih
    · obtain ⟨ws,mem⟩ := noTick one
      rw [ih] at mem
      cases frameDone _ mem

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay
