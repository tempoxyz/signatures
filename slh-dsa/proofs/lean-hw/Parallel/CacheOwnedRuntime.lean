import Parallel.CacheFillProgress
import Parallel.CachePublicRuntime

open Aeneas Aeneas.Std Result ParallelWorkerInterleave
namespace CacheopsRust.cache.parallelSign
open CachePoolHeap CachePoolHeap.Replay

/-- Inputs from a dispatch: the extracted callback, setter history, and
    machine reads. The queue contract and physical output equality are
    proved from these inputs. -/
structure SourceFill (jobs : TypedPlan N) (limit xmss fors : Nat) (out : PhysicalReturn N) where
  run : Writes N → Worker N
  instructions : EachInstruction jobs run
  geometry : ArrayGeometry xmss fors out
  dispatch : PostJoin.Dispatch
  coherent : dispatch.Coherence
  count : slhdsa.ParallelKeygenHost.participants out.pool limit=dispatch.workers+1
  trace : Nat → OwnedState N
  admitted : Nat → Nat → Prop
  starts : trace 0=⟨0#usize,fun _ => .empty,List.replicate (dispatch.workers+1) (.running [])⟩
  moves : OwnedMoves jobs trace admitted
  progress : ∀ t, (∃ next, Move ((trace t).erase.project run) next) → ∃ u≥t, trace (u+1)≠trace u

/-- Physical observations at a stable join. The read times and source
    addresses are machine inputs, independent of the expected signature. -/
structure SourceFill.Reads (fill : SourceFill jobs limit xmss fors out) (last : Nat) where
  counter : out.counter=(fill.trace last).counter.val
  loads : ∀ i, FlagLoad (fun t => (fill.trace t).erase) last i
  loaded : ∀ i, out.flagAt xmss i (out.layoutAt xmss i).flag=(loads i).word
  coherence : ∀ i, FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.complete i) (.loadFlag i) →
    ∀ t<last, ∀ actor, fill.admitted t actor →
    FillStep jobs actor (.cell i .release) (fill.trace t).erase (fill.trace (t+1)).erase →
    flagIndex ((fill.trace (t+1)).cells i).erase≤flagIndex ((fill.trace (loads i).sourceTime).cells i).erase
  sources : ∀ i<xmss+fors,
    FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.writePayload i) (.readPayload i) →
    ∀ k<out.xmss.layout.bytes, ∃ u≤last, ∃ j<xmss+fors, ∃ l<out.xmss.layout.bytes, ∃ copied,
      out.payloadByte xmss i k=out.payloadByte xmss j l ∧
      copiedPayload ((fill.trace u).cells j).erase=some copied ∧
      (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k]?=copied.val[l]?

theorem SourceFill.returned {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out)
    (reads : ∀ last, (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned →
      (∀ u≥last, fill.trace u=fill.trace last) → Nonempty (fill.Reads last))
    (positive : 0<limit) (fits : jobs.length+limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned out.pool limit (fill.run []) start (out.readHeap xmss fors) := by
  let n := slhdsa.ParallelKeygenHost.participants out.pool limit
  have bound : n≤limit := by
    unfold n slhdsa.ParallelKeygenHost.participants
    split
    · have := Nat.min_le_left (limit-1) out.pool.spawned
      omega
    · omega
  have capacity : jobs.length+n<Usize.max := by omega
  have cnt : n=fill.dispatch.workers+1 := fill.count
  have initial : (fill.trace 0).erase=FillState.initial n := by rw [cnt,fill.starts]; rfl
  have owns := cover.nodup_iff.mpr List.nodup_range
  obtain ⟨t,finished,_,stable⟩ := fill.moves.retire fill.run fill.instructions out.pool limit owns capacity
    fill.trace fill.admitted initial fill.progress
  rw [fill.count] at finished
  obtain ⟨obs⟩ := reads t finished stable
  have source := obs.sources
  rw [fill.geometry.xmssValid.1] at source
  exact (fill.moves.physical_return fill.run fill.instructions out limit xmss fors fill.geometry
    fill.dispatch fill.coherent cnt cover (cnt ▸ capacity) fill.trace fill.admitted fill.starts t finished
    obs.counter obs.loads obs.loaded obs.coherence source).1

theorem SourceFill.joined {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out)
    (reads : ∀ last, (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned →
      (∀ u≥last, fill.trace u=fill.trace last) → Nonempty (fill.Reads last))
    (positive : 0<limit) (fits : jobs.length+limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    let final := out.readHeap xmss fors
    let st : TypedHeap N := ⟨jobs.length,final.counter,[],final.cells⟩
    ∃ n, 0<n ∧ n≤limit ∧ ParallelCached.Tickets.Reach jobs n st ∧
      ¬∃ next, ParallelCached.Tickets.Step jobs st next := by
  let n := slhdsa.ParallelKeygenHost.participants out.pool limit
  have bound : n≤limit := by
    unfold n slhdsa.ParallelKeygenHost.participants
    split
    · have := Nat.min_le_left (limit-1) out.pool.spawned
      omega
    · omega
  have capacity : jobs.length+n<Usize.max := by omega
  have cnt : n=fill.dispatch.workers+1 := fill.count
  have owns := cover.nodup_iff.mpr List.nodup_range
  have returned := fill.returned reads positive fits cover
  obtain ⟨threads,path,normal⟩ := returned.callbacks
  have model := normal_return jobs fill.run fill.instructions n owns capacity _ threads normal path
  have live : 0<n := by omega
  exact ⟨n,live,bound,terminal_of_callbacks jobs n live owns _ threads model normal⟩

/-- Evidence for a particular extracted callback and its physical result.
    The callback and table dimensions appear in the indices so a witness
    for a different worker cannot be substituted. -/
structure SourceReadback (cb : Worker N) (pool : slhdsa.ParallelKeygenHost.PoolOutcome)
    (limit xmss fors : Nat) (h : CachePoolHeap N) where
  jobs : TypedPlan N
  out : PhysicalReturn N
  fill : SourceFill jobs limit xmss fors out
  worker : fill.run []=cb
  samePool : out.pool=pool
  physical : out.readHeap xmss fors=h
  positive : 0<limit
  fits : jobs.length+limit<Usize.max
  cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))
  reads : ∀ last, (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned →
    (∀ u≥last, fill.trace u=fill.trace last) → Nonempty (fill.Reads last)

theorem SourceReadback.returned (raw : SourceReadback cb pool limit xmss fors h) :
    ParallelWorkerPool.Returned pool limit cb start h := by
  simpa only [raw.worker,raw.samePool,raw.physical] using
    raw.fill.returned raw.reads raw.positive raw.fits raw.cover

def SourceFill.Observed (execute : PhysicalExecute N) : Prop :=
  ∀ limit xmss fors jobs, 0<limit → jobs.length+limit<Usize.max →
    (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)) →
    execute limit xmss fors jobs ⦃ out => ∃ fill : SourceFill jobs limit xmss fors out,
      ∀ last, (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned →
        (∀ u≥last, fill.trace u=fill.trace last) → Nonempty (fill.Reads last) ⦄

def CacheRuntime.ofSourceFill (available : Usize) (execute : PhysicalExecute N) (observed : SourceFill.Observed execute) :
    CacheRuntime N where
  available := available
  sort := modeledWeightedSort
  sort_perm jobs := WP.spec_mono (modeled_weighted_sort_observed jobs) (fun _ ran => ran.perm)
  join limit xmss fors jobs := do
    let out ← execute limit xmss fors jobs
    let final := out.readHeap xmss fors
    ok ⟨jobs.length,final.counter,[],final.cells⟩
  joined limit xmss fors jobs positive fits cover := by
    apply WP.spec_bind (observed limit xmss fors jobs positive fits cover)
    rintro out ⟨fill,reads⟩
    exact (WP.spec_ok _).mpr (fill.joined reads positive fits cover)

end CacheopsRust.cache.parallelSign

namespace CacheopsRust.Public
open CacheopsRust.cache.parallelSign slhdsa slhdsa.cache.endtoend slhdsa.ShakeBatch
set_option linter.concreteInstances false

/-- The public randomized and deterministic entry points consume the
    byte-addressed return of the concrete setter histories. -/
theorem source_fill_signatures [Machine] (available : Usize) (execute : PhysicalExecute N)
    (observed : SourceFill.Observed execute) (simd : Bool) (width : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val+257))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    let rt := CacheRuntime.ofSourceFill available execute observed
    let P := familyParams p c.family
    (signParallelCached rt simd p c m ctx sk rnd ⦃ sig => sig.map (fun out => bytes out.val)=
      Spec.slhSign P (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val) ⦄) ∧
    (signParallelDeterministicCached rt simd p c m ctx sk ⦃ sig => sig.map (fun out => bytes out.val)=
      Spec.slhSign P (bytes m.val) (bytes ctx.val) (bytes sk.val) (Spec.block P (bytes sk.val) 2) ⦄) :=
  ⟨parallel_sign_cached _ simd width permutes p pn c m ctx sk rnd size room key valid,
    parallel_sign_deterministic_cached _ simd width permutes p pn c m ctx sk size room key valid⟩

end CacheopsRust.Public
