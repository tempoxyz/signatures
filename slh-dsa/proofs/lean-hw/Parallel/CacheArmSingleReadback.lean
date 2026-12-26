import Parallel.CacheArmSingleHelper
import Parallel.CacheArmSampleTrace

namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill

open Aeneas Aeneas.Std ParallelCached ParallelCached.ArmCoherence ParallelCached.ArmReadback
open ParallelCached.ArmWorkerPath ParallelPool.Borrow ParallelPool.Lease

/-- Register the exact location and the retiring thread of a published store.
    This is required only for stores to the returned cell arrays. -/
private abbrev publicationStore {E : Type} {model : RC11.Events E} (p : Projection model)
    (loc : RC11.Location model.candidate) (stamp : Nat) (caller retire : E) :=
  loc.modified stamp ∧ p.write (loc.event stamp) ∧ p.mem (loc.event stamp) ∧
    (model.po (loc.event stamp) caller ∨ model.po (loc.event stamp) retire)

/-- Attach the actual single-helper join to the physical reads used by
    MachineFill.Execution. The same events model supplies all store, load
    and counter observations. The resulting record retains the given
    reads-from choices, returned values, and allocation addresses. -/
noncomputable def Execution.singleHelper {N : Usize} {out : PhysicalReturn N} {xmss fors : Nat}
    {jobs : TypedPlan N} {admitted : Nat → Nat → Prop} {trace : Nat → State N} {initialBytes : Nat → Option U8}
    {log : Nat → Issued N}
    (issued : Issued.Classified log jobs out xmss fors trace admitted) (allocations : CapturedReservations xmss fors out)
    (records : (k : Nat) → Worker.DispatchRecord k) (j : Nat) (co : Coherent (fun k => (records k).epoch))
    (guard : ReturnLog records j (fun t => (trace t).frames) .returned)
    {computed : Result (TypedPlan N)} (queue : computed = .ok jobs) {limit : Nat}
    (acquired : out.pool.claimed = true) (helpers : (records j).workers = min (limit-1) out.pool.spawned)
    (object : Nat → Object) (cell : CellLog (fun k => (records k).epoch))
    (starts : trace 0 = initial 2)
    {E A : Type} (g : ArmCoherence.Execution E A) (obs : SampleTrace out xmss fors (records j).time g)
    (facts : Issued.CellEvents obs.samples issued initialBytes) (p : Projection obs.model) {a : A} {n count : Nat}
    (ns : Numbering g a n) (s : EpochSlices n count) {e : Fin count}
    (value : E → BitVec 64) (c : ClosedGuard g ns s p.toEvents value e)
    (joined : JoinedSlice s e c.src) (legal : ArmCoherence.Legal g) (normal : value (ns.event g c.src) = 0)
    (aligned : ∀ i, s.origin e i = e) (one : s.workers e = 1)
    (size : (records j).workers = s.workers e)
    (active : ∀ i, g.lse (ns.event g (s.updateIndex e i)))
    (effect : ∀ i, let w := ns.event g (s.updateIndex e i); let old := value (g.source (g.half w))
      value w = if s.flag e i then old ||| 1 else old + -(2 : BitVec 64))
    (readHalf : ∀ i, obs.model.read (g.half (ns.event g (s.updateIndex e i))))
    (pairs : ∀ i, let w := ns.event g (s.updateIndex e i); obs.model.candidate.rmw (g.half w) w)
    (dec : ∀ i, s.flag e i = false → let w := ns.event g (s.updateIndex e i)
      p.mem w ∧ p.release w ∧ obs.model.candidate.atomicWrite w ∧ obs.model.candidate.release w ∧
        p.thread w ≠ p.thread c.join)
    (acq : obs.model.candidate.acquireRead c.join)
    (guardReturn : obs.model.po c.join obs.callerReturn)
    (flags : ∀ i (hi : i < xmss+fors), obs.model.po obs.callerReturn (obs.flag ⟨i,hi⟩))
    (bytes : ∀ i (hi : i < xmss+fors), ∀ k, obs.model.po obs.callerReturn (obs.byte ⟨i,hi⟩ k))
    (flagStore : ∀ i < xmss+fors, ∀ t < (records j).time, let addr := out.flagAddress xmss i
      ∀ actor v, log t = .machine actor → (trace t).cells i = .written actor v →
        (trace (t+1)).cells i = .complete actor v →
        publicationStore p (obs.location addr) (t+1) obs.callerReturn (ns.event g c.src))
    (byteStore : ∀ i < xmss+fors, ∀ k : Fin N.val, ∀ t < (records j).time, let addr := out.payloadByte xmss i k.val
      ∀ a site word v off len, log t = .store a i site word v →
        (issued.text site.1).bind (fun op => ParallelCached.CopyProgram.armStoreRow op site.2) = some (off,len) → off ≤ k.val → k.val < off+len →
        publicationStore p (obs.location addr) (t+1) obs.callerReturn (ns.event g c.src))
    (loadFlag : ∀ i (hi : i < xmss+fors), let r := (obs.flag ⟨i,hi⟩)
      p.read r ∧ p.mem r ∧ ∀ t, (obs.location (out.flagAddress xmss i)).modified t →
        p.sameLoc ((obs.location (out.flagAddress xmss i)).event t) r)
    (loadByte : ∀ i (hi : i < xmss+fors), ∀ k, let r := (obs.byte ⟨i,hi⟩ k)
      p.read r ∧ p.mem r ∧ ∀ t, (obs.location (out.payloadByte xmss i k.val)).modified t →
        p.sameLoc ((obs.location (out.payloadByte xmss i k.val)).event t) r)
    : Execution computed out.pool limit xmss fors := by
  have workers : (records j).workers = 1 := size.trans one
  let dispatch := PostJoin.Dispatch.claimed (fun k => (records k).epoch) j
  refine { jobs := jobs, queue := queue, out := out, samePool := rfl, allocations := allocations,
           dispatch := dispatch, coherent := co, trace := trace, admitted := admitted,
           image := Issued.image log out xmss issued.code, program := issued.program,
           starts := ?_, last := (records j).time, initialBytes := initialBytes,
           exit := .claimed records j acquired (by omega) helpers object cell guard, memory := ?_ }
  · change trace 0 = initial ((records j).workers+1)
    simpa [workers] using starts
  let geometry := allocations.geometry
  have joinedMemory :=
    joined.epoch_memory g ns s p value c legal normal aligned one (fun k => (records k).epoch) j co size ((records j).success guard.exit guard.notUnwinding).zero active effect (fun i => ⟨readHalf i,rfl⟩) pairs dec acq
  let epoch := joinedMemory.choose
  obtain ⟨binding,before,after⟩ := joinedMemory.choose_spec
  let visibility := Visibility.arm p binding
  refine { toPhysicalReads := obs.samples.physical issued.program geometry (facts.captured geometry).sampleValues, epoch := epoch, visibility := visibility,
            flagOrder := ?_, byteOrder := ?_, flagEvents := ?_, byteEvents := ?_ }
  · intro i hi
    exact (after _ _).mpr ⟨flags i hi,obs.poTrans guardReturn (flags i hi)⟩
  · intro i hi k
    exact (after _ _).mpr ⟨bytes i hi k,obs.poTrans guardReturn (bytes i hi k)⟩
  · intro i hi t ht location store
    obtain ⟨actor,v,ev,old,new⟩ := issued.release_of_flag geometry hi store
    obtain ⟨modified,w,wm,ord⟩ := flagStore i hi t ht actor v ev old new
    obtain ⟨r,rm,loc⟩ := loadFlag i hi
    exact ⟨modified,⟨w,wm,r,rm,loc _ modified⟩,(before _ _).mpr ord⟩
  · intro i hi k t ht addr empty filled
    obtain ⟨a,site,word,v,off,len,ev,range,lo,bound⟩ :=
      issued.issued_store k (issued.program.new_store geometry hi k empty filled)
    obtain ⟨modified,w,wm,ord⟩ := byteStore i hi k t ht a site word v off len ev (by simpa [issued.fetch_store ev] using range) lo bound
    obtain ⟨r,rm,loc⟩ := loadByte i hi k
    exact ⟨modified,⟨w,wm,r,rm,loc _ modified⟩,(before _ _).mpr ord⟩

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
