import Parallel.CacheAppleSignatureBuffer
import Parallel.CacheReadbackGeometry

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign.AppleAllocator
open CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill
open ParallelCached ParallelCached.Tickets slhdsa slhdsa.ParallelCachedRead

/-- The remaining distance is held explicitly by the 24- and 40-byte
    loops. The 32-byte loop holds the end pointer and compares it to the
    incremented cursor. Subtracting the cursor gives the same distance. -/
theorem end_pointer_step (stop current stride : BitVec 64) :
    stop-(current+stride)=(stop-current)-stride ∧
      (current+stride=stop ↔ (stop-current)-stride=0) := by
  rw [BitVec.sub_sub]
  refine ⟨rfl,fun h => by simp [h],fun h => ?_⟩
  have sum := BitVec.sub_add_cancel stop (current+stride)
  simpa [h] using sum

def walkRows (stride : BitVec 64) (read : BitVec 64 → Option Spec.Bytes) :
    Nat → BitVec 64 → BitVec 64 → Option (List Spec.Bytes)
  | 0,_,_ => none
  | fuel+1,current,left => do
    let row ← read current
    if left-stride=0 then some [row]
    else return row :: (← walkRows stride read fuel (current+stride) (left-stride))

theorem walkRows_complete (stride start count : Nat) (first : BitVec 64)
    (read : BitVec 64 → Option Spec.Bytes) (row : Nat → Spec.Bytes)
    (wide : 0<stride) (positive : 0<count) (fits : count*stride<2^64)
    (loads : ∀ i<count, read (first+BitVec.ofNat 64 (i*stride))=some (row (start+i))) :
    walkRows (BitVec.ofNat 64 stride) read count first (BitVec.ofNat 64 (count*stride)) =
      some ((List.range' start count).map row) := by
  induction count generalizing first start with
  | zero => omega
  | succ k ih =>
    have head := loads 0 (Nat.zero_lt_succ k)
    simp at head
    have restSize : BitVec.ofNat 64 ((k+1)*stride)-BitVec.ofNat 64 stride =
        BitVec.ofNat 64 (k*stride) := by rw [Nat.succ_mul,BitVec.ofNat_add,BitVec.add_sub_cancel]
    rw [walkRows,head]
    rw [restSize]
    change (if BitVec.ofNat 64 (k*stride)=0 then some [row start] else _) = _
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_mul] at fits
      have nonzero : BitVec.ofNat 64 ((k+1)*stride)≠0 := by
        intro eq
        have val := congrArg BitVec.toNat eq
        change ((k+1)*stride)%(2^64)=0 at val
        rw [Nat.mod_eq_of_lt (by omega)] at val
        exact (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ k) wide)) val
      have tail (i : Nat) (hi : i<k+1) :
          read ((first+BitVec.ofNat 64 stride)+BitVec.ofNat 64 (i*stride))=some (row ((start+1)+i)) := by
        have next := loads (i+1) (by omega)
        rw [Nat.succ_mul,BitVec.ofNat_add] at next
        simpa [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 stride),Nat.add_assoc,Nat.add_comm 1 i] using next
      rw [ite_eq_right nonzero,ih (start+1) (first+BitVec.ofNat 64 stride) (by omega) (by omega) tail]
      rfl

/-- Recover the byte-valued source ledger from the physical cells used at
    post-join readback and the checked per-ticket job implementation. -/
theorem execution_ledger {computed : Result (TypedPlan N)} (raw : Execution computed pool limit xmss fors)
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (want : Nat → Spec.Bytes)
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,want i)))
    (cover : plan.flatten.Perm (List.range (xmss+fors))) :
    Run plan.length (planWrites plan (fun _ => want)) plan.length []
      (fun i => (raw.heap.cells i).map (fun v => bytes v.val)) := by
  obtain ⟨len,owned,correct⟩ := checked_ledger raw.jobs plan want _ packed cover
  have unique := owned.nodup_iff.mpr List.nodup_range
  let record : Recorded computed pool limit xmss fors raw.heap := ⟨raw,rfl⟩
  obtain ⟨threads,ran,normal⟩ := (record.returned raw.queue steps room owned).callbacks
  have count := raw.exit.count
  rw [raw.samePool] at count
  have live : 0<ParallelKeygenHost.participants pool limit := by omega
  have model := normal_return raw.jobs run steps _ unique room raw.heap threads normal ran
  obtain ⟨reached,stopped⟩ := terminal_of_callbacks raw.jobs _ live unique _ _ model normal
  have joined := (maximal_join reached live unique stopped).2.2
  rw [len] at joined
  exact project_run _ _ correct joined

def nativeFors (out : PhysicalReturn N) (count : Nat) : Option (List Spec.Bytes) :=
  let a := out.fors
  let read := fun cursor : BitVec 64 =>
    if out.flag cursor.toNat=0 then
      some (bytes (out.payload (cursor-BitVec.ofNat 64 a.layout.flag+BitVec.ofNat 64 a.layout.payload).toNat).val)
    else none
  if count=0 then some [] else
    walkRows (BitVec.ofNat 64 a.stride) read count (BitVec.ofNat 64 (a.base+a.layout.flag))
      (BitVec.ofNat 64 (count*a.stride))

/-- The byte source selected by the positive FORS acquire. -/
def forsPayload (out : PhysicalReturn N) (row : Nat) : Spec.Bytes :=
  bytes (out.payload (out.fors.base+row*out.fors.stride+out.fors.layout.payload)).val

theorem physical_fors_row (out : PhysicalReturn N) (i : Nat) (inside : i<fors)
    (published : ((out.readHeap xmss fors).cells (xmss+i)).map (fun v => bytes v.val)=some value) :
    out.flag (out.fors.base+i*out.fors.stride+out.fors.layout.flag)=0 ∧ forsPayload out i=value := by
  have no : ¬ xmss+i<xmss := by omega
  have yes : xmss+i<xmss+fors := by omega
  simp [PhysicalReturn.readHeap,ofPublication,PhysicalReturn.flagAt,PhysicalReturn.cellBase,
    PhysicalReturn.layoutAt,PhysicalReturn.arrayAt,PhysicalReturn.payloadAt,ParallelOnceRead.getRef,no,yes] at published
  exact published

theorem captured_fors_walk (out : PhysicalReturn N)
    (r : CompiledReservation bits .fors ops out.fors count N.val) (run : AllocatorRun bits ops)
    (apple : bits=64) (nonemptyDigest : 0<N.val)
    (ready : ∀ i<count, out.flag (out.fors.base+i*out.fors.stride+out.fors.layout.flag)=0) :
    nativeFors out count=some ((List.range count).map (forsPayload out)) := by
  subst bits
  by_cases zero : count=0
  · simp [zero,nativeFors]
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨wide,limit,_⟩ := r.vector.positive pos
  have size := (Nat.le_div_iff_mul_le wide).mp limit
  have live := (run.grants _ (r.vector.live pos)).2.2.trans (Nat.min_le_left _ _)
  change out.fors.base+count*out.fors.stride≤2^64 at live
  have valid := (r.vector.vector run).valid
  unfold nativeFors
  rw [ite_eq_right zero,List.range_eq_range']
  apply walkRows_complete _ 0 _ _ _ _ wide pos (by omega)
  intro i hi
  have step := Nat.mul_le_mul_right out.fors.stride (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at step
  obtain ⟨width,_,flagFit,payloadFit,_,flagWidth,_⟩ := valid
  have addr (off : Nat) (h : off<out.fors.stride) :
      (BitVec.ofNat 64 (out.fors.base+i*out.fors.stride+off)).toNat=out.fors.base+i*out.fors.stride+off := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cursor : BitVec.ofNat 64 (out.fors.base+out.fors.layout.flag)+BitVec.ofNat 64 (i*out.fors.stride) =
      BitVec.ofNat 64 (out.fors.base+i*out.fors.stride)+BitVec.ofNat 64 out.fors.layout.flag := by
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.add_right_comm]
  simp only [cursor,BitVec.add_sub_cancel,Nat.zero_add]
  simp only [←BitVec.ofNat_add]
  rw [addr _ (by rcases flagWidth with h|h <;> omega),ready i hi,ite_eq_left rfl,addr _ (by omega)]
  rfl

/-- The physical rows, in the order traversed by the linked iterator,
    form exactly the FIPS FORS fragment for this returned execution. -/
theorem execution_fors_rows {computed : Result (TypedPlan N)} (p : Spec.Params) (md sk pk : Spec.Bytes)
    (a : Spec.Adrs) (tree leaf : Nat) (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i))) :
    (∀ i<p.k*(1+p.a), raw.out.flag (raw.out.fors.base+i*raw.out.fors.stride+raw.out.fors.layout.flag)=0) ∧
    (List.range (p.k*(1+p.a))).flatMap (forsPayload raw.out)=Spec.forsSign p md sk pk a := by
  have joined := execution_ledger raw run steps room plan _ packed cover
  have row (i : Nat) (hi : i<p.k*(1+p.a)) := physical_fors_row raw.out i hi
    (joined_value plan _ _ cover joined (activeLayers p hit*p.hp+i) (by omega))
  refine ⟨fun i hi => (row i hi).1,?_⟩
  rw [← fors_bytes,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [fors_length])
  intro i hi hj
  have bound : i<p.k*(1+p.a) := by simpa using hi
  simpa [desired,List.getElem?_eq_getElem hj] using (row i bound).2

/-- From the native row-cursor loop and the shared worker readback history
    to the FORS bytes in the output Vec, for either backend. -/
theorem execution_fors_output {computed : Result (TypedPlan N)} (p : Spec.Params) (md sk pk : Spec.Bytes)
    (a : Spec.Adrs) (tree leaf : Nat) (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val) :
    ∃ parts, nativeFors raw.out (p.k*(1+p.a))=some parts ∧ parts.flatten=Spec.forsSign p md sk pk a ∧
      ∀ {before after : SignatureBuffer} {prior : Spec.Bytes}, before.contains prior → Appends before parts after →
        after.contains (prior++Spec.forsSign p md sk pk a) := by
  obtain ⟨flags,flat⟩ := execution_fors_rows p md sk pk a tree leaf hit raw run steps room plan cover packed
  have path := captured_fors_walk _ raw.allocations.forsReservation raw.allocations.run apple width flags
  rw [List.flatMap_def] at flat
  exact ⟨_,path,flat,fun prior appended => flat ▸ appended.contents prior⟩

/-- Read back a signature whose first append takes the borrowed randomizer
    and whose next appends follow the checked FORS iterator. -/
theorem prefix_readback (parts : List Spec.Bytes) (forest : parts.flatten=fors)
    (steps : Appends first (randomizer :: parts ++ tail) last) (valid : first.valid)
    (empty : first.header.length=0) :
    last.readback=randomizer++fors++tail.flatten := by
  simpa [List.flatten_append,forest,List.append_assoc] using steps.readback valid empty

/-- A consumer loads the committed FORS suffix directly from the signature
    allocation, including after a reserve moves the randomizer. -/
theorem prefix_recovery_bytes (parts : List Spec.Bytes) (forest : parts.flatten=fors)
    (steps : Appends first (randomizer :: parts) last) (valid : first.valid)
    (empty : first.header.length=0) :
    last.header.length-randomizer.length=fors.length ∧
      ∀ (i : Nat) (hi : i<fors.length),
        last.memory ((BitVec.ofNat 64 last.header.pointer + BitVec.ofNat 64 randomizer.length +
          BitVec.ofNat 64 i).toNat)=fors[i] := by
  have stored := steps.from_empty valid empty
  simp only [List.flatten_cons,forest] at stored
  obtain ⟨⟨_,capacity,_,inside⟩,length,data⟩ := stored
  rw [List.length_append] at length
  refine ⟨by omega,?_⟩
  intro i hi
  have found := data (randomizer.length+i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at found
  have addr : last.header.pointer+(randomizer.length+i)<18446744073709551616 := by omega
  simpa [←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addr,Nat.add_assoc] using found

/-- The recovery slice of the returned FORS loop, at the physical address used by the caller. -/
theorem execution_fors_recovery {computed : Result (TypedPlan N)} (p : Spec.Params) (md sk pk : Spec.Bytes)
    (a : Spec.Adrs) (tree leaf : Nat) (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val) (randomizer : Spec.Bytes)
    (randomizerSize : randomizer.length=N.val) :
    ∃ parts, nativeFors raw.out (p.k*(1+p.a))=some parts ∧
      ∀ {first last}, Appends first (randomizer :: parts) last → first.valid → first.header.length=0 →
        let signature := Spec.forsSign p md sk pk a
        last.header.length-N.val=signature.length ∧ ∀ (i : Nat) (hi : i<signature.length),
          last.memory ((BitVec.ofNat 64 last.header.pointer + BitVec.ofNat 64 N.val +
            BitVec.ofNat 64 i).toNat)=signature[i] := by
  obtain ⟨parts,path,flat,_⟩ := execution_fors_output p md sk pk a tree leaf hit raw run steps room plan
    cover packed apple width
  exact ⟨parts,path,fun appended valid empty => randomizerSize ▸ prefix_recovery_bytes parts flat appended valid empty⟩

end CacheopsRust.cache.parallelSign.AppleAllocator
