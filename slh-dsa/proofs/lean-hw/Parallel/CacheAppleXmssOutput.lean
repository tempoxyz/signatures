import Parallel.CacheAppleForsOutput

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign.AppleAllocator
open CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill
open ParallelCached ParallelCached.Tickets slhdsa slhdsa.ParallelCachedRead

/-- One native authentication loop has a row index, a byte displacement
    and a remaining row count. Its back edge updates all three words. -/
def walkAuth (stride : BitVec 64) (read : BitVec 64 → BitVec 64 → Option Spec.Bytes) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (List Spec.Bytes)
  | 0,_,_,_ => none
  | fuel+1,index,offset,left => do
    let row ← read index offset
    if left-1=0 then some [row]
    else return row :: (← walkAuth stride read fuel (index+1) (offset+stride) (left-1))

theorem walkAuth_complete (stride start count : Nat) (read : BitVec 64 → BitVec 64 → Option Spec.Bytes)
    (row : Nat → Spec.Bytes) (positive : 0<count) (fits : count<2^64)
    (loads : ∀ (i : Nat), (start ≤ i) → (i < start + count) →
      read (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i*stride))=some (row i)) :
    walkAuth (BitVec.ofNat 64 stride) read count (BitVec.ofNat 64 start)
      (BitVec.ofNat 64 (start*stride)) (BitVec.ofNat 64 count) =
      some ((List.range' start count).map row) := by
  induction count generalizing start with
  | zero => omega
  | succ k ih =>
    have head := loads start (by omega) (by omega)
    have next : BitVec.ofNat 64 (k+1)-1=BitVec.ofNat 64 k := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..
    rw [walkAuth,head,next]
    change (if BitVec.ofNat 64 k=0 then some [row start] else _) = _
    cases k with
    | zero => simp
    | succ k =>
      have nz : BitVec.ofNat 64 (k+1)≠0 := by
        intro eq
        have val := congrArg BitVec.toNat eq
        change (k+1)% (2^64)=0 at val
        rw [Nat.mod_eq_of_lt (by omega)] at val
        omega
      have tail := ih (start+1) (by omega) (by omega) (fun i lo hi => loads i (by omega) (by omega))
      rw [Nat.succ_mul,BitVec.ofNat_add,BitVec.ofNat_add] at tail
      change walkAuth _ _ _ (BitVec.ofNat 64 start+1) _ _ = _ at tail
      rw [ite_eq_right nz,tail]
      rfl

def readXmss (out : PhysicalReturn N) (count : Nat) (index offset : BitVec 64) : Option Spec.Bytes :=
  let base := BitVec.ofNat 64 out.xmss.base+offset
  if index.toNat<count ∧ out.flag (base+BitVec.ofNat 64 out.xmss.layout.flag).toNat=0 then
    some (bytes (out.payload (base+BitVec.ofNat 64 out.xmss.layout.payload).toNat).val)
  else none

theorem physical_xmss_row (out : PhysicalReturn N) (i : Nat) (inside : i<count)
    (published : ((out.readHeap count fors).cells i).map (fun v => bytes v.val)=some value)
    (r : CompiledReservation 64 .xmss ops out.xmss count N.val) (run : AllocatorRun 64 ops)
    (nonemptyDigest : 0<N.val) :
    readXmss out count (BitVec.ofNat 64 i) (BitVec.ofNat 64 (i*out.xmss.stride))=some value := by
  have pos : 0<count := by omega
  obtain ⟨wide,limit,_⟩ := r.vector.positive pos
  have size := (Nat.le_div_iff_mul_le wide).mp limit
  have countFits := Nat.le_mul_of_pos_right count wide
  have live := (run.grants _ (r.vector.live pos)).2.2.trans (Nat.min_le_left _ _)
  change out.xmss.base+count*out.xmss.stride≤2^64 at live
  obtain ⟨width,_,flagFit,payloadFit,_,flagWidth,_⟩ := (r.vector.vector run).valid
  have step := Nat.mul_le_mul_right out.xmss.stride (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at step
  have addr (off : Nat) (h : off<out.xmss.stride) :
      (BitVec.ofNat 64 (out.xmss.base+i*out.xmss.stride+off)).toNat=out.xmss.base+i*out.xmss.stride+off := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp [PhysicalReturn.readHeap,ofPublication,PhysicalReturn.flagAt,PhysicalReturn.cellBase,
    PhysicalReturn.layoutAt,PhysicalReturn.arrayAt,PhysicalReturn.payloadAt,ParallelOnceRead.getRef,inside] at published
  unfold readXmss
  simp only [← BitVec.ofNat_add]
  rw [addr _ (by rcases flagWidth with h|h <;> omega),addr _ (by omega),published.1]
  have ix : (BitVec.ofNat 64 i).toNat=i := Nat.mod_eq_of_lt (by omega)
  simp [ix,inside,published.2]

/-- Run the counted loop from the first physical slot in an active layer. -/
def nativeAuth (out : PhysicalReturn N) (active hp layer : Nat) :=
  walkAuth (BitVec.ofNat 64 out.xmss.stride) (readXmss out (active*hp)) hp
    (BitVec.ofNat 64 (layer*hp)) (BitVec.ofNat 64 ((layer*hp)*out.xmss.stride)) (BitVec.ofNat 64 hp)

/-- For an active layer, the WOTS fragment followed by the native
    authentication rows appends exactly Algorithm 10's XMSS signature. -/
theorem execution_xmss_layer {computed : Result (TypedPlan N)} (p : Spec.Params) (md sk pk : Spec.Bytes)
    (a : Spec.Adrs) (tree leaf : Nat) (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val) (valid : p.Valid)
    (layer : Nat) (active : layer<activeLayers p hit) (message : Spec.Bytes) :
    let pos := ParallelSigning.loc p.hp tree leaf layer
    let adrs := slhdsa.cache.endtoend.layerAdrs layer pos.1
    let wots := Spec.wotsSign p message sk pk {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := pos.2}
    ∃ rows, nativeAuth raw.out (activeLayers p hit) p.hp layer=some rows ∧
      ∀ {first last prior}, first.contains prior → Appends first (wots :: rows) last →
        last.contains (prior++Spec.xmssSign p message sk pos.2 pk adrs) := by
  intro pos adrs wots
  let value := xmssValue p sk pk tree leaf
  have joined := execution_ledger raw run steps room plan _ packed cover
  have res : CompiledReservation 64 .xmss raw.allocations.ops raw.out.xmss (activeLayers p hit*p.hp) N.val :=
    apple ▸ raw.allocations.xmssReservation
  have alloc : AllocatorRun 64 raw.allocations.ops := apple ▸ raw.allocations.run
  have lastRow := Nat.mul_le_mul_right p.hp (Nat.succ_le_of_lt active)
  rw [Nat.succ_mul] at lastRow
  have walk : nativeAuth raw.out (activeLayers p hit) p.hp layer =
      some ((List.range' (layer*p.hp) p.hp).map value) := by
    apply walkAuth_complete _ _ _ _ _ valid.hp_pos (by have := valid.hp_le; omega)
    intro i lo hi
    have inside : i<activeLayers p hit*p.hp := by omega
    have cell := joined_value plan _ _ cover joined i (by omega)
    apply physical_xmss_row (fors := p.k*(1+p.a)) raw.out i inside _ res alloc width
    simpa [desired,inside,value,Execution.heap] using cell
  refine ⟨_,walk,?_⟩
  intro first last prior stored appended
  have bytes := appended.contents stored
  rw [List.flatten_cons,List.range'_eq_map_range,List.map_map] at bytes
  have nodes : ((List.range p.hp).map (value ∘ (layer*p.hp+·))).flatten =
      (List.range p.hp).flatMap (fun h => Spec.xmssNode p sk ((pos.2/2^h) ^^^ 1) h pk adrs) := by
    rw [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro h inside
    exact loc_auth p valid sk pk tree leaf layer h (List.mem_range.mp inside)
  rwa [nodes] at bytes

end CacheopsRust.cache.parallelSign.AppleAllocator
