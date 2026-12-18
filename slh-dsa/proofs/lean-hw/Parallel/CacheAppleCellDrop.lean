import Parallel.CacheAppleAllocator
import Parallel.CacheCopyBytes

namespace CacheopsRust.cache.parallelSign.AppleAllocator

/-- Entry, back edge and fallthrough of the linked cell destructor. The
    cursor points one stride beyond the current flag. The counter starts
    at 1-length and the back edge tests its increment against 1. -/
structure DropState where
  cursor : BitVec 64
  counter : BitVec 64
  deriving DecidableEq

def DropState.advance (s : DropState) (stride : BitVec 64) : DropState :=
  ⟨s.cursor+stride,s.counter+1⟩

def dropCells (stride : BitVec 64) (flag : BitVec 64 → BitVec 64) :
    Nat → DropState → Option DropState
  | 0,_ => none
  | fuel+1,s =>
    let value := flag (s.cursor-stride)
    if value=0 ∨ value=2 ∨ value=3 then
      let next := s.advance stride
      if next.counter=1 then some next else dropCells stride flag fuel next
    else none

/-- All accesses in the byte-checked loop can be composed for arbitrary
    representable positive counts, even when the machine counter wraps. -/
theorem dropCells_complete (flag : BitVec 64 → BitVec 64) (stride first : BitVec 64)
    (count : Nat) (positive : 0<count) (fits : count<2^64)
    (valid : ∀ i<count, let v := flag (first+BitVec.ofNat 64 i*stride)
      v=0 ∨ v=2 ∨ v=3) :
    dropCells stride flag count ⟨first+stride,1-BitVec.ofNat 64 count⟩ =
      some ⟨first+BitVec.ofNat 64 count*stride+stride,1⟩ := by
  induction count generalizing first with
  | zero => contradiction
  | succ n ih =>
    have head := valid 0 (Nat.zero_lt_succ n)
    have accepted : flag first=0 ∨ flag first=2 ∨ flag first=3 := by simpa using head
    rw [dropCells]
    simp only [BitVec.add_sub_cancel,accepted,ite_true,DropState.advance]
    have next : 1-BitVec.ofNat 64 (n+1)+1=1-BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]; bv_decide
    simp only [next]
    cases n with
    | zero => simp
    | succ k =>
      have kn : k+1<2^64 := by omega
      have nz : BitVec.ofNat 64 (k+1)≠0 := by
        intro zero
        have val := congrArg BitVec.toNat zero
        change (k+1)%(2^64)=0 at val
        rw [Nat.mod_eq_of_lt kn] at val
        omega
      have more : (1:BitVec 64)-BitVec.ofNat 64 (k+1)≠1 := by
        intro eq
        apply nz
        have h := congrArg (fun x : BitVec 64 => 1-x) eq
        simpa using h
      simp only [ite_eq_right (fun h => (more h).elim)]
      have rest : ∀ i<k+1, let v := flag (first+stride+BitVec.ofNat 64 i*stride)
          v=0 ∨ v=2 ∨ v=3 := by
        intro i hi
        have eq : first+stride+BitVec.ofNat 64 i*stride = first+BitVec.ofNat 64 (i+1)*stride := by
          rw [BitVec.ofNat_add,BitVec.add_mul]; simp; abel
        rw [eq]
        exact valid _ (by omega)
      rw [ih (first+stride) (by omega) kn rest]
      simp only [BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul]
      congr 2
      abel

/-- The destructor's machine-word address agrees with the full physical
    address of every flag in the captured allocator generation. -/
theorem granted_drop (r : CompiledReservation 64 site ops array count bytes)
    (allocated : AllocatorRun 64 ops) (positive : 0<count) (physical : Nat → Nat)
    (complete : ∀ i<count, physical (array.base+i*array.stride+array.layout.flag)=0) :
    let stride := BitVec.ofNat 64 array.stride
    let first := BitVec.ofNat 64 (array.base+array.layout.flag)
    dropCells stride (fun addr => BitVec.ofNat 64 (physical addr.toNat)) count
      ⟨first+stride,1-BitVec.ofNat 64 count⟩ =
      some ⟨first+BitVec.ofNat 64 count*stride+stride,1⟩ := by
  have live := allocated.grants _ (r.vector.live positive)
  have bound : array.base+count*array.stride≤2^64 := live.2.2.trans (Nat.min_le_left _ _)
  obtain ⟨stridePos,limit,_⟩ := r.vector.positive positive
  have countFit := (Nat.le_div_iff_mul_le stridePos).mp limit
  have atLeast := Nat.mul_le_mul_left count stridePos
  simp only [Nat.mul_one] at atLeast
  apply dropCells_complete _ _ _ count positive (by omega)
  intro i inside
  left
  have layout := of_decide_eq_true r.abi
  obtain ⟨_,_,slotSize,_,width,_⟩ := layout
  have order := Nat.mul_le_mul_right array.stride (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at order
  have within : array.base+array.layout.flag+i*array.stride<2^64 := by rcases width with h|h <;> omega
  have addr : (BitVec.ofNat 64 (array.base+array.layout.flag) +
      BitVec.ofNat 64 i * BitVec.ofNat 64 array.stride).toNat=array.base+i*array.stride+array.layout.flag := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
    omega
  simp only [addr,complete i inside]
  rfl

/-- Normal completion of an empty or nonempty cell-vector destructor,
    up to its capacity check and release of the saved allocation. -/
def finishes (array : CellArray) (count : Nat) (physical : Nat → Nat) :=
  count=0 ∨
    let stride := BitVec.ofNat 64 array.stride
    let first := BitVec.ofNat 64 (array.base+array.layout.flag)
    dropCells stride (fun addr => BitVec.ofNat 64 (physical addr.toNat)) count
      ⟨first+stride,1-BitVec.ofNat 64 count⟩ =
        some ⟨first+BitVec.ofNat 64 count*stride+stride,1⟩

theorem captured_drops {out : PhysicalReturn N} (arrays : CapturedReservations xmss fors out)
    (bits : arrays.bits=64) (physical : Nat → Nat)
    (complete : ∀ i<xmss+fors, physical (out.flagAddress xmss i)=0) :
    finishes out.fors fors physical ∧ finishes out.xmss xmss physical := by
  cases arrays with
  | mk width _ ops allocated x f =>
    change width=64 at bits
    subst width
    constructor
    · by_cases empty : fors=0
      · exact .inl empty
      apply Or.inr
      apply granted_drop f allocated (Nat.pos_of_ne_zero empty)
      intro i hi
      simpa [PhysicalReturn.flagAddress,PhysicalReturn.cellBase,PhysicalReturn.layoutAt,PhysicalReturn.arrayAt]
        using complete (xmss+i) (by omega)
    · by_cases empty : xmss=0
      · exact .inl empty
      apply Or.inr
      apply granted_drop x allocated (Nat.pos_of_ne_zero empty)
      intro i hi
      simpa [PhysicalReturn.flagAddress,PhysicalReturn.cellBase,PhysicalReturn.layoutAt,PhysicalReturn.arrayAt,hi]
        using complete i (by omega)

open Aeneas Aeneas.Std CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill

/-- Later loads use the same modification events as signature readback.
    A native ordinary load and the earlier flag acquire may select distinct
    reads-from sources. Each cleanup load follows the caller's flag read. -/
structure CleanupLoads {out : PhysicalReturn N}
    (m : MemoryReadback jobs out xmss fors dispatch co trace admitted last initialBytes image)
    (physical : Nat → Nat) where
  load : ∀ i (_ : i < xmss+fors), ParallelCached.RC11.Read m.model.candidate (m.location (out.flagAddress xmss i))
  time : Nat → Nat
  issued : ∀ i (hi : i < xmss+fors), m.flagTime i≤time i ∧ (load i hi).source≤time i
  order : ∀ i (hi : i < xmss+fors), m.model.po (m.flag i hi).event (load i hi).event
  value : ∀ i (hi : i < xmss+fors), let addr := out.flagAddress xmss i
    match sourceTick (load i hi).source with
    | none => physical addr=3
    | some t => FlagStore out xmss fors trace t addr (physical addr)
  access : ∀ i (hi : i < xmss+fors), ∀ t<last, let loc := m.location (out.flagAddress xmss i)
    FlagStore out xmss fors trace t (out.flagAddress xmss i) 0 →
      m.visibility.access (loc.event (t+1)) (load i hi).event

private theorem after_later {m : ParallelCached.RC11.Candidate E} (g : ParallelCached.RC11.Guard m n)
    (trans : ∀ {a b c}, m.sb a b → m.sb b c → m.sb a c)
    (before : g.afterReturn caller a) (later : m.sb a b) : g.afterReturn caller b := by
  refine ⟨trans before.1 later,?_⟩
  cases g with
  | direct => trivial
  | joined => exact trans before.2 later

def CleanupLoads.flags {m : MemoryReadback jobs out xmss fors dispatch co trace admitted last initialBytes image}
    (c : CleanupLoads m physical) :
    AcquireFlags jobs {out with flag:=physical} xmss fors dispatch trace admitted last := by
  let updated : MemoryReadback jobs {out with flag:=physical} xmss fors dispatch co trace admitted last initialBytes image :=
    {m with
      flag := c.load
      flagTime := c.time
      flagIssued := fun i hi => ⟨(m.flagIssued i hi).1.trans (c.issued i hi).1,(c.issued i hi).2⟩
      flagValue := c.value
      flagOrder := fun i hi => after_later _ m.programOrder (m.flagOrder i hi) (c.order i hi)
      flagEvents := fun i hi t ht store => ⟨(m.flagEvents i hi t ht store).1,c.access i hi t ht store,
        (m.flagEvents i hi t ht store).2.2⟩}
  exact updated.flags

/-- Each later destructor load gets its own source and issue time. Coverage
    and the actual returning worker history force every such flag to zero. -/
theorem execution_drops {computed : Result (TypedPlan N)} (raw : Execution computed pool limit xmss fors)
    (bits : raw.allocations.bits=64) (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (capacity : raw.jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (cover : (raw.jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (physical : Nat → Nat)
    (reads : CleanupLoads raw.memory physical) :
    finishes raw.out.fors fors physical ∧ finishes raw.out.xmss xmss physical := by
  apply captured_drops raw.allocations bits
  intro i hi
  let moves := raw.program.bytes.machine
  have count := raw.exit.count
  rw [raw.samePool] at count
  rw [count] at capacity
  have done := raw.exit.retired moves raw.starts raw.coherent
  let fill := moves.sourceFill run steps raw.allocations.geometry raw.dispatch raw.coherent raw.exit.count
    raw.trace raw.admitted raw.starts raw.last done
  have stopped : (fill.trace raw.last).frames=List.replicate (raw.dispatch.workers+1) .returned := by
    change (raw.trace raw.last).frames.map _ = _
    simp [done,Local.view]
  obtain ⟨v,published⟩ := (fill.terminal_slots_iff raw.last stopped capacity cover i).mpr hi
  have initial : (fill.trace 0).erase=FillState.initial (raw.dispatch.workers+1) := by rw [fill.starts]; rfl
  have geom := raw.allocations.geometry
  obtain ⟨_,_,_,_,_,_,zero⟩ := reads.flags.writer fill.moves.erase
    ⟨geom.xmssValid,geom.forsValid,geom.arraysDisjoint⟩ initial raw.coherent hi published
  exact zero

end CacheopsRust.cache.parallelSign.AppleAllocator
