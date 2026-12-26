import Parallel.CachePoolJoin

open Aeneas Aeneas.Std Result

namespace CacheopsRust.cache.parallelSign
open slhdsa.ParallelKeygenHost (PoolOutcome)

/-- One of the two cell arrays allocated by the cached signer. -/
structure CellArray where
  base : Nat
  stride : Nat
  layout : ParallelOnceRead.Layout

def CellArray.Valid (array : CellArray) (count bytes : Nat) : Prop :=
  array.layout.bytes = bytes ∧ array.layout.separate ∧
    array.layout.flag + array.layout.flagBytes ≤ array.stride ∧
    array.layout.payload + array.layout.bytes ≤ array.stride ∧
    array.base + count*array.stride ≤ Usize.max+1 ∧
    (array.layout.flagBytes = 4 ∨ array.layout.flagBytes = 8) ∧
    (array.base+array.layout.flag) % array.layout.flagBytes = 0 ∧
    array.stride % array.layout.flagBytes = 0

private theorem row_end (array : CellArray) {i j : Nat} (before : i < j) :
    array.base+i*array.stride+array.stride ≤ array.base+j*array.stride := by
  have h := Nat.mul_le_mul_right array.stride (Nat.succ_le_of_lt before)
  simpa only [Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_left h array.base

theorem CellArray.Valid.row_ranges {array : CellArray} (valid : array.Valid count bytes)
    (inside : i < count) :
    let base := array.base+i*array.stride
    base+array.layout.flag+array.layout.flagBytes ≤ base+array.stride ∧
    base+array.layout.payload+bytes ≤ base+array.stride ∧
    base+array.stride ≤ Usize.max+1 ∧
    (base+array.layout.flag) % array.layout.flagBytes = 0 := by
  obtain ⟨size,_,flag,payload,bound,_,first,step⟩ := valid
  simp only
  refine ⟨by omega,by omega,(row_end array inside).trans bound,?_⟩
  rw [Nat.add_right_comm array.base, Nat.add_mod,first,Nat.mul_mod,step,Nat.mul_zero]
  simp

/-- Two views of the same return. The joined callback heap is the model
witness. The runtime reads its result from the two allocated arrays and
their observed acquire flags and payloads at absolute addresses. -/
structure PhysicalReturn (N : Usize) where
  pool : PoolOutcome
  joined : CachePoolHeap N
  counter : Nat
  xmss : CellArray
  fors : CellArray
  flag : Nat → Nat
  payload : Nat → Array U8 N

def PhysicalReturn.arrayAt (out : PhysicalReturn N) (xmssCount slot : Nat) : CellArray :=
  if slot < xmssCount then out.xmss else out.fors

def PhysicalReturn.cellBase (out : PhysicalReturn N) (xmssCount slot : Nat) : Nat :=
  let array := out.arrayAt xmssCount slot
  array.base + (if slot < xmssCount then slot else slot-xmssCount)*array.stride

def PhysicalReturn.layoutAt (out : PhysicalReturn N) (xmssCount slot : Nat) : ParallelOnceRead.Layout :=
  (out.arrayAt xmssCount slot).layout

def PhysicalReturn.flagAt (out : PhysicalReturn N) (xmssCount slot offset : Nat) : Nat :=
  out.flag (out.cellBase xmssCount slot + offset)

def PhysicalReturn.payloadAt (out : PhysicalReturn N) (xmssCount slot offset : Nat) : Array U8 N :=
  out.payload (out.cellBase xmssCount slot + offset)

/-- The signer consumes the physical readback, with FORS rows immediately
following the XMSS rows in the flattened worker numbering. -/
def PhysicalReturn.readHeap (out : PhysicalReturn N) (xmss fors : Nat) : CachePoolHeap N :=
  let row := fun isFors i => if isFors then xmss+i else i
  CachePoolHeap.ofPublication out.counter xmss fors (fun b i => out.layoutAt xmss (row b i))
    (fun b i => out.flagAt xmss (row b i)) (fun b i => out.payloadAt xmss (row b i))

/-- The observation belongs to the returned dispatch. Both arrays stay
live and disjoint through readback. The witness binds the physical writes
to the same returned callback history used for the ticket proof. -/
structure ArrayGeometry (xmssCount forsCount : Nat)
    (out : PhysicalReturn N) : Prop where
  xmssValid : out.xmss.Valid xmssCount N.val
  forsValid : out.fors.Valid forsCount N.val
  arraysDisjoint : xmssCount = 0 ∨ forsCount = 0 ∨
    out.xmss.base + xmssCount*out.xmss.stride ≤ out.fors.base ∨
    out.fors.base + forsCount*out.fors.stride ≤ out.xmss.base

structure PhysicalObservation (jobs : TypedPlan N) (limit xmssCount forsCount : Nat)
    (out : PhysicalReturn N) : Prop extends ArrayGeometry xmssCount forsCount out where
  counter : out.counter = out.joined.counter
  writes : ∃ history : CachePoolHeap.ReturnedPublications jobs out.pool limit out.joined,
    Nonempty (CachePoolHeap.PostJoin.Observation history.dispatch out.joined.cells
      (out.layoutAt xmssCount) (out.flagAt xmssCount) (out.payloadAt xmssCount) history.wrote)

/-- Distinct flattened slots identify disjoint records of the two arrays. -/
theorem ArrayGeometry.cells_disjoint (obs : ArrayGeometry xmss fors out)
    {i j : Nat} (ordered : i < j) (inside : j < xmss+fors) :
    out.cellBase xmss i + (out.arrayAt xmss i).stride ≤ out.cellBase xmss j ∨
    out.cellBase xmss j + (out.arrayAt xmss j).stride ≤ out.cellBase xmss i := by
  by_cases ix : i < xmss
  · by_cases jx : j < xmss
    · left
      simpa [PhysicalReturn.cellBase,PhysicalReturn.arrayAt,ix,jx] using row_end out.xmss ordered
    · have jf : j-xmss < fors := by omega
      simp only [PhysicalReturn.cellBase,PhysicalReturn.arrayAt,ix,jx,if_true,if_false]
      rcases obs.arraysDisjoint with empty | empty | before | before
      · omega
      · omega
      · left
        exact (row_end out.xmss ix).trans (before.trans (Nat.le_add_right _ _))
      · right
        exact (row_end out.fors jf).trans (before.trans (Nat.le_add_right _ _))
  · have jx : ¬j < xmss := by omega
    left
    simpa [PhysicalReturn.cellBase,PhysicalReturn.arrayAt,ix,jx] using
      row_end out.fors (i := i-xmss) (j := j-xmss) (by omega)

theorem PhysicalObservation.cells_disjoint (obs : PhysicalObservation jobs limit xmss fors out)
    {i j : Nat} (ordered : i < j) (inside : j < xmss+fors) :
    out.cellBase xmss i + (out.arrayAt xmss i).stride ≤ out.cellBase xmss j ∨
    out.cellBase xmss j + (out.arrayAt xmss j).stride ≤ out.cellBase xmss i :=
  obs.toArrayGeometry.cells_disjoint ordered inside

def PhysicalReturn.payloadByte (out : PhysicalReturn N) (xmss i k : Nat) : Nat :=
  out.cellBase xmss i + (out.layoutAt xmss i).payload + k

theorem ArrayGeometry.payload_inside {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out)
    (byte : k<N.val) :
    out.cellBase xmss i ≤ out.payloadByte xmss i k ∧
      out.payloadByte xmss i k < out.cellBase xmss i + (out.arrayAt xmss i).stride := by
  unfold PhysicalReturn.payloadByte PhysicalReturn.layoutAt
  have bounded : (out.arrayAt xmss i).layout.payload+N.val ≤ (out.arrayAt xmss i).stride := by
    unfold PhysicalReturn.arrayAt
    split
    · have valid := g.xmssValid
      obtain ⟨size,_,_,bound,_⟩ := valid
      omega
    · have valid := g.forsValid
      obtain ⟨size,_,_,bound,_⟩ := valid
      omega
  omega

theorem ArrayGeometry.payloadByte_injective {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out)
    (hi : i<xmss+fors) (hj : j<xmss+fors) (hk : k<N.val) (hl : l<N.val)
    (same : out.payloadByte xmss i k=out.payloadByte xmss j l) : i=j ∧ k=l := by
  have a := g.payload_inside (i:=i) hk
  have b := g.payload_inside (i:=j) hl
  have slot : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · rcases g.cells_disjoint h hj with bound|bound <;> omega
    · exact h
    · rcases g.cells_disjoint h hi with bound|bound <;> omega
  subst j
  exact ⟨rfl,by simpa [PhysicalReturn.payloadByte] using same⟩

theorem PhysicalObservation.readHeap_eq
    (obs : PhysicalObservation jobs limit xmss fors out)
    (positive : 0 < limit) (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    out.readHeap xmss fors = out.joined := by
  obtain ⟨history,⟨reads⟩⟩ := obs.writes
  unfold PhysicalReturn.readHeap
  rw [obs.counter]
  exact CachePoolHeap.returned_publication jobs out.pool limit xmss fors positive cover
    out.joined history _ _ _ reads

abbrev PhysicalExecute (N : Usize) :=
  Nat → Nat → Nat → TypedPlan N → Result (PhysicalReturn N)

def PhysicalExecute.Observed (execute : PhysicalExecute N) : Prop :=
  ∀ limit xmss fors jobs, 0 < limit → jobs.length+limit < Usize.max →
    (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)) →
    execute limit xmss fors jobs ⦃ out => PhysicalObservation jobs limit xmss fors out ⦄

/-- A physical execution adapter for both cached signing families. The
field fed to the FORS and hypertree consumers is constructed from the
actual flag and payload observations. -/
def CacheRuntime.ofPhysicalObserved {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J)))
    (sorted : ObservedSort sort) (execute : PhysicalExecute N)
    (observed : execute.Observed) : CacheRuntime N where
  available := available
  sort := sort
  sort_perm jobs := WP.spec_mono (sorted jobs) (fun _ ran => ran.perm)
  join limit xmss fors jobs := do
    let out ← execute limit xmss fors jobs
    let physical := out.readHeap xmss fors
    ok ⟨jobs.length,physical.counter,[],physical.cells⟩
  joined limit xmss fors jobs positive capacity cover := by
    apply WP.spec_bind (observed limit xmss fors jobs positive capacity cover)
    intro out obs
    obtain ⟨history,_⟩ := obs.writes
    rw [obs.readHeap_eq positive cover]
    exact (WP.spec_ok _).mpr (CachePoolHeap.returned_join jobs out.pool limit positive
      (cover.nodup_iff.mpr List.nodup_range) out.joined history.returned)

end CacheopsRust.cache.parallelSign
