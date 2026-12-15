import Parallel.CacheOwnedRuntime

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign
open CachePoolHeap CachePoolHeap.Replay

/-- One byte of one executed payload copy. Absolute address matching
    happens at the physical read, independently of the slot being read. -/
structure ByteStore (N : Usize) where
  tick : Nat
  actor : Nat
  slot : Nat
  byte : Fin N.val
  value : Array U8 N

def ByteStore.OccurredOn (s : ByteStore N) (jobs : TypedPlan N) (trace : Nat → OwnedState N)
    (admitted : Nat → Nat → Prop) (slots last : Nat) : Prop :=
  s.tick<last ∧ s.slot<slots ∧ sourceOperation jobs trace admitted s.slot s.tick s.actor .write s.value

def ByteStore.Occurred {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N} (s : ByteStore N)
    (fill : SourceFill jobs limit xmss fors out) (last : Nat) : Prop :=
  s.OccurredOn jobs fill.trace fill.admitted (xmss+fors) last

/-- A normal ordinary read can take an initial byte only in the absence
    of a prior happens-before store. A copied byte has a concrete address,
    write event, and value. No uniqueness of a source is required. -/
inductive VisibleByte (occurred ordered : ByteStore N → Prop) (address : ByteStore N → Nat)
    (atAddress : Nat) (result : Option U8) : Prop where
  | initial (unwritten : ∀ s, occurred s → address s=atAddress → ¬ordered s) :
      VisibleByte occurred ordered address atAddress result
  | copied (s : ByteStore N) (store : occurred s) (same : address s=atAddress)
      (value : result=s.value.val[s.byte.val]?) : VisibleByte occurred ordered address atAddress result

theorem ByteStore.copy_value {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {fill : SourceFill jobs limit xmss fors out} {s : ByteStore N} (actual : s.Occurred fill last) :
    copiedPayload ((fill.trace (s.tick+1)).cells s.slot).erase=some s.value := by
  obtain ⟨_,_,_,step,tail,frame⟩ := actual
  have copy {a b : OwnedState N} {actor i value} (op : OwnedTick jobs actor (.cell i .write) a b)
      (current : a.frames[actor]?=some (.running ((i,value)::tail))) :
      copiedPayload (b.cells i).erase=some value := by
    cases op with
    | cell ctr cells left right slot v rest action next one =>
      simp at current
      generalize eq : cells i=old at one
      cases one
      simp_all [copiedPayload,OwnedCell.erase]
  exact copy step frame

theorem SourceFill.terminal_slots_iff {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out) (last : Nat)
    (done : (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned)
    (fits : jobs.length+(fill.dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) (i : Nat) :
    (∃ v, (fill.trace last).erase.1.heap.cells i=some v) ↔ i<xmss+fors := by
  have owns := cover.nodup_iff.mpr List.nodup_range
  have initial : (fill.trace 0).erase=FillState.initial (fill.dispatch.workers+1) := by rw [fill.starts]; rfl
  have ret := fill.moves.erase.returned fill.run fill.instructions out.pool limit owns (fill.count ▸ fits)
    (fun t => (fill.trace t).erase) fill.admitted (fill.count ▸ initial) last (fill.count ▸ done)
  obtain ⟨threads,path,normal⟩ := ret.callbacks
  rw [fill.count] at path
  have ran := normal_return jobs fill.run fill.instructions _ owns fits _ threads normal path
  have term := terminal_of_callbacks jobs _ (by omega) owns _ threads ran normal
  exact terminal_slots jobs _ xmss fors (by omega) cover _ term.1 term.2 i

theorem SourceFill.terminal_range {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out) (last : Nat)
    (done : (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned)
    (fits : jobs.length+(fill.dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) (i : Nat) (inside : i<xmss+fors) :
    ∃ actor v,(fill.trace last).cells i=.complete actor v := by
  obtain ⟨v,live⟩ := (fill.terminal_slots_iff last done fits cover i).mpr inside
  change ((fill.trace last).cells i).erase.published=some v at live
  cases h : (fill.trace last).cells i <;> simp_all [OwnedCell.erase,ParallelOnceRead.Uncontended.published]

/-- A completed store excludes an initial read on each individual byte.
    Even when different bytes select different stores, their observed
    physical addresses recover every source needed for signature readback. -/
theorem SourceFill.byte_sources {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out) (last : Nat)
    (done : (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned)
    (fits : jobs.length+(fill.dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (i : Nat) (inside : i<xmss+fors)
    (ordered : FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.writePayload i) (.readPayload i))
    (k : Fin N.val)
    (observed : VisibleByte (N:=N) (fun s => s.Occurred fill last)
      (fun s => FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.writePayload s.slot) (.readPayload i))
      (fun s => out.payloadByte xmss s.slot s.byte.val) (out.payloadByte xmss i k.val)
      ((out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?)) :
    ∃ u≤last, ∃ j<xmss+fors, ∃ l<N.val, ∃ copied,
      out.payloadByte xmss i k.val=out.payloadByte xmss j l ∧
      copiedPayload ((fill.trace u).cells j).erase=some copied ∧
      (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?=copied.val[l]? := by
  cases observed with
  | initial unwritten =>
    obtain ⟨actor,v,complete⟩ := fill.terminal_range last done fits cover i inside
    have history := fill.moves.slot_history (by simp [fill.starts]) i
    obtain ⟨_,u,t,_,before,early,_,copy,_⟩ := history.publication complete
    exact False.elim (unwritten ⟨u,actor,i,k,v⟩ ⟨Nat.lt_trans before early,inside,copy⟩ rfl ordered)
  | copied s store same value =>
    exact ⟨s.tick+1,by have := store.1; omega,s.slot,store.2.1,s.byte.val,s.byte.isLt,s.value,
      same.symm,ByteStore.copy_value (fill:=fill) store,value⟩

private theorem valid_row {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out) (i : Nat) :
    let a := out.arrayAt xmss i
    a.layout.bytes=N.val ∧ a.layout.separate ∧ a.layout.flag+a.layout.flagBytes≤a.stride := by
  unfold PhysicalReturn.arrayAt
  split
  · exact ⟨g.xmssValid.1,g.xmssValid.2.1,g.xmssValid.2.2.1⟩
  · exact ⟨g.forsValid.1,g.forsValid.2.1,g.forsValid.2.2.1⟩

theorem ArrayGeometry.flag_ne_payload {N : Usize} {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out)
    (hi : i<xmss+fors) (hj : j<xmss+fors) (hk : k<N.val) (hl : l<(out.layoutAt xmss j).flagBytes) :
    out.cellBase xmss j+(out.layoutAt xmss j).flag+l ≠ out.payloadByte xmss i k := by
  obtain ⟨size,apart,bound⟩ := valid_row g j
  have pin := g.payload_inside (i:=i) hk
  change (out.layoutAt xmss j).flag+(out.layoutAt xmss j).flagBytes≤(out.arrayAt xmss j).stride at bound
  rcases lt_trichotomy i j with h|h|h
  · rcases g.cells_disjoint h hj with before|before <;> omega
  · subst j
    change (out.layoutAt xmss i).bytes=N.val at size
    change (out.layoutAt xmss i).flag+(out.layoutAt xmss i).flagBytes≤(out.layoutAt xmss i).payload ∨
      (out.layoutAt xmss i).payload+(out.layoutAt xmss i).bytes≤(out.layoutAt xmss i).flag at apart
    unfold PhysicalReturn.payloadByte
    omega
  · rcases g.cells_disjoint h hi with before|before <;> omega

/-- Classify ordinary read sources at the machine address. The address
    may designate a flag byte or unrelated storage. Those alternatives
    are tested against the live allocations by the proof. -/
inductive HeapByte {N : Usize} (out : PhysicalReturn N) (xmss fors : Nat)
    (occurred ordered : ByteStore N → Prop) (addr : Nat) (value : Option U8) : Prop where
  | data (read : VisibleByte occurred ordered (fun s => out.payloadByte xmss s.slot s.byte.val) addr value) :
      HeapByte out xmss fors occurred ordered addr value
  | flag (j l : Nat) (inside : j<xmss+fors) (inFlag : l<(out.layoutAt xmss j).flagBytes)
      (atFlag : out.cellBase xmss j+(out.layoutAt xmss j).flag+l=addr) : HeapByte out xmss fors occurred ordered addr value
  | other (away : ∀ j<xmss+fors, addr<out.cellBase xmss j ∨ out.cellBase xmss j+(out.arrayAt xmss j).stride≤addr) :
      HeapByte out xmss fors occurred ordered addr value

theorem HeapByte.data_at {N : Usize} {out : PhysicalReturn N} {occurred ordered : ByteStore N → Prop} (g : ArrayGeometry xmss fors out)
    (hi : i<xmss+fors) (hk : k<N.val)
    (read : HeapByte out xmss fors occurred ordered (out.payloadByte xmss i k) value) :
    VisibleByte occurred ordered (fun s => out.payloadByte xmss s.slot s.byte.val) (out.payloadByte xmss i k) value := by
  cases read with
  | data observed => exact observed
  | flag j l hj hl eq => exact False.elim (g.flag_ne_payload hi hj hk hl eq)
  | other away =>
    have inside := g.payload_inside (i:=i) hk
    rcases away i hi with lo|hi <;> omega

/-- Machine observations of coherent flag loads and ordinary bytes.
    The caller does not supply the expected payload or a choice of setter. -/
structure SourceFill.MemoryReads {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out) (last : Nat) where
  counter : out.counter=(fill.trace last).counter.val
  loads : ∀ i, FlagLoad (fun t => (fill.trace t).erase) last i
  loaded : ∀ i, out.flagAt xmss i (out.layoutAt xmss i).flag=(loads i).word
  coherence : ∀ i, FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.complete i) (.loadFlag i) →
    ∀ t<last, ∀ actor, fill.admitted t actor →
    FillStep jobs actor (.cell i .release) (fill.trace t).erase (fill.trace (t+1)).erase →
    flagIndex ((fill.trace (t+1)).cells i).erase≤flagIndex ((fill.trace (loads i).sourceTime).cells i).erase
  bytes : ∀ i<xmss+fors, ∀ k : Fin N.val,
    HeapByte out xmss fors (fun s => s.Occurred fill last)
      (fun s => FillOrder jobs fill.dispatch (fun t => (fill.trace t).erase) fill.admitted last (.writePayload s.slot) (.readPayload i))
      (out.payloadByte xmss i k.val) ((out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?)

def SourceFill.MemoryReads.reads {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {fill : SourceFill jobs limit xmss fors out} (obs : fill.MemoryReads last)
    (done : (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned)
    (fits : jobs.length+(fill.dispatch.workers+1)<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) : fill.Reads last where
  counter := obs.counter
  loads := obs.loads
  loaded := obs.loaded
  coherence := obs.coherence
  sources := by
    rw [fill.geometry.xmssValid.1]
    intro i hi ordered k hk
    have b := (obs.bytes i hi ⟨k,hk⟩).data_at fill.geometry hi hk
    exact fill.byte_sources last done fits cover i hi ordered ⟨k,hk⟩ b

theorem SourceFill.returned_from_memory {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    (fill : SourceFill jobs limit xmss fors out) (positive : 0<limit) (fits : jobs.length+limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (observed : ∀ last, (fill.trace last).frames=List.replicate (fill.dispatch.workers+1) .returned →
      (∀ u≥last, fill.trace u=fill.trace last) → Nonempty (fill.MemoryReads last)) :
    ParallelWorkerPool.Returned out.pool limit (fill.run []) start (out.readHeap xmss fors) := by
  apply fill.returned _ positive fits cover
  intro last done stable
  obtain ⟨reads⟩ := observed last done stable
  have bound : fill.dispatch.workers+1 ≤ limit := by
    rw [←fill.count]
    unfold slhdsa.ParallelKeygenHost.participants
    split
    · have := Nat.min_le_left (limit-1) out.pool.spawned
      omega
    · omega
  exact ⟨reads.reads done (by omega) cover⟩

end CacheopsRust.cache.parallelSign
