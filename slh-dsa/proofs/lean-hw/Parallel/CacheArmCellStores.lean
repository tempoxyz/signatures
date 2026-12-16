import Parallel.CacheCopyBytes

namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
open Aeneas Aeneas.Std ParallelCached.CopyProgram

/-- An actually advanced row of the callback's register-copy program. The
    cursor change distinguishes executing a store from waiting at that PC. -/
structure ProgramClock.StoreAt {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} {image : Nat → Copies} {admitted : Nat → Nat → Prop}
    (clock : ProgramClock jobs out xmss fors trace image admitted)
    (t slot : Nat) (lane : Fin N.val) : Prop where
  advanced : clock.cursor (t+1) slot = clock.cursor t slot + 1
  instruction : ∃ row, (decodedOperands (clock.code slot))[clock.cursor t slot]? = some row ∧
    (lane,lane) ∈ row

private theorem untouched {out : PhysicalReturn N} (row : List (Fin N.val × Fin N.val))
    (away : ∀ p ∈ row, out.payloadByte xmss slot p.1.val ≠ addr) (v : Array U8 N) (mem : Copies) :
    row.foldl (operandStore out xmss slot v) mem addr = mem addr := by
  induction row generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih (fun q h => away q (List.mem_cons_of_mem _ h))]
    simp [operandStore,Function.update,Ne.symm (away p List.mem_cons_self)]

private theorem row_has_value {out : PhysicalReturn N} {slot xmss fors} (g : ArrayGeometry xmss fors out)
    (inside : slot < xmss+fors) (lane : Fin N.val) (v : Array U8 N) (row : List (Fin N.val × Fin N.val))
    (correct : ∀ p ∈ row, p.1 = p.2) (mem : Copies)
    (written : (lane,lane) ∈ row ∨ mem (out.payloadByte xmss slot lane.val) = some v.val[lane.val]?) :
    row.foldl (operandStore out xmss slot v) mem (out.payloadByte xmss slot lane.val) = some v.val[lane.val]? := by
  induction row generalizing mem with
  | nil => simpa using written
  | cons p ps ih =>
    apply ih (fun q h => correct q (List.mem_cons_of_mem _ h))
    by_cases eq : out.payloadByte xmss slot lane.val = out.payloadByte xmss slot p.1.val
    · obtain rfl := Fin.ext (g.payloadByte_injective inside inside lane.isLt p.1.isLt eq).2
      exact .inr (by simp [operandStore,correct p List.mem_cons_self])
    · rcases written with hit|old
      · exact .inl ((List.mem_cons.mp hit).resolve_left (fun same => eq (by rw [← same])))
      · exact .inr (by simpa [operandStore,Function.update,eq] using old)

/-- Resolve a newly present byte back to the row actually issued for its
    cell, even if unrelated helpers are interleaved between copy rows. -/
theorem ProgramClock.new_store {out : PhysicalReturn N} (clock : ProgramClock jobs out xmss fors trace image admitted)
    (g : ArrayGeometry xmss fors out) (inside : slot < xmss+fors) (lane : Fin N.val)
    (empty : image t (out.payloadByte xmss slot lane.val) = none)
    (filled : image (t+1) (out.payloadByte xmss slot lane.val) ≠ none) : clock.StoreAt t slot lane := by
  have changed : image (t+1) (out.payloadByte xmss slot lane.val) ≠ image t (out.payloadByte xmss slot lane.val) := by
    rwa [empty]
  obtain ⟨_,same,_⟩ | ⟨actor,_,step⟩ := clock.moves t
  · exact False.elim (changed (congrFun same _))
  generalize next : clock.cursor (t+1) = nextPC at step ⊢
  generalize post : image (t+1) = afterMem at step changed
  generalize st : trace (t+1) = afterState at step
  cases step with
  | machine => exact False.elim (changed rfl)
  | @store dest row a v tail state mem pc instruction frame live owner =>
    by_cases hit : ∃ p ∈ row, out.payloadByte xmss dest p.1.val = out.payloadByte xmss slot lane.val
    · obtain ⟨⟨l,r⟩,occurs,loc⟩ := hit
      obtain ⟨rfl,leq⟩ := g.payloadByte_injective live inside l.isLt lane.isLt loc
      obtain rfl := Fin.ext leq
      have correct := (operands_sound (accepted (clock.checked _ live)).2).2 row
        (List.mem_of_getElem? instruction) l r occurs
      subst r
      exact ⟨by simp [next],⟨row,instruction,occurs⟩⟩
    · exact False.elim (changed (untouched row (fun p h eq => hit ⟨p,h,eq⟩) _ _))

/-- At that instruction's stamp the byte image contains the owner's input
    lane. Distinct cell arrays and row offsets prevent aliasing. -/
theorem ProgramClock.store_value {out : PhysicalReturn N} (clock : ProgramClock jobs out xmss fors trace image admitted)
    (g : ArrayGeometry xmss fors out) (event : clock.StoreAt t slot lane) :
    ∃ actor v, admitted t actor ∧ (trace t).cells slot = .running actor v ∧
      image (t+1) (out.payloadByte xmss slot lane.val) = some v.val[lane.val]? := by
  obtain ⟨advanced,row,instruction,occurs⟩ := event
  obtain ⟨_,_,same⟩ | ⟨actor,allowed,step⟩ := clock.moves t
  · rw [same] at advanced
    omega
  generalize next : clock.cursor (t+1) = nextPC at step advanced
  generalize post : image (t+1) = afterMem at step ⊢
  generalize st : trace (t+1) = afterState at step
  cases step with
  | machine => omega
  | @store dest ops a v tail state mem pc rowAt frame live owner =>
    by_cases eq : slot = dest
    · subst dest
      obtain rfl := Option.some.inj (rowAt.symm.trans instruction)
      refine ⟨actor,v,allowed,owner,row_has_value g live lane v _ ?_ _ (.inl occurs)⟩
      intro pair mem
      exact (operands_sound (accepted (clock.checked slot live)).2).2 _ (List.mem_of_getElem? rowAt) _ _ mem
    · simp [Function.update,eq] at advanced

structure SampleLoads {N : Usize} {out : PhysicalReturn N}
    (samples : ReadSamples out xmss fors last) (jobs : TypedPlan N) (trace : Nat → State N)
    (initialBytes : Nat → Option U8) where
  valueAt : samples.events → Option U8
  flags : ∀ i (hi : i < xmss+fors), let addr := out.flagAddress xmss i
      match sourceTick (samples.flag i hi).source with
      | none => out.flag addr = 3
      | some t => FlagStore out xmss fors (fun u => ((trace u).view jobs).erase) t addr (out.flag addr)
  loads : ∀ i (hi : i < xmss+fors), ∀ k, let addr := out.payloadByte xmss i k.val
      (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? =
        valueAt ((samples.location addr).event (samples.byte i hi k).source)
  initial : ∀ i < xmss+fors, ∀ k : Fin N.val, let addr := out.payloadByte xmss i k.val
      (samples.location addr).modified 0 → valueAt ((samples.location addr).event 0) = initialBytes addr

structure SampleValues {N : Usize} {out : PhysicalReturn N}
    {jobs : TypedPlan N} {trace : Nat → State N} {admitted : Nat → Nat → Prop}
    {image : Nat → Copies}
    (samples : ReadSamples out xmss fors last) (clock : ProgramClock jobs out xmss fors trace image admitted)
    (initialBytes : Nat → Option U8) extends SampleLoads samples jobs trace initialBytes where
  source : ∀ i (hi : i < xmss+fors), ∀ k t, (samples.byte i hi k).source = t+1 →
      let addr := out.payloadByte xmss i k.val
      ∃ slot < xmss+fors, ∃ lane actor v,
        out.payloadByte xmss slot lane.val = addr ∧ clock.StoreAt t slot lane ∧
        (trace t).cells slot = .running actor v ∧
        valueAt ((samples.location addr).event (t+1)) = v.val[lane.val]?

/-- Construct the record's byte values from sampled reads of memory
    events. A positive source identifies the writer's slot and lane by
    its absolute address; the writer need not name the reader's slot.
    The register operand, allocation geometry and single program clock
    establish the equation with the byte image at the rf stamp. -/
def ReadSamples.physical {N : Usize} {out : PhysicalReturn N}
    {jobs : TypedPlan N} {trace : Nat → State N} {admitted : Nat → Nat → Prop}
    {initialBytes : Nat → Option U8} {image : Nat → Copies}
    (samples : ReadSamples out xmss fors last) (clock : ProgramClock jobs out xmss fors trace image admitted)
    (geometry : ArrayGeometry xmss fors out) (facts : SampleValues samples clock initialBytes) :
    PhysicalReads out xmss fors (fun u => ((trace u).view jobs).erase) last initialBytes image where
  toReadSamples := samples
  flagValue := facts.flags
  byteValue := by
    intro i hi k addr
    rw [facts.loads i hi k]
    cases stamp : (samples.byte i hi k).source with
    | zero =>
      have valid := (samples.byte i hi k).valid
      rw [stamp] at valid
      simpa only [clock.fresh,Option.getD_none] using facts.initial i hi k valid
    | succ t =>
      obtain ⟨slot,live,lane,actor,v,same,atStore,cell,data⟩ := facts.source i hi k t stamp
      obtain ⟨actor',v',_,old,stored⟩ := clock.store_value geometry atStore
      rw [cell] at old
      cases old
      rw [same] at stored
      rw [data,stored]
      rfl

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
