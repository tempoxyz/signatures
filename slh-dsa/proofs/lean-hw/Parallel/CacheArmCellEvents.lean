import Parallel.CacheArmIssuedClock

namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill.Issued
open Aeneas Aeneas.Std ParallelCached.CopyProgram

private theorem release_cell {before after : OwnedCell α} (step : OwnedCell.Step actor v before op after)
    (changed : before.erase.word ≠ after.erase.word) (zero : after.erase.word = 0) :
    before = .written actor v ∧ after = .complete actor v := by
  cases step <;> simp_all [OwnedCell.erase,ParallelOnceRead.Uncontended.word]

private theorem release_of_step {pre post : State N} (step : Step jobs actor pre post)
    (changed : (pre.cells i).erase.word ≠ (post.cells i).erase.word)
    (zero : (post.cells i).erase.word = 0) :
    ∃ v, pre.cells i = .written actor v ∧ post.cells i = .complete actor v := by
  cases step with
  | cell left right dest input tail op one =>
    dsimp only at changed zero ⊢
    by_cases same : i = dest
    · subst dest
      simp only at changed zero ⊢
      exact ⟨input,release_cell one changed zero⟩
    · simp [same] at changed
  | _ => exact False.elim (changed rfl)

/-- A changed flag that reads zero identifies a specific retiring cell
    instruction, including the worker and the value it had written. -/
theorem Classified.release_of_flag {N : Usize} {jobs : TypedPlan N} {trace : Nat → State N}
    {out : PhysicalReturn N} {log : Nat → Issued N} (c : Classified log jobs out xmss fors trace admitted)
    (g : ArrayGeometry xmss fors out) (live : i < xmss+fors)
    (store : FlagStore out xmss fors (fun u => ((trace u).view jobs).erase) t (out.flagAddress xmss i) 0) :
    ∃ actor v, log t = .machine actor ∧ (trace t).cells i = .written actor v ∧
      (trace (t+1)).cells i = .complete actor v := by
  obtain ⟨j,hj,addr,changed,zero⟩ := store
  cases g.flagAddress_injective hj live addr
  change ((trace t).cells i).erase.word ≠ ((trace (t+1)).cells i).erase.word at changed
  cases h : log t with
  | other => exact False.elim (changed (c.other t h ▸ rfl))
  | store a dest site word v =>
    exact False.elim (changed ((c.issued t a dest site word v h).2.2.2.1 ▸ rfl))
  | machine a =>
    obtain ⟨v,prior,after⟩ := release_of_step (c.machine _ _ h).2.1 changed zero
    exact ⟨a,v,rfl,prior,after⟩

/-- Classify a modification in the event candidate by its actual address.
    A flag represents one whole atomic word. A payload address represents
    one byte of a possibly wider callback instruction. -/
inductive Modification {N : Usize} (log : Nat → Issued N) (jobs : TypedPlan N)
    (out : PhysicalReturn N) (xmss fors : Nat) (trace : Nat → State N)
    (c : Classified log jobs out xmss fors trace admitted)
    (t addr wordValue : Nat) (byteValue : Option U8) : Prop where
  | flag (change : FlagStore out xmss fors (fun u => ((trace u).view jobs).erase) t addr wordValue)
  | payload (a slot : Nat) (site : StoreSite) (word : Nat) (v : Array U8 N) (lane : Fin N.val)
      (issued : log t = .store a slot site word v)
      (address : out.payloadByte xmss slot lane.val = addr)
      (emitted : Emits (c.code slot) (fun l => v.val[l.val]?) (cursor log t slot) lane byteValue)
  | other (outside : ∀ i < xmss+fors, addr < out.cellBase xmss i ∨
      out.cellBase xmss i + (out.arrayAt xmss i).stride ≤ addr)

/-- Reads and writes observed on one execution. Reads-from preserves the
    sampled value. The inventory ranges over all modifying events at an
    address independently of which loads chose those events. -/
structure CellEvents {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} (samples : ReadSamples out xmss fors last)
    (c : Classified log jobs out xmss fors trace admitted) (initialBytes : Nat → Option U8) where
  word : samples.events → Nat
  byte : samples.events → Option U8
  wordRF : ∀ i (hi : i < xmss+fors), ∀ w, samples.model.rf w (samples.flag i hi).event → word (samples.flag i hi).event = word w
  byteRF : ∀ i (hi : i < xmss+fors), ∀ k w, samples.model.rf w (samples.byte i hi k).event → byte (samples.byte i hi k).event = byte w
  flagLoad : ∀ i (hi : i < xmss+fors), out.flag (out.flagAddress xmss i) = word (samples.flag i hi).event
  byteLoad : ∀ i (hi : i < xmss+fors), ∀ k, (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? =
    byte (samples.byte i hi k).event
  flagInit : ∀ i < xmss+fors, let loc := samples.location (out.flagAddress xmss i)
    loc.modified 0 → word (loc.event 0) = 3
  byteInit : ∀ i < xmss+fors, ∀ k : Fin N.val, let addr := out.payloadByte xmss i k.val
    (samples.location addr).modified 0 → byte ((samples.location addr).event 0) = initialBytes addr
  modifications : ∀ addr t, (samples.location addr).modified (t+1) →
    let w := (samples.location addr).event (t+1)
    Modification log jobs out xmss fors trace c t addr (word w) (byte w)

private theorem flag_width {out : PhysicalReturn N} (g : ArrayGeometry xmss fors out) (i : Nat) :
    0 < (out.layoutAt xmss i).flagBytes := by
  unfold PhysicalReturn.layoutAt PhysicalReturn.arrayAt
  split
  · have := g.xmssValid.2.2.2.2.2.1; omega
  · have := g.forsValid.2.2.2.2.2.1; omega

def CellEvents.captured {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} {samples : ReadSamples out xmss fors last}
    {c : Classified log jobs out xmss fors trace admitted} (m : CellEvents samples c initialBytes)
    (g : ArrayGeometry xmss fors out) : CapturedValues samples c initialBytes where
  valueAt := m.byte
  initial := m.byteInit
  loads i hi k := (m.byteLoad i hi k).trans (m.byteRF i hi k _ (samples.byte i hi k).readsFrom)
  flags := by
    intro i hi addr
    have data := (m.flagLoad i hi).trans (m.wordRF i hi _ (samples.flag i hi).readsFrom)
    have valid := (samples.flag i hi).valid
    cases stamp : (samples.flag i hi).source with
    | zero =>
      rw [stamp] at data valid
      exact data.trans (m.flagInit i hi valid)
    | succ t =>
      rw [stamp] at data valid
      cases m.modifications addr t valid with
      | flag change => exact data ▸ change
      | payload a slot site word v lane issued address =>
        have live := (c.store t a slot site word v issued).2.1
        exact False.elim (g.flag_ne_payload live hi lane.isLt (flag_width g i) (by simpa [addr,PhysicalReturn.flagAddress] using address.symm))
      | other outside =>
        have within := g.flag_inside i
        rcases outside i hi with h|h <;> dsimp [addr] at h <;> omega
  writer := by
    intro i hi k t stamp addr
    have valid := (samples.byte i hi k).valid
    rw [stamp] at valid
    cases m.modifications addr t valid with
    | flag change =>
      obtain ⟨j,hj,same,_⟩ := change
      exact False.elim (g.flag_ne_payload hi hj k.isLt (flag_width g j) (by simpa [PhysicalReturn.flagAddress] using same))
    | payload a slot site word v lane issued address emitted =>
      obtain ⟨data,row,idx,member⟩ := emitted.lane (c.accepted slot)
      have store : c.program.StoreAt t slot lane := ⟨by simp [Classified.program,cursor,issued],row,idx,member⟩
      obtain ⟨_,_,_,_,off,len,took,range,lo,bound⟩ := c.issued_store lane store
      rw [issued] at took
      cases took
      exact ⟨a,slot,site,word,v,lane,off,len,issued,range,lo,bound,address,data⟩
    | other outside =>
      have within := g.payload_inside (i:=i) k.isLt
      rcases outside i hi with h|h <;> dsimp [addr] at h <;> omega

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill.Issued
