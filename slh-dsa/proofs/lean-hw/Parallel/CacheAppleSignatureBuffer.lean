import Parallel.CacheAppleCellHeader

namespace CacheopsRust.cache.parallelSign.AppleAllocator

/-- A byte view of the live signature Vec at an append boundary. -/
structure SignatureBuffer where
  header : VecHeader
  memory : Nat → BitVec 8

def SignatureBuffer.valid (s : SignatureBuffer) : Prop :=
  0<s.header.pointer ∧ s.header.length≤s.header.capacity ∧ s.header.capacity<2^63 ∧
    s.header.pointer+s.header.capacity≤2^64

def SignatureBuffer.contains (s : SignatureBuffer) (bs : List (BitVec 8)) : Prop :=
  s.valid ∧ bs.length=s.header.length ∧
  ∀ i (hi : i<bs.length), s.memory (s.header.pointer+i)=bs[i]

/-- Storage after the fast path or a returning malloc/realloc. On realloc
    the platform preserves the old initialized prefix at the returned pointer. -/
structure Spare (s : SignatureBuffer) (n : Nat) where
  pointer : Nat
  capacity : Nat
  memory : Nat → BitVec 8
  positive : 0<pointer
  room : s.header.length+n≤capacity
  fits : capacity<2^63
  addressed : pointer+capacity≤2^64
  preserved : ∀ i<s.header.length, memory (pointer+i)=s.memory (s.header.pointer+i)

def Spare.commit {s : SignatureBuffer} {part : List (BitVec 8)} (r : Spare s part.length) :
    SignatureBuffer :=
  let start := r.pointer+s.header.length
  ⟨⟨r.capacity,r.pointer,s.header.length+part.length⟩,fun a =>
    if h : start≤a ∧ a-start<part.length then part[a-start] else r.memory a⟩

theorem Spare.commit_contains (old : s.contains priorBytes) {part : List (BitVec 8)}
    (r : Spare s part.length) : r.commit.contains (priorBytes++part) := by
  obtain ⟨_,size,prior⟩ := old
  refine ⟨⟨r.positive,r.room,r.fits,r.addressed⟩,by simp [commit,size],?_⟩
  intro i hi
  simp only [List.length_append] at hi
  by_cases first : i<priorBytes.length
  · rw [List.getElem_append_left first]
    have before : r.pointer+i<r.pointer+s.header.length := by omega
    simpa [commit,show ¬r.pointer+s.header.length≤r.pointer+i by omega] using
      (r.preserved i (by omega)).trans (prior i first)
  · rw [List.getElem_append_right (by omega)]
    have sub : r.pointer+i-(r.pointer+s.header.length)=i-priorBytes.length := by omega
    simp [commit,sub,show r.pointer+s.header.length≤r.pointer+i by omega,show i-priorBytes.length<part.length by omega]

/-- Any finite order of digest-sized and bulk appends, including empty
    parts and multiple relocating reserves, shares one signature byte image. -/
inductive Appends : SignatureBuffer → List (List (BitVec 8)) → SignatureBuffer → Prop where
  | stop : Appends s [] s
  | step {part : List (BitVec 8)} (r : Spare s part.length) (tail : Appends r.commit rest last) :
      Appends s (part::rest) last

theorem Appends.contents (steps : Appends s parts last) (old : s.contains priorBytes) :
    last.contains (priorBytes++parts.flatten) := by
  induction steps generalizing priorBytes with
  | stop => simpa using old
  | step r _ ih => simpa [List.append_assoc] using ih (r.commit_contains old)

theorem Appends.from_empty (steps : Appends s parts last) (valid : s.valid)
    (empty : s.header.length=0) : last.contains parts.flatten := by
  have h : s.contains [] := ⟨valid,empty.symm,by simp⟩
  simpa using steps.contents h

def SignatureBuffer.readback (s : SignatureBuffer) : List (BitVec 8) :=
  (List.range s.header.length).map fun i =>
    s.memory ((BitVec.ofNat 64 s.header.pointer+BitVec.ofNat 64 i).toNat)

theorem Appends.readback (steps : Appends s parts last) (valid : s.valid)
    (empty : s.header.length=0) : last.readback=parts.flatten := by
  obtain ⟨⟨_,len,_,addressed⟩,size,data⟩ := steps.from_empty valid empty
  apply List.ext_getElem (by simp [SignatureBuffer.readback,size])
  intro i _ hi
  have fits : last.header.pointer+i<2^64 := by omega
  have exactAddress : (last.header.pointer+i)%18446744073709551616=last.header.pointer+i := Nat.mod_eq_of_lt fits
  simpa [SignatureBuffer.readback,← BitVec.ofNat_add,BitVec.toNat_ofNat,exactAddress] using
    data i hi

/-- The active XMSS recovery ABI starts at the length saved before WOTS.
    Its length is the final committed length minus that saved value. -/
def SignatureBuffer.suffix (s : SignatureBuffer) (beginAt : Nat) : Spec.Bytes :=
  (List.range (s.header.length-beginAt)).map fun i =>
    s.memory ((BitVec.ofNat 64 s.header.pointer+BitVec.ofNat 64 beginAt+BitVec.ofNat 64 i).toNat)

theorem SignatureBuffer.suffix_bytes {before after : SignatureBuffer} (old : before.contains prior)
    (new : after.contains (prior++part)) : after.suffix before.header.length=part := by
  obtain ⟨_,start,_⟩ := old
  obtain ⟨⟨_,n,_,fits⟩,size,data⟩ := new
  rw [List.length_append] at size
  unfold SignatureBuffer.suffix
  apply List.ext_getElem (by simp; omega)
  intro i _ hi
  have k := data (prior.length+i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at k
  have addr : (after.header.pointer+(prior.length+i))%2^64=after.header.pointer+(prior.length+i) :=
    Nat.mod_eq_of_lt (by omega)
  simpa only [List.getElem_map,List.getElem_range,← BitVec.ofNat_add,BitVec.toNat_ofNat,addr,
    ← start,Nat.add_assoc,Nat.add_sub_cancel_left] using k

/-- The linked return stores the capacity and the pointer/length pair
    into the caller's indirect result. The caller reads the payload using
    that descriptor after the scratch allocations have been dropped. -/
theorem SignatureBuffer.returned_bytes {last : SignatureBuffer} (stored : last.contains bs) (result : Nat) (frame : Nat → UInt8) (payload : Nat → BitVec 8)
    (cap : WordStored frame result last.header.capacity)
    (ptr : WordStored frame (result+8) last.header.pointer)
    (len : WordStored frame (result+16) last.header.length)
    (kept : ∀ i<last.header.length, payload (last.header.pointer+i)=last.memory (last.header.pointer+i)) :
    let returned := readHeader frame result
    returned=last.header ∧ returned.capacity≠2^64-1 ∧
      (SignatureBuffer.mk returned payload).readback=bs := by
  have same : readHeader frame result=last.header := by rw [readHeader,cap.decode,ptr.decode,len.decode]
  obtain ⟨⟨_,lenBound,capBound,room⟩,count,data⟩ := stored
  dsimp only
  rw [same]
  refine ⟨rfl,by omega,?_⟩
  unfold SignatureBuffer.readback
  apply List.ext_getElem (by simp [count])
  intro i _ h
  have inside : i<last.header.length := by omega
  have exactAddress : (last.header.pointer+i)%2^64=last.header.pointer+i := Nat.mod_eq_of_lt (by omega)
  simp only [List.getElem_map,List.getElem_range,← BitVec.ofNat_add,BitVec.toNat_ofNat,exactAddress]
  exact (kept i inside).trans (data i h)

theorem Appends.returned_readback (steps : Appends s parts last) (valid : s.valid)
    (empty : s.header.length=0) (result : Nat) (frame : Nat → UInt8) (payload : Nat → BitVec 8)
    (cap : WordStored frame result last.header.capacity)
    (ptr : WordStored frame (result+8) last.header.pointer)
    (len : WordStored frame (result+16) last.header.length)
    (kept : ∀ i<last.header.length, payload (last.header.pointer+i)=last.memory (last.header.pointer+i)) :
    let returned := readHeader frame result
    returned=last.header ∧ returned.capacity≠2^64-1 ∧
      (SignatureBuffer.mk returned payload).readback=parts.flatten := by
  exact SignatureBuffer.returned_bytes (steps.from_empty valid empty) result frame payload cap ptr len kept

end CacheopsRust.cache.parallelSign.AppleAllocator
