import Parallel.CacheAppleCellDrop

namespace CacheopsRust.cache.parallelSign.AppleAllocator

/-- A native store assigns arbitrary bytes in one contiguous extent. -/
structure Store where
  dest : Extent
  value : Nat → UInt8

def Store.apply (s : Store) (m : Nat → UInt8) (a : Nat) : UInt8 :=
  if s.dest.base ≤ a ∧ a < s.dest.base+s.dest.bytes then s.value (a-s.dest.base) else m a

def readBytes (m : Nat → UInt8) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m a).toNat+256*readBytes m (a+1) n

def readWord (m : Nat → UInt8) (a : Nat) := readBytes m a 8

private theorem readBytes_same (m n : Nat → UInt8) (a k : Nat)
    (same : ∀ i<k, m (a+i)=n (a+i)) : readBytes m a k=readBytes n a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have head := same 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at head
    rw [readBytes,readBytes,head,ih]
    intro i hi
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using same (i+1) (by omega)

/-- Each byte is the corresponding little-endian octet of the stored
    machine word. This also applies to STR pairs which install two words. -/
def WordStored (m : Nat → UInt8) (a v : Nat) : Prop :=
  v<256^8 ∧ ∀ i<8, (m (a+i)).toNat=(v/256^i)%256

theorem readBytes_le (m : Nat → UInt8) (k a v : Nat) (fits : v<256^k)
    (bytes : ∀ i<k, (m (a+i)).toNat=(v/256^i)%256) : readBytes m a k=v := by
  induction k generalizing a v with
  | zero => simp at fits; simp [readBytes,fits]
  | succ k ih =>
    have head := bytes 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero,pow_zero,Nat.div_one] at head
    have rest : readBytes m (a+1) k=v/256 := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
        exact fits
      · intro i hi
        simpa [Nat.add_assoc,Nat.add_comm 1 i,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 256]
          using bytes (i+1) (by omega)
    rw [readBytes,head,rest,Nat.mod_add_div]

theorem WordStored.decode (h : WordStored m a v) : readWord m a=v := by
  exact readBytes_le m 8 a v h.1 h.2

def readHeader (m : Nat → UInt8) (a : Nat) : VecHeader :=
  ⟨readWord m a,readWord m (a+8),readWord m (a+16)⟩

/-- The containing extent may change at every store, including after realloc. -/
def Store.outside (s : Store) (header : Nat) : Prop :=
  ∃ region : Extent, region.apart ⟨header,24⟩ ∧ region.base≤s.dest.base ∧
    s.dest.base+s.dest.bytes≤region.base+region.bytes

/-- Stores disjoint from a live allocation preserve each byte in it, even
    when successive stores have different base addresses and sizes. -/
theorem stores_preserve_byte (stores : List Store) (m : Nat → UInt8) (region : Extent) (a : Nat)
    (inside : region.base≤a ∧ a<region.base+region.bytes)
    (writes : ∀ s ∈ stores, s.dest.apart region) :
    stores.foldl (fun mem s => s.apply mem) m a=m a := by
  induction stores generalizing m with
  | nil => rfl
  | cons s tail ih =>
    rw [List.foldl_cons,ih _ (fun t h => writes t (List.mem_cons_of_mem _ h))]
    have apart := writes s List.mem_cons_self
    unfold Extent.apart at apart
    simp [Store.apply,show ¬ (s.dest.base≤a ∧ a<s.dest.base+s.dest.bytes) by omega]

private theorem byte_stable (stores : List Store) (m : Nat → UInt8) (header a : Nat)
    (inside : header≤a ∧ a<header+24) (writes : ∀ s ∈ stores, s.outside header) :
    stores.foldl (fun mem s => s.apply mem) m a=m a := by
  apply stores_preserve_byte stores m ⟨header,24⟩ a inside
  intro s hs
  obtain ⟨_,apart,left,right⟩ := writes s hs
  change _ ≤ header ∨ header+24 ≤ _ at apart ⊢
  omega

theorem header_stable (stores : List Store) (m : Nat → UInt8) (a : Nat)
    (writes : ∀ s ∈ stores, s.outside a) :
    readHeader (stores.foldl (fun mem s => s.apply mem) m) a=readHeader m a := by
  have word (off : Nat) (h : off≤16) :
      readWord (stores.foldl (fun mem s => s.apply mem) m) (a+off)=readWord m (a+off) := by
    apply readBytes_same
    intro i hi
    exact byte_stable stores m a (a+off+i) (by omega) writes
  unfold readHeader
  have first := word 0 (by decide)
  simp only [Nat.add_zero] at first
  rw [first,word 8 (by decide),word 16 (by decide)]

structure SavedHeader (r : CompiledReservation bits site ops array count bytes) where
  address : Nat
  memory : Nat → UInt8
  stores : List Store
  installed : some (readHeader memory address) =
    reserveHeader r.check bits count array.stride r.align r.allocate
  writes : ∀ s ∈ stores, s.outside address

def SavedHeader.fromStores (r : CompiledReservation bits site ops array count bytes)
    (address : Nat) (memory : Nat → UInt8) (stores : List Store)
    (cap : WordStored memory address count) (ptr : WordStored memory (address+8) array.base)
    (len : WordStored memory (address+16) count) (writes : ∀ s ∈ stores, s.outside address) :
    SavedHeader r :=
  ⟨address,memory,stores,by rw [r.returned,readHeader,cap.decode,ptr.decode,len.decode],writes⟩

def SavedHeader.loaded {r : CompiledReservation bits site ops array count bytes} (s : SavedHeader r) :=
  readHeader (s.stores.foldl (fun m w => w.apply m) s.memory) s.address

theorem SavedHeader.fields {r : CompiledReservation bits site ops array count bytes} (s : SavedHeader r) :
    s.loaded=⟨count,array.base,count⟩ := by
  unfold loaded
  rw [header_stable _ _ _ s.writes]
  exact Option.some.inj (s.installed.trans r.returned)

def VecRelease (h : VecHeader) (stride : Nat) : Option (Nat × Nat × Nat) :=
  if h.capacity=0 then none else some (h.pointer,h.capacity*stride,8)

def releasedFrom (h : VecHeader) (a : CellArray) (count : Nat) (physical : Nat → Nat) : Prop :=
  finishes {a with base:=h.pointer} h.length physical ∧
    VecRelease h a.stride=(if count=0 then none else some (a.base,count*a.stride,8))

theorem SavedHeader.release {r : CompiledReservation bits site ops a count bytes} (s : SavedHeader r)
    (done : finishes a count physical) : releasedFrom s.loaded a count physical := by
  rw [s.fields]
  exact ⟨done,rfl⟩

open Aeneas Aeneas.Std CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill

theorem execution_stack_cleanup {computed : Result (TypedPlan N)} (raw : Execution computed pool limit xmss fors)
    (bits : raw.allocations.bits=64) (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (capacity : raw.jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (cover : (raw.jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors)))
    (physical : Nat → Nat) (reads : CleanupLoads raw.memory physical)
    (x : SavedHeader raw.allocations.xmssReservation) (f : SavedHeader raw.allocations.forsReservation) :
    releasedFrom f.loaded raw.out.fors fors physical ∧ releasedFrom x.loaded raw.out.xmss xmss physical := by
  obtain ⟨fd,xd⟩ := execution_drops raw bits run steps capacity cover physical reads
  exact ⟨f.release fd,x.release xd⟩

end CacheopsRust.cache.parallelSign.AppleAllocator
