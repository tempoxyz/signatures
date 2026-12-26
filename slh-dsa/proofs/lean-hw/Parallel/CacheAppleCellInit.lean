import Parallel.CacheAppleAllocator
import Parallel.OnceRead

namespace CacheopsRust.cache.parallelSign.AppleAllocator

/-- Row indices emitted by the four-store bulk loop and single-store tail. -/
def initRows (count : Nat) : List Nat :=
  (List.range (count/4)).flatMap (fun group => (List.range 4).map (4*group+·)) ++
    (List.range (count%4)).map (4*(count/4)+·)

theorem mem_initRows (i count : Nat) : i ∈ initRows count ↔ i<count := by
  simp only [initRows,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro (⟨g,hg,l,hl,rfl⟩|⟨l,hl,rfl⟩) <;> omega
  · intro h
    by_cases bulk : i/4<count/4
    · exact Or.inl ⟨i/4,bulk,i%4,by omega,by omega⟩
    · exact Or.inr ⟨i-4*(count/4),by omega,by omega⟩

/-- The linked STR/STUR writes the little-endian 64-bit value three. -/
def initStore (start : Nat) (bytes : Nat → UInt8) (addr : Nat) : UInt8 :=
  if addr=start then 3 else if start<addr ∧ addr<start+8 then 0 else bytes addr

private theorem init_byte (rows : List Nat) (first stride row byte : Nat)
    (wide : 8≤stride) (inside : byte<8) (bytes : Nat → UInt8) :
    rows.foldl (fun m i => initStore (first+i*stride) m) bytes (first+row*stride+byte) =
      if row ∈ rows then (if byte=0 then 3 else 0) else bytes (first+row*stride+byte) := by
  induction rows generalizing bytes with
  | nil => simp
  | cons i tail ih =>
    rw [List.foldl_cons,ih]
    by_cases later : row ∈ tail
    · simp [later]
    · simp only [List.mem_cons,later,or_false,ite_false]
      by_cases same : row=i
      · subst i
        by_cases lo : byte=0
        · simp [lo,initStore]
        · simp [lo,initStore]; omega
      · simp only [same,ite_false]
        have sep : first+row*stride+byte<first+i*stride ∨
            first+i*stride+8≤first+row*stride+byte := by
          rcases lt_or_gt_of_ne same with h|h
          · have bound := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
            rw [Nat.succ_mul] at bound
            omega
          · have bound := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
            rw [Nat.succ_mul] at bound
            omega
        simp [initStore,show first+row*stride+byte≠first+i*stride by omega,
          show ¬ (first+i*stride<first+row*stride+byte ∧ first+row*stride+byte<first+i*stride+8) by omega]

/-- For any initial byte image, each initialized flag decodes to the empty
    Once state. Loads are expressed as the little-endian eight-byte sum. -/
theorem initRows_empty (count first stride row : Nat) (wide : 8≤stride)
    (live : row<count) (bytes : Nat → UInt8) :
    let m := (initRows count).foldl (fun m i => initStore (first+i*stride) m) bytes
    (List.range 8).foldl (fun n b => n+(m (first+row*stride+b)).toNat*256^b) 0 = 3 := by
  dsimp only
  have atByte (b : Nat) (h : b<8) := init_byte (initRows count) first stride row b wide h bytes
  simp only [(mem_initRows row count).2 live,ite_true] at atByte
  have low := atByte 0 (by decide)
  simp only [Nat.add_zero,ite_true] at low
  simp [List.range_succ,atByte,low]

theorem initRows_get (count base stride row : Nat) (layout : ParallelOnceRead.Layout)
    (wide : 8≤stride) (live : row<count) (bytes : Nat → UInt8) :
    let m := (initRows count).foldl (fun m i => initStore (base+layout.flag+i*stride) m) bytes
    ParallelOnceRead.getRef layout (fun off =>
      (List.range 8).foldl (fun n b => n+(m (base+off+row*stride+b)).toNat*256^b) 0) = none := by
  exact ParallelOnceRead.get_empty _ _ (initRows_empty count (base+layout.flag) stride row wide live bytes)

/-- Both constructors run in the same address space, XMSS first. -/
def initArray (a : CellArray) (n : Nat) (bytes : Nat → UInt8) : Nat → UInt8 :=
  (initRows n).foldl (fun m i => initStore (a.base+a.layout.flag+i*a.stride) m) bytes

private theorem untouched (rows : List Nat) (first stride addr : Nat)
    (outside : ∀ i ∈ rows, addr<first+i*stride ∨ first+i*stride+8≤addr)
    (bytes : Nat → UInt8) :
    rows.foldl (fun m i => initStore (first+i*stride) m) bytes addr=bytes addr := by
  induction rows generalizing bytes with
  | nil => rfl
  | cons i tail ih =>
    rw [List.foldl_cons,ih (fun j h => outside j (List.mem_cons_of_mem _ h))]
    have h := outside i List.mem_cons_self
    simp [initStore,show addr≠first+i*stride by omega,
      show ¬ (first+i*stride<addr ∧ addr<first+i*stride+8) by omega]

theorem captured_init_bytes (r : CapturedReservations x f out)
    (xWidth : out.xmss.layout.flagBytes=8) (fWidth : out.fors.layout.flagBytes=8)
    (bytes : Nat → UInt8) :
    let m := initArray out.fors f (initArray out.xmss x bytes)
    (∀ i<x, ∀ b<8, m (out.xmss.base+out.xmss.layout.flag+i*out.xmss.stride+b) =
      if b=0 then 3 else 0) ∧
    (∀ i<f, ∀ b<8, m (out.fors.base+out.fors.layout.flag+i*out.fors.stride+b) =
      if b=0 then 3 else 0) := by
  have xFits := r.geometry.xmssValid.2.2.1
  have fFits := r.geometry.forsValid.2.2.1
  rw [xWidth] at xFits
  rw [fWidth] at fFits
  dsimp only
  constructor
  · intro i hi b hb
    unfold initArray
    rw [untouched]
    · simpa [(mem_initRows i x).2 hi] using
        init_byte (initRows x) (out.xmss.base+out.xmss.layout.flag) out.xmss.stride i b (by omega) hb bytes
    · intro j hj
      have jf := (mem_initRows j f).1 hj
      have xb := Nat.mul_le_mul_right out.xmss.stride (Nat.succ_le_of_lt hi)
      have fb := Nat.mul_le_mul_right out.fors.stride (Nat.succ_le_of_lt jf)
      rw [Nat.succ_mul] at xb fb
      rcases r.geometry.arraysDisjoint with zero|zero|before|after <;> omega
  · intro i hi b hb
    simpa [initArray,(mem_initRows i f).2 hi] using
      init_byte (initRows f) (out.fors.base+out.fors.layout.flag) out.fors.stride i b
        (by omega) hb (initArray out.xmss x bytes)

end CacheopsRust.cache.parallelSign.AppleAllocator
