module
public import Release.Types
@[expose] public section

open Aeneas Aeneas.Std Result ml_dsa_gate_a
set_option linter.dupNamespace false

namespace ReleaseAdapters

/-- The cell is already initialized with the portable CPUID decision. -/
def loadPortable (_ : core.sync.atomic.Atomic U8) : core.sync.atomic.Ordering → Result U8
  | .Release | .AcqRel => fail .panic
  | _ => ok 0#u8

/-- Stores on this fixed-cache path must preserve the cached decision. -/
def storePortable (_ : core.sync.atomic.Atomic U8) (v : U8) :
    core.sync.atomic.Ordering → Result Unit
  | .Acquire | .AcqRel => fail .panic
  | _ => if v = 0#u8 then ok () else fail .panic

/-- The matrix iterator visits 7 columns for each row, low byte first. -/
def matrixNonces (r : core.ops.range.Range Usize) : List (Array U8 2#usize) :=
  (List.range' r.start.val (r.«end».val - r.start.val)).flatMap fun i =>
    (List.range 7).map fun j =>
      Array.make 2#usize [⟨BitVec.ofNat 8 j⟩, ⟨BitVec.ofNat 8 i⟩]

def counts {n : Usize} (active : Array (Option (Array U8 2#usize)) n) :
    Result (Array Usize n) :=
  ok (Array.from (active.val.map fun x => if x.isSome then 0#usize else 256#usize)
    (by simp [active.property]))

def enumerateList {α : Type} (it : core.iter.adapters.enumerate.Enumerate (List α)) :
    Result (Option (Usize × α) × core.iter.adapters.enumerate.Enumerate (List α)) :=
  match it.iter with
  | [] => ok (none, it)
  | x :: xs => ok (some (it.count, x), ⟨xs, it.count.wrapping_add 1#usize⟩)

def nextList {α : Type} (xs : List α) : Result (Option α × List α) :=
  ok (xs.head?, xs.drop 1)

/-- Monomorphic fold used by the two signed packing instances. -/
def rangeMask (it : core.slice.iter.Iter module_lattice.algebra.Elem) (init : U32)
    (bounds : U32 × U32) : Result U32 :=
  ok ((it.slice.val.drop it.i).foldl (fun acc x =>
    acc ||| (bounds.1.wrapping_sub x &&& x.wrapping_sub bounds.2)) init)

/-- Aeneas exposes the iterator collection, but its Map carries only a
unit capture. Interpret its three callback specializations on the remaining
rows. Check the centered range and emit least significant bytes first. -/
def packRow (width low high : Nat) (n : Usize)
    (row : module_lattice.algebra.Polynomial) : Result (Array U8 n) := do
  let zs := row.val.map fun x =>
    if x.val ≤ 4190208 then (x.val : Int) else (x.val : Int) - 8380417
  if zs.all (fun z => decide (-(low : Int) ≤ z ∧ z ≤ (high : Int))) then
    let word := zs.foldr (fun z acc => ((high : Int) - z).toNat + acc * 2^width) 0
    let bytes := (List.range n.val).map fun j => (⟨BitVec.ofNat 8 (word / 256^j)⟩ : U8)
    ok (Array.from bytes (by simp [bytes]))
  else fail .panic

def collectRows (width low high : Nat) (n r : Usize)
    (it : core.slice.iter.Iter module_lattice.algebra.Polynomial) :
    Result (Array (Array U8 n) r) := do
  let rows ← (it.slice.val.drop it.i).mapM (packRow width low high n)
  if h : rows.length = r.val then ok (Array.from rows h) else fail .panic

end ReleaseAdapters

open ReleaseAdapters
namespace ml_dsa_gate_a

def core.core_arch.x86.avx._mm256_loadu_si256 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_storeu_si256 :
  MutRawPtr CoreArch.core.core_arch.x86.__m256i →
    CoreArch.core.core_arch.x86.__m256i → Result Unit :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx._mm256_movehdup_ps :
  core.core_arch.x86.__m256 → Result core.core_arch.x86.__m256 :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_moveldup_ps :
  core.core_arch.x86.__m256 → Result core.core_arch.x86.__m256 :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_movemask_ps :
  core.core_arch.x86.__m256 → Result Std.I32 :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_setr_epi8 :
  Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 →
    Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8
    → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 →
    Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8
    → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail .panic

def core.core_arch.x86.avx._mm256_setr_epi32 :
  Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 →
    Std.I32 → Std.I32 → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ _ _ _ _ _ _ => fail .panic

def core.core_arch.x86.avx._mm256_castps_si256 :
  core.core_arch.x86.__m256 → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_castsi256_ps :
  CoreArch.core.core_arch.x86.__m256i → Result core.core_arch.x86.__m256 :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_blend_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_cmpgt_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_cvtepu8_epi32 :
  CoreArch.core.core_arch.x86.__m128i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_min_epu32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_mul_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_permutevar8x32_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_permute4x64_epi64 :
  CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_permute4x64_epi64_1 :
  CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_permute2x128_si256 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_permute2x128_si256_1 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_srai_epi32 :
  CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_srai_epi32_1 :
  CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_srlv_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_sub_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_sub_epi64 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_unpackhi_epi64 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_unpacklo_epi64 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_maskz_compress_epi32 :
  Std.U16 → CoreArch.core.core_arch.x86.__m512i → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm256_maskz_compress_epi32 :
  Std.U8 → CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_inserti32x4 :
  CoreArch.core.core_arch.x86.__m512i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_inserti32x4_1 :
  CoreArch.core.core_arch.x86.__m512i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_inserti32x4_2 :
  CoreArch.core.core_arch.x86.__m512i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_castsi128_si512 :
  CoreArch.core.core_arch.x86.__m128i → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ => fail .panic

def core.core_arch.x86.avx512f._mm512_castsi512_si256 :
  CoreArch.core.core_arch.x86.__m512i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx512f._mm256_cmplt_epu32_mask :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result Std.U8 :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_loadu_si512 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m512i → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ => fail .panic

def core.core_arch.x86.avx512f._mm512_storeu_si512 :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i →
    CoreArch.core.core_arch.x86.__m512i → Result Unit :=
  fun _ _ => fail .panic

def core.core_arch.x86.sse2._mm_setr_epi8 :
  Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 →
    Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8 → Std.I8
    → Std.I8 → Std.I8 → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail .panic

def core.core_arch.x86.sse2._mm_loadl_epi64 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m128i → Result
    CoreArch.core.core_arch.x86.__m128i :=
  fun _ => fail .panic

def core.core_arch.x86.sse2._mm_loadu_si128 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m128i → Result
    CoreArch.core.core_arch.x86.__m128i :=
  fun _ => fail .panic

def Array__m256i4.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 4#usize → Result
    core.array.iter.IntoIter_2 :=
  fun a => ok a.val

def Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 8#usize → Result
    core.array.iter.IntoIter :=
  fun a => ok a.val

def Array__m512i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m512i 8#usize → Result
    core.array.iter.IntoIter_5 :=
  fun a => ok a.val

def core.slice.SliceI32.as_ptr :
  Slice Std.I32 → Result (ConstRawPtr Std.I32) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstI32.cast :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def hybrid_array.Array_7ElemBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.as_ptr :
  Array module_lattice.algebra.Elem 256#usize → Result (ConstRawPtr
    module_lattice.algebra.Elem) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstElemBaseField.add :
  ConstRawPtr module_lattice.algebra.Elem → Std.Usize → Result (ConstRawPtr
    module_lattice.algebra.Elem) :=
  fun _ _ => fail .panic

def core.ptr.const_ptr.RawPtrConstElemBaseField.cast :
  ConstRawPtr module_lattice.algebra.Elem → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_29U64UInt_5UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_3 → Result (Array
    Std.U64 1#usize) :=
  fun p => do
    let s ← Array.index_usize p.1 0#usize
    let w ← Array.index_usize s p.2
    ok (Array.make 1#usize [w])

def core.slice.SliceU64.as_ptr :
  Slice Std.U64 → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU64.cast_1 :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU64.cast_2 :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.hint.unreachable_unchecked :
  Result Never :=
  fail .undef

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m256i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter)) :=
  enumerateList

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1 :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_2 → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m256i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_2)) :=
  enumerateList

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_2 :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_5 → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m512i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_5)) :=
  enumerateList

def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.flatten.FlatMap → Result ((Option (Array Std.U8
    2#usize)) × core.iter.adapters.flatten.FlatMap) :=
  nextList

def core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.flatten.Flatten → Result ((Option (Array Std.U8
    2#usize)) × core.iter.adapters.flatten.Flatten) :=
  nextList

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_1 :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32) → Result ((Option (Std.I32 × Std.I32))
    × (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.I32) (core.slice.iter.IterMut Std.I32) →
    Option (Std.I32 × Std.I32) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.I32) (core.slice.iter.IterMut Std.I32)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32) → Option (Std.I32 × Std.I32) →
    core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32))) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t, fun t _ => t)
    | some x =>
      let (b, ib, wb) ← core.slice.iter.IteratorIterMut.next z.snd
      ok (b.map (x, ·), ⟨ia, ib⟩,
        fun t p => { t with fst := wa t.fst (p.map Prod.fst) },
        fun t p => { t with snd := wb t.snd (p.map Prod.snd) })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1 → Result ((Option
    (module_lattice.algebra.Elem × Std.U32)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    core.array.iter.IntoIter_1) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    core.array.iter.IntoIter_1 → Option (module_lattice.algebra.Elem ×
    Std.U32) → core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1)) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t)
    | some x => ok (z.snd.head?.map (x, ·), ⟨ia, z.snd.drop 1⟩,
        fun t p => { t with fst := wa t.fst (p.map Prod.fst) })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_2 :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_3 → Result ((Option (Std.U32 × Std.U32)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_3) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_3 → Option
    (Std.U32 × Std.U32) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_3)) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t)
    | some x => ok (z.snd.head?.map (x, ·), ⟨ia, z.snd.drop 1⟩,
        fun t p => { t with fst := wa t.fst (p.map Prod.fst) })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_3 :
  core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_4 → Result ((Option (Std.Usize × Std.U8)) ×
    (core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_4)) :=
  fun z =>
    let i := z.fst.start
    ok (z.snd.head?.map (i, ·), ⟨⟨i.wrapping_add 1#usize⟩, z.snd.drop 1⟩)

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4 :
  core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → Result ((Option (Std.U64 ×
    (Slice Std.U8))) × (core.iter.adapters.zip.Zip (core.slice.iter.Iter
    Std.U64) (core.slice.iter.ChunksExactMut Std.U8)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → Option (Std.U64 × (Slice
    Std.U8)) → core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8))) :=
  fun z => do
    let (a, ia) ← core.slice.iter.IteratorSliceIter.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t, id)
    | some x =>
      let (b, ib, wb) ← core.slice.iter.IteratorChunksExactMut.next z.snd
      ok (b.map (x, ·), ⟨ia, ib⟩, fun t p => { t with snd := wb t.snd (p.map Prod.snd) }, id)

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32) → Result ((core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.I32) (core.slice.iter.IterMut Std.I32)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.I32) (core.slice.iter.IterMut Std.I32)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.I32)
    (core.slice.iter.IterMut Std.I32) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.I32) (core.slice.iter.IterMut Std.I32))) :=
  fun z => ok (z, id, id)

def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.flatten.FlatMap → Result
    core.iter.adapters.flatten.FlatMap :=
  ok

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1 :
  core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_4 → Result (core.iter.adapters.zip.Zip
    (core.ops.range.RangeFrom Std.Usize) core.array.iter.IntoIter_4) :=
  ok

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_2 :
  core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → Result
    ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8))) :=
  fun z => ok (z, id, id)

def core.iter.traits.iterator.Iterator.zip_into_iter.default :
  core.slice.iter.IterMut module_lattice.algebra.Elem → Array Std.U32 8#usize
    → Result ((core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1 →
    core.slice.iter.IterMut module_lattice.algebra.Elem)) :=
  fun it a => ok (⟨it, a.val⟩, fun z => z.fst)

def core.iter.traits.iterator.Iterator.zip_into_iter_1.default :
  core.slice.iter.IterMut Std.U32 → Array Std.U32 256#usize → Result
    ((core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_3) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_3 →
    core.slice.iter.IterMut Std.U32)) :=
  fun it a => ok (⟨it, a.val⟩, fun z => z.fst)

def core.iter.traits.iterator.Iterator.zip_into_iter_2.default :
  core.ops.range.RangeFrom Std.Usize → Array Std.U8 2#usize → Result
    (core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_4) :=
  fun r a => ok ⟨r, a.val⟩

def core.iter.traits.iterator.Iterator.zip_into_iter_3.default :
  core.slice.iter.Iter Std.U64 → core.slice.iter.ChunksExactMut Std.U8 →
    Result ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.slice.iter.ChunksExactMut Std.U8) × (core.slice.iter.ChunksExactMut
    Std.U8 → core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → core.slice.iter.ChunksExactMut
    Std.U8)) :=
  fun it c => ok (⟨it, c⟩, fun z => z.snd, fun _ z => z.snd)

def core.iter.traits.iterator.Iterator.flat_map.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.sampling.parallel.matrix_nonces.closure_1 → Result
    core.iter.adapters.flatten.FlatMap :=
  fun r _ => ok (matrixNonces r)

def core.iter.traits.iterator.Iterator.flatten.default :
  core.slice.iter.Iter (Option (Array Std.U8 2#usize)) → Result
    core.iter.adapters.flatten.Flatten :=
  fun it => ok ((it.slice.val.drop it.i).filterMap id)

def core.iter.traits.iterator.Iterator.collect_from_iter.default :
  core.iter.adapters.map.Map (core.slice.iter.Iter
    module_lattice.algebra.Polynomial)
    ml_dsa.encode.BitPackVectorBaseFieldUInt_29UInt_30UInt_5UTermB1B1B1UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_4UInt_5UTermB1B0UInt_4UInt_5UTermB1B0.pack.closure
    → Result (Array (Array Std.U8 96#usize) 7#usize) :=
  fun m => collectRows 3 2 2 96#usize 7#usize m.iter

def core.iter.traits.iterator.Iterator.collect_from_iter_1.default :
  core.iter.adapters.map.Map (core.slice.iter.Iter
    module_lattice.algebra.Polynomial)
    ml_dsa.encode.BitPackVector_1BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_4UInt_5UTermB1B0UInt_4UInt_5UTermB1B0.pack.closure
    → Result (Array (Array Std.U8 96#usize) 8#usize) :=
  fun m => collectRows 3 2 2 96#usize 8#usize m.iter

def core.iter.traits.iterator.Iterator.collect_from_iter_2.default :
  core.iter.adapters.map.Map (core.slice.iter.Iter
    module_lattice.algebra.Polynomial)
    ml_dsa.encode.BitPackVector_1BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_60UInt_61UInt_62UInt_63UInt_64UInt_65UInt_66UInt_67UInt_68UInt_29UInt_30UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1UInt_69UInt_70UInt_71UInt_72UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0.pack.closure
    → Result (Array (Array Std.U8 416#usize) 8#usize) :=
  fun m => collectRows 13 4095 4096 416#usize 8#usize m.iter

def core.iter.traits.iterator.Iterator.collect_from_iter_3.default :
  core.iter.adapters.map.Map (core.iter.adapters.zip.Zip (core.slice.iter.Iter
    module_lattice.algebra.Elem) (core.slice.iter.Iter
    module_lattice.algebra.Elem))
    module_lattice.algebra.SubSharedNttPolynomialBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0SharedNttPolynomialBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.sub.closure
    → Result (Array module_lattice.algebra.Elem 256#usize) :=
  fun m => do
    let a := m.iter.fst
    let b := m.iter.snd
    let xs := (a.slice.val.drop a.i).zipWith (fun x y =>
      let d := x.wrapping_sub y
      if x < y then d.wrapping_add 8380417#u32 else d) (b.slice.val.drop b.i)
    if h : xs.length = (256#usize).val then ok (Array.from xs h) else fail .panic

def core.mem.maybe_uninit.MaybeUninitArrayArrayU81928.uninit :
  Result core.mem.maybe_uninit.MaybeUninit :=
  fail .panic

def core.mem.maybe_uninit.MaybeUninitArrayArrayU81928.as_mut_ptr :
  core.mem.maybe_uninit.MaybeUninit → Result ((MutRawPtr (Array (Array Std.U8
    192#usize) 8#usize)) × core.mem.maybe_uninit.MaybeUninit) :=
  fun _ => fail .panic

def core.mem.maybe_uninit.MaybeUninitArrayArrayU81928.assume_init :
  core.mem.maybe_uninit.MaybeUninit → Result (Array (Array Std.U8 192#usize)
    8#usize) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstI32.cast_1 :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast_1 :
  ConstRawPtr Std.U8 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast :
  ConstRawPtr Std.U8 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m128i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.add :
  ConstRawPtr Std.U8 → Std.Usize → Result (ConstRawPtr Std.U8) :=
  fun _ _ => fail .panic

def core.ptr.const_ptr.RawPtrConst__m512i.add :
  ConstRawPtr CoreArch.core.core_arch.x86.__m512i → Std.Usize → Result
    (ConstRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast :
  MutRawPtr Std.U8 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU32.cast :
  MutRawPtr Std.U32 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_2 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayU8192.cast :
  MutRawPtr (Array Std.U8 192#usize) → Result (MutRawPtr Std.U8) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayArrayU81928.cast :
  MutRawPtr (Array (Array Std.U8 192#usize) 8#usize) → Result (MutRawPtr
    (Array Std.U8 192#usize)) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast_1 :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMut__m512i.cast_const :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.add :
  MutRawPtr Std.U8 → Std.Usize → Result (MutRawPtr Std.U8) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayU8192.add :
  MutRawPtr (Array Std.U8 192#usize) → Std.Usize → Result (MutRawPtr (Array
    Std.U8 192#usize)) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.add :
  MutRawPtr module_lattice.algebra.Elem → Std.Usize → Result (MutRawPtr
    module_lattice.algebra.Elem) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMut__m512i.add :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i → Std.Usize → Result
    (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold :
  core.slice.iter.Iter module_lattice.algebra.Elem → Std.U32 →
    ml_dsa.encode.BitPackPolynomialBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_4UInt_5UTermB1B0UInt_4UInt_5UTermB1B0.pack.closure
    → Result Std.U32 :=
  rangeMask

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold_1 :
  core.slice.iter.Iter module_lattice.algebra.Elem → Std.U32 →
    ml_dsa.encode.BitPackPolynomialBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_60UInt_61UInt_62UInt_63UInt_64UInt_65UInt_66UInt_67UInt_68UInt_29UInt_30UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1UInt_69UInt_70UInt_71UInt_72UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0.pack.closure
    → Result Std.U32 :=
  rangeMask

def core.slice.iter.ChunksMut.Insts.CoreIterTraitsIteratorIterator.nth :
  core.slice.iter.ChunksMut Std.U8 → Std.Usize → Result ((Option (Slice
    Std.U8)) × (core.slice.iter.ChunksMut Std.U8) ×
    (core.slice.iter.ChunksMut Std.U8 → Option (Slice Std.U8) →
    core.slice.iter.ChunksMut Std.U8)) :=
  fun _ _ => fail .panic

def core.slice.SliceU8.as_ptr :
  Slice Std.U8 → Result (ConstRawPtr Std.U8) :=
  fun _ => fail .panic

def core.slice.SliceU32.as_mut_ptr :
  Slice Std.U32 → Result ((MutRawPtr Std.U32) × (Slice Std.U32)) :=
  fun _ => fail .panic

def core.slice.SliceU64.as_mut_ptr :
  Slice Std.U64 → Result ((MutRawPtr Std.U64) × (Slice Std.U64)) :=
  fun _ => fail .panic

def core.slice.SliceElemBaseField.as_mut_ptr :
  Slice module_lattice.algebra.Elem → Result ((MutRawPtr
    module_lattice.algebra.Elem) × (Slice module_lattice.algebra.Elem)) :=
  fun _ => fail .panic

def core.slice.raw.from_ref :
  module_lattice.algebra.NttPolynomial → Result (Slice
    module_lattice.algebra.NttPolynomial) :=
  fun p => ok (Array.to_slice (Array.make 1#usize [p]))

def core.sync.atomic.AtomicU8.load :
  core.sync.atomic.Atomic Std.U8 → core.sync.atomic.Ordering → Result
    Std.U8 :=
  loadPortable

def core.sync.atomic.AtomicU8.store :
  core.sync.atomic.Atomic Std.U8 → Std.U8 → core.sync.atomic.Ordering →
    Result Unit :=
  storePortable

def U32.Insts.CmovCmov.cmovnz :
  Std.U32 → Std.U32 → Std.U8 → Result Std.U32 :=
  fun dst src c => ok (if c = 0#u8 then dst else src)

def hybrid_array.from_fn.Array_25UsizeUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_3
    → Result (Array Std.Usize 8#usize) :=
  counts

def hybrid_array.from_fn.Array_25UsizeUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_1 → Result (Array
    Std.Usize 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_25UsizeUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn_2 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_4_3 → Result (Array
    Std.Usize 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_28UsizeUInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_4
    → Result (Array Std.Usize 4#usize) :=
  counts

def hybrid_array.from_fn.Array_28UsizeUInt_3UInt_4UInt_5UTermB1B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_2_1 → Result (Array
    Std.Usize 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_28UsizeUInt_3UInt_4UInt_5UTermB1B0B0.from_fn_2 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_5_3 → Result (Array
    Std.Usize 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_31UsizeUInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_5
    → Result (Array Std.Usize 1#usize) :=
  counts

def hybrid_array.from_fn.Array_31UsizeUInt_5UTermB1.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_3_2 → Result (Array
    Std.Usize 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_31UsizeUInt_5UTermB1.from_fn_2 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_6_3 → Result (Array
    Std.Usize 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_32ArrayU82UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleRejBoundedTwo.call_once.closure_1
    → Result (Array (Array Std.U8 2#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_32ArrayU82UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample.BackendClosureSample_1RejBoundedFour.call_once.closure_1
    → Result (Array (Array Std.U8 2#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_33ArrayU82UInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleRejBoundedTwo.call_once.closure_2
    → Result (Array (Array Std.U8 2#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_33ArrayU82UInt_3UInt_4UInt_5UTermB1B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample.BackendClosureSample_1RejBoundedFour.call_once.closure_2
    → Result (Array (Array Std.U8 2#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_34ArrayU82UInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleRejBoundedTwo.call_once.closure_3
    → Result (Array (Array Std.U8 2#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_34ArrayU82UInt_5UTermB1.from_fn_1 :
  ml_dsa.sampling.parallel.sample.BackendClosureSample_1RejBoundedFour.call_once.closure_3
    → Result (Array (Array Std.U8 2#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_36ArrayU8136UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_3 → Result (Array
    (Array Std.U8 136#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_36ArrayU8136UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_6_1 → Result (Array
    (Array Std.U8 136#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_38ArrayU8136UInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_4_1 → Result (Array
    (Array Std.U8 136#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_38ArrayU8136UInt_3UInt_4UInt_5UTermB1B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_7_1 → Result (Array
    (Array Std.U8 136#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_40ArrayU8136UInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_5_1 → Result (Array
    (Array Std.U8 136#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_40ArrayU8136UInt_5UTermB1.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_8_1 → Result (Array
    (Array Std.U8 136#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_35ArrayU8272UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure → Result (Array (Array
    Std.U8 272#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_35ArrayU8272UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_3_3 → Result (Array
    (Array Std.U8 272#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_37ArrayU8272UInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_1_1 → Result (Array
    (Array Std.U8 272#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_37ArrayU8272UInt_3UInt_4UInt_5UTermB1B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_4_4 → Result (Array
    (Array Std.U8 272#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_39ArrayU8272UInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_2_2 → Result (Array
    (Array Std.U8 272#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_39ArrayU8272UInt_5UTermB1.from_fn_1 :
  ml_dsa.sampling.parallel.sample_by_rejection.closure_5_4 → Result (Array
    (Array Std.U8 272#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_41ArrayU6425UInt_5UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.from_fn.Array_9MaybeBox_2NttVectorBaseFieldUInt_29UInt_30UInt_5UTermB1B1B1UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.algebra.NttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1.from_fn.closure
    → Result ((Array module_lattice.maybe_box.MaybeBox_2 8#usize) ×
    ml_dsa.algebra.NttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1.from_fn.closure) :=
  fun f => ok (Array.repeat 8#usize ⟨Array.repeat 7#usize (Array.repeat 256#usize 0#u32)⟩, f)

def hybrid_array.from_fn.Array_7ElemBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn :
  module_lattice.montgomery.canonicalize.closure_1 → Result (Array
    module_lattice.algebra.Elem 256#usize) :=
  fun env => Mono.array_from_fn_mut 256#usize (fun (p : module_lattice.montgomery.canonicalize.closure_1) i => do
    let a ← Array.index_usize p.1 i
    let mask ← Array.index_usize p.2.1 i
    ok (⟨(a.wrapping_add (mask &&& p.2.2)).bv⟩, p)) env

def hybrid_array.from_fn.Array_24OptionArrayU82UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_2
    → Result ((Array (Option (Array Std.U8 2#usize)) 8#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_2
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_2) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_27OptionArrayU82UInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_3_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 4#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_3_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_3_1) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_30OptionArrayU82UInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_4_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 1#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_4_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedNttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1False.call_once.closure_4_1) :=
  fun _ => fail .panic

def hybrid_array.Array_23U64UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.as_ptr :
  Array Std.U64 8#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_26U64UInt_3UInt_4UInt_5UTermB1B0B0.as_ptr :
  Array Std.U64 4#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_29U64UInt_5UTermB1.as_ptr :
  Array Std.U64 1#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_7ElemBaseFieldUInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.as_mut_ptr :
  Array module_lattice.algebra.Elem 256#usize → Result ((MutRawPtr
    module_lattice.algebra.Elem) × (Array module_lattice.algebra.Elem
    256#usize)) :=
  fun _ => fail .panic

def hybrid_array.Array_41ArrayU6425UInt_5UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

end ml_dsa_gate_a

namespace ml_dsa_gate_a

/-- Without allocation a boxed row is a value, cloned by copying its elements. -/
instance : Mono.MonoClone module_lattice.maybe_box.MaybeBox_2 where
  clone b := ok b

/-- Recover the intermediate type-level sums erased from the chain of
hybrid-array concatenations. The backend still checks each length. -/
class ConcatSize (n m : Usize) (k : outParam Usize) : Prop where
  size : n.val + m.val = k.val

instance : ConcatSize 32#usize 32#usize 64#usize := ⟨rfl⟩
instance : ConcatSize 64#usize 64#usize 128#usize := ⟨rfl⟩
instance : ConcatSize 128#usize 672#usize 800#usize := ⟨rfl⟩
instance : ConcatSize 800#usize 768#usize 1568#usize := ⟨rfl⟩
instance : ConcatSize 1568#usize 3328#usize 4896#usize := ⟨rfl⟩
instance : ConcatSize 32#usize 2560#usize 2592#usize := ⟨rfl⟩

abbrev Aeneas.Std.Mono.ha_concat {T : Type} {N M K : Usize} [ConcatSize N M K]
    (a : Array T N) (b : Array T M) :=
  _root_.Aeneas.Std.Mono.ha_concat (K := K) a b

end ml_dsa_gate_a
