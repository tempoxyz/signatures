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

def iterMut {α : Type} {n : Usize} (a : Array α n) :
    Result (core.slice.iter.IterMut α × (core.slice.iter.IterMut α → Array α n)) :=
  ok (⟨Array.to_slice a, 0⟩, fun it => Array.from_slice a it.slice)

/-- Hybrid array split_ref, for the two statically determined output lengths. -/
def splitRef {N M K : Usize} (a : Array Std.U8 N) (hsum : M.val + K.val = N.val) :
    Result ((Array Std.U8 M) × (Array Std.U8 K)) :=
  have hlen : a.val.length = N.val := a.property
  have hM : (a.val.take M.val).length = M.val := by
    rw [List.length_take, hlen]; omega
  have hK : (a.val.drop M.val).length = K.val := by
    rw [List.length_drop, hlen]; omega
  ok (Array.from (a.val.take M.val) hM, Array.from (a.val.drop M.val) hK)

/-- The matrix iterator visits seven columns for each row, low byte first. -/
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

def core.core_arch.x86.avx2._mm256_permute4x64_epi64_1 :
  CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx2._mm256_permute4x64_epi64 :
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

def core.core_arch.x86.avx512bw._mm_maskz_loadu_epi8 :
  Std.U16 → ConstRawPtr Std.I8 → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512bw._mm_test_epi8_mask :
  CoreArch.core.core_arch.x86.__m128i → CoreArch.core.core_arch.x86.__m128i
    → Result Std.U16 :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_setr_epi32 :
  Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 →
    Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 →
    Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_maskz_compress_epi32 :
  Std.U16 → CoreArch.core.core_arch.x86.__m512i → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm256_maskz_compress_epi32 :
  Std.U8 → CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_srlv_epi32 :
  CoreArch.core.core_arch.x86.__m512i → CoreArch.core.core_arch.x86.__m512i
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

def core.core_arch.x86.avx512f._mm512_inserti32x4 :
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

def core.core_arch.x86.sse2._mm_madd_epi16 :
  CoreArch.core.core_arch.x86.__m128i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ => fail .panic

def core.core_arch.x86.sse2._mm_set1_epi32 :
  Std.I32 → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ => fail .panic

def core.core_arch.x86.sse2._mm_set1_epi16 :
  Std.I16 → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ => fail .panic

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

def core.core_arch.x86.sse2._mm_storel_epi64 :
  MutRawPtr CoreArch.core.core_arch.x86.__m128i →
    CoreArch.core.core_arch.x86.__m128i → Result Unit :=
  fun _ _ => fail .panic

def core.core_arch.x86.sse2._mm_packus_epi16 :
  CoreArch.core.core_arch.x86.__m128i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ => fail .panic

def core.core_arch.x86.ssse3._mm_shuffle_epi8 :
  CoreArch.core.core_arch.x86.__m128i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ => fail .panic

def core.core_arch.x86.ssse3._mm_maddubs_epi16 :
  CoreArch.core.core_arch.x86.__m128i → CoreArch.core.core_arch.x86.__m128i
    → Result CoreArch.core.core_arch.x86.__m128i :=
  fun _ _ => fail .panic

def Array__m512i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m512i 8#usize → Result
    core.array.iter.IntoIter_4 :=
  fun a => ok a.val

def Array__m256i4.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 4#usize → Result
    core.array.iter.IntoIter_2 :=
  fun a => ok a.val

def Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 8#usize → Result
    core.array.iter.IntoIter :=
  fun a => ok a.val

def hybrid_array.Array_9BoolUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.as_ptr :
  Array Bool 256#usize → Result (ConstRawPtr Bool) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstBool.add :
  ConstRawPtr Bool → Std.Usize → Result (ConstRawPtr Bool) :=
  fun _ _ => fail .panic

def core.ptr.const_ptr.RawPtrConstBool.cast :
  ConstRawPtr Bool → Result (ConstRawPtr CoreArch.core.core_arch.x86.__m128i) :=
  fun _ => fail .panic

def core.slice.SliceI32.as_ptr :
  Slice Std.I32 → Result (ConstRawPtr Std.I32) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstI32.cast :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def hybrid_array.Array_6ElemBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.as_ptr :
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

def hybrid_array.from_fn.Array_58U64UInt_11UTermB1.from_fn :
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

def core.fmt.Arguments.from_str_nonconst :
  Str → Result core.fmt.Arguments :=
  core.fmt.Arguments.from_str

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

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_3 :
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut
    Std.U8) → Result ((Option (Std.Usize × (Slice Std.U8))) ×
    (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut
    Std.U8)) × (core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.ChunksExactMut Std.U8) → Option (Std.Usize × (Slice
    Std.U8)) → core.iter.adapters.enumerate.Enumerate
    (core.slice.iter.ChunksExactMut Std.U8))) :=
  fun e => do
    let (block, it, put) ← core.slice.iter.IteratorChunksExactMut.next e.iter
    let restore := fun (future : core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.ChunksExactMut U8)) (v : Option (Usize × Slice U8)) =>
      {future with iter := put future.iter (v.map Prod.snd)}
    match block with
    | none => ok (none, e, restore)
    | some s => ok (some (e.count,s), ⟨it,e.count.wrapping_add 1#usize⟩, restore)

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_2 :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_4 → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m512i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_4)) :=
  enumerateList

def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.filter.Filter → Result ((Option Std.Usize) ×
    core.iter.adapters.filter.Filter) :=
  nextList

def core.iter.adapters.filter.Filter_1.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.filter.Filter_1 → Result ((Option Std.Usize) ×
    core.iter.adapters.filter.Filter_1) :=
  nextList

def core.iter.adapters.filter.Filter_2.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.filter.Filter_2 → Result ((Option Std.Usize) ×
    core.iter.adapters.filter.Filter_2) :=
  nextList

def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.flatten.FlatMap → Result ((Option (Array Std.U8
    2#usize)) × core.iter.adapters.flatten.FlatMap) :=
  nextList

def core.iter.adapters.flatten.FlatMap_1.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.flatten.FlatMap_1 → Result ((Option (Array Std.U8
    2#usize)) × core.iter.adapters.flatten.FlatMap_1) :=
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

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_3 :
  core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_3 → Result ((Option (Std.Usize × Std.U8)) ×
    (core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_3)) :=
  fun z =>
    let i := z.fst.start
    ok (z.snd.head?.map (i, ·), ⟨⟨i.wrapping_add 1#usize⟩, z.snd.drop 1⟩)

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

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_2 :
  core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_3 → Result (core.iter.adapters.zip.Zip
    (core.ops.range.RangeFrom Std.Usize) core.array.iter.IntoIter_3) :=
  ok

def core.iter.adapters.flatten.FlatMap_1.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.flatten.FlatMap_1 → Result
    core.iter.adapters.flatten.FlatMap_1 :=
  ok

def core.iter.traits.iterator.Iterator.zip_into_iter_2.default :
  core.ops.range.RangeFrom Std.Usize → Array Std.U8 2#usize → Result
    (core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.Usize)
    core.array.iter.IntoIter_3) :=
  fun r a => ok ⟨r, a.val⟩

def core.iter.traits.iterator.Iterator.zip_into_iter.default :
  core.slice.iter.IterMut module_lattice.algebra.Elem → Array Std.U32 8#usize
    → Result ((core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_1 →
    core.slice.iter.IterMut module_lattice.algebra.Elem)) :=
  fun it a => ok (⟨it, a.val⟩, fun z => z.fst)

def core.iter.traits.iterator.Iterator.zip_into_iter_1.default :
  core.slice.iter.Iter Std.U64 → core.slice.iter.ChunksExactMut Std.U8 →
    Result ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.slice.iter.ChunksExactMut Std.U8) × (core.slice.iter.ChunksExactMut
    Std.U8 → core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → core.slice.iter.ChunksExactMut
    Std.U8)) :=
  fun it c => ok (⟨it, c⟩, fun z => z.snd, fun _ z => z.snd)

def core.iter.traits.iterator.Iterator.filter.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.verify_chunk.closure_1 → Result
    core.iter.adapters.filter.Filter :=
  fun _ _ => fail .panic

def core.iter.traits.iterator.Iterator.filter_1.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.verify_chunk.closure_2_1 → Result
    core.iter.adapters.filter.Filter_1 :=
  fun _ _ => fail .panic

def core.iter.traits.iterator.Iterator.filter_2.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.verify_chunk.closure_3_2 → Result
    core.iter.adapters.filter.Filter_2 :=
  fun _ _ => fail .panic

def core.iter.traits.iterator.Iterator.flat_map.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.sampling.parallel.matrix_nonces.closure_1 → Result
    core.iter.adapters.flatten.FlatMap :=
  fun r _ => ok (matrixNonces r)

def core.iter.traits.iterator.Iterator.flat_map_1.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.sampling.parallel.matrix_nonces.closure_3 → Result
    core.iter.adapters.flatten.FlatMap_1 :=
  fun r _ => ok (matrixNonces r)

def core.iter.traits.iterator.Iterator.flatten.default :
  core.slice.iter.Iter (Option (Array Std.U8 2#usize)) → Result
    core.iter.adapters.flatten.Flatten :=
  fun it => ok ((it.slice.val.drop it.i).filterMap id)

def core.iter.traits.iterator.Iterator.collect_from_iter.default :
  core.iter.adapters.map.Map (core.iter.adapters.zip.Zip (core.slice.iter.Iter
    module_lattice.algebra.Elem) (core.slice.iter.Iter
    module_lattice.algebra.Elem))
    module_lattice.algebra.SubSharedNttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0SharedNttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.sub.closure
    → Result (Array module_lattice.algebra.Elem 256#usize) :=
  fun m => do
    let a := m.iter.fst
    let b := m.iter.snd
    let xs := (a.slice.val.drop a.i).zipWith (fun x y =>
      let d := x.wrapping_sub y
      if x < y then d.wrapping_add 8380417#u32 else d) (b.slice.val.drop b.i)
    if h : xs.length = (256#usize).val then ok (Array.from xs h) else fail .panic

def core.iter.traits.iterator.Iterator.all.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.message_hashes.closure_2 → Result (Bool ×
    (core.ops.range.Range Std.Usize)) :=
  fun _ _ => fail .panic

def core.iter.traits.iterator.Iterator.all_1.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.message_hashes.closure_3_1 → Result (Bool ×
    (core.ops.range.Range Std.Usize)) :=
  fun _ _ => fail .panic

def core.iter.traits.iterator.Iterator.all_2.default :
  core.ops.range.Range Std.Usize →
    ml_dsa.verifying.batch.message_hashes.closure_4_2 → Result (Bool ×
    (core.ops.range.Range Std.Usize)) :=
  fun _ _ => fail .panic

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

def core.option.Option.Insts.CoreCmpPartialEqOptionSharedSliceU8.eq :
  Option (Slice Std.U8) → Option (Slice Std.U8) → Result Bool :=
  fun a b => ok (a.map Slice.val == b.map Slice.val)

def core.ptr.const_ptr.RawPtrConstI8.cast :
  ConstRawPtr Std.I8 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstI32.cast_1 :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast_1 :
  ConstRawPtr Std.U8 → Result (ConstRawPtr Std.I8) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast_2 :
  ConstRawPtr Std.U8 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast :
  ConstRawPtr Std.U8 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m128i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstNttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.cast :
  ConstRawPtr module_lattice.algebra.NttPolynomial → Result (ConstRawPtr
    (Array (Array Std.I32 16#usize) 16#usize)) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.add :
  ConstRawPtr Std.U8 → Std.Usize → Result (ConstRawPtr Std.U8) :=
  fun _ _ => fail .panic

def core.ptr.const_ptr.RawPtrConst__m512i.add :
  ConstRawPtr CoreArch.core.core_arch.x86.__m512i → Std.Usize → Result
    (ConstRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ _ => fail .panic

def core.ptr.write_unaligned :
  MutRawPtr Std.U32 → Std.U32 → Result Unit :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutI32.cast :
  MutRawPtr Std.I32 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast_1 :
  MutRawPtr Std.U8 → Result (MutRawPtr Std.U32) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast_2 :
  MutRawPtr Std.U8 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast :
  MutRawPtr Std.U8 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m128i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_2 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayU8192.cast :
  MutRawPtr (Array Std.U8 192#usize) → Result (MutRawPtr Std.U8) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayArrayU81928.cast :
  MutRawPtr (Array (Array Std.U8 192#usize) 8#usize) → Result (MutRawPtr
    (Array Std.U8 192#usize)) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayElemBaseField16.cast :
  MutRawPtr (Array module_lattice.algebra.Elem 16#usize) → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast_3 :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr Std.I32) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast_1 :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr (Array
    module_lattice.algebra.Elem 16#usize)) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast_2 :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMut__m512i.cast_const :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutI32.add :
  MutRawPtr Std.I32 → Std.Usize → Result (MutRawPtr Std.I32) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.add :
  MutRawPtr Std.U8 → Std.Usize → Result (MutRawPtr Std.U8) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayU8192.add :
  MutRawPtr (Array Std.U8 192#usize) → Std.Usize → Result (MutRawPtr (Array
    Std.U8 192#usize)) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutArrayElemBaseField16.add :
  MutRawPtr (Array module_lattice.algebra.Elem 16#usize) → Std.Usize →
    Result (MutRawPtr (Array module_lattice.algebra.Elem 16#usize)) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.add :
  MutRawPtr module_lattice.algebra.Elem → Std.Usize → Result (MutRawPtr
    module_lattice.algebra.Elem) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMut__m512i.add :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i → Std.Usize → Result
    (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.all :
  core.slice.iter.Iter Std.Usize →
    ml_dsa.verifying.batch.sample_in_ball_batch.closure_5 → Result (Bool ×
    (core.slice.iter.Iter Std.Usize)) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.all_1 :
  core.slice.iter.Iter Std.Usize →
    ml_dsa.verifying.batch.sample_in_ball_batch.closure_6 → Result (Bool ×
    (core.slice.iter.Iter Std.Usize)) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.all_2 :
  core.slice.iter.Iter Std.Usize →
    ml_dsa.verifying.batch.sample_in_ball_batch.closure_7 → Result (Bool ×
    (core.slice.iter.Iter Std.Usize)) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold :
  core.slice.iter.Iter module_lattice.algebra.Elem → Std.U32 →
    ml_dsa.encode.unpack_bounded.closure → Result Std.U32 :=
  fun it start bound =>
    ok ((it.slice.val.drop it.i).foldl (fun acc x => acc ||| U32.wrapping_sub bound x) start)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.position :
  core.slice.iter.Iter (Option (Slice Std.U8)) →
    ml_dsa.verifying.batch.verify_chunk.closure_4_3 → Result ((Option
    Std.Usize) × (core.slice.iter.Iter (Option (Slice Std.U8)))) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.position_1 :
  core.slice.iter.Iter (Option (Slice Std.U8)) →
    ml_dsa.verifying.batch.verify_chunk.closure_7_3 → Result ((Option
    Std.Usize) × (core.slice.iter.Iter (Option (Slice Std.U8)))) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.position_2 :
  core.slice.iter.Iter (Option (Slice Std.U8)) →
    ml_dsa.verifying.batch.verify_chunk.closure_10_3 → Result ((Option
    Std.Usize) × (core.slice.iter.Iter (Option (Slice Std.U8)))) :=
  fun _ _ => fail .panic

def core.slice.SliceI8.as_ptr :
  Slice Std.I8 → Result (ConstRawPtr Std.I8) :=
  fun _ => fail .panic

def core.slice.SliceU8.as_ptr :
  Slice Std.U8 → Result (ConstRawPtr Std.U8) :=
  fun _ => fail .panic

def core.slice.SliceNttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.as_ptr :
  Slice module_lattice.algebra.NttPolynomial → Result (ConstRawPtr
    module_lattice.algebra.NttPolynomial) :=
  fun _ => fail .panic

def core.slice.SliceU8.as_mut_ptr :
  Slice Std.U8 → Result ((MutRawPtr Std.U8) × (Slice Std.U8)) :=
  fun _ => fail .panic

def core.slice.SliceU64.as_mut_ptr :
  Slice Std.U64 → Result ((MutRawPtr Std.U64) × (Slice Std.U64)) :=
  fun _ => fail .panic

def core.slice.SliceElemBaseField.as_mut_ptr :
  Slice module_lattice.algebra.Elem → Result ((MutRawPtr
    module_lattice.algebra.Elem) × (Slice module_lattice.algebra.Elem)) :=
  fun _ => fail .panic

def core.slice.raw.from_raw_parts :
  ConstRawPtr (Array (Array Std.I32 16#usize) 16#usize) → Std.Usize →
    Result (Slice (Array (Array Std.I32 16#usize) 16#usize)) :=
  fun _ _ => fail .panic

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

def hybrid_array.from_fn.Array_44UsizeUInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_7_2 → Result (Array Std.Usize
    1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_44UsizeUInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_6_1 → Result (Array
    Std.Usize 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_44UsizeUInt_11UTermB1.from_fn_2 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_5
    → Result (Array Std.Usize 1#usize) :=
  counts

def hybrid_array.from_fn.Array_44UsizeUInt_11UTermB1.from_fn_3 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_5
    → Result (Array Std.Usize 1#usize) :=
  counts

def hybrid_array.from_fn.Array_35UsizeUInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_6_1 → Result (Array Std.Usize
    4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_35UsizeUInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_5_1 → Result (Array
    Std.Usize 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_35UsizeUInt_22UInt_10UInt_11UTermB1B0B0.from_fn_2 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_4
    → Result (Array Std.Usize 4#usize) :=
  counts

def hybrid_array.from_fn.Array_35UsizeUInt_22UInt_10UInt_11UTermB1B0B0.from_fn_3 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_4
    → Result (Array Std.Usize 4#usize) :=
  counts

def hybrid_array.from_fn.Array_26UsizeUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_5 → Result (Array Std.Usize
    8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_26UsizeUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_4 → Result (Array
    Std.Usize 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_26UsizeUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_2 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_3
    → Result (Array Std.Usize 8#usize) :=
  counts

def hybrid_array.from_fn.Array_26UsizeUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_3 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_3
    → Result (Array Std.Usize 8#usize) :=
  counts

def hybrid_array.from_fn.Array_45BoolUInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_13 → Result (Array Bool
    1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_36BoolUInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_12 → Result (Array Bool
    4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_27BoolUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_11 → Result (Array Bool
    8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_60ArrayU88UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_5_2 → Result (Array
    (Array Std.U8 8#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_54ArrayU88UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_4_1 → Result (Array
    (Array Std.U8 8#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_48ArrayU88UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_3 → Result (Array
    (Array Std.U8 8#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_59ArrayU8136UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_3_2 → Result (Array
    (Array Std.U8 136#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_59ArrayU8136UInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.ParShake256_2Backend.new.closure_1 → Result (Array
    (Array Std.U8 136#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_53ArrayU8136UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_2_1 → Result (Array
    (Array Std.U8 136#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_53ArrayU8136UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ParShake256_1Avx2Backend.new.closure_1 → Result
    (Array (Array Std.U8 136#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_47ArrayU8136UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_1 → Result (Array
    (Array Std.U8 136#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_47ArrayU8136UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ParShake256Avx512Backend.new.closure_1 → Result
    (Array (Array Std.U8 136#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_61ArrayU644UInt_11UTermB1.from_fn :
  ml_dsa.sampling.parallel.expand_a_multi_rho_rows.closure_2_2 → Result
    (Array (Array Std.U64 4#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_55ArrayU644UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_a_multi_rho_rows.closure_1_1 → Result
    (Array (Array Std.U64 4#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_49ArrayU644UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_a_multi_rho_rows.closure → Result (Array
    (Array Std.U64 4#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_66ArrayU6425UInt_11UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.from_fn.Array_39PolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_4_2 → Result (Array
    module_lattice.algebra.Polynomial 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_30PolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_3_1 → Result (Array
    module_lattice.algebra.Polynomial 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_8PolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.sample_in_ball_batch.closure_2 → Result (Array
    module_lattice.algebra.Polynomial 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_15MaybeBox_2NttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.algebra.NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1.from_fn.closure
    → Result ((Array module_lattice.maybe_box.MaybeBox_2 8#usize) ×
    ml_dsa.algebra.NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1.from_fn.closure) :=
  fun f => ok (Array.repeat 8#usize ⟨Array.repeat 7#usize (Array.repeat 256#usize 0#u32)⟩, f)

def hybrid_array.from_fn.Array_42NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure_3 → Result (Array
    module_lattice.algebra.NttPolynomial 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_42NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure_3 → Result (Array
    module_lattice.algebra.NttPolynomial 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_33NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure_2 → Result (Array
    module_lattice.algebra.NttPolynomial 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_33NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure_2 → Result (Array
    module_lattice.algebra.NttPolynomial 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_16NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure_1 → Result (Array
    module_lattice.algebra.NttPolynomial 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_16NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure_1 → Result (Array
    module_lattice.algebra.NttPolynomial 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_37OptionSignatureMlDsa87UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_2_2 → Result (Array (Option
    ml_dsa.Signature) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_28OptionSignatureMlDsa87UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_1_1 → Result (Array (Option
    ml_dsa.Signature) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_21OptionSignatureMlDsa87UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure → Result (Array (Option
    ml_dsa.Signature) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_38ArrayU864UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_12_1 → Result (Array (Array
    Std.U8 64#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_38ArrayU864UInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.message_hashes.closure_3_2 → Result (Array (Array
    Std.U8 64#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_38ArrayU864UInt_11UTermB1.from_fn_2 :
  ml_dsa.verifying.batch.message_hashes.closure_5_2 → Result (Array (Array
    Std.U8 64#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_29ArrayU864UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_11_1 → Result (Array (Array
    Std.U8 64#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_29ArrayU864UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.message_hashes.closure_2_1 → Result (Array (Array
    Std.U8 64#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_29ArrayU864UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_2 :
  ml_dsa.verifying.batch.message_hashes.closure_4_1 → Result (Array (Array
    Std.U8 64#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_22ArrayU864UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_10 → Result (Array (Array
    Std.U8 64#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_22ArrayU864UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.message_hashes.closure_1 → Result (Array (Array
    Std.U8 64#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_22ArrayU864UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_2 :
  ml_dsa.verifying.batch.message_hashes.closure_3 → Result (Array (Array
    Std.U8 64#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_6ElemBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.from_fn :
  module_lattice.montgomery.canonicalize.closure_1 → Result (Array
    module_lattice.algebra.Elem 256#usize) :=
  fun env => Mono.array_from_fn_mut 256#usize (fun (p : module_lattice.montgomery.canonicalize.closure_1) i => do
    let a ← Array.index_usize p.1 i
    let mask ← Array.index_usize p.2.1 i
    ok (⟨(a.wrapping_add (mask &&& p.2.2)).bv⟩, p)) env

def hybrid_array.from_fn.Array_40ArrayU81024UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_5_2 → Result (Array (Array
    Std.U8 1024#usize) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_31ArrayU81024UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_4_1 → Result (Array (Array
    Std.U8 1024#usize) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_23ArrayU81024UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_3 → Result (Array (Array Std.U8
    1024#usize) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_41OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure_2_1 → Result (Array (Option
    module_lattice.algebra.NttVector) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_41OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure_2_1 → Result
    (Array (Option module_lattice.algebra.NttVector) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_32OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure_1_1 → Result (Array (Option
    module_lattice.algebra.NttVector) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_32OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure_1_1 → Result
    (Array (Option module_lattice.algebra.NttVector) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_24OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.ntt_batch.closure → Result (Array (Option
    module_lattice.algebra.NttVector) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_24OptionNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.ntt_batch.ntt_batch_avx512.closure → Result (Array
    (Option module_lattice.algebra.NttVector) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_43OptionSharedSliceU8UInt_11UTermB1.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_6_2 → Result (Array (Option
    (Slice Std.U8)) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_43OptionSharedSliceU8UInt_11UTermB1.from_fn_1 :
  ml_dsa.verifying.batch.verify_chunk.closure_8_2 → Result (Array (Option
    (Slice Std.U8)) 1#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_34OptionSharedSliceU8UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_5_1 → Result (Array (Option
    (Slice Std.U8)) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_34OptionSharedSliceU8UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.verifying.batch.verify_chunk.closure_7_1 → Result (Array (Option
    (Slice Std.U8)) 4#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_25OptionSharedSliceU8UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.verifying.batch.verify_chunk.closure_4 → Result (Array (Option
    (Slice Std.U8)) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_25OptionSharedSliceU8UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.verifying.batch.verify_chunk.closure_6 → Result (Array (Option
    (Slice Std.U8)) 8#usize) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_65OptionArrayU82UInt_11UTermB1.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_4_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 1#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_4_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_4_1) :=
  fun env => ok (Array.make 1#usize [none], env, env)

def hybrid_array.from_fn.Array_65OptionArrayU82UInt_11UTermB1.from_fn_1 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_4_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 1#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_4_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_4_1) :=
  fun env => ok (Array.make 1#usize [none], env, env)

def hybrid_array.from_fn.Array_64OptionArrayU82UInt_22UInt_10UInt_11UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_3_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 4#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_3_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_3_1) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_64OptionArrayU82UInt_22UInt_10UInt_11UTermB1B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_3_1
    → Result ((Array (Option (Array Std.U8 2#usize)) 4#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_3_1
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_3_1) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_63OptionArrayU82UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_2
    → Result ((Array (Option (Array Std.U8 2#usize)) 8#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_2
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSchedArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08True.call_once.closure_2) :=
  fun _ => fail .panic

def hybrid_array.from_fn.Array_63OptionArrayU82UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn_1 :
  ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_2
    → Result ((Array (Option (Array Std.U8 2#usize)) 8#usize) ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_2
    ×
    ml_dsa.sampling.parallel.expand_matrix.BackendClosureCoSched_1NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1True.call_once.closure_2) :=
  fun _ => fail .panic

def hybrid_array.Array_58U64UInt_11UTermB1.as_ptr :
  Array Std.U64 1#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_52U64UInt_22UInt_10UInt_11UTermB1B0B0.as_ptr :
  Array Std.U64 4#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_46U64UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.as_ptr :
  Array Std.U64 8#usize → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def hybrid_array.Array_6ElemBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.as_mut_ptr :
  Array module_lattice.algebra.Elem 256#usize → Result ((MutRawPtr
    module_lattice.algebra.Elem) × (Array module_lattice.algebra.Elem
    256#usize)) :=
  fun _ => fail .panic

def hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UInt_11UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref :
  Array Std.U8 2592#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8
    2560#usize)) :=
  fun x => splitRef (M := 32#usize) (K := 2560#usize) x (by decide)

def hybrid_array.Array_1U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_21UInt_22UInt_10UInt_11UTermB1B0B0B1B0B0B0B0B1B0B0B1B1.split_ref :
  Array Std.U8 4627#usize → Result ((Array Std.U8 4544#usize) × (Array
    Std.U8 83#usize)) :=
  fun x => splitRef (M := 4544#usize) (K := 83#usize) x (by decide)

def hybrid_array.Array_13U8UInt_46UInt_47UInt_7UInt_8UInt_9UInt_10UInt_11UTermB1B0B1B0B0B1B1.split_ref :
  Array Std.U8 83#usize → Result ((Array Std.U8 75#usize) × (Array Std.U8
    8#usize)) :=
  fun x => splitRef (M := 75#usize) (K := 8#usize) x (by decide)

def hybrid_array.Array_17U8UInt_66UInt_67UInt_68UInt_69UInt_70UInt_71UInt_72UInt_44UInt_45UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B1B1B1B0B0B0B0B0B0.split_ref :
  Array Std.U8 4544#usize → Result ((Array Std.U8 64#usize) × (Array Std.U8
    4480#usize)) :=
  fun x => splitRef (M := 64#usize) (K := 4480#usize) x (by decide)

def hybrid_array.Array_66ArrayU6425UInt_11UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

/-- Only used beyond the width-one branch of verify_chunk. -/
def core.option.Option.is_some_and (_ : Option ml_dsa.Signature)
    (_ : Array U8 2592#usize × Slice U8 × Slice U8) : Result Bool := fail .panic

end ml_dsa_gate_a

namespace ReleaseAdapters

/-- The commitment in raw_verify_mu only flows into slices. Its ML-DSA-87
type is EncodedW1: 8 rows of 128 bytes. -/
class CommitmentShape (T : Type) (n : Usize) : Prop where
  known : True

instance {T : Type} {n : Usize} : CommitmentShape T n := ⟨trivial⟩
@[default_instance] instance : CommitmentShape U8 1024#usize := ⟨trivial⟩

/-- Each ring entry in expand_a_multi_rho_rows holds NTT vectors.
The length is fixed by the backend's lane count. -/
class RingShape (T : Type) (n : Usize) : Prop where
  known : True

instance {T : Type} {n : Usize} : RingShape T n := ⟨trivial⟩
@[default_instance] instance {n : Usize} :
    RingShape module_lattice.algebra.NttVector n := ⟨trivial⟩

instance : Mono.MonoDefault (Usize × Usize × Usize) := ⟨ok (0#usize,0#usize,0#usize)⟩

end ReleaseAdapters

namespace ml_dsa_gate_a

abbrev ml_dsa.verifying.VerifyingKeyMlDsa87.Aeneas.Std.Mono.ha_default {T : Type} {N : Usize}
    [ReleaseAdapters.CommitmentShape T N] [_root_.Aeneas.Std.Mono.MonoDefault T] :
    Result (Array T N) := _root_.Aeneas.Std.Mono.ha_default

abbrev ml_dsa.sampling.parallel.Aeneas.Std.Mono.ha_default {T : Type} {N : Usize}
    [ReleaseAdapters.RingShape T N] [_root_.Aeneas.Std.Mono.MonoDefault T] :
    Result (Array T N) := _root_.Aeneas.Std.Mono.ha_default

end ml_dsa_gate_a
