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

def enumerateList {α : Type} (it : core.iter.adapters.enumerate.Enumerate (List α)) :
    Result (Option (Usize × α) × core.iter.adapters.enumerate.Enumerate (List α)) :=
  match it.iter with
  | [] => ok (none, it)
  | x :: xs => ok (some (it.count, x), ⟨xs, it.count.wrapping_add 1#usize⟩)

/-- Monomorphic fold used by the signed packing instance. -/
def rangeMask (it : core.slice.iter.Iter module_lattice.algebra.Elem) (init : U32)
    (bounds : U32 × U32) : Result U32 :=
  ok ((it.slice.val.drop it.i).foldl (fun acc x =>
    acc ||| (bounds.1.wrapping_sub x &&& x.wrapping_sub bounds.2)) init)

/-- Aeneas exposes the iterator collection, but its Map carries only a
unit capture. Interpret the packing callback on the remaining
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

def collectRows (width low high : Nat) (n : Usize)
    (it : core.slice.iter.Iter module_lattice.algebra.Polynomial) :
    Result (Array (Array U8 n) 7#usize) := do
  let rows ← (it.slice.val.drop it.i).mapM (packRow width low high n)
  if h : rows.length = (7#usize).val then ok (Array.from rows h) else fail .panic


/-- The outer hint map retains the low and high vectors, not a Lean callback. -/
def hintRow (low high : module_lattice.algebra.Polynomial) : Result (Array Bool 256#usize) :=
  Mono.array_from_fn_mut 256#usize (fun (rows : module_lattice.algebra.Polynomial ×
      module_lattice.algebra.Polynomial) i => do
    let x ← Array.index_usize rows.1 i
    let w ← Array.index_usize rows.2 i
    let outside := (261888#u32).wrapping_sub x &&& x.wrapping_sub 8118529#u32
    let edge := (x ^^^ 8118529#u32).wrapping_sub 1#u32 &&& (0#u32).wrapping_sub w
    ok ((outside ||| edge).bv.getLsbD 31, rows)) (low, high)

def nonceRows (n : Usize) (env : Usize × U16 × Usize) :
    Result (Array (Array U8 2#usize) n) :=
  Mono.array_from_fn_mut n (fun (e : Usize × U16 × Usize) i => do
    let x := if i < e.1 then e.2.1.val + e.2.2.val + i.val else 0
    ok (Array.make 2#usize [(⟨BitVec.ofNat 8 x⟩ : U8), ⟨BitVec.ofNat 8 (x / 256)⟩], e)) env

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

def core.core_arch.x86.avx2._mm256_min_epu32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx2._mm256_mul_epi32 :
  CoreArch.core.core_arch.x86.__m256i → CoreArch.core.core_arch.x86.__m256i
    → Result CoreArch.core.core_arch.x86.__m256i :=
  fun _ _ => fail .panic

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

def core.core_arch.x86.avx512f._mm512_setr_epi32 :
  Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 →
    Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Std.I32 →
    Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_srlv_epi32 :
  CoreArch.core.core_arch.x86.__m512i → CoreArch.core.core_arch.x86.__m512i
    → Result CoreArch.core.core_arch.x86.__m512i :=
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

def ArrayU32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array Std.U32 256#usize → Result core.array.iter.IntoIter_1 :=
  fun a => ok a.val

def Array__m256i4.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 4#usize → Result
    core.array.iter.IntoIter_3 :=
  fun a => ok a.val

def Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  Array CoreArch.core.core_arch.x86.__m256i 8#usize → Result
    core.array.iter.IntoIter :=
  fun a => ok a.val

def core.num.U32.wrapping_neg :
  Std.U32 → Result Std.U32 :=
  fun x => ok ((0#u32).wrapping_sub x)

def core.slice.SliceI32.as_ptr :
  Slice Std.I32 → Result (ConstRawPtr Std.I32) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstI32.cast :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def hybrid_array.Array_11ElemBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.as_ptr :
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

def hybrid_array.from_fn.Array_25U64UInt_5UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_3 → Result (Array
    Std.U64 1#usize) :=
  fun p => do
    let s ← Array.index_usize p.1 0#usize
    let w ← Array.index_usize s p.2
    ok (Array.make 1#usize [w])

def core.slice.SliceU64.as_ptr :
  Slice Std.U64 → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU64.cast_2 :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU64.cast_1 :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.hint.unreachable_unchecked :
  Result Never :=
  fail .panic

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m256i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter)) :=
  enumerateList

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1 :
  core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_3 → Result
    ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m256i)) ×
    (core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter_3)) :=
  enumerateList

def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count :
  core.iter.adapters.filter.Filter → Result Std.Usize :=
  fun l => UScalar.tryMk .Usize l.length

def core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive Std.U16) →
    Result ((Option Std.U16) × (core.iter.adapters.step_by.StepBy
    (core.ops.range.RangeInclusive Std.U16))) :=
  fun it =>
    let r := it.iter
    if r.exhausted || r.start > r.«end» then ok (none, it)
    else
      let n := r.start.val + it.step_by.val
      let next := if n > r.«end».val then { r with exhausted := true }
                  else { r with start := ⟨BitVec.ofNat 16 n⟩ }
      ok (some r.start, { it with iter := next })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) → Result ((Option
    (module_lattice.algebra.Polynomial × module_lattice.algebra.Polynomial))
    × (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial) → Option
    (module_lattice.algebra.Polynomial × module_lattice.algebra.Polynomial)
    → core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial) → Option
    (module_lattice.algebra.Polynomial × module_lattice.algebra.Polynomial)
    → core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial))) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t, fun t _ => t)
    | some x =>
      let (b, ib, wb) ← core.slice.iter.IteratorIterMut.next z.snd
      ok (b.map (x, ·), ⟨ia, ib⟩,
        fun t p => { t with fst := wa t.fst (p.map Prod.fst) },
        fun t p => { t with snd := wb t.snd (p.map Prod.snd) })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4 :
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

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_1 :
  core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1) → Result ((Option
    ((module_lattice.algebra.Elem × module_lattice.algebra.Elem) × (Std.U32
    × Std.U32))) × (core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1)) × (core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1) → Option
    ((module_lattice.algebra.Elem × module_lattice.algebra.Elem) × (Std.U32
    × Std.U32)) → core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1)) × (core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1) → Option
    ((module_lattice.algebra.Elem × module_lattice.algebra.Elem) × (Std.U32
    × Std.U32)) → core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1))) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst.fst
    match a with
    | none => ok (none, ⟨⟨ia, z.fst.snd⟩, z.snd⟩, fun t _ => t, fun t _ => t)
    | some x =>
      let (b, ib, wb) ← core.slice.iter.IteratorIterMut.next z.fst.snd
      let c := z.snd
      let q := b.bind fun y => c.fst.head?.bind fun u => c.snd.head?.map fun v => ((x, y), u, v)
      let rest := if b.isSome then core.iter.adapters.zip.Zip.mk (c.fst.drop 1) (c.snd.drop 1) else c
      ok (q, ⟨⟨ia, ib⟩, rest⟩,
        fun t p => { t with fst := { t.fst with fst := wa t.fst.fst (p.map fun v => v.1.1) } },
        fun t p => { t with fst := { t.fst with snd := wb t.fst.snd (p.map fun v => v.1.2) } })

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_3 :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_2 → Result ((Option
    (module_lattice.algebra.Elem × Std.U32)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    core.array.iter.IntoIter_2) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    core.array.iter.IntoIter_2 → Option (module_lattice.algebra.Elem ×
    Std.U32) → core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_2)) :=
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

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_5 :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_1 → Result ((Option (Std.U32 × Std.U32)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_1) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_1 → Option
    (Std.U32 × Std.U32) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_1)) :=
  fun z => do
    let (a, ia, wa) ← core.slice.iter.IteratorIterMut.next z.fst
    match a with
    | none => ok (none, ⟨ia, z.snd⟩, fun t _ => t)
    | some x => ok (z.snd.head?.map (x, ·), ⟨ia, z.snd.drop 1⟩,
        fun t p => { t with fst := wa t.fst (p.map Prod.fst) })

def core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive Std.U16) →
    Result (core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive
    Std.U16)) :=
  ok

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) → Result ((core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) (core.slice.iter.IterMut
    module_lattice.algebra.Polynomial) → core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial)
    (core.slice.iter.IterMut module_lattice.algebra.Polynomial))) :=
  fun z => ok (z, id, id)

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1 :
  core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1) → Result ((core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1)) ×
    (core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1) → core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1)) ×
    (core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1) → core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1))) :=
  fun z => ok (z, id, id)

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

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_3 :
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

def core.iter.traits.iterator.Iterator.zip_into_iter_1.default :
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem) → core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1 → Result
    ((core.iter.adapters.zip.Zip (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut module_lattice.algebra.Elem)
    (core.slice.iter.IterMut module_lattice.algebra.Elem))
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1)) × (core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1) →
    core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) × (core.iter.adapters.zip.Zip
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem)) (core.iter.adapters.zip.Zip
    core.array.iter.IntoIter_1 core.array.iter.IntoIter_1) →
    core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) (core.slice.iter.IterMut
    module_lattice.algebra.Elem))) :=
  fun z b => ok (⟨z, b⟩, fun t => t.fst, fun t => t.fst)

def core.iter.traits.iterator.Iterator.zip_into_iter_3.default :
  core.slice.iter.IterMut module_lattice.algebra.Elem → Array Std.U32 8#usize
    → Result ((core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_2) ×
    (core.iter.adapters.zip.Zip (core.slice.iter.IterMut
    module_lattice.algebra.Elem) core.array.iter.IntoIter_2 →
    core.slice.iter.IterMut module_lattice.algebra.Elem)) :=
  fun it a => ok (⟨it, a.val⟩, fun z => z.fst)

def core.iter.traits.iterator.Iterator.zip_into_iter.default :
  core.array.iter.IntoIter_1 → Array Std.U32 256#usize → Result
    (core.iter.adapters.zip.Zip core.array.iter.IntoIter_1
    core.array.iter.IntoIter_1) :=
  fun xs a => ok ⟨xs, a.val⟩

def core.iter.traits.iterator.Iterator.zip_into_iter_2.default :
  core.slice.iter.Iter Std.U64 → core.slice.iter.ChunksExactMut Std.U8 →
    Result ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.slice.iter.ChunksExactMut Std.U8) × (core.slice.iter.ChunksExactMut
    Std.U8 → core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → core.slice.iter.ChunksExactMut
    Std.U8)) :=
  fun it c => ok (⟨it, c⟩, fun z => z.snd, fun _ z => z.snd)

def core.iter.traits.iterator.Iterator.zip_into_iter_4.default :
  core.slice.iter.IterMut Std.U32 → Array Std.U32 256#usize → Result
    ((core.iter.adapters.zip.Zip (core.slice.iter.IterMut Std.U32)
    core.array.iter.IntoIter_1) × (core.iter.adapters.zip.Zip
    (core.slice.iter.IterMut Std.U32) core.array.iter.IntoIter_1 →
    core.slice.iter.IterMut Std.U32)) :=
  fun it a => ok (⟨it, a.val⟩, fun z => z.fst)

def core.iter.traits.iterator.Iterator.filter.default :
  core.slice.iter.Iter Bool →
    ml_dsa.hint.HintMlDsa87.hamming_weight.closure_1 → Result
    core.iter.adapters.filter.Filter :=
  fun it _ => ok ((it.slice.val.drop it.i).filter id)

def core.iter.traits.iterator.Iterator.collect_from_iter.default :
  core.iter.adapters.map.Map (core.slice.iter.Iter
    module_lattice.algebra.Polynomial)
    ml_dsa.encode.BitPackVectorBaseFieldUInt_17UInt_18UInt_5UTermB1B1B1UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_48UInt_49UInt_50UInt_17UInt_18UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.pack.closure
    → Result (Array (Array Std.U8 640#usize) 7#usize) :=
  fun m => collectRows 20 524287 524288 640#usize m.iter

def core.iter.traits.iterator.Iterator.collect_from_iter_1.default :
  core.iter.adapters.map.Map (core.iter.adapters.zip.Zip (core.slice.iter.Iter
    module_lattice.algebra.Elem) (core.slice.iter.Iter
    module_lattice.algebra.Elem))
    module_lattice.algebra.SubSharedNttPolynomialBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0SharedNttPolynomialBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.sub.closure
    → Result (Array module_lattice.algebra.Elem 256#usize) :=
  fun m => do
    let a := m.iter.fst
    let b := m.iter.snd
    let xs := (a.slice.val.drop a.i).zipWith (fun x y =>
      let d := x.wrapping_sub y
      if x < y then d.wrapping_add 8380417#u32 else d) (b.slice.val.drop b.i)
    if h : xs.length = (256#usize).val then ok (Array.from xs h) else fail .panic

def core.iter.traits.iterator.Iterator.sum_from_iter.default :
  core.iter.adapters.map.Map (core.slice.iter.Iter (Array Bool 256#usize))
    ml_dsa.hint.HintMlDsa87.hamming_weight.closure → Result Std.Usize :=
  fun m =>
    let rows := m.iter.slice.val.drop m.iter.i
    UScalar.tryMk .Usize (rows.foldl (fun acc row => acc + (row.val.filter id).length) 0)

def U32.Insts.CoreOpsBitBitOrSharedU32.bitor :
  Std.U32 → Std.U32 → Result Std.U32 :=
  fun a b => ok (a ||| b)

def core.ptr.const_ptr.RawPtrConstI32.cast_1 :
  ConstRawPtr Std.I32 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU8.cast_1 :
  ConstRawPtr Std.U8 → Result (ConstRawPtr Std.I8) :=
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

def core.ptr.write_unaligned :
  MutRawPtr Std.U32 → Std.U32 → Result Unit :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutI32.cast :
  MutRawPtr Std.I32 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast_1 :
  MutRawPtr Std.U8 → Result (MutRawPtr Std.U32) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU8.cast :
  MutRawPtr Std.U8 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m128i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_2 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast_1 :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr Std.I32) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutElemBaseField.cast :
  MutRawPtr module_lattice.algebra.Elem → Result (MutRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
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

def core.ptr.mut_ptr.RawPtrMutElemBaseField.add :
  MutRawPtr module_lattice.algebra.Elem → Std.Usize → Result (MutRawPtr
    module_lattice.algebra.Elem) :=
  fun _ _ => fail .panic

def core.ptr.mut_ptr.RawPtrMut__m512i.add :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i → Std.Usize → Result
    (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ _ => fail .panic

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold :
  core.slice.iter.Iter Std.U32 → Std.U32 →
    ml_dsa.algebra.norm_reaches_array_inline.closure → Result Std.U32 :=
  fun it init _ => ok ((it.slice.val.drop it.i).foldl (fun a x => a ||| x) init)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold_1 :
  core.slice.iter.Iter module_lattice.algebra.Elem → Std.U32 →
    ml_dsa.encode.BitPackPolynomialBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_48UInt_49UInt_50UInt_17UInt_18UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.pack.closure
    → Result Std.U32 :=
  rangeMask

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold_2 :
  core.slice.iter.Iter module_lattice.algebra.Elem → Std.U32 →
    ml_dsa.encode.unpack_bounded.closure → Result Std.U32 :=
  fun it init b => ok ((it.slice.val.drop it.i).foldl (fun a x => a ||| b.wrapping_sub x) init)

def core.slice.iter.ChunksMut.Insts.CoreIterTraitsIteratorIterator.nth :
  core.slice.iter.ChunksMut Std.U8 → Std.Usize → Result ((Option (Slice
    Std.U8)) × (core.slice.iter.ChunksMut Std.U8) ×
    (core.slice.iter.ChunksMut Std.U8 → Option (Slice Std.U8) →
    core.slice.iter.ChunksMut Std.U8)) :=
  fun it n => core.slice.iter.IteratorChunksMut.next
    { it with i := min it.slice.length (it.i + n.val * it.chunk_size) }

def core.slice.SliceU8.as_ptr :
  Slice Std.U8 → Result (ConstRawPtr Std.U8) :=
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

def hybrid_array.from_fn.Array_3BoolUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn :
  ml_dsa.hint.hint_from_low_bits_inline.closure_2 → Result (Array Bool
    256#usize) :=
  fun env => Mono.array_from_fn_mut 256#usize (fun (p : ml_dsa.hint.hint_from_low_bits_inline.closure_2) i => do
    let a ← Array.index_usize p.1 i
    let b ← Array.index_usize p.2 i
    ok ((a ||| b) == 1#u32, p)) env

def hybrid_array.from_fn.Array_17ArrayU82UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleMaskUInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.call_once.closure_1
    → Result (Array (Array Std.U8 2#usize) 8#usize) :=
  nonceRows 8#usize

def hybrid_array.from_fn.Array_18ArrayU82UInt_3UInt_4UInt_5UTermB1B0B0.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleMaskUInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.call_once.closure_2
    → Result (Array (Array Std.U8 2#usize) 4#usize) :=
  nonceRows 4#usize

def hybrid_array.from_fn.Array_19ArrayU82UInt_5UTermB1.from_fn :
  ml_dsa.sampling.parallel.sample.BackendClosureSampleMaskUInt_51UInt_52UInt_53UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.call_once.closure_3
    → Result (Array (Array Std.U8 2#usize) 1#usize) :=
  nonceRows 1#usize

def hybrid_array.from_fn.Array_26ArrayU6425UInt_5UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.from_fn.Array_12ArrayBool256UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn :
  ml_dsa.hint.HintMlDsa87.from_low_bits.closure → Result (Array (Array Bool
    256#usize) 8#usize) :=
  fun env => Mono.array_from_fn_mut 8#usize (fun (p : ml_dsa.hint.HintMlDsa87.from_low_bits.closure) i => do
    let a ← Array.index_usize p.1 i
    let b ← Array.index_usize p.2 i
    let row ← hintRow a b
    ok (row, p)) env

def hybrid_array.from_fn.Array_11ElemBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn :
  module_lattice.montgomery.canonicalize.closure_1 → Result (Array
    module_lattice.algebra.Elem 256#usize) :=
  fun env => Mono.array_from_fn_mut 256#usize (fun (p : module_lattice.montgomery.canonicalize.closure_1) i => do
    let a ← Array.index_usize p.1 i
    let mask ← Array.index_usize p.2.1 i
    ok (⟨(a.wrapping_add (mask &&& p.2.2)).bv⟩, p)) env

def hybrid_array.Array_11ElemBaseFieldUInt_19UInt_20UInt_16UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.as_mut_ptr :
  Array module_lattice.algebra.Elem 256#usize → Result ((MutRawPtr
    module_lattice.algebra.Elem) × (Array module_lattice.algebra.Elem
    256#usize)) :=
  fun _ => fail .panic

def hybrid_array.Array_26ArrayU6425UInt_5UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

/-- Recover the iterator default after monomorphization erased the trait argument. -/
abbrev core.iter.traits.iterator.Iterator.step_by.trait_default :=
  @_root_.Aeneas.Std.core.iter.traits.iterator.Iterator.step_by.default
    (core.ops.range.RangeInclusive U16)

/-- The first result size is not present in the generated nested concatenation. -/
class ConcatSize (n m : Usize) (k : outParam Usize) : Prop where
  size : n.val + m.val = k.val

instance : ConcatSize 64#usize 4480#usize 4544#usize := ⟨rfl⟩
instance : ConcatSize 4544#usize 83#usize 4627#usize := ⟨rfl⟩

abbrev Aeneas.Std.Mono.ha_concat {T : Type} {N M K : Usize} [ConcatSize N M K]
    (a : Array T N) (b : Array T M) :=
  _root_.Aeneas.Std.Mono.ha_concat (K := K) a b

end ml_dsa_gate_a

namespace ml_dsa_gate_a

/-- The NTT call sites retain both entries of a borrow restoration pair.
Decomposition omits the unchanged entry in each direction. -/
class ZipRestore (T : Type) (R : outParam Type) where
  run : T → T → Result (core.iter.adapters.zip.Zip T T ×
    (core.iter.adapters.zip.Zip T T → R) × (core.iter.adapters.zip.Zip T T → R))

open core.slice.iter in
instance : ZipRestore (IterMut I32) (IterMut I32 × IterMut I32) where
  run := _root_.Aeneas.Std.Mono.iter_zip_mut

def singleRestore {T : Type} (a b : T) :
    Result (core.iter.adapters.zip.Zip T T ×
      (core.iter.adapters.zip.Zip T T → T) × (core.iter.adapters.zip.Zip T T → T)) :=
  ok (⟨a, b⟩, fun z => z.fst, fun z => z.snd)

open core.slice.iter in
instance : ZipRestore (IterMut module_lattice.algebra.Elem) (IterMut module_lattice.algebra.Elem) where
  run := singleRestore

open core.slice.iter module_lattice.algebra in
instance : ZipRestore (IterMut Polynomial) (IterMut Polynomial) where
  run := singleRestore

abbrev Aeneas.Std.Mono.iter_zip_mut {T R : Type} [ZipRestore T R] (a b : T) :=
  ZipRestore.run a b

end ml_dsa_gate_a
