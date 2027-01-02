module
public import Release.Types
@[expose] public section

open Aeneas Aeneas.Std Result slh_dsa_gate_a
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

def be32 (x : zerocopy.byteorder.U32) := (core.num.U32.to_be_bytes x.val).val
def be64 (x : zerocopy.byteorder.U64) := (core.num.U64.to_be_bytes x.val).val

def address (xs : List U8) (h : xs.length = 32) : Result (Slice U8) :=
  ok (Slice.from xs (by rw [h]; scalar_tac))

def splat (n : Usize) (arg : Array U64 25#usize × Usize) : Result (Array U64 n) :=
  Mono.array_from_fn_mut n (fun (a : Array U64 25#usize × Usize) _ => do
    let x ← Array.index_usize a.1 a.2
    ok (x, a)) arg

def chainNext := core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
  (core.iter.traits.iterator.IteratorSliceIter U16) (core.iter.traits.iterator.IteratorSliceIter U16)

/-- Return the residual iterator as well as the array for a captured mutable chain. -/
def startArray (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1) :
    Result (Array U32 35#usize × slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1) := do
  let (v, tail) ← StateT.run (Vector.ofFnM (m := StateT _ Result) (n := 35) fun _ it => do
    let (o, it') ← chainNext it
    match o with
    | none => fail .panic
    | some x => ok (UScalar.cast .U32 x, it')) c
  ok (Array.from v.toList (by simp), tail)

end ReleaseAdapters
open ReleaseAdapters

def core.core_arch.x86.avx._mm256_loadu_si256 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m256i → Result
    CoreArch.core.core_arch.x86.__m256i :=
  fun _ => fail .panic

def core.core_arch.x86.avx._mm256_storeu_si256 :
  MutRawPtr CoreArch.core.core_arch.x86.__m256i →
    CoreArch.core.core_arch.x86.__m256i → Result Unit :=
  fun _ _ => fail .panic

def core.core_arch.x86.avx512f._mm512_loadu_si512 :
  ConstRawPtr CoreArch.core.core_arch.x86.__m512i → Result
    CoreArch.core.core_arch.x86.__m512i :=
  fun _ => fail .panic

def core.core_arch.x86.avx512f._mm512_storeu_si512 :
  MutRawPtr CoreArch.core.core_arch.x86.__m512i →
    CoreArch.core.core_arch.x86.__m512i → Result Unit :=
  fun _ _ => fail .panic

def U32.Insts.CoreConvertIntoU32BigEndian.into :
  Std.U32 → Result zerocopy.byteorder.U32 :=
  fun x => ok ⟨x⟩

def U64.Insts.CoreConvertIntoU64BigEndian.into :
  Std.U64 → Result zerocopy.byteorder.U64 :=
  fun x => ok ⟨x⟩

def hybrid_array.from_fn.Array_10U64UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_3 → Result (Array Std.U64 8#usize) :=
  splat 8#usize

def zerocopy.byteorder.U32BigEndian.set :
  zerocopy.byteorder.U32 → Std.U32 → Result zerocopy.byteorder.U32 :=
  fun _ x => ok ⟨x⟩

def zerocopy.byteorder.U64BigEndian.set :
  zerocopy.byteorder.U64 → Std.U64 → Result zerocopy.byteorder.U64 :=
  fun _ x => ok ⟨x⟩

def hybrid_array.from_fn.Array_13U64UInt_2UInt_3UInt_4UTermB1B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_4 → Result (Array Std.U64 4#usize) :=
  splat 4#usize

def hybrid_array.from_fn.Array_16U64UInt_4UTermB1.from_fn :
  slh_dsa.hashes.shake.splat.closure_5 → Result (Array Std.U64 1#usize) :=
  splat 1#usize

def hybrid_array.from_fn.Array_16U64UInt_4UTermB1.from_fn_1 :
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

def MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.ForsTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def core.fmt.Arguments.from_str_nonconst :
  Str → Result core.fmt.Arguments :=
  core.fmt.Arguments.from_str

def core.hint.unreachable_unchecked :
  Result Never :=
  fail .undef

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next :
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
    let (x, a) ← core.slice.iter.IteratorSliceIter.next z.fst
    match x with
    | none => ok (none, ⟨a, z.snd⟩, fun z' _ => z', id)
    | some w =>
      let (y, b, back) ← core.slice.iter.IteratorChunksExactMut.next z.snd
      ok (y.map (fun s => (w, s)), ⟨a, b⟩,
        fun z' o => ⟨z'.fst, back z'.snd (o.map Prod.snd)⟩, id)

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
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
  core.slice.iter.Iter Std.U64 → core.slice.iter.ChunksExactMut Std.U8 →
    Result ((core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8)) × (core.iter.adapters.zip.Zip
    (core.slice.iter.Iter Std.U64) (core.slice.iter.ChunksExactMut Std.U8) →
    core.slice.iter.ChunksExactMut Std.U8) × (core.slice.iter.ChunksExactMut
    Std.U8 → core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.ChunksExactMut Std.U8) → core.slice.iter.ChunksExactMut
    Std.U8)) :=
  fun a b => ok (⟨a, b⟩, fun z => z.snd, fun _ z => z.snd)

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_2 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.slice.SliceU64.as_mut_ptr :
  Slice Std.U64 → Result ((MutRawPtr Std.U64) × (Slice Std.U64)) :=
  fun _ => fail .panic

def core.sync.atomic.AtomicU8.load :
  core.sync.atomic.Atomic Std.U8 → core.sync.atomic.Ordering → Result
    Std.U8 :=
  loadPortable

def core.sync.atomic.AtomicU8.store :
  core.sync.atomic.Atomic Std.U8 → Std.U8 → core.sync.atomic.Ordering →
    Result Unit :=
  storePortable

def hybrid_array.from_fn.Array_21U32UInt_13UInt_14UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn :
  slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1 → Result ((Array Std.U32
    35#usize) × slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1) :=
  startArray

def hybrid_array.from_fn.Array_21U32UInt_13UInt_14UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_1 :
  slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_2 → Result (Array Std.U32
    35#usize) :=
  fun start => Mono.array_from_fn_mut 35#usize (fun a i => do
    let x ← Array.index_usize a i
    ok ((15#u32).wrapping_sub x, a)) start

def hybrid_array.from_fn.Array_25ArrayU6425UInt_4UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.from_fn.Array_9ArrayU816UInt_9UInt_7UInt_8UInt_4UTermB1B1B1B0.from_fn :
  slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_1 → Result (Array (Array
    Std.U8 16#usize) 14#usize) :=
  fun sig => Mono.array_from_fn_mut 14#usize (fun a i => do
    let x ← Array.index_usize a i
    ok (slh_dsa.fors.ForsMTSig.sk x, a)) sig

def hybrid_array.Array_25ArrayU6425UInt_4UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

def hybrid_array.Array_7U8UInt_15UInt_16UInt_17UInt_3UInt_4UTermB1B0B1B0B1.from_slice :
  Slice Std.U8 → Result (Array Std.U8 21#usize) :=
  fun s => if h : s.val.length = (21#usize).val then ok (Array.from s.val h) else fail .panic

def zerocopy.IntoBytes.as_bytes_4.default :
  slh_dsa.address.WotsHash → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.chain_adrs ++ be32 a.hash_adrs)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.byteorder.U64.Insts.CoreCloneClone.clone :
  zerocopy.byteorder.U64 → Result zerocopy.byteorder.U64 :=
  ok

def zerocopy.byteorder.U32.Insts.CoreCloneClone.clone :
  zerocopy.byteorder.U32 → Result zerocopy.byteorder.U32 :=
  ok

def zerocopy.IntoBytes.as_bytes_3.default :
  slh_dsa.address.WotsPk → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be64 a.padding)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_1.default :
  slh_dsa.address.HashTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.padding ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_2.default :
  slh_dsa.address.ForsRoots → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be64 a.padding)
    (by simp [be32, be64, Std.Array.property])

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.enumerate.Enumerate (core.iter.adapters.take.Take
    (core.slice.iter.Iter Std.U8)) → Result ((Option (Std.Usize × Std.U8))
    × (core.iter.adapters.enumerate.Enumerate (core.iter.adapters.take.Take
    (core.slice.iter.Iter Std.U8)))) :=
  core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorTake (core.iter.traits.iterator.IteratorSliceIter U8))

def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next :
  core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive Std.Usize) →
    Result ((Option Std.Usize) × (core.iter.adapters.rev.Rev
    (core.ops.range.RangeInclusive Std.Usize))) :=
  Aeneas.Std.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    (core.ops.range.RangeInclusive.Insts.DoubleEndedIterator core.iter.range.StepUsize)

def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive Std.Usize) →
    Result (core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive
    Std.Usize)) :=
  ok

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter :
  core.iter.adapters.enumerate.Enumerate (core.iter.adapters.take.Take
    (core.slice.iter.Iter Std.U8)) → Result
    (core.iter.adapters.enumerate.Enumerate (core.iter.adapters.take.Take
    (core.slice.iter.Iter Std.U8))) :=
  ok

def hybrid_array.from_fn.from_fn :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_3
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn2 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_4_1
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn4 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_5_2
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn6 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_6_3
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn8 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_7_4
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn10 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_8_5
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn12 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_9_5
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn14 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_10_5
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn16 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.fors_public_keys.closure_11_5
    → Result (Array slh_dsa.batch_verify.fors_public_keys.ClimbLane 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u32, 0#u32, false⟩)

def hybrid_array.from_fn.from_fn1 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn3 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_1_1
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn5 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_2_2
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 8#usize) :=
  fun _ => ok (Array.repeat 8#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn7 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_3_3
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn9 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_4_4
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn11 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_5_4
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 4#usize) :=
  fun _ => ok (Array.repeat 4#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn13 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_6_4
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn15 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_7_4
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def hybrid_array.from_fn.from_fn17 :
  slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.wots_leaves.closure_8_4
    → Result (Array slh_dsa.batch_verify.wots_leaves.ChainSlot 1#usize) :=
  fun _ => ok (Array.repeat 1#usize ⟨0#usize, 0#usize, 0#u8, false⟩)

def zerocopy.IntoBytes.as_bytes.default :
  slh_dsa.address.ForsTree → Result (Slice Std.U8) :=
  MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref

-- The sole take call in this extraction is on a shared byte iterator.
-- No updated iterator escapes the call to wots_digits.
def slh_dsa_gate_a.Aeneas.Std.Mono.iter_take_mut (it : core.slice.iter.Iter U8) (n : Usize) :
    Result (core.iter.adapters.take.Take (core.slice.iter.Iter U8)) :=
  ok ⟨it,n⟩

-- Supply the two dictionaries erased at the inclusive reverse range call.
def slh_dsa_gate_a.core.iter.traits.iterator.Iterator.rev.trait_default :=
  Aeneas.Std.core.iter.traits.iterator.Iterator.rev.trait_default
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepUsize)
    (core.ops.range.RangeInclusive.Insts.DoubleEndedIterator core.iter.range.StepUsize)

-- Inside the backend implementation the field projection ShakeBatchVerify.ok
-- would otherwise hide the result constructor.
namespace slh_dsa_gate_a.slh_dsa.batch_verify.ShakeBatchVerify.Insts.KeccakBackendsBackendClosure
export Aeneas.Std.Result (ok)
end slh_dsa_gate_a.slh_dsa.batch_verify.ShakeBatchVerify.Insts.KeccakBackendsBackendClosure
