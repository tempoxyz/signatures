module
import all Init.Internal.Order.Basic
public import Release.Types
public import Release.Indexed
@[expose] public section

open Aeneas Aeneas.Std Result slh_dsa_gate_b
set_option linter.dupNamespace false
set_option linter.concreteInstances false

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

def flatten {α : Type} (a : Array (Array α 35#usize) 8#usize) : Slice α :=
  Slice.from (a.val.flatMap Array.val) (by
    have len (xs : List (Array α 35#usize)) : (xs.flatMap Array.val).length = xs.length * 35 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
    rw [len, a.property]; scalar_tac)

/-- Re-form the eight WOTS rows after a mutable slice has been returned. -/
def restore {α : Type} (a : Array (Array α 35#usize) 8#usize) (s : Slice α) :
    Array (Array α 35#usize) 8#usize :=
  if h : s.val.length = 280 then
    Array.from (List.ofFn fun i : Fin 8 =>
      Array.from (n := 35#usize) ((s.val.drop (35 * i.val)).take 35)
        (by rw [List.length_take, List.length_drop, h]; change _ = 35; omega))
      (by rw [List.length_ofFn]; rfl)
  else a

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

def hybrid_array.from_fn.Array_16U64UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_3 → Result (Array Std.U64 8#usize) :=
  splat 8#usize

def hybrid_array.from_fn.Array_17U64UInt_2UInt_3UInt_4UTermB1B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_4 → Result (Array Std.U64 4#usize) :=
  splat 4#usize

def hybrid_array.from_fn.Array_18U64UInt_4UTermB1.from_fn :
  slh_dsa.hashes.shake.splat.closure_5 → Result (Array Std.U64 1#usize) :=
  splat 1#usize

def hybrid_array.from_fn.Array_18U64UInt_4UTermB1.from_fn_1 :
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

def MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.ForsTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def MutHashTree.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.HashTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.padding ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def MutWotsPrf.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.WotsPrf → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.chain_adrs ++ be32 a.hash_adrs)
    (by simp [be32, be64, Std.Array.property])

def U32.Insts.CoreConvertIntoU32BigEndian.into :
  Std.U32 → Result zerocopy.byteorder.U32 :=
  fun x => ok ⟨x⟩

def U64.Insts.CoreConvertIntoU64BigEndian.into :
  Std.U64 → Result zerocopy.byteorder.U64 :=
  fun x => ok ⟨x⟩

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

def core.ptr.mut_ptr.RawPtrMutU64.cast_2 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m512i) :=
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

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_3 :
  slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1 → Result ((Array Std.U32
    35#usize) × slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_1) :=
  startArray

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4 :
  slh_dsa.wots.WotsParams.wots_pk_from_sig.closure_2 → Result (Array Std.U32
    35#usize) :=
  fun start => Mono.array_from_fn_mut 35#usize (fun a i => do
    let x ← Array.index_usize a i
    ok ((15#u32).wrapping_sub x, a)) start

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_6 :
  slh_dsa.wots.WotsParams.wots_pk_gen_many.closure_1_1 → Result (Array
    Std.U32 35#usize) :=
  fun _ => ok (Array.repeat 35#usize 15#u32)

def hybrid_array.from_fn.Array_22ArrayU6425UInt_4UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.from_fn.Array_9ArrayU816UInt_12UInt_7UInt_8UInt_4UTermB1B1B1B0.from_fn :
  slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_1 → Result (Array (Array
    Std.U8 16#usize) 14#usize) :=
  fun sig => Mono.array_from_fn_mut 14#usize (fun a i => do
    let x ← Array.index_usize a i
    ok (slh_dsa.fors.ForsMTSig.sk x, a)) sig

def hybrid_array.from_fn.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn_1 :
  slh_dsa.wots.WotsParams.wots_pk_gen_many.closure_1 → Result (Array (Array
    Std.U32 35#usize) 8#usize) :=
  fun _ => ok (Array.repeat 8#usize (Array.repeat 35#usize 15#u32))

def hybrid_array.Array_22ArrayU6425UInt_4UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

def hybrid_array.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened :
  Array (Array Std.U32 35#usize) 8#usize → Result (Slice Std.U32) :=
  fun a => ok (flatten a)

def hybrid_array.Array_14ArrayArrayU81635UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened_mut :
  Array (Array (Array Std.U8 16#usize) 35#usize) 8#usize → Result ((Slice
    (Array Std.U8 16#usize)) × (Slice (Array Std.U8 16#usize) → Array (Array
    (Array Std.U8 16#usize) 35#usize) 8#usize)) :=
  fun a => ok (flatten a, restore a)

def hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice :
  Slice Std.U8 → Result (Array Std.U8 21#usize) :=
  fun s => if h : s.val.length = (21#usize).val then ok (Array.from s.val h) else fail .panic

def zerocopy.byteorder.U32BigEndian.set :
  zerocopy.byteorder.U32 → Std.U32 → Result zerocopy.byteorder.U32 :=
  fun _ x => ok ⟨x⟩

def zerocopy.IntoBytes.as_bytes_5.default :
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

def zerocopy.IntoBytes.as_bytes.default :
  slh_dsa.address.ForsRoots → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be64 a.padding)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_4.default :
  slh_dsa.address.WotsPk → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be64 a.padding)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_1.default :
  slh_dsa.address.HashTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.padding ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.byteorder.U64BigEndian.set :
  zerocopy.byteorder.U64 → Std.U64 → Result zerocopy.byteorder.U64 :=
  fun _ x => ok ⟨x⟩

def MutForsPrf.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.ForsPrf → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_2.default :
  slh_dsa.address.ForsPrf → Result (Slice Std.U8) :=
  MutForsPrf.Insts.CoreConvertAsRefSliceU8.as_ref

def zerocopy.IntoBytes.as_bytes_3.default :
  slh_dsa.address.ForsTree → Result (Slice Std.U8) :=
  MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_2 :
  slh_dsa.wots.WotsParams.wots_sign.closure_2 → Result ((Array Std.U32
    35#usize) × slh_dsa.wots.WotsParams.wots_sign.closure_2) :=
  startArray

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_5 :
  slh_dsa.wots.WotsParams.wots_pk_gen_indexed.closure_1_1 → Result (Array Std.U32 35#usize) :=
  fun _ => ok (Array.repeat 35#usize 15#u32)

def hybrid_array.from_fn.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn :
  slh_dsa.wots.WotsParams.wots_pk_gen_indexed.closure_1 → Result (Array (Array Std.U32 35#usize) 8#usize) :=
  fun _ => ok (Array.repeat 8#usize (Array.repeat 35#usize 15#u32))

/- The monomorphic printer omits the three dictionaries at the signing entry.
   Specialize them at their only uses; the two Unit closures are erased
   by this translation and are part of the interpretation. -/
namespace slh_dsa_gate_b

def core.result.Result.unwrap (r : core.result.Result (Array U8 16#usize) core.array.TryFromSliceError) :=
  Aeneas.Std.core.result.Result.unwrap core.fmt.DebugTryFromSliceError r

def core.result.Result.map_err {α ε : Type} (r : core.result.Result α ε) (u : Unit) :
    Result (core.result.Result α signature.error.Error) :=
  Aeneas.Std.core.result.Result.map_err ⟨fun (_ : Unit) _ => ok ()⟩ r u

def core.option.Option.is_some_and (r : Option (Slice U8)) (u : Unit) : Result Bool :=
  Aeneas.Std.core.option.Option.is_some_and ⟨fun (_ : Unit) (s : Slice U8) => ok (s.len != 16#usize)⟩ r u

end slh_dsa_gate_b

namespace ReleaseAdapters
open Lean.Order

@[partial_fixpoint_monotone]
theorem loop_mono {α β γ : Type} [Lean.Order.PartialOrder γ]
    (body : γ → α → Result (ControlFlow α β)) (x : α) (hm : monotone body) :
    monotone (fun c => loop (body c) x) := by
  intro a b hab
  have h : loop (body a) ⊑ loop (body b) := by
    conv => lhs; delta Aeneas.Std.loop
    apply fix_induct _ (fun f => f ⊑ loop (body b))
    · intro c hc h
      exact csup_le hc h
    · intro f hf i
      rw [loop.eq_1]
      apply Lean.Order.PartialOrder.rel_trans
      · exact MonoBind.bind_mono_left (m := Result) (hm a b hab i)
      · apply MonoBind.bind_mono_right (m := Result)
        intro r
        cases r with
        | cont j => exact hf j
        | done _ => exact Lean.Order.PartialOrder.rel_refl
  exact h x

/-- Recover the two dimensions not inferable from downstream slice uses:
    XMSS auth has nine nodes, and a WOTS start row has 35 counters. -/
class ArrayShape (T : Type) (n : Usize) : Prop where
  known : True

instance {T : Type} {n : Usize} : ArrayShape T n := ⟨trivial⟩
@[default_instance 20] instance : ArrayShape (Array U8 16#usize) 9#usize := ⟨trivial⟩
@[default_instance 10] instance : ArrayShape U32 35#usize := ⟨trivial⟩

end ReleaseAdapters

namespace slh_dsa_gate_b
abbrev Aeneas.Std.Mono.ha_default {T : Type} {N : Usize}
    [ReleaseAdapters.ArrayShape T N] [Aeneas.Std.Mono.MonoDefault T] : Result (Array T N) :=
  _root_.Aeneas.Std.Mono.ha_default

end slh_dsa_gate_b

/-- The monomorphic Result branch for a node has the same behavior as
    the polymorphic library branch. -/
def core.result.Result.Insts.CoreOpsTry_traitTry.branch :=
  @Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch (Array U8 16#usize) signature.error.Error

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn
    (_ : slh_dsa.wots.WotsParams.wots_chain_table.closure_2) :=
  ok (Array.repeat 35#usize 1#u32)

def hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_1
    (step : slh_dsa.wots.WotsParams.wots_chain_table.closure_3) :=
  ok (Array.repeat 35#usize step)

def hybrid_array.from_fn.Array_7ArrayArrayU81616UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn
    (_ : slh_dsa.wots.WotsParams.wots_chain_table.closure_1) :=
  ok (Array.repeat 35#usize (Array.repeat 16#usize (Array.repeat 16#usize 0#u8)))

/-- Thread the mutable digit iterator through all 35 calls. Each row
    selection checks both indices before returning the selected element. -/
def hybrid_array.from_fn.Array_10ArrayU816UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn
    (c : slh_dsa.wots.WotsParams.wots_sign_from_table.closure_1) :
    Result (Array (Array U8 16#usize) 35#usize ×
      slh_dsa.wots.WotsParams.wots_sign_from_table.closure_1) := do
  let (v, tail) ← StateT.run (Vector.ofFnM (m := StateT _ Result) (n := 35) fun i it => do
    let (digit, it') ← chainNext it
    match digit with
    | none => fail .panic
    | some d =>
      let row ← Array.index_usize c.2 (Usize.ofNatCore i.val (by scalar_tac))
      let x ← Array.index_usize row (UScalar.cast .Usize d)
      ok (x, it')) c.1
  ok (Array.from v.toList (by simp), tail, c.2)

namespace slh_dsa_gate_b
open slh_dsa.parallel_sign

/-- Supplied after the generated file, using its translated map callback.
    This is the only link from the collection API to the worker. -/
class Calls where
  worker : slh_dsa.hashes.shake.Shake × slh_dsa.signing_key.SkSeed ×
    slh_dsa.address.ForsTree → Job → Result JobOutput

def alloc.vec.Vec.Insts.RayonIterIntoParallelRefIterator.par_iter
    (jobs : Aeneas.Std.alloc.vec.Vec Job) : Result rayon.slice.Iter :=
  ok ⟨jobs.slice⟩

def rayon.iter.ParallelIterator.map.default (it : rayon.slice.Iter)
    (op : slh_dsa.hashes.shake.Shake × slh_dsa.signing_key.SkSeed × slh_dsa.address.ForsTree) :
    Result rayon.iter.map.Map :=
  ok ⟨it,op⟩

def rayon.iter.IndexedParallelIterator.collect_into_vec.default [c : Calls]
    (m : rayon.iter.map.Map) (_dest : Aeneas.Std.alloc.vec.Vec JobOutput) :=
  SlhParallel.Indexed.collect (c.worker m.map_op) m.base.slice.val

end slh_dsa_gate_b

namespace slh_dsa_gate_b
open slh_dsa.parallel_sign
open Aeneas.Std.alloc.vec (Vec)

def alloc.vec.VecPairU64U32Global.with_capacity (n : Usize) :=
  ok (Vec.with_capacity (U64 × U32) n)
def alloc.vec.VecPairU64U32Global.push := @Vec.push (U64 × U32)
def alloc.vec.VecJobGlobal.new := ok (Vec.new Job)
def alloc.vec.VecJobGlobal.push := @Vec.push Job
def alloc.vec.VecJobGlobal.len (v : Aeneas.Std.alloc.vec.Vec Job) := ok v.len
def alloc.vec.VecJobOutputShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0Global.with_capacity
    (n : Usize) := ok (Vec.with_capacity JobOutput n)
def alloc.vec.VecArrayU816Global.with_capacity (n : Usize) :=
  ok (Vec.with_capacity (Array U8 16#usize) n)
def alloc.vec.VecArrayU816Global.push := @Vec.push (Array U8 16#usize)
def alloc.vec.VecArrayU816Global.pop := @Vec.pop (Array U8 16#usize)
def alloc.vec.VecArrayU816Global.len (v : Aeneas.Std.alloc.vec.Vec (Array U8 16#usize)) := ok v.len

def alloc.vec.from_elem (x : Array U8 16#usize) (n : Usize) :=
  ok (Vec.from (List.replicate n.val x) (by simp; scalar_tac))

def alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref (v : Aeneas.Std.alloc.vec.Vec (U64 × U32)) := ok v.slice
def alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref_1 (v : Aeneas.Std.alloc.vec.Vec JobOutput) := ok v.slice
def alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref_2 (v : Aeneas.Std.alloc.vec.Vec (Array U8 16#usize)) := ok v.slice
def alloc.vec.Vec.Insts.CoreOpsDerefDerefMut.deref_mut (v : Aeneas.Std.alloc.vec.Vec (Array U8 16#usize)) :=
  ok (v.slice, fun s : Slice (Array U8 16#usize) => Vec.mk s)
def alloc.vec.Vec.Insts.CoreOpsIndexIndexUsize.index (v : Aeneas.Std.alloc.vec.Vec (Array U8 16#usize)) (i : Usize) :=
  Slice.index_usize v.slice i

def core.option.Option.ok_or_else (o : Option (Array U8 16#usize)) (err : Result signature.error.Error) :
    Result (core.result.Result (Array U8 16#usize) signature.error.Error) :=
  match o with
  | some x => ok (.Ok x)
  | none => do let e ← err; ok (.Err e)

end slh_dsa_gate_b
