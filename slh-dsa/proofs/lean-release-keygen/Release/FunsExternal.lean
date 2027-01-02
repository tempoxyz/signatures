module
public import Release.Types
@[expose] public section

open Aeneas Aeneas.Std Result slh_dsa_gate_b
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

def hybrid_array.from_fn.Array_5U64UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_3 → Result (Array Std.U64 8#usize) :=
  splat 8#usize

def hybrid_array.from_fn.Array_6U64UInt_2UInt_3UInt_4UTermB1B0B0.from_fn :
  slh_dsa.hashes.shake.splat.closure_4 → Result (Array Std.U64 4#usize) :=
  splat 4#usize

def hybrid_array.from_fn.Array_7U64UInt_4UTermB1.from_fn :
  slh_dsa.hashes.shake.splat.closure_5 → Result (Array Std.U64 1#usize) :=
  splat 1#usize

def hybrid_array.from_fn.Array_7U64UInt_4UTermB1.from_fn_1 :
  keccak.backends.Backend.get_par_f1600_lanes.closure_3 → Result (Array
    Std.U64 1#usize) :=
  fun p => do
    let s ← Array.index_usize p.1 0#usize
    let w ← Array.index_usize s p.2
    ok (Array.make 1#usize [w])

def core.slice.SliceU64.as_ptr :
  Slice Std.U64 → Result (ConstRawPtr Std.U64) :=
  fun _ => fail .panic

def core.ptr.const_ptr.RawPtrConstU64.cast :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m512i) :=
  fun _ => fail .panic

def U32.Insts.CoreConvertIntoU32BigEndian.into :
  Std.U32 → Result zerocopy.byteorder.U32 :=
  fun x => ok ⟨x⟩

def U64.Insts.CoreConvertIntoU64BigEndian.into :
  Std.U64 → Result zerocopy.byteorder.U64 :=
  fun x => ok ⟨x⟩

def core.ptr.const_ptr.RawPtrConstU64.cast_1 :
  ConstRawPtr Std.U64 → Result (ConstRawPtr
    CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast_1 :
  MutRawPtr Std.U64 → Result (MutRawPtr CoreArch.core.core_arch.x86.__m256i) :=
  fun _ => fail .panic

def core.ptr.mut_ptr.RawPtrMutU64.cast :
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

def hybrid_array.from_fn.Array_11ArrayU6425UInt_4UTermB1.from_fn :
  keccak.backends.Backend.get_par_f1600_lanes.closure_1 → Result (Array
    (Array Std.U64 25#usize) 1#usize) :=
  fun lanes => do
    let s ← Mono.array_from_fn_mut 25#usize (fun a i => do
      let row ← Array.index_usize a i
      let w ← Array.index_usize row 0#usize
      ok (w, a)) lanes
    ok (Array.make 1#usize [s])

def hybrid_array.Array_11ArrayU6425UInt_4UTermB1.slice_as_chunks_mut :
  Slice (Array Std.U64 25#usize) → Result (((Slice (Array (Array Std.U64
    25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) × (((Slice (Array
    (Array Std.U64 25#usize) 1#usize)) × (Slice (Array Std.U64 25#usize))) →
    Slice (Array Std.U64 25#usize))) :=
  core.slice.Slice.as_chunks_mut 1#usize

def zerocopy.byteorder.U32BigEndian.set :
  zerocopy.byteorder.U32 → Std.U32 → Result zerocopy.byteorder.U32 :=
  fun _ x => ok ⟨x⟩

def zerocopy.byteorder.U64.Insts.CoreCloneClone.clone :
  zerocopy.byteorder.U64 → Result zerocopy.byteorder.U64 :=
  ok

def zerocopy.byteorder.U32.Insts.CoreCloneClone.clone :
  zerocopy.byteorder.U32 → Result zerocopy.byteorder.U32 :=
  ok

def MutWotsPrf.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.WotsPrf → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.chain_adrs ++ be32 a.hash_adrs)
    (by simp [be32, be64, Std.Array.property])

def MutHashTree.Insts.CoreConvertAsRefSliceU8.as_ref :
  slh_dsa.address.HashTree → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.padding ++ be32 a.tree_height ++ be32 a.tree_index)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes.default :
  slh_dsa.address.WotsHash → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be32 a.chain_adrs ++ be32 a.hash_adrs)
    (by simp [be32, be64, Std.Array.property])

def zerocopy.IntoBytes.as_bytes_1.default :
  slh_dsa.address.WotsPk → Result (Slice Std.U8) :=
  fun a => address (be32 a.layer_adrs ++ be32 a.tree_adrs_high ++ be64 a.tree_adrs_low ++
    be32 a.type_const ++ be32 a.key_pair_adrs ++ be64 a.padding)
    (by simp [be32, be64, Std.Array.property])

def hybrid_array.Array_3ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened :
    Array (Array U32 35#usize) 8#usize → Result (Slice U32) :=
  fun a => ok (flatten a)

def hybrid_array.Array_1ArrayArrayU81635UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened_mut
    (a : Array (Array (Array U8 16#usize) 35#usize) 8#usize) :
    Result (Slice (Array U8 16#usize) × (Slice (Array U8 16#usize) →
      Array (Array (Array U8 16#usize) 35#usize) 8#usize)) :=
  ok (flatten a, restore a)

def core.fmt.Arguments.from_str_nonconst :
  Str → Result core.fmt.Arguments :=
  core.fmt.Arguments.from_str

/-- The two index-independent callbacks constructing the full chain lengths. -/
def hybrid_array.from_fn.Array_4U32UInt_10UInt_11UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn :
    slh_dsa.wots.WotsParams.wots_pk_gen_many.closure_1_1 → Result (Array Std.U32 35#usize) :=
  fun _ => ok (Array.repeat 35#usize 15#u32)

def hybrid_array.from_fn.Array_3ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn :
    slh_dsa.wots.WotsParams.wots_pk_gen_many.closure_1 → Result (Array (Array Std.U32 35#usize) 8#usize) :=
  fun _ => ok (Array.repeat 8#usize (Array.repeat 35#usize 15#u32))
