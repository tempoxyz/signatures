-- Pure transparent Lean 4 definitions for external stdlib, zerocopy, and sponge_cursor functions.
module
public import Aeneas
public import SlhDsaExtracted.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

open slh_dsa_extract_harness

-- Array IntoIter
def ArraySharedSliceU81.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array (Slice Std.U8) 1#usize) : Result core.array.iter.IntoIter :=
  ok { rem := a.val }

def ArraySharedSliceU82.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array (Slice Std.U8) 2#usize) : Result core.array.iter.IntoIter_1 :=
  ok { rem := a.val }

def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    (it : core.array.iter.IntoIter) : Result ((Option (Slice Std.U8)) × core.array.iter.IntoIter) :=
  match it.rem with
  | [] => ok (none, { rem := [] })
  | x :: xs => ok (some x, { rem := xs })

def core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next
    (it : core.array.iter.IntoIter_1) : Result ((Option (Slice Std.U8)) × core.array.iter.IntoIter_1) :=
  match it.rem with
  | [] => ok (none, { rem := [] })
  | x :: xs => ok (some x, { rem := xs })

def SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array Std.U64 24#usize) : Result (core.slice.iter.Iter Std.U64) :=
  ok ⟨Array.to_slice a, 0⟩

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next
    (it : core.slice.iter.Iter Std.U64) : Result ((Option Std.U64) × (core.slice.iter.Iter Std.U64)) :=
  if h : it.i < it.slice.val.length then
    ok (some it.slice.val[it.i], { it with i := it.i + 1 })
  else
    ok (none, it)

-- Slice / Array conversions
def SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref (s : Slice Std.U8) : Result (Slice Std.U8) :=
  ok s

def ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref (a : Array Std.U8 16#usize) : Result (Slice Std.U8) :=
  ok (Array.to_slice a)

def hybrid_array.Array_11U8UInt_25UInt_26UInt_27UInt_3UInt_4UTermB1B0B1B0B1.from_slice
    (s : Slice Std.U8) : Result (Array Std.U8 21#usize) :=
  if h : s.val.length = (21#usize).val then ok (Array.from s.val h) else fail .panic

-- Integer TryFrom / TryInto
def Usize.Insts.CoreConvertTryIntoU16.try_into (x : Std.Usize) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U16 then ok (.Ok ⟨BitVec.ofNat 16 x.val⟩) else ok (.Err ())

def Usize.Insts.CoreConvertTryIntoU32.try_into (x : Std.Usize) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U32 then ok (.Ok ⟨BitVec.ofNat 32 x.val⟩) else ok (.Err ())

def U64.Insts.CoreConvertTryIntoU32.try_into (x : Std.U64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U32 then ok (.Ok ⟨BitVec.ofNat 32 x.val⟩) else ok (.Err ())

def U8.Insts.CoreConvertTryFromUsize.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U8 then ok (.Ok ⟨BitVec.ofNat 8 x.val⟩) else ok (.Err ())

-- U64 bitwise ops
def U64.Insts.CoreOpsBitNot.not (x : Std.U64) : Result Std.U64 :=
  ok ⟨~~~x.bv⟩

def U64.Insts.CoreOpsBitBitAndU64.bitand (x y : Std.U64) : Result Std.U64 :=
  ok ⟨x.bv &&& y.bv⟩

def U64.Insts.CoreOpsBitBitXorU64.bitxor (x y : Std.U64) : Result Std.U64 :=
  ok ⟨x.bv ^^^ y.bv⟩

-- Formatting stub (only reachable on panic paths)
def core.fmt.Arguments.from_str_nonconst (_s : Str) : Result core.fmt.Arguments :=
  ok ()

-- Debug instance for Unit (needed by Result.unwrap with () error type)
def Unit.Insts.CoreFmtDebug : core.fmt.Debug Unit where
  fmt := fun _ f => ok (.Ok (), f)

-- Big-endian zerocopy U32/U64 and FIPS 205 32-byte ADRS serialization
def u32ToBeBytes (x : Std.U32) : List Std.U8 :=
  [ ⟨BitVec.ofNat 8 (x.val / 16777216)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 65536) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 256) % 256)⟩,
    ⟨BitVec.ofNat 8 (x.val % 256)⟩ ]

def u64ToBeBytes (x : Std.U64) : List Std.U8 :=
  [ ⟨BitVec.ofNat 8 (x.val / 72057594037927936)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 281474976710656) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 1099511627776) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 4294967296) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 16777216) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 65536) % 256)⟩,
    ⟨BitVec.ofNat 8 ((x.val / 256) % 256)⟩,
    ⟨BitVec.ofNat 8 (x.val % 256)⟩ ]

def mkAdrsSlice (bs : List Std.U8) (hlen : bs.length = 32) : Slice Std.U8 :=
  Slice.from bs (by rw [hlen]; scalar_tac)

def zerocopy.byteorder.U32BigEndian.set
    (_self : zerocopy.byteorder.U32) (v : Std.U32) : Result zerocopy.byteorder.U32 :=
  ok { val := v }

def zerocopy.byteorder.U64BigEndian.set
    (_self : zerocopy.byteorder.U64) (v : Std.U64) : Result zerocopy.byteorder.U64 :=
  ok { val := v }

def zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    (self : zerocopy.byteorder.U32) : Result zerocopy.byteorder.U32 :=
  ok self

def zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
    (self : zerocopy.byteorder.U64) : Result zerocopy.byteorder.U64 :=
  ok self

def zerocopy.IntoBytes.as_bytes.default (a : slh_dsa.address.ForsRoots) : Result (Slice Std.U8) :=
  let bs := u32ToBeBytes a.layer_adrs.val ++ u32ToBeBytes a.tree_adrs_high.val ++
    u64ToBeBytes a.tree_adrs_low.val ++ u32ToBeBytes a.type_const.val ++
    u32ToBeBytes a.key_pair_adrs.val ++ u64ToBeBytes a.padding.val
  ok (mkAdrsSlice bs (by simp [bs, u32ToBeBytes, u64ToBeBytes]))

def zerocopy.IntoBytes.as_bytes_1.default (a : slh_dsa.address.ForsTree) : Result (Slice Std.U8) :=
  let bs := u32ToBeBytes a.layer_adrs.val ++ u32ToBeBytes a.tree_adrs_high.val ++
    u64ToBeBytes a.tree_adrs_low.val ++ u32ToBeBytes a.type_const.val ++
    u32ToBeBytes a.key_pair_adrs.val ++ u32ToBeBytes a.tree_height.val ++
    u32ToBeBytes a.tree_index.val
  ok (mkAdrsSlice bs (by simp [bs, u32ToBeBytes, u64ToBeBytes]))

def zerocopy.IntoBytes.as_bytes_2.default (a : slh_dsa.address.WotsPk) : Result (Slice Std.U8) :=
  let bs := u32ToBeBytes a.layer_adrs.val ++ u32ToBeBytes a.tree_adrs_high.val ++
    u64ToBeBytes a.tree_adrs_low.val ++ u32ToBeBytes a.type_const.val ++
    u32ToBeBytes a.key_pair_adrs.val ++ u64ToBeBytes a.padding.val
  ok (mkAdrsSlice bs (by simp [bs, u32ToBeBytes, u64ToBeBytes]))

def zerocopy.IntoBytes.as_bytes_3.default (a : slh_dsa.address.HashTree) : Result (Slice Std.U8) :=
  let bs := u32ToBeBytes a.layer_adrs.val ++ u32ToBeBytes a.tree_adrs_high.val ++
    u64ToBeBytes a.tree_adrs_low.val ++ u32ToBeBytes a.type_const.val ++
    u32ToBeBytes a.padding.val ++ u32ToBeBytes a.tree_height.val ++
    u32ToBeBytes a.tree_index.val
  ok (mkAdrsSlice bs (by simp [bs, u32ToBeBytes, u64ToBeBytes]))

def zerocopy.IntoBytes.as_bytes_4.default (a : slh_dsa.address.WotsHash) : Result (Slice Std.U8) :=
  let bs := u32ToBeBytes a.layer_adrs.val ++ u32ToBeBytes a.tree_adrs_high.val ++
    u64ToBeBytes a.tree_adrs_low.val ++ u32ToBeBytes a.type_const.val ++
    u32ToBeBytes a.key_pair_adrs.val ++ u32ToBeBytes a.chain_adrs.val ++
    u32ToBeBytes a.hash_adrs.val
  ok (mkAdrsSlice bs (by simp [bs, u32ToBeBytes, u64ToBeBytes]))

-- Exact FIPS 202 SpongeCursor<136> (SHAKE256 rate = 136 bytes = 17 × u64 LE)
def spongeXorByte (state : Array Std.U64 25#usize) (pos : Nat) (b : Std.U8) : Array Std.U64 25#usize :=
  let wordIdx := pos / 8
  let byteShift := (pos % 8) * 8
  let mask : BitVec 64 := BitVec.ofNat 64 (b.val <<< byteShift)
  let newVal := state.val.mapIdx fun i w => if i = wordIdx then ⟨w.bv ^^^ mask⟩ else w
  Array.from newVal (by simp [newVal, state.property])

def spongeGetByte (state : Array Std.U64 25#usize) (pos : Nat) : Std.U8 :=
  let wordIdx := pos / 8
  let byteShift := (pos % 8) * 8
  let w := state.val.getD wordIdx 0#u64
  ⟨BitVec.ofNat 8 ((w.val >>> byteShift) % 256)⟩

def spongeAbsorbAux (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    Nat → Array Std.U64 25#usize → List Std.U8 →
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize)
  | pos, st, [] => ok ({ pos := pos }, st)
  | pos, st, b :: bs => do
    let st1 := spongeXorByte st pos b
    let pos1 := pos + 1
    if pos1 = 136 then
      let st2 ← perm st1
      spongeAbsorbAux perm 0 st2 bs
    else
      spongeAbsorbAux perm pos1 st1 bs

def sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default :
    Result sponge_cursor.SpongeCursor :=
  ok { pos := 0 }

def sponge_cursor.SpongeCursor136.absorb_u64_le
    (cur : sponge_cursor.SpongeCursor)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (input : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize) :=
  spongeAbsorbAux perm cur.pos state input.val

def spongeSqueezeVec (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    (n : Nat) → Nat → Array Std.U64 25#usize →
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize × { l : List Std.U8 // l.length = n })
  | 0, pos, st => ok ({ pos := pos }, st, ⟨[], rfl⟩)
  | n + 1, pos, st => do
    let st' ← if pos = 0 then perm st else ok st
    let b := spongeGetByte st' pos
    let nextPos := if pos + 1 = 136 then 0 else pos + 1
    let (cur'', st'', restSub) ← spongeSqueezeVec perm n nextPos st'
    ok (cur'', st'', ⟨b :: restSub.val, by simp [restSub.property]⟩)

def sponge_cursor.SpongeCursor136.squeeze_read_u64_le
    (cur : sponge_cursor.SpongeCursor)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (out : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize × Slice Std.U8) := do
  let (cur', st', bytesSub) ← spongeSqueezeVec perm out.val.length cur.pos state
  ok (cur', st', Slice.from bytesSub.val (by rw [bytesSub.property]; exact out.property))

def sponge_cursor.SpongeCursor136.pos (cur : sponge_cursor.SpongeCursor) : Result Std.Usize :=
  ok ⟨BitVec.ofNat System.Platform.numBits cur.pos⟩
