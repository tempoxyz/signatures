-- Pure transparent Lean 4 definitions for external stdlib and zerocopy functions.
module
public import Aeneas
public import SlhDsaGateB.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

open slh_dsa_gate_b

def core.num.Usize.trailing_zeros (x : Std.Usize) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 x.bv.ctz.toNat⟩

-- Slice / Array conversions
def SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref (s : Slice Std.U8) : Result (Slice Std.U8) :=
  ok s

def ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref (a : Array Std.U8 16#usize) : Result (Slice Std.U8) :=
  ok (Array.to_slice a)

def hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice
    (s : Slice Std.U8) : Result (Array Std.U8 21#usize) :=
  if h : s.val.length = (21#usize).val then ok (Array.from s.val h) else fail .panic

-- Integer TryFrom / TryInto
def U8.Insts.CoreConvertTryFromUsize.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U8 then ok (.Ok ⟨BitVec.ofNat 8 x.val⟩) else ok (.Err ())

-- Debug instance for Unit (needed by Result.unwrap with () error type)
def Unit.Insts.CoreFmtDebug : core.fmt.Debug Unit where
  fmt := fun _ f => ok (.Ok (), f)

def zerocopy.byteorder.U32BigEndian.set
    (_self : zerocopy.byteorder.U32) (v : Std.U32) : Result zerocopy.byteorder.U32 :=
  ok { val := v }

-- The generated position check returns before this call for every valid cursor.
def core.hint.unreachable_unchecked : Result Never := fail .undef

def SharedSliceU8.Insts.CoreConvertTryIntoSharedArrayU816.try_into (s : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 16#usize) core.array.TryFromSliceError) :=
  Mono.try_into s

def zerocopy.byteorder.U64BigEndian.set
    (_self : zerocopy.byteorder.U64) (v : Std.U64) : Result zerocopy.byteorder.U64 :=
  ok { val := v }

def U32.Insts.CoreConvertTryFromUsize.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U32 then ok (.Ok ⟨BitVec.ofNat 32 x.val⟩) else ok (.Err ())

def U64.Insts.CoreConvertTryFromUsize.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U64 then ok (.Ok ⟨BitVec.ofNat 64 x.val⟩) else ok (.Err ())

def core.ops.range.RangeInclusive.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (it : core.ops.range.RangeInclusive Std.Usize) : Result (core.ops.range.RangeInclusive Std.Usize) :=
  ok it

def cloneBlock : core.clone.Clone (Array Std.U8 16#usize) :=
  ⟨Mono.ha_clone, fun _ src => Mono.ha_clone src⟩

def Usize.Insts.CoreConvertTryIntoU16.try_into (x : Std.Usize) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U16 then ok (.Ok ⟨BitVec.ofNat 16 x.val⟩) else ok (.Err ())

def U64.Insts.CoreConvertTryIntoU32.try_into (x : Std.U64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .U32 then ok (.Ok ⟨BitVec.ofNat 32 x.val⟩) else ok (.Err ())

def Usize.Insts.CoreConvertTryFromU64.try_from (x : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  if x.val ≤ UScalar.max .Usize then ok (.Ok ⟨BitVec.ofNat System.Platform.numBits x.val⟩) else ok (.Err ())

def optionBranch {T : Type} : Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def optionResidual {T : Type} : Option Never → Result (Option T)
  | none => ok none
  | some n => nomatch n

def zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    (self : zerocopy.byteorder.U32) : Result zerocopy.byteorder.U32 :=
  ok self

def zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
    (self : zerocopy.byteorder.U64) : Result zerocopy.byteorder.U64 :=
  ok self
