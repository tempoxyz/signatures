-- Pure transparent Lean 4 definitions for core/ctutils primitives used by ml-dsa arithmetic kernels.
module
public import Aeneas
public import MlDsaExtracted.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

open ml_dsa_extract_harness

def natTrailingZerosAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then 0 else 1 + natTrailingZerosAux fuel (n / 2)

@[rust_fun "core::convert::num::{core::convert::From<i64, u32>}::from"]
def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok ⟨BitVec.ofNat 64 x.val⟩

@[rust_fun "core::num::{u32}::trailing_zeros"]
def core.num.U32.trailing_zeros (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 (if x.val = 0 then 32 else natTrailingZerosAux 32 x.val)⟩

@[rust_fun "core::num::{u32}::ilog2"]
def core.num.U32.ilog2 (x : Std.U32) : Result Std.U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat 32 (Nat.log2 x.val)⟩

@[rust_fun "core::panicking::panic_const::panic_const_shr_overflow"]
def core.panicking.panic_const.panic_const_shr_overflow : Result Never :=
  fail .panic

@[rust_fun "ctutils::choice::{ctutils::choice::Choice}::select_u32"]
def ctutils.choice.Choice.select_u32
    (c : ctutils.choice.Choice) (a b : Std.U32) : Result Std.U32 :=
  ok (if c.val then b else a)

@[rust_fun "ctutils::choice::{ctutils::choice::Choice}::to_u8"]
def ctutils.choice.Choice.to_u8 (c : ctutils.choice.Choice) : Result Std.U8 :=
  ok (if c.val then 1#u8 else 0#u8)

@[rust_fun "ctutils::traits::ct_eq::{ctutils::traits::ct_eq::CtEq<u32, u32>}::ct_eq"]
def U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq
    (a b : Std.U32) : Result ctutils.choice.Choice :=
  ok ⟨decide (a = b)⟩

@[rust_fun "ctutils::traits::ct_gt::{ctutils::traits::ct_gt::CtGt<u32>}::ct_gt"]
def U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    (a b : Std.U32) : Result ctutils.choice.Choice :=
  ok ⟨decide (a.val > b.val)⟩

@[rust_fun "core::num::{u32}::wrapping_neg"]
def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 :=
  ok (Std.U32.wrapping_sub 0#u32 x)

@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type} (x : T) : Result (T × (T → T)) :=
  ok (x, fun y => y)

@[rust_fun "core::hint::black_box#1"]
def core.hint.black_box_1 {T : Type} (x : T) : Result (T × (T → T)) :=
  ok (x, fun y => y)

@[rust_fun "hybrid_array::{core::convert::TryFrom<hybrid_array::Array<u8, 3309>, &'_ [u8]>}::try_from"]
def ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
    (s : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 3309#usize) core.array.TryFromSliceError) :=
  if h : s.val.length = (3309#usize).val then
    ok (.Ok (Array.from s.val h))
  else
    ok (.Err ())

def haSplitRef {N M K : Usize} (a : Array Std.U8 N) (hsum : M.val + K.val = N.val) :
    Result ((Array Std.U8 M) × (Array Std.U8 K)) :=
  have hlen : a.val.length = N.val := a.property
  have hM : (a.val.take M.val).length = M.val := by
    rw [List.length_take, hlen]; omega
  have hK : (a.val.drop M.val).length = K.val := by
    rw [List.length_drop, hlen]; omega
  ok (Array.from (a.val.take M.val) hM, Array.from (a.val.drop M.val) hK)

def hybrid_array.Array_23U8UInt_67UInt_68UInt_46UInt_15UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref
    (y : Array Std.U8 61#usize) : Result ((Array Std.U8 55#usize) × (Array Std.U8 6#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_4U8UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
    (y : Array Std.U8 3309#usize) : Result ((Array Std.U8 3248#usize) × (Array Std.U8 61#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_24U8UInt_70UInt_71UInt_72UInt_73UInt_74UInt_75UInt_66UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    (y : Array Std.U8 3248#usize) : Result ((Array Std.U8 48#usize) × (Array Std.U8 3200#usize)) :=
  haSplitRef y (by decide)
