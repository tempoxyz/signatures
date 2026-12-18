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
