-- Primitive bindings required by Aeneas. See TRUSTED.md for the complete list.
module
public import MlDsaExtractGateB.Types
@[expose] public section
open Aeneas Aeneas.Std Result Mono

def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok (UScalar.hcast .I64 x)

def core.num.U32.trailing_zeros (x : Std.U32) : Result Std.U32 :=
  ok ⟨x.bv.ctz⟩

def core.num.U32.ilog2 (x : Std.U32) : Result Std.U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat 32 (Nat.log2 x.val)⟩

def core.panicking.panic_const.panic_const_shr_overflow : Result Never :=
  fail .panic

def ctutils.choice.Choice.select_u32 (c : ctutils.choice.Choice) (a b : Std.U32) :=
  u32_ct_select a b c

def ctutils.choice.Choice.to_u8 (c : ctutils.choice.Choice) : Result Std.U8 :=
  MonoFrom.fromVal c.val

def U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq (a b : Std.U32) :=
  MonoCtEq.ct_eq a b

def U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt (a b : Std.U32) :=
  u32_ct_lt b a
