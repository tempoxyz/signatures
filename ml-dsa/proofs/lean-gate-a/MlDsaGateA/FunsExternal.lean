module
public import Aeneas
public import MlDsaGateA.Types
@[expose] public section
namespace ml_dsa_gate_a
open Aeneas Aeneas.Std Result

/-- Hybrid array split_ref, for the two statically determined output lengths. -/
def splitRef {N M K : Usize} (a : Array Std.U8 N) (hsum : M.val + K.val = N.val) :
    Result ((Array Std.U8 M) × (Array Std.U8 K)) :=
  have hlen : a.val.length = N.val := a.property
  have hM : (a.val.take M.val).length = M.val := by
    rw [List.length_take, hlen]; omega
  have hK : (a.val.drop M.val).length = K.val := by
    rw [List.length_drop, hlen]; omega
  ok (Array.from (a.val.take M.val) hM, Array.from (a.val.drop M.val) hK)

def arrayFromSlice {n : Usize} (s : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 n) core.array.TryFromSliceError) :=
  if h : s.val.length = n.val then ok (.Ok (Array.from s.val h)) else ok (.Err ())

def optionBranch {T : Type} : Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def optionResidual {T : Type} : Option Never → Result (Option T)
  | none => ok none
  | some n => nomatch n

/-! The dependency signatures of the split Aeneas module. Functions without
library semantics here are universally quantified by the generated Calls
binder. They are not assigned a concrete default implementation. -/

set_option linter.concreteInstances false
class Calls where
  asPtr : Slice module_lattice.algebra.Elem → Result ((MutRawPtr module_lattice.algebra.Elem) × (Slice module_lattice.algebra.Elem))
  avx512Z : Slice Std.U8 → Std.Usize → Std.U32 → Array module_lattice.algebra.Elem 256#usize → Result (Array module_lattice.algebra.Elem 256#usize)
  avx512 : Slice Std.U8 → MutRawPtr module_lattice.algebra.Elem → Result Unit
  bounded18 : Array Std.U8 576#usize → Std.U32 → Std.U32 → Result module_lattice.algebra.Polynomial
  bounded20 : Array Std.U8 640#usize → Std.U32 → Std.U32 → Result module_lattice.algebra.Polynomial
  expand44 : Slice Std.U8 → Slice Std.U8 → Result (ml_dsa.algebra.NttMatrix × (Array Std.U8 64#usize))
  expand65 : Slice Std.U8 → Slice Std.U8 → Result (ml_dsa.algebra.NttMatrix_1 × (Array Std.U8 64#usize))
  expand87 : Slice Std.U8 → Slice Std.U8 → Result (ml_dsa.algebra.NttMatrix_2 × (Array Std.U8 64#usize))
  cache44 : module_lattice.algebra.Vector → Array Std.U8 64#usize → ml_dsa.algebra.NttMatrix → Result ml_dsa.verifying.PrecomputedValues
  cache65 : module_lattice.algebra.Vector_1 → Array Std.U8 64#usize → ml_dsa.algebra.NttMatrix_1 → Result ml_dsa.verifying.PrecomputedValues_1
  cache87 : module_lattice.algebra.Vector_3 → Array Std.U8 64#usize → ml_dsa.algebra.NttMatrix_2 → Result ml_dsa.verifying.PrecomputedValues_2

variable [calls : Calls]
abbrev core.hint.black_box : Array Std.U32 256#usize → Result ((Array Std.U32 256#usize) × (Array Std.U32 256#usize → Array Std.U32 256#usize)) :=
  fun a => ok (a, id)
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter : core.slice.iter.Iter module_lattice.algebra.Polynomial → Result (core.slice.iter.Iter module_lattice.algebra.Polynomial) :=
  ok
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1 : core.slice.iter.Iter module_lattice.algebra.Elem → Result (core.slice.iter.Iter module_lattice.algebra.Elem) :=
  ok
abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch : Option ml_dsa.hint.Hint → Result (core.ops.control_flow.ControlFlow (Option Never) ml_dsa.hint.Hint) :=
  optionBranch
abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch_1 : Option ml_dsa.hint.Hint_1 → Result (core.ops.control_flow.ControlFlow (Option Never) ml_dsa.hint.Hint_1) :=
  optionBranch
abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch_2 : Option ml_dsa.hint.Hint_2 → Result (core.ops.control_flow.ControlFlow (Option Never) ml_dsa.hint.Hint_2) :=
  optionBranch
abbrev core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual : Option Never → Result (Option ml_dsa.Signature) :=
  optionResidual
abbrev core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_1 : Option Never → Result (Option ml_dsa.Signature_1) :=
  optionResidual
abbrev core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_2 : Option Never → Result (Option ml_dsa.Signature_2) :=
  optionResidual
abbrev SharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter : Slice Std.U8 → Result (core.slice.iter.Iter Std.U8) :=
  core.slice.Slice.iter
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1 : core.slice.iter.Iter Std.U8 → Result ((Option Std.U8) × (core.slice.iter.Iter Std.U8)) :=
  core.slice.iter.IteratorSliceIter.next
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next : core.slice.iter.Iter module_lattice.algebra.Polynomial → Result ((Option module_lattice.algebra.Polynomial) × (core.slice.iter.Iter module_lattice.algebra.Polynomial)) :=
  core.slice.iter.IteratorSliceIter.next
abbrev core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_2 : core.slice.iter.Iter module_lattice.algebra.Elem → Result ((Option module_lattice.algebra.Elem) × (core.slice.iter.Iter module_lattice.algebra.Elem)) :=
  core.slice.iter.IteratorSliceIter.next
abbrev core.slice.SliceElemBaseField.as_mut_ptr := calls.asPtr
abbrev hybrid_array.ArrayU8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B0B0B0B0B0.split_ref : Array Std.U8 1312#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8 1280#usize)) :=
  fun a => splitRef (M := 32#usize) (K := 1280#usize) a (by decide)
abbrev hybrid_array.Array_1U8UInt_11UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B1B1B1B0B1B0B0.split_ref : Array Std.U8 2420#usize → Result ((Array Std.U8 2336#usize) × (Array Std.U8 84#usize)) :=
  fun a => splitRef (M := 2336#usize) (K := 84#usize) a (by decide)
abbrev hybrid_array.Array_2U8UInt_21UInt_22UInt_23UInt_24UInt_25UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref : Array Std.U8 1952#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8 1920#usize)) :=
  fun a => splitRef (M := 32#usize) (K := 1920#usize) a (by decide)
abbrev hybrid_array.Array_15U8UInt_26UInt_27UInt_28UInt_29UInt_30UInt_10UTermB1B1B1B1B0B1.split_ref : Array Std.U8 61#usize → Result ((Array Std.U8 55#usize) × (Array Std.U8 6#usize)) :=
  fun a => splitRef (M := 55#usize) (K := 6#usize) a (by decide)
abbrev hybrid_array.Array_3U8UInt_31UInt_32UInt_33UInt_34UInt_35UInt_36UInt_37UInt_38UInt_39UInt_40UInt_30UInt_10UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref : Array Std.U8 3309#usize → Result ((Array Std.U8 3248#usize) × (Array Std.U8 61#usize)) :=
  fun a => splitRef (M := 3248#usize) (K := 61#usize) a (by decide)
abbrev hybrid_array.Array_4U8UInt_41UInt_42UInt_43UInt_44UInt_45UInt_46UInt_47UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B0B1B0B0B0B0B0.split_ref : Array Std.U8 2592#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8 2560#usize)) :=
  fun a => splitRef (M := 32#usize) (K := 2560#usize) a (by decide)
abbrev hybrid_array.Array_5U8UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_55UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B0B0B0B1B0B0B1B1.split_ref : Array Std.U8 4627#usize → Result ((Array Std.U8 4544#usize) × (Array Std.U8 83#usize)) :=
  fun a => splitRef (M := 4544#usize) (K := 83#usize) a (by decide)
abbrev hybrid_array.Array_11U8UInt_71UInt_72UInt_73UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B1B0B0.split_ref : Array Std.U8 84#usize → Result ((Array Std.U8 80#usize) × (Array Std.U8 4#usize)) :=
  fun a => splitRef (M := 80#usize) (K := 4#usize) a (by decide)
abbrev hybrid_array.Array_18U8UInt_99UInt_5UInt_6UInt_7UInt_8UInt_9UInt_10UTermB1B0B1B0B0B1B1.split_ref : Array Std.U8 83#usize → Result ((Array Std.U8 75#usize) × (Array Std.U8 8#usize)) :=
  fun a => splitRef (M := 75#usize) (K := 8#usize) a (by decide)
abbrev hybrid_array.Array_24U8UInt_100UInt_101UInt_102UInt_103UInt_104UInt_105UInt_55UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B0B0B1B0B0B1B0B0B0B0B0.split_ref : Array Std.U8 2336#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8 2304#usize)) :=
  fun a => splitRef (M := 32#usize) (K := 2304#usize) a (by decide)
abbrev hybrid_array.Array_32U8UInt_128UInt_129UInt_130UInt_131UInt_132UInt_133UInt_88UInt_38UInt_39UInt_40UInt_30UInt_10UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref : Array Std.U8 3248#usize → Result ((Array Std.U8 48#usize) × (Array Std.U8 3200#usize)) :=
  fun a => splitRef (M := 48#usize) (K := 3200#usize) a (by decide)
abbrev hybrid_array.Array_40U8UInt_141UInt_142UInt_143UInt_144UInt_145UInt_146UInt_147UInt_97UInt_98UInt_58UInt_20UInt_9UInt_10UTermB1B0B0B0B1B1B1B0B0B0B0B0B0.split_ref : Array Std.U8 4544#usize → Result ((Array Std.U8 64#usize) × (Array Std.U8 4480#usize)) :=
  fun a => splitRef (M := 64#usize) (K := 4480#usize) a (by decide)
abbrev ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref : Array module_lattice.algebra.Elem 256#usize → Result (Array module_lattice.algebra.Elem 256#usize) :=
  ok
abbrev ArrayElemBaseField256.Insts.CoreConvertAsMutArrayElemBaseField256.as_mut : Array module_lattice.algebra.Elem 256#usize → Result ((Array module_lattice.algebra.Elem 256#usize) × (Array module_lattice.algebra.Elem 256#usize → Array module_lattice.algebra.Elem 256#usize)) :=
  fun a => ok (a, id)
abbrev SharedArrayU8640.Insts.CoreConvertTryFromSharedSliceU8.try_from : Slice Std.U8 → Result (core.result.Result (Array Std.U8 640#usize) core.array.TryFromSliceError) :=
  arrayFromSlice
abbrev SharedArrayU8576.Insts.CoreConvertTryFromSharedSliceU8.try_from : Slice Std.U8 → Result (core.result.Result (Array Std.U8 576#usize) core.array.TryFromSliceError) :=
  arrayFromSlice
abbrev ml_dsa.encode.unpack_z_coeffs_avx512 := calls.avx512Z
abbrev ml_dsa.encode.decode_t1_poly_avx512 := calls.avx512
abbrev ml_dsa.encode.unpack_bounded := calls.bounded18
abbrev ml_dsa.encode.unpack_bounded_1 := calls.bounded20
abbrev ml_dsa.sampling.expand_a_and_hash_tr := calls.expand44
abbrev ml_dsa.sampling.expand_a_and_hash_tr_1 := calls.expand65
abbrev ml_dsa.sampling.expand_a_and_hash_tr_2 := calls.expand87
abbrev ml_dsa.verifying.PrecomputedValuesMlDsa44.precompute := calls.cache44
abbrev ml_dsa.verifying.PrecomputedValues_1MlDsa65.precompute := calls.cache65
abbrev ml_dsa.verifying.PrecomputedValues_2MlDsa87.precompute := calls.cache87

end ml_dsa_gate_a
