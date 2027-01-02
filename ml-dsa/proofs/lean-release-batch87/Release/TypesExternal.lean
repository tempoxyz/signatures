module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace ml_dsa_gate_a

abbrev core.core_arch.x86.__m256 := BitVec 256

/-- Monomorphic array iterators hold the unconsumed elements. -/
abbrev core.array.iter.IntoIter := List CoreArch.core.core_arch.x86.__m256i
abbrev core.array.iter.IntoIter_1 := List U32
abbrev core.array.iter.IntoIter_2 := List CoreArch.core.core_arch.x86.__m256i
abbrev core.array.iter.IntoIter_3 := List U8
abbrev core.array.iter.IntoIter_4 := List CoreArch.core.core_arch.x86.__m512i

structure core.cell.UnsafeCell where
  val : U8

abbrev core.iter.adapters.flatten.FlatMap := List (Array U8 2#usize)
abbrev core.iter.adapters.flatten.Flatten := List (Array U8 2#usize)
abbrev core.mem.maybe_uninit.MaybeUninit := Option (Array (Array U8 192#usize) 8#usize)

abbrev core.iter.adapters.filter.Filter := List Usize
abbrev core.iter.adapters.filter.Filter_1 := List Usize
abbrev core.iter.adapters.filter.Filter_2 := List Usize
abbrev core.iter.adapters.flatten.FlatMap_1 := List (Array U8 2#usize)

end ml_dsa_gate_a
