module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace ml_dsa_gate_a

abbrev core.core_arch.x86.__m256 := BitVec 256
abbrev core.array.iter.IntoIter := List CoreArch.core.core_arch.x86.__m256i
abbrev core.array.iter.IntoIter_1 := List U32
abbrev core.array.iter.IntoIter_2 := List U32
abbrev core.array.iter.IntoIter_3 := List CoreArch.core.core_arch.x86.__m256i
abbrev core.iter.adapters.filter.Filter := List Bool

structure core.cell.UnsafeCell where
  val : U8

end ml_dsa_gate_a
