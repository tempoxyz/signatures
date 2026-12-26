/-
The round-constant table `permute` reads. `permuteSpec` takes `rcBase ↦₆₄ᵣ* Ref.rc` as a
precondition; this file checks that the pinned ELF holds exactly those 24 words,
little-endian, at the table's file offset.
-/
import KeccakBin.Code
import KeccakBin.Ref
import ProofLib

namespace KeccakBin.Data
open KeccakBin ProofLib.ProgramReflection

/-- The 24 round constants as the 192 little-endian bytes the loader maps at `rcBase`. -/
def rcBytes : List (BitVec 8) :=
  Ref.rc.flatMap fun w => (List.range 8).map fun i => w.extractLsb' (8 * i) 8

set_option maxRecDepth 4000000 in
/-- The ELF's bytes at file offset `0x4038` (link address `0x204038`) are `Ref.rc`. -/
theorem rcTable_eq_elf : (Code.elfBytes.drop 0x4038).take 192 = rcBytes := by
  rfl_kernel

end KeccakBin.Data
