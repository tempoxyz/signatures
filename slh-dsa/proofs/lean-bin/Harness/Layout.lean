/-
Data addresses the proved functions read from `.rodata` and `.bss` (the code forms them from its
own pc with `adr` or `adrp` + `add`/load/store). Position-independent proofs are stated for an
arbitrary `Layout` and instantiated at `Layout.harness`.
-/
import Arm64

namespace Harness

structure Layout where
  rc       : BitVec 64
  adrsShl0 : BitVec 64
  adrsShl1 : BitVec 64
  adrsShl2 : BitVec 64
  adrsShl3 : BitVec 64
  adrsShl4 : BitVec 64
  outShl0  : BitVec 64
  outShl1  : BitVec 64
  outShl2  : BitVec 64
  outShl3  : BitVec 64
  forsTyp  : BitVec 64
  treeTyp  : BitVec 64
  heap     : BitVec 64
  input    : BitVec 64

/-- The pinned `bin/slhdsa-harness.elf`'s addresses (built on `main` `a7c5565e`). -/
def Layout.harness : Layout where
  rc       := 0x200a88#64
  adrsShl0 := 0x2001c0#64
  adrsShl1 := 0x200220#64
  adrsShl2 := 0x200230#64
  adrsShl3 := 0x200260#64
  adrsShl4 := 0x200230#64
  outShl0  := 0x2001f0#64
  outShl1  := 0x2001e0#64
  outShl2  := 0x200200#64
  outShl3  := 0x200280#64
  forsTyp  := 0x2001c0#64
  treeTyp  := 0x2001c8#64
  heap     := 0x244638#64
  input    := 0x1244640#64

end Harness
