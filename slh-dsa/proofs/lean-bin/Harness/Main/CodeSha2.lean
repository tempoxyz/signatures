/-
Machine code of the harness keygen dispatch and call blocks, and the `api::keygen` wrappers, for
SLH-DSA-SHA2-128s (set 0) and SLH-DSA-SHA2-128f (set 1).
-/
import Harness.Main.Code

namespace Harness.Main
open Arm64 ProofLib.ProgramReflection ProofLib.GenDecodes

gen_concrete_fetches hmainSha2 Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0xa8, 0xac), (0x590, 0x5a8), (0x358, 0x35c), (0x814, 0x82c), (0x1f9d8, 0x1fa64), (0x17080, 0x17080)]

def dispS0Words : List (BitVec 32) := [0x7100051f#32, 0x54002721#32]

theorem dispS0_hasCode : Harness.Text.mainProg.hasCode 0x212e88#64 dispS0Words :=
  Harness.Text.mainProg_hasWords 42 2 _ rfl (by decide +kernel)

def dispS1Words : List (BitVec 32) := [0x7100051f#32, 0x540025c1#32]

theorem dispS1_hasCode : Harness.Text.mainProg.hasCode 0x213138#64 dispS1Words :=
  Harness.Text.mainProg_hasWords 214 2 _ rfl (by decide +kernel)

def kgcallS0Words : List (BitVec 32) := [0x350025e8#32, 0xf100c17f#32, 0x540043a1#32, 0x910003e0#32, 0x910203e1#32, 0x94007d2c#32, 0x140000cf#32]

theorem kgcallS0_hasCode : Harness.Text.mainProg.hasCode 0x213370#64 kgcallS0Words :=
  Harness.Text.mainProg_hasWords 356 7 _ rfl (by decide +kernel)

def kgcallS1Words : List (BitVec 32) := [0x35002348#32, 0xf100c17f#32, 0x54003301#32, 0x910003e0#32, 0x910203e1#32, 0x94007c6c#32, 0x1400002e#32]

theorem kgcallS1_hasCode : Harness.Text.mainProg.hasCode 0x2135f4#64 kgcallS1Words :=
  Harness.Text.mainProg_hasWords 517 7 _ rfl (by decide +kernel)

/-- `api::keygen` for SLH-DSA-SHA2-128f at `0x2327b8` (d = 22, h' = 3) and the shared
n = 16 body it falls into at `0x2327cc`. -/
def wrapSWords : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528002c0#32, 0x52800061#32, 0x14000001#32, 0xd10083ff#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0x79400d09#32, 0x7940090a#32, 0x7940050b#32, 0x7940010c#32, 0x7940150d#32, 0xaa0203e3#32, 0x78408d0e#32, 0x79400d0f#32, 0x79400908#32, 0x2a094149#32, 0xaa0b418a#32, 0xaa0d41cb#32, 0x910003e2#32, 0x2a0f4108#32, 0xaa098149#32, 0xaa088168#32, 0xf90003e9#32, 0xa900fbe8#32, 0x97ffdd8f#32, 0xf9400bfe#32, 0x910083ff#32, 0xd65f03c0#32]

theorem wrapS_hasCode : Harness.Text.mainProg.hasCode 0x2327b8#64 wrapSWords :=
  Harness.Text.mainProg_hasWords 32374 31 _ rfl (by decide +kernel)

/-- `api::keygen` for SLH-DSA-SHA2-128s at `0x232834` (d = 7, h' = 9). -/
def wrapS0Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528000e0#32, 0x52800121#32, 0x17ffffe2#32]

theorem wrapS0_hasCode : Harness.Text.mainProg.hasCode 0x232834#64 wrapS0Words :=
  Harness.Text.mainProg_hasWords 32405 5 _ rfl (by decide +kernel)

/-- The tail `b` at `0x229e60` into `slh_keygen_internal::<Sha2, 16>` (`0x229e64`). -/
def tailSWords : List (BitVec 32) := [0x14000001#32]

theorem tailS_hasCode : Harness.Text.mainProg.hasCode 0x229e60#64 tailSWords :=
  Harness.Text.mainProg_hasWords 23584 1 _ rfl (by decide +kernel)

end Harness.Main
