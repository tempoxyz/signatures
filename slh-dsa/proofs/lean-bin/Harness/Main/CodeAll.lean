/-
Machine code of the harness keygen dispatch, call and output blocks, and the `api::keygen`
wrappers, for the SHAKE parameter sets other than 128f (sets 6, 8, 9, 10, 11).
-/
import Harness.Main.Code

namespace Harness.Main
open Arm64 ProofLib.ProgramReflection ProofLib.GenDecodes

gen_concrete_fetches hmainAll Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0x418, 0x41c), (0x4d8, 0x4dc), (0x1d8, 0x1dc), (0x478, 0x47c), (0x118, 0x11c), (0x8cc, 0x8e0), (0x9cc, 0x9e0), (0x6a4, 0x6bc), (0x94c, 0x960), (0x5ec, 0x604), (0x9e4, 0xa04), (0x964, 0x984), (0x1f83c, 0x1f84c), (0x1f850, 0x1f860), (0x1f864, 0x1f8ec), (0x1f8f0, 0x1f900), (0x1f904, 0x1f914), (0x1f918, 0x1f9c0), (0x1f9c4, 0x1f9d4), (0x1f670, 0x1f670), (0x1f674, 0x1f674)]

def disp6Words : List (BitVec 32) := [0x7100051f#32, 0x54002581#32]

theorem disp6_hasCode : Harness.Text.mainProg.hasCode 0x2131f8#64 disp6Words :=
  Harness.Text.mainProg_hasWords 262 2 _ rfl (by decide +kernel)

def disp8Words : List (BitVec 32) := [0x7100051f#32, 0x54002781#32]

theorem disp8_hasCode : Harness.Text.mainProg.hasCode 0x2132b8#64 disp8Words :=
  Harness.Text.mainProg_hasWords 310 2 _ rfl (by decide +kernel)

def disp9Words : List (BitVec 32) := [0x7100051f#32, 0x54002641#32]

theorem disp9_hasCode : Harness.Text.mainProg.hasCode 0x212fb8#64 disp9Words :=
  Harness.Text.mainProg_hasWords 118 2 _ rfl (by decide +kernel)

def disp10Words : List (BitVec 32) := [0x7100051f#32, 0x54002681#32]

theorem disp10_hasCode : Harness.Text.mainProg.hasCode 0x213258#64 disp10Words :=
  Harness.Text.mainProg_hasWords 286 2 _ rfl (by decide +kernel)

def disp11Words : List (BitVec 32) := [0x7100051f#32, 0x54002681#32]

theorem disp11_hasCode : Harness.Text.mainProg.hasCode 0x212ef8#64 disp11Words :=
  Harness.Text.mainProg_hasWords 70 2 _ rfl (by decide +kernel)

def kgcall6Words : List (BitVec 32) := [0x35002288#32, 0xf100c17f#32, 0x54002e41#32, 0x910003e0#32, 0x910203e1#32, 0x94007bd7#32]

theorem kgcall6_hasCode : Harness.Text.mainProg.hasCode 0x2136ac#64 kgcall6Words :=
  Harness.Text.mainProg_hasWords 563 6 _ rfl (by decide +kernel)

def kgcall8Words : List (BitVec 32) := [0x35001f88#32, 0xf101217f#32, 0x54002741#32, 0x910003e0#32, 0x910203e1#32, 0x94007bc4#32]

theorem kgcall8_hasCode : Harness.Text.mainProg.hasCode 0x2137ac#64 kgcall8Words :=
  Harness.Text.mainProg_hasWords 627 6 _ rfl (by decide +kernel)

def kgcall9Words : List (BitVec 32) := [0x350024c8#32, 0xf101217f#32, 0x54003c81#32, 0x910003e0#32, 0x910203e1#32, 0x94007c66#32, 0x140000ca#32]

theorem kgcall9_hasCode : Harness.Text.mainProg.hasCode 0x213484#64 kgcall9Words :=
  Harness.Text.mainProg_hasWords 425 7 _ rfl (by decide +kernel)

def kgcall10Words : List (BitVec 32) := [0x35002108#32, 0xf101817f#32, 0x54002ac1#32, 0x910003e0#32, 0x910203e1#32, 0x94007c19#32]

theorem kgcall10_hasCode : Harness.Text.mainProg.hasCode 0x21372c#64 kgcall10Words :=
  Harness.Text.mainProg_hasWords 595 6 _ rfl (by decide +kernel)

def kgcall11Words : List (BitVec 32) := [0x35002588#32, 0xf101817f#32, 0x54004141#32, 0x910003e0#32, 0x910203e1#32, 0x94007cc1#32, 0x140000d8#32]

theorem kgcall11_hasCode : Harness.Text.mainProg.hasCode 0x2133cc#64 kgcall11Words :=
  Harness.Text.mainProg_hasWords 379 7 _ rfl (by decide +kernel)

def outp8Words : List (BitVec 32) := [0x910003e0#32, 0x52800c01#32, 0x9400025d#32, 0x910203e0#32, 0x52800601#32, 0x9400025a#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32]

theorem outp8_hasCode : Harness.Text.mainProg.hasCode 0x2137c4#64 outp8Words :=
  Harness.Text.mainProg_hasWords 633 9 _ rfl (by decide +kernel)

def outp10Words : List (BitVec 32) := [0x910003e0#32, 0x52801001#32, 0x9400027d#32, 0x910203e0#32, 0x52800801#32, 0x9400027a#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32]

theorem outp10_hasCode : Harness.Text.mainProg.hasCode 0x213744#64 outp10Words :=
  Harness.Text.mainProg_hasWords 601 9 _ rfl (by decide +kernel)

def wrap6Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528000e0#32, 0x52800121#32, 0x17ffffe2#32]

theorem wrap6_hasCode : Harness.Text.mainProg.hasCode 0x23261c#64 wrap6Words :=
  Harness.Text.mainProg_hasWords 32271 5 _ rfl (by decide +kernel)

def wrap9Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528002c0#32, 0x52800061#32, 0x14000001#32]

theorem wrap9_hasCode : Harness.Text.mainProg.hasCode 0x232630#64 wrap9Words :=
  Harness.Text.mainProg_hasWords 32276 5 _ rfl (by decide +kernel)

def body24Words : List (BitVec 32) := [0xd100c3ff#32, 0xf90013fe#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0x79400d09#32, 0x7940090a#32, 0xaa0803eb#32, 0x7940010c#32, 0x78408d6d#32, 0x2a094149#32, 0x7940050a#32, 0x7940150e#32, 0x79402510#32, 0x78410d11#32, 0x79400d6f#32, 0x7940096b#32, 0xaa0a418a#32, 0x79400d0c#32, 0x79400908#32, 0xaa0e41ad#32, 0x2a0f416b#32, 0xaa098149#32, 0xaa10422a#32, 0x2a0c4108#32, 0xaa0203e3#32, 0x910023e2#32, 0xaa0b81ab#32, 0xaa088148#32, 0xa900afe9#32, 0xf9000fe8#32, 0x97ffff64#32, 0xf94013fe#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem body24_hasCode : Harness.Text.mainProg.hasCode 0x232644#64 body24Words :=
  Harness.Text.mainProg_hasWords 32281 35 _ rfl (by decide +kernel)

def wrap8Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528000e0#32, 0x52800121#32, 0x17ffffd9#32]

theorem wrap8_hasCode : Harness.Text.mainProg.hasCode 0x2326d0#64 wrap8Words :=
  Harness.Text.mainProg_hasWords 32316 5 _ rfl (by decide +kernel)

def wrap11Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x52800220#32, 0x52800081#32, 0x14000001#32]

theorem wrap11_hasCode : Harness.Text.mainProg.hasCode 0x2326e4#64 wrap11Words :=
  Harness.Text.mainProg_hasWords 32321 5 _ rfl (by decide +kernel)

def body32Words : List (BitVec 32) := [0xd100c3ff#32, 0xf90013fe#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0xaa0803ed#32, 0x79400d09#32, 0x7940090a#32, 0x7940050b#32, 0x7940010c#32, 0x7940150e#32, 0x78408daf#32, 0x2a094149#32, 0xaa0b418a#32, 0x79400dac#32, 0x794009ad#32, 0xaa0e41eb#32, 0xaa0803ee#32, 0xaa0203e3#32, 0x78410dcf#32, 0x79402510#32, 0x79403512#32, 0x78418d02#32, 0x79400dd1#32, 0x794009ce#32, 0x2a0c41ac#32, 0x79400d0d#32, 0x79400908#32, 0xaa098149#32, 0xaa1041ea#32, 0x2a1141ce#32, 0xaa0c816b#32, 0xaa12404c#32, 0x2a0d4108#32, 0x910003e2#32, 0xaa0e814a#32, 0xa9002fe9#32, 0xaa088188#32, 0xa90123ea#32, 0x97ffff30#32, 0xf94013fe#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem body32_hasCode : Harness.Text.mainProg.hasCode 0x2326f8#64 body32Words :=
  Harness.Text.mainProg_hasWords 32326 43 _ rfl (by decide +kernel)

def wrap10Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x52800100#32, 0x52800101#32, 0x17ffffd1#32]

theorem wrap10_hasCode : Harness.Text.mainProg.hasCode 0x2327a4#64 wrap10Words :=
  Harness.Text.mainProg_hasWords 32369 5 _ rfl (by decide +kernel)

def tail24Words : List (BitVec 32) := [0x17ffff67#32]

theorem tail24_hasCode : Harness.Text.mainProg.hasCode 0x232450#64 tail24Words :=
  Harness.Text.mainProg_hasWords 32156 1 _ rfl (by decide +kernel)

def tail32Words : List (BitVec 32) := [0x17ffffae#32]

theorem tail32_hasCode : Harness.Text.mainProg.hasCode 0x232454#64 tail32Words :=
  Harness.Text.mainProg_hasWords 32157 1 _ rfl (by decide +kernel)

end Harness.Main
