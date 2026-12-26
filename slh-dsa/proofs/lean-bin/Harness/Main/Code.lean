/-
Machine code of the harness `_start`/`main` path for keygen (SLH-DSA-SHAKE-128f), `write_all`,
and the `slh_keygen_internal` wrapper, in `Harness.Text.mainProg` (the shared `.text` under the standard
`svc` handler).
-/
import Harness.Text

namespace Harness.Text
open Arm64 ProofLib.ProgramReflection

theorem mainProg_fetch_addr {o : Nat} {a : BitVec 64} {inst : Instr}
    (h : textProg_tree.fetchDecodeAt o = some inst)
    (haddr : textBase + BitVec.ofNat 64 o = a)
    (hb : Nat.ble o 0x100000 = true) :
    mainProg.fetch a = some inst :=
  haddr ▸ fetch_of_wordTree (prog := mainProg) 34326 textProg_code_eq textProg_tree_size h
    (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hb) (by decide))

theorem mainProg_hasWords (k m : Nat) (ws : List (BitVec 32)) (hk : Nat.ble (k + m) 34326 = true)
    (hw : (textWords.drop k).take m = ws) :
    mainProg.hasWords (textBase + BitVec.ofNat 64 (4 * k)) ws := by
  have hk' := Nat.le_of_ble_eq_true hk
  rw [← hw]
  exact Harness.Slice.ofWords_hasWords_slice _ textWords k m (textWords_length ▸ hk') (by omega)

end Harness.Text

namespace Harness.Main
open Arm64 ProofLib.ProgramReflection ProofLib.GenDecodes

gen_concrete_fetches hmain Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0x0, 0xa4), (0x2f8, 0x2fc), (0x7b8, 0x7d0), (0x8e4, 0x904), (0x1360, 0x139c), (0x1f66c, 0x1f66c), (0x1f7c0, 0x1f838)]

def entryWords : List (BitVec 32) := [0xaa1f03fd#32, 0xaa1f03fe#32, 0x94000002#32, 0x14000000#32, 0xd10343ff#32, 0xf90063fe#32, 0xaa1f03e9#32, 0x52a0020b#32, 0xd000818a#32, 0x9119014a#32, 0xf144013f#32, 0x540006e8#32, 0xaa1f03e0#32, 0x8b090141#32, 0xcb090162#32, 0x528007e8#32, 0xd4000001#32, 0xb7f82860#32, 0xb4000100#32, 0x8b090009#32, 0xf144013f#32, 0x54fffea1#32, 0x52800060#32, 0x52800bc8#32, 0xd4000001#32, 0xd4200020#32, 0xb40027c9#32, 0xf100053f#32, 0x54002800#32, 0xd0008188#32, 0x3959050b#32, 0x71002d7f#32, 0x54002808#32, 0xd0008188#32, 0xd503201f#32, 0x10f6992c#32, 0x39590108#32, 0x1000000d#32, 0xb8ab798e#32, 0x8b0e01ad#32, 0xd100092b#32, 0xd61f01a0#32]

theorem entry_hasCode : Harness.Text.mainProg.hasCode 0x212de0#64 entryWords :=
  Harness.Text.mainProg_hasWords 0 42 _ rfl (by decide +kernel)

def dispWords : List (BitVec 32) := [0x7100051f#32, 0x540025e1#32]

theorem disp_hasCode : Harness.Text.mainProg.hasCode 0x2130d8#64 dispWords :=
  Harness.Text.mainProg_hasWords 190 2 _ rfl (by decide +kernel)

def kgcallWords : List (BitVec 32) := [0x350023a8#32, 0xf100c17f#32, 0x54003561#32, 0x910003e0#32, 0x910203e1#32, 0x94007bfd#32, 0x14000045#32]

theorem kgcall_hasCode : Harness.Text.mainProg.hasCode 0x213598#64 kgcallWords :=
  Harness.Text.mainProg_hasWords 494 7 _ rfl (by decide +kernel)

def outpWords : List (BitVec 32) := [0x910003e0#32, 0x52800801#32, 0x9400029d#32, 0x910203e0#32, 0x52800401#32, 0x9400029a#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32]

theorem outp_hasCode : Harness.Text.mainProg.hasCode 0x2136c4#64 outpWords :=
  Harness.Text.mainProg_hasWords 569 9 _ rfl (by decide +kernel)

def wallWords : List (BitVec 32) := [0xf81f0ffe#32, 0xaa0103e2#32, 0xb4000181#32, 0xaa0003e1#32, 0x52800020#32, 0x52800808#32, 0xd4000001#32, 0xf100041f#32, 0x5400014b#32, 0xeb000048#32, 0x540000c3#32, 0x8b000021#32, 0xaa0803e2#32, 0x54fffee1#32, 0xf84107fe#32, 0xd65f03c0#32]

theorem wall_hasCode : Harness.Text.mainProg.hasCode 0x214140#64 wallWords :=
  Harness.Text.mainProg_hasWords 1240 16 _ rfl (by decide +kernel)

def tailWords : List (BitVec 32) := [0x17ffff29#32]

theorem tail_hasCode : Harness.Text.mainProg.hasCode 0x23244c#64 tailWords :=
  Harness.Text.mainProg_hasWords 32155 1 _ rfl (by decide +kernel)

def wrapWords : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528002c0#32, 0x52800061#32, 0x14000001#32, 0xd10083ff#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0x79400d09#32, 0x7940090a#32, 0x7940050b#32, 0x7940010c#32, 0x7940150d#32, 0xaa0203e3#32, 0x78408d0e#32, 0x79400d0f#32, 0x79400908#32, 0x2a094149#32, 0xaa0b418a#32, 0xaa0d41cb#32, 0x910003e2#32, 0x2a0f4108#32, 0xaa098149#32, 0xaa088168#32, 0xf90003e9#32, 0xa900fbe8#32, 0x97ffff90#32, 0xf9400bfe#32, 0x910083ff#32, 0xd65f03c0#32]

theorem wrap_hasCode : Harness.Text.mainProg.hasCode 0x2325a0#64 wrapWords :=
  Harness.Text.mainProg_hasWords 32240 31 _ rfl (by decide +kernel)

end Harness.Main
