import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

theorem decodeNttPtr_0 : decode (windowNttPtr 0) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 2) := by rw [show (0 : Nat) = 64 * 0 + 0 from rfl, windowNttPtr_pair 0 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_1 : decode (windowNttPtr 2) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532324, rip := true, fs := false })
    0
    false), 10) := by rw [show (2 : Nat) = 64 * 0 + 2 from rfl, windowNttPtr_pair 0 2 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_2 : decode (windowNttPtr 12) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532410, rip := true, fs := false })
    0
    false), 10) := by rw [show (12 : Nat) = 64 * 0 + 12 from rfl, windowNttPtr_pair 0 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_3 : decode (windowNttPtr 22) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531652, rip := true, fs := false })
    0
    false), 10) := by rw [show (22 : Nat) = 64 * 0 + 22 from rfl, windowNttPtr_pair 0 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_4 : decode (windowNttPtr 32) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    1
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531698, rip := true, fs := false })
    0
    false), 10) := by rw [show (32 : Nat) = 64 * 0 + 32 from rfl, windowNttPtr_pair 0 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_5 : decode (windowNttPtr 42) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532292, rip := true, fs := false })
    0
    false), 10) := by rw [show (42 : Nat) = 64 * 0 + 42 from rfl, windowNttPtr_pair 0 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_6 : decode (windowNttPtr 52) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531654, rip := true, fs := false })
    0
    false), 10) := by rw [show (52 : Nat) = 64 * 0 + 52 from rfl, windowNttPtr_pair 0 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_7 : decode (windowNttPtr 62) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532344, rip := true, fs := false })
    0
    false), 10) := by rw [show (62 : Nat) = 64 * 0 + 62 from rfl, windowNttPtr_pair 0 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_8 : decode (windowNttPtr 72) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531622, rip := true, fs := false })
    0
    false), 10) := by rw [show (72 : Nat) = 64 * 1 + 8 from rfl, windowNttPtr_pair 1 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_9 : decode (windowNttPtr 82) = some (Janus.Amd64.Instr.nop, 14) := by rw [show (82 : Nat) = 64 * 1 + 18 from rfl, windowNttPtr_pair 1 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_10 : decode (windowNttPtr 96) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (96 : Nat) = 64 * 1 + 32 from rfl, windowNttPtr_pair 1 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_11 : decode (windowNttPtr 103) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 3) := by rw [show (103 : Nat) = 64 * 1 + 39 from rfl, windowNttPtr_pair 1 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_12 : decode (windowNttPtr 106) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.or) 64 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.imm 512), 7) := by rw [show (106 : Nat) = 64 * 1 + 42 from rfl, windowNttPtr_pair 1 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_13 : decode (windowNttPtr 113) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 1, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (113 : Nat) = 64 * 1 + 49 from rfl, windowNttPtr_pair 1 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_14 : decode (windowNttPtr 120) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (120 : Nat) = 64 * 1 + 56 from rfl, windowNttPtr_pair 1 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_15 : decode (windowNttPtr 126) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (126 : Nat) = 64 * 1 + 62 from rfl, windowNttPtr_pair 1 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_16 : decode (windowNttPtr 133) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (133 : Nat) = 64 * 2 + 5 from rfl, windowNttPtr_pair 2 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_17 : decode (windowNttPtr 139) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (139 : Nat) = 64 * 2 + 11 from rfl, windowNttPtr_pair 2 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_18 : decode (windowNttPtr 146) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (146 : Nat) = 64 * 2 + 18 from rfl, windowNttPtr_pair 2 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_19 : decode (windowNttPtr 153) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (153 : Nat) = 64 * 2 + 25 from rfl, windowNttPtr_pair 2 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_20 : decode (windowNttPtr 159) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (159 : Nat) = 64 * 2 + 31 from rfl, windowNttPtr_pair 2 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_21 : decode (windowNttPtr 165) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (165 : Nat) = 64 * 2 + 37 from rfl, windowNttPtr_pair 2 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_22 : decode (windowNttPtr 171) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (171 : Nat) = 64 * 2 + 43 from rfl, windowNttPtr_pair 2 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_23 : decode (windowNttPtr 177) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (177 : Nat) = 64 * 2 + 49 from rfl, windowNttPtr_pair 2 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_24 : decode (windowNttPtr 183) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 2) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 3) := by rw [show (183 : Nat) = 64 * 2 + 55 from rfl, windowNttPtr_pair 2 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_25 : decode (windowNttPtr 186) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.or) 64 (Janus.Amd64.Loc.reg 2) (Janus.Amd64.Src.imm 256), 7) := by rw [show (186 : Nat) = 64 * 2 + 58 from rfl, windowNttPtr_pair 2 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_26 : decode (windowNttPtr 193) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 2, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (193 : Nat) = 64 * 3 + 1 from rfl, windowNttPtr_pair 3 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_27 : decode (windowNttPtr 200) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 8) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 3) := by rw [show (200 : Nat) = 64 * 3 + 8 from rfl, windowNttPtr_pair 3 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_28 : decode (windowNttPtr 203) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.or) 64 (Janus.Amd64.Loc.reg 8) (Janus.Amd64.Src.imm 768), 7) := by rw [show (203 : Nat) = 64 * 3 + 11 from rfl, windowNttPtr_pair 3 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_29 : decode (windowNttPtr 210) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 8, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (210 : Nat) = 64 * 3 + 18 from rfl, windowNttPtr_pair 3 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_30 : decode (windowNttPtr 217) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (217 : Nat) = 64 * 3 + 25 from rfl, windowNttPtr_pair 3 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_31 : decode (windowNttPtr 223) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (223 : Nat) = 64 * 3 + 31 from rfl, windowNttPtr_pair 3 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_32 : decode (windowNttPtr 230) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (230 : Nat) = 64 * 3 + 38 from rfl, windowNttPtr_pair 3 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_33 : decode (windowNttPtr 236) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (236 : Nat) = 64 * 3 + 44 from rfl, windowNttPtr_pair 3 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_34 : decode (windowNttPtr 243) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (243 : Nat) = 64 * 3 + 51 from rfl, windowNttPtr_pair 3 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_35 : decode (windowNttPtr 250) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (250 : Nat) = 64 * 3 + 58 from rfl, windowNttPtr_pair 3 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_36 : decode (windowNttPtr 256) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (256 : Nat) = 64 * 4 + 0 from rfl, windowNttPtr_pair 4 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_37 : decode (windowNttPtr 262) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (262 : Nat) = 64 * 4 + 6 from rfl, windowNttPtr_pair 4 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_38 : decode (windowNttPtr 268) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (268 : Nat) = 64 * 4 + 12 from rfl, windowNttPtr_pair 4 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_39 : decode (windowNttPtr 274) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (274 : Nat) = 64 * 4 + 18 from rfl, windowNttPtr_pair 4 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_40 : decode (windowNttPtr 280) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (280 : Nat) = 64 * 4 + 24 from rfl, windowNttPtr_pair 4 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_41 : decode (windowNttPtr 286) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (286 : Nat) = 64 * 4 + 30 from rfl, windowNttPtr_pair 4 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_42 : decode (windowNttPtr 293) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (293 : Nat) = 64 * 4 + 37 from rfl, windowNttPtr_pair 4 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_43 : decode (windowNttPtr 299) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (299 : Nat) = 64 * 4 + 43 from rfl, windowNttPtr_pair 4 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_44 : decode (windowNttPtr 306) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 11 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (306 : Nat) = 64 * 4 + 50 from rfl, windowNttPtr_pair 4 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_45 : decode (windowNttPtr 313) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (313 : Nat) = 64 * 4 + 57 from rfl, windowNttPtr_pair 4 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_46 : decode (windowNttPtr 319) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (319 : Nat) = 64 * 4 + 63 from rfl, windowNttPtr_pair 4 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_47 : decode (windowNttPtr 325) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (325 : Nat) = 64 * 5 + 5 from rfl, windowNttPtr_pair 5 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_48 : decode (windowNttPtr 331) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (331 : Nat) = 64 * 5 + 11 from rfl, windowNttPtr_pair 5 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_49 : decode (windowNttPtr 337) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (337 : Nat) = 64 * 5 + 17 from rfl, windowNttPtr_pair 5 17 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_50 : decode (windowNttPtr 343) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (343 : Nat) = 64 * 5 + 23 from rfl, windowNttPtr_pair 5 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_51 : decode (windowNttPtr 349) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (349 : Nat) = 64 * 5 + 29 from rfl, windowNttPtr_pair 5 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_52 : decode (windowNttPtr 356) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (356 : Nat) = 64 * 5 + 36 from rfl, windowNttPtr_pair 5 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_53 : decode (windowNttPtr 362) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (362 : Nat) = 64 * 5 + 42 from rfl, windowNttPtr_pair 5 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_54 : decode (windowNttPtr 369) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 11 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (369 : Nat) = 64 * 5 + 49 from rfl, windowNttPtr_pair 5 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_55 : decode (windowNttPtr 376) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (376 : Nat) = 64 * 5 + 56 from rfl, windowNttPtr_pair 5 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_56 : decode (windowNttPtr 382) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (382 : Nat) = 64 * 5 + 62 from rfl, windowNttPtr_pair 5 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_57 : decode (windowNttPtr 388) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (388 : Nat) = 64 * 6 + 4 from rfl, windowNttPtr_pair 6 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_58 : decode (windowNttPtr 394) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (394 : Nat) = 64 * 6 + 10 from rfl, windowNttPtr_pair 6 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_59 : decode (windowNttPtr 400) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (400 : Nat) = 64 * 6 + 16 from rfl, windowNttPtr_pair 6 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_60 : decode (windowNttPtr 406) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 12)
    0
    false), 7) := by rw [show (406 : Nat) = 64 * 6 + 22 from rfl, windowNttPtr_pair 6 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_61 : decode (windowNttPtr 413) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 2, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 7) := by rw [show (413 : Nat) = 64 * 6 + 29 from rfl, windowNttPtr_pair 6 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_62 : decode (windowNttPtr 420) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 11)
    0
    false), 7) := by rw [show (420 : Nat) = 64 * 6 + 36 from rfl, windowNttPtr_pair 6 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_63 : decode (windowNttPtr 427) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 8, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (427 : Nat) = 64 * 6 + 43 from rfl, windowNttPtr_pair 6 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_64 : decode (windowNttPtr 434) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 64), 4) := by rw [show (434 : Nat) = 64 * 6 + 50 from rfl, windowNttPtr_pair 6 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_65 : decode (windowNttPtr 438) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 256), 6) := by rw [show (438 : Nat) = 64 * 6 + 54 from rfl, windowNttPtr_pair 6 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_66 : decode (windowNttPtr 444) = some (Janus.Amd64.Instr.jcc 5 18446744073709551262, 6) := by rw [show (444 : Nat) = 64 * 6 + 60 from rfl, windowNttPtr_pair 6 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_67 : decode (windowNttPtr 450) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 2) := by rw [show (450 : Nat) = 64 * 7 + 2 from rfl, windowNttPtr_pair 7 2 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_68 : decode (windowNttPtr 452) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531730, rip := true, fs := false })
    0
    false), 10) := by rw [show (452 : Nat) = 64 * 7 + 4 from rfl, windowNttPtr_pair 7 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_69 : decode (windowNttPtr 462) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531784, rip := true, fs := false })
    0
    false), 10) := by rw [show (462 : Nat) = 64 * 7 + 14 from rfl, windowNttPtr_pair 7 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_70 : decode (windowNttPtr 472) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531206, rip := true, fs := false })
    0
    false), 10) := by rw [show (472 : Nat) = 64 * 7 + 24 from rfl, windowNttPtr_pair 7 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_71 : decode (windowNttPtr 482) = some (Janus.Amd64.Instr.vop (Janus.Amd64.SseOp.xor) 128 5 5 (Janus.Amd64.XLoc.xmm 5), 4) := by rw [show (482 : Nat) = 64 * 7 + 34 from rfl, windowNttPtr_pair 7 34 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_72 : decode (windowNttPtr 486) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531264, rip := true, fs := false })
    0
    false), 10) := by rw [show (486 : Nat) = 64 * 7 + 38 from rfl, windowNttPtr_pair 7 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_73 : decode (windowNttPtr 496) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 1)), 2) := by rw [show (496 : Nat) = 64 * 7 + 48 from rfl, windowNttPtr_pair 7 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_74 : decode (windowNttPtr 498) = some (Janus.Amd64.Instr.nop, 14) := by rw [show (498 : Nat) = 64 * 7 + 50 from rfl, windowNttPtr_pair 7 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_75 : decode (windowNttPtr 512) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (512 : Nat) = 64 * 8 + 0 from rfl, windowNttPtr_pair 8 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_76 : decode (windowNttPtr 519) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (519 : Nat) = 64 * 8 + 7 from rfl, windowNttPtr_pair 8 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_77 : decode (windowNttPtr 527) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (527 : Nat) = 64 * 8 + 15 from rfl, windowNttPtr_pair 8 15 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_78 : decode (windowNttPtr 535) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    10
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2098408, rip := false, fs := false })
    0
    false), 10) := by rw [show (535 : Nat) = 64 * 8 + 23 from rfl, windowNttPtr_pair 8 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_79 : decode (windowNttPtr 545) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (545 : Nat) = 64 * 8 + 33 from rfl, windowNttPtr_pair 8 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_80 : decode (windowNttPtr 553) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    12
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2099432, rip := false, fs := false })
    0
    false), 10) := by rw [show (553 : Nat) = 64 * 8 + 41 from rfl, windowNttPtr_pair 8 41 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_81 : decode (windowNttPtr 563) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    12
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (563 : Nat) = 64 * 8 + 51 from rfl, windowNttPtr_pair 8 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_82 : decode (windowNttPtr 569) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (569 : Nat) = 64 * 8 + 57 from rfl, windowNttPtr_pair 8 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_83 : decode (windowNttPtr 576) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    14
    12
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (576 : Nat) = 64 * 9 + 0 from rfl, windowNttPtr_pair 9 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_84 : decode (windowNttPtr 582) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 13)
    0
    32
    0
    false), 7) := by rw [show (582 : Nat) = 64 * 9 + 6 from rfl, windowNttPtr_pair 9 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_85 : decode (windowNttPtr 589) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 13 14 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (589 : Nat) = 64 * 9 + 13 from rfl, windowNttPtr_pair 9 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_86 : decode (windowNttPtr 596) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (596 : Nat) = 64 * 9 + 20 from rfl, windowNttPtr_pair 9 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_87 : decode (windowNttPtr 602) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (602 : Nat) = 64 * 9 + 26 from rfl, windowNttPtr_pair 9 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_88 : decode (windowNttPtr 608) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (608 : Nat) = 64 * 9 + 32 from rfl, windowNttPtr_pair 9 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_89 : decode (windowNttPtr 614) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    13
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (614 : Nat) = 64 * 9 + 38 from rfl, windowNttPtr_pair 9 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_90 : decode (windowNttPtr 620) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (620 : Nat) = 64 * 9 + 44 from rfl, windowNttPtr_pair 9 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_91 : decode (windowNttPtr 626) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    12
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (626 : Nat) = 64 * 9 + 50 from rfl, windowNttPtr_pair 9 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_92 : decode (windowNttPtr 632) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (632 : Nat) = 64 * 9 + 56 from rfl, windowNttPtr_pair 9 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_93 : decode (windowNttPtr 639) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (639 : Nat) = 64 * 9 + 63 from rfl, windowNttPtr_pair 9 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_94 : decode (windowNttPtr 645) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (645 : Nat) = 64 * 10 + 5 from rfl, windowNttPtr_pair 10 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_95 : decode (windowNttPtr 652) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (652 : Nat) = 64 * 10 + 12 from rfl, windowNttPtr_pair 10 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_96 : decode (windowNttPtr 659) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (659 : Nat) = 64 * 10 + 19 from rfl, windowNttPtr_pair 10 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_97 : decode (windowNttPtr 665) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (665 : Nat) = 64 * 10 + 25 from rfl, windowNttPtr_pair 10 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_98 : decode (windowNttPtr 671) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (671 : Nat) = 64 * 10 + 31 from rfl, windowNttPtr_pair 10 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_99 : decode (windowNttPtr 677) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (677 : Nat) = 64 * 10 + 37 from rfl, windowNttPtr_pair 10 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_100 : decode (windowNttPtr 683) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    11
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099448, rip := false, fs := false })
    0
    false), 11) := by rw [show (683 : Nat) = 64 * 10 + 43 from rfl, windowNttPtr_pair 10 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_101 : decode (windowNttPtr 694) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (694 : Nat) = 64 * 10 + 54 from rfl, windowNttPtr_pair 10 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_102 : decode (windowNttPtr 700) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (700 : Nat) = 64 * 10 + 60 from rfl, windowNttPtr_pair 10 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_103 : decode (windowNttPtr 706) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (706 : Nat) = 64 * 11 + 2 from rfl, windowNttPtr_pair 11 2 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_104 : decode (windowNttPtr 713) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (713 : Nat) = 64 * 11 + 9 from rfl, windowNttPtr_pair 11 9 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_105 : decode (windowNttPtr 719) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (719 : Nat) = 64 * 11 + 15 from rfl, windowNttPtr_pair 11 15 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_106 : decode (windowNttPtr 726) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 8 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (726 : Nat) = 64 * 11 + 22 from rfl, windowNttPtr_pair 11 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_107 : decode (windowNttPtr 733) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098424, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (733 : Nat) = 64 * 11 + 29 from rfl, windowNttPtr_pair 11 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_108 : decode (windowNttPtr 744) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (744 : Nat) = 64 * 11 + 40 from rfl, windowNttPtr_pair 11 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_109 : decode (windowNttPtr 750) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (750 : Nat) = 64 * 11 + 46 from rfl, windowNttPtr_pair 11 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_110 : decode (windowNttPtr 756) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (756 : Nat) = 64 * 11 + 52 from rfl, windowNttPtr_pair 11 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_111 : decode (windowNttPtr 762) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    13
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (762 : Nat) = 64 * 11 + 58 from rfl, windowNttPtr_pair 11 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_112 : decode (windowNttPtr 768) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100952, rip := false, fs := false })
    0
    false), 10) := by rw [show (768 : Nat) = 64 * 12 + 0 from rfl, windowNttPtr_pair 12 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_113 : decode (windowNttPtr 778) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101976, rip := false, fs := false })
    0
    false), 10) := by rw [show (778 : Nat) = 64 * 12 + 10 from rfl, windowNttPtr_pair 12 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_114 : decode (windowNttPtr 788) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103000, rip := false, fs := false })
    0
    false), 10) := by rw [show (788 : Nat) = 64 * 12 + 20 from rfl, windowNttPtr_pair 12 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_115 : decode (windowNttPtr 798) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104024, rip := false, fs := false })
    0
    false), 10) := by rw [show (798 : Nat) = 64 * 12 + 30 from rfl, windowNttPtr_pair 12 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_116 : decode (windowNttPtr 808) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 15 10 (Janus.Amd64.XLoc.xmm 8) 1 0 false), 7) := by rw [show (808 : Nat) = 64 * 12 + 40 from rfl, windowNttPtr_pair 12 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_117 : decode (windowNttPtr 815) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (815 : Nat) = 64 * 12 + 47 from rfl, windowNttPtr_pair 12 47 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_118 : decode (windowNttPtr 822) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (822 : Nat) = 64 * 12 + 54 from rfl, windowNttPtr_pair 12 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_119 : decode (windowNttPtr 828) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    16
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (828 : Nat) = 64 * 12 + 60 from rfl, windowNttPtr_pair 12 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_120 : decode (windowNttPtr 835) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    16
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (835 : Nat) = 64 * 13 + 3 from rfl, windowNttPtr_pair 13 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_121 : decode (windowNttPtr 841) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (841 : Nat) = 64 * 13 + 9 from rfl, windowNttPtr_pair 13 9 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_122 : decode (windowNttPtr 848) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100440, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (848 : Nat) = 64 * 13 + 16 from rfl, windowNttPtr_pair 13 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_123 : decode (windowNttPtr 858) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (858 : Nat) = 64 * 13 + 26 from rfl, windowNttPtr_pair 13 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_124 : decode (windowNttPtr 865) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (865 : Nat) = 64 * 13 + 33 from rfl, windowNttPtr_pair 13 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_125 : decode (windowNttPtr 871) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (871 : Nat) = 64 * 13 + 39 from rfl, windowNttPtr_pair 13 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_126 : decode (windowNttPtr 877) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 15)
    0
    0
    false), 6) := by rw [show (877 : Nat) = 64 * 13 + 45 from rfl, windowNttPtr_pair 13 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_127 : decode (windowNttPtr 883) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    15
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (883 : Nat) = 64 * 13 + 51 from rfl, windowNttPtr_pair 13 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_128 : decode (windowNttPtr 889) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 11 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (889 : Nat) = 64 * 13 + 57 from rfl, windowNttPtr_pair 13 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_129 : decode (windowNttPtr 896) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (896 : Nat) = 64 * 14 + 0 from rfl, windowNttPtr_pair 14 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_130 : decode (windowNttPtr 903) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (903 : Nat) = 64 * 14 + 7 from rfl, windowNttPtr_pair 14 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_131 : decode (windowNttPtr 909) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    15
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (909 : Nat) = 64 * 14 + 13 from rfl, windowNttPtr_pair 14 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_132 : decode (windowNttPtr 916) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    15
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (916 : Nat) = 64 * 14 + 20 from rfl, windowNttPtr_pair 14 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_133 : decode (windowNttPtr 922) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (922 : Nat) = 64 * 14 + 26 from rfl, windowNttPtr_pair 14 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_134 : decode (windowNttPtr 929) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (929 : Nat) = 64 * 14 + 33 from rfl, windowNttPtr_pair 14 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_135 : decode (windowNttPtr 936) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101464, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (936 : Nat) = 64 * 14 + 40 from rfl, windowNttPtr_pair 14 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_136 : decode (windowNttPtr 946) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (946 : Nat) = 64 * 14 + 50 from rfl, windowNttPtr_pair 14 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_137 : decode (windowNttPtr 952) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (952 : Nat) = 64 * 14 + 56 from rfl, windowNttPtr_pair 14 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_138 : decode (windowNttPtr 958) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (958 : Nat) = 64 * 14 + 62 from rfl, windowNttPtr_pair 14 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_139 : decode (windowNttPtr 964) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (964 : Nat) = 64 * 15 + 4 from rfl, windowNttPtr_pair 15 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_140 : decode (windowNttPtr 970) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (970 : Nat) = 64 * 15 + 10 from rfl, windowNttPtr_pair 15 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_141 : decode (windowNttPtr 976) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    8
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (976 : Nat) = 64 * 15 + 16 from rfl, windowNttPtr_pair 15 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_142 : decode (windowNttPtr 982) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (982 : Nat) = 64 * 15 + 22 from rfl, windowNttPtr_pair 15 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_143 : decode (windowNttPtr 988) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (988 : Nat) = 64 * 15 + 28 from rfl, windowNttPtr_pair 15 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_144 : decode (windowNttPtr 995) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (995 : Nat) = 64 * 15 + 35 from rfl, windowNttPtr_pair 15 35 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_145 : decode (windowNttPtr 1001) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (1001 : Nat) = 64 * 15 + 41 from rfl, windowNttPtr_pair 15 41 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_146 : decode (windowNttPtr 1008) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1008 : Nat) = 64 * 15 + 48 from rfl, windowNttPtr_pair 15 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_147 : decode (windowNttPtr 1015) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102488, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1015 : Nat) = 64 * 15 + 55 from rfl, windowNttPtr_pair 15 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_148 : decode (windowNttPtr 1025) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1025 : Nat) = 64 * 16 + 1 from rfl, windowNttPtr_pair 16 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_149 : decode (windowNttPtr 1031) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1031 : Nat) = 64 * 16 + 7 from rfl, windowNttPtr_pair 16 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_150 : decode (windowNttPtr 1037) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1037 : Nat) = 64 * 16 + 13 from rfl, windowNttPtr_pair 16 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_151 : decode (windowNttPtr 1043) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1043 : Nat) = 64 * 16 + 19 from rfl, windowNttPtr_pair 16 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_152 : decode (windowNttPtr 1049) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 11 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (1049 : Nat) = 64 * 16 + 25 from rfl, windowNttPtr_pair 16 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_153 : decode (windowNttPtr 1056) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1056 : Nat) = 64 * 16 + 32 from rfl, windowNttPtr_pair 16 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_154 : decode (windowNttPtr 1062) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1062 : Nat) = 64 * 16 + 38 from rfl, windowNttPtr_pair 16 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_155 : decode (windowNttPtr 1069) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 14)
    0
    32
    0
    false), 7) := by rw [show (1069 : Nat) = 64 * 16 + 45 from rfl, windowNttPtr_pair 16 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_156 : decode (windowNttPtr 1076) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1076 : Nat) = 64 * 16 + 52 from rfl, windowNttPtr_pair 16 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_157 : decode (windowNttPtr 1082) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1082 : Nat) = 64 * 16 + 58 from rfl, windowNttPtr_pair 16 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_158 : decode (windowNttPtr 1089) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1089 : Nat) = 64 * 17 + 1 from rfl, windowNttPtr_pair 17 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_159 : decode (windowNttPtr 1096) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103512, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1096 : Nat) = 64 * 17 + 8 from rfl, windowNttPtr_pair 17 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_160 : decode (windowNttPtr 1106) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1106 : Nat) = 64 * 17 + 18 from rfl, windowNttPtr_pair 17 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_161 : decode (windowNttPtr 1112) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1112 : Nat) = 64 * 17 + 24 from rfl, windowNttPtr_pair 17 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_162 : decode (windowNttPtr 1118) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (1118 : Nat) = 64 * 17 + 30 from rfl, windowNttPtr_pair 17 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_163 : decode (windowNttPtr 1125) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1125 : Nat) = 64 * 17 + 37 from rfl, windowNttPtr_pair 17 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_164 : decode (windowNttPtr 1131) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1131 : Nat) = 64 * 17 + 43 from rfl, windowNttPtr_pair 17 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_165 : decode (windowNttPtr 1137) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 11) (Janus.Amd64.XLoc.xmm 10) 0 false), 6) := by rw [show (1137 : Nat) = 64 * 17 + 49 from rfl, windowNttPtr_pair 17 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_166 : decode (windowNttPtr 1143) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 11 2 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1143 : Nat) = 64 * 17 + 55 from rfl, windowNttPtr_pair 17 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_167 : decode (windowNttPtr 1149) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 10 3 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1149 : Nat) = 64 * 17 + 61 from rfl, windowNttPtr_pair 17 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_168 : decode (windowNttPtr 1155) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1155 : Nat) = 64 * 18 + 3 from rfl, windowNttPtr_pair 18 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_169 : decode (windowNttPtr 1161) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    8
    (Janus.Amd64.XLoc.xmm 8)
    0
    23
    0
    false), 7) := by rw [show (1161 : Nat) = 64 * 18 + 9 from rfl, windowNttPtr_pair 18 9 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_170 : decode (windowNttPtr 1168) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1168 : Nat) = 64 * 18 + 16 from rfl, windowNttPtr_pair 18 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_171 : decode (windowNttPtr 1174) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1174 : Nat) = 64 * 18 + 22 from rfl, windowNttPtr_pair 18 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_172 : decode (windowNttPtr 1180) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 8) 0 0), 6) := by rw [show (1180 : Nat) = 64 * 18 + 28 from rfl, windowNttPtr_pair 18 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_173 : decode (windowNttPtr 1186) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1186 : Nat) = 64 * 18 + 34 from rfl, windowNttPtr_pair 18 34 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_174 : decode (windowNttPtr 1192) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1192 : Nat) = 64 * 18 + 40 from rfl, windowNttPtr_pair 18 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_175 : decode (windowNttPtr 1198) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1198 : Nat) = 64 * 18 + 46 from rfl, windowNttPtr_pair 18 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_176 : decode (windowNttPtr 1204) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1204 : Nat) = 64 * 18 + 52 from rfl, windowNttPtr_pair 18 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_177 : decode (windowNttPtr 1210) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    23
    0
    false), 7) := by rw [show (1210 : Nat) = 64 * 18 + 58 from rfl, windowNttPtr_pair 18 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_178 : decode (windowNttPtr 1217) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1217 : Nat) = 64 * 19 + 1 from rfl, windowNttPtr_pair 19 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_179 : decode (windowNttPtr 1223) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1223 : Nat) = 64 * 19 + 7 from rfl, windowNttPtr_pair 19 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_180 : decode (windowNttPtr 1229) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 10) 0 0), 6) := by rw [show (1229 : Nat) = 64 * 19 + 13 from rfl, windowNttPtr_pair 19 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_181 : decode (windowNttPtr 1235) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1235 : Nat) = 64 * 19 + 19 from rfl, windowNttPtr_pair 19 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_182 : decode (windowNttPtr 1241) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1241 : Nat) = 64 * 19 + 25 from rfl, windowNttPtr_pair 19 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_183 : decode (windowNttPtr 1247) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1247 : Nat) = 64 * 19 + 31 from rfl, windowNttPtr_pair 19 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_184 : decode (windowNttPtr 1253) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    11
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099452, rip := false, fs := false })
    0
    false), 11) := by rw [show (1253 : Nat) = 64 * 19 + 37 from rfl, windowNttPtr_pair 19 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_185 : decode (windowNttPtr 1264) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1264 : Nat) = 64 * 19 + 48 from rfl, windowNttPtr_pair 19 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_186 : decode (windowNttPtr 1270) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1270 : Nat) = 64 * 19 + 54 from rfl, windowNttPtr_pair 19 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_187 : decode (windowNttPtr 1277) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1277 : Nat) = 64 * 19 + 61 from rfl, windowNttPtr_pair 19 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_188 : decode (windowNttPtr 1283) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1283 : Nat) = 64 * 20 + 3 from rfl, windowNttPtr_pair 20 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_189 : decode (windowNttPtr 1290) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098428, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (1290 : Nat) = 64 * 20 + 10 from rfl, windowNttPtr_pair 20 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_190 : decode (windowNttPtr 1301) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1301 : Nat) = 64 * 20 + 21 from rfl, windowNttPtr_pair 20 21 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_191 : decode (windowNttPtr 1308) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1308 : Nat) = 64 * 20 + 28 from rfl, windowNttPtr_pair 20 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_192 : decode (windowNttPtr 1314) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1314 : Nat) = 64 * 20 + 34 from rfl, windowNttPtr_pair 20 34 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_193 : decode (windowNttPtr 1320) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1320 : Nat) = 64 * 20 + 40 from rfl, windowNttPtr_pair 20 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_194 : decode (windowNttPtr 1326) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1326 : Nat) = 64 * 20 + 46 from rfl, windowNttPtr_pair 20 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_195 : decode (windowNttPtr 1332) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101016, rip := false, fs := false })
    0
    false), 10) := by rw [show (1332 : Nat) = 64 * 20 + 52 from rfl, windowNttPtr_pair 20 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_196 : decode (windowNttPtr 1342) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102040, rip := false, fs := false })
    0
    false), 10) := by rw [show (1342 : Nat) = 64 * 20 + 62 from rfl, windowNttPtr_pair 20 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_197 : decode (windowNttPtr 1352) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103064, rip := false, fs := false })
    0
    false), 10) := by rw [show (1352 : Nat) = 64 * 21 + 8 from rfl, windowNttPtr_pair 21 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_198 : decode (windowNttPtr 1362) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104088, rip := false, fs := false })
    0
    false), 10) := by rw [show (1362 : Nat) = 64 * 21 + 18 from rfl, windowNttPtr_pair 21 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_199 : decode (windowNttPtr 1372) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 15 11 (Janus.Amd64.XLoc.xmm 7) 1 0 false), 7) := by rw [show (1372 : Nat) = 64 * 21 + 28 from rfl, windowNttPtr_pair 21 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_200 : decode (windowNttPtr 1379) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 7 11 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1379 : Nat) = 64 * 21 + 35 from rfl, windowNttPtr_pair 21 35 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_201 : decode (windowNttPtr 1386) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1386 : Nat) = 64 * 21 + 42 from rfl, windowNttPtr_pair 21 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_202 : decode (windowNttPtr 1392) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    16
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1392 : Nat) = 64 * 21 + 48 from rfl, windowNttPtr_pair 21 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_203 : decode (windowNttPtr 1399) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    16
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1399 : Nat) = 64 * 21 + 55 from rfl, windowNttPtr_pair 21 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_204 : decode (windowNttPtr 1405) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1405 : Nat) = 64 * 21 + 61 from rfl, windowNttPtr_pair 21 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_205 : decode (windowNttPtr 1412) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 11 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1412 : Nat) = 64 * 22 + 4 from rfl, windowNttPtr_pair 22 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_206 : decode (windowNttPtr 1419) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100504, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1419 : Nat) = 64 * 22 + 11 from rfl, windowNttPtr_pair 22 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_207 : decode (windowNttPtr 1429) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1429 : Nat) = 64 * 22 + 21 from rfl, windowNttPtr_pair 22 21 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_208 : decode (windowNttPtr 1435) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1435 : Nat) = 64 * 22 + 27 from rfl, windowNttPtr_pair 22 27 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_209 : decode (windowNttPtr 1441) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 15)
    0
    0
    false), 6) := by rw [show (1441 : Nat) = 64 * 22 + 33 from rfl, windowNttPtr_pair 22 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_210 : decode (windowNttPtr 1447) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    15
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1447 : Nat) = 64 * 22 + 39 from rfl, windowNttPtr_pair 22 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_211 : decode (windowNttPtr 1453) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 11 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1453 : Nat) = 64 * 22 + 45 from rfl, windowNttPtr_pair 22 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_212 : decode (windowNttPtr 1460) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 7 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1460 : Nat) = 64 * 22 + 52 from rfl, windowNttPtr_pair 22 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_213 : decode (windowNttPtr 1467) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1467 : Nat) = 64 * 22 + 59 from rfl, windowNttPtr_pair 22 59 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_214 : decode (windowNttPtr 1473) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    15
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1473 : Nat) = 64 * 23 + 1 from rfl, windowNttPtr_pair 23 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_215 : decode (windowNttPtr 1480) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    15
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1480 : Nat) = 64 * 23 + 8 from rfl, windowNttPtr_pair 23 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_216 : decode (windowNttPtr 1486) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1486 : Nat) = 64 * 23 + 14 from rfl, windowNttPtr_pair 23 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_217 : decode (windowNttPtr 1493) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1493 : Nat) = 64 * 23 + 21 from rfl, windowNttPtr_pair 23 21 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_218 : decode (windowNttPtr 1500) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101528, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1500 : Nat) = 64 * 23 + 28 from rfl, windowNttPtr_pair 23 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_219 : decode (windowNttPtr 1510) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1510 : Nat) = 64 * 23 + 38 from rfl, windowNttPtr_pair 23 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_220 : decode (windowNttPtr 1516) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1516 : Nat) = 64 * 23 + 44 from rfl, windowNttPtr_pair 23 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_221 : decode (windowNttPtr 1522) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1522 : Nat) = 64 * 23 + 50 from rfl, windowNttPtr_pair 23 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_222 : decode (windowNttPtr 1528) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1528 : Nat) = 64 * 23 + 56 from rfl, windowNttPtr_pair 23 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_223 : decode (windowNttPtr 1534) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1534 : Nat) = 64 * 23 + 62 from rfl, windowNttPtr_pair 23 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_224 : decode (windowNttPtr 1540) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    7
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1540 : Nat) = 64 * 24 + 4 from rfl, windowNttPtr_pair 24 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_225 : decode (windowNttPtr 1546) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1546 : Nat) = 64 * 24 + 10 from rfl, windowNttPtr_pair 24 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_226 : decode (windowNttPtr 1552) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1552 : Nat) = 64 * 24 + 16 from rfl, windowNttPtr_pair 24 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_227 : decode (windowNttPtr 1559) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1559 : Nat) = 64 * 24 + 23 from rfl, windowNttPtr_pair 24 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_228 : decode (windowNttPtr 1565) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1565 : Nat) = 64 * 24 + 29 from rfl, windowNttPtr_pair 24 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_229 : decode (windowNttPtr 1572) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1572 : Nat) = 64 * 24 + 36 from rfl, windowNttPtr_pair 24 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_230 : decode (windowNttPtr 1579) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102552, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1579 : Nat) = 64 * 24 + 43 from rfl, windowNttPtr_pair 24 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_231 : decode (windowNttPtr 1589) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1589 : Nat) = 64 * 24 + 53 from rfl, windowNttPtr_pair 24 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_232 : decode (windowNttPtr 1595) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1595 : Nat) = 64 * 24 + 59 from rfl, windowNttPtr_pair 24 59 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_233 : decode (windowNttPtr 1601) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1601 : Nat) = 64 * 25 + 1 from rfl, windowNttPtr_pair 25 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_234 : decode (windowNttPtr 1607) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1607 : Nat) = 64 * 25 + 7 from rfl, windowNttPtr_pair 25 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_235 : decode (windowNttPtr 1613) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 11 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1613 : Nat) = 64 * 25 + 13 from rfl, windowNttPtr_pair 25 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_236 : decode (windowNttPtr 1620) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1620 : Nat) = 64 * 25 + 20 from rfl, windowNttPtr_pair 25 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_237 : decode (windowNttPtr 1626) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1626 : Nat) = 64 * 25 + 26 from rfl, windowNttPtr_pair 25 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_238 : decode (windowNttPtr 1633) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 14)
    0
    32
    0
    false), 7) := by rw [show (1633 : Nat) = 64 * 25 + 33 from rfl, windowNttPtr_pair 25 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_239 : decode (windowNttPtr 1640) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1640 : Nat) = 64 * 25 + 40 from rfl, windowNttPtr_pair 25 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_240 : decode (windowNttPtr 1646) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1646 : Nat) = 64 * 25 + 46 from rfl, windowNttPtr_pair 25 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_241 : decode (windowNttPtr 1653) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103576, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1653 : Nat) = 64 * 25 + 53 from rfl, windowNttPtr_pair 25 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_242 : decode (windowNttPtr 1663) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1663 : Nat) = 64 * 25 + 63 from rfl, windowNttPtr_pair 25 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_243 : decode (windowNttPtr 1670) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1670 : Nat) = 64 * 26 + 6 from rfl, windowNttPtr_pair 26 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_244 : decode (windowNttPtr 1676) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1676 : Nat) = 64 * 26 + 12 from rfl, windowNttPtr_pair 26 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_245 : decode (windowNttPtr 1682) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 7 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1682 : Nat) = 64 * 26 + 18 from rfl, windowNttPtr_pair 26 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_246 : decode (windowNttPtr 1689) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1689 : Nat) = 64 * 26 + 25 from rfl, windowNttPtr_pair 26 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_247 : decode (windowNttPtr 1695) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1695 : Nat) = 64 * 26 + 31 from rfl, windowNttPtr_pair 26 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_248 : decode (windowNttPtr 1701) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 11) (Janus.Amd64.XLoc.xmm 9) 0 false), 6) := by rw [show (1701 : Nat) = 64 * 26 + 37 from rfl, windowNttPtr_pair 26 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_249 : decode (windowNttPtr 1707) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 11 2 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (1707 : Nat) = 64 * 26 + 43 from rfl, windowNttPtr_pair 26 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_250 : decode (windowNttPtr 1713) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 9 3 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (1713 : Nat) = 64 * 26 + 49 from rfl, windowNttPtr_pair 26 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_251 : decode (windowNttPtr 1719) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1719 : Nat) = 64 * 26 + 55 from rfl, windowNttPtr_pair 26 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_252 : decode (windowNttPtr 1725) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    23
    0
    false), 7) := by rw [show (1725 : Nat) = 64 * 26 + 61 from rfl, windowNttPtr_pair 26 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_253 : decode (windowNttPtr 1732) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1732 : Nat) = 64 * 27 + 4 from rfl, windowNttPtr_pair 27 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_254 : decode (windowNttPtr 1738) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1738 : Nat) = 64 * 27 + 10 from rfl, windowNttPtr_pair 27 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_255 : decode (windowNttPtr 1744) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 7) 0 0), 6) := by rw [show (1744 : Nat) = 64 * 27 + 16 from rfl, windowNttPtr_pair 27 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_256 : decode (windowNttPtr 1750) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1750 : Nat) = 64 * 27 + 22 from rfl, windowNttPtr_pair 27 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_257 : decode (windowNttPtr 1756) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1756 : Nat) = 64 * 27 + 28 from rfl, windowNttPtr_pair 27 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_258 : decode (windowNttPtr 1762) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1762 : Nat) = 64 * 27 + 34 from rfl, windowNttPtr_pair 27 34 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_259 : decode (windowNttPtr 1768) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1768 : Nat) = 64 * 27 + 40 from rfl, windowNttPtr_pair 27 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_260 : decode (windowNttPtr 1774) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    23
    0
    false), 7) := by rw [show (1774 : Nat) = 64 * 27 + 46 from rfl, windowNttPtr_pair 27 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_261 : decode (windowNttPtr 1781) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1781 : Nat) = 64 * 27 + 53 from rfl, windowNttPtr_pair 27 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_262 : decode (windowNttPtr 1787) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1787 : Nat) = 64 * 27 + 59 from rfl, windowNttPtr_pair 27 59 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_263 : decode (windowNttPtr 1793) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 9) 0 0), 6) := by rw [show (1793 : Nat) = 1792 + 1 from rfl, windowNttPtr_penult 1]; decide +kernel
theorem decodeNttPtr_264 : decode (windowNttPtr 1799) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1799 : Nat) = 1792 + 7 from rfl, windowNttPtr_penult 7]; decide +kernel
theorem decodeNttPtr_265 : decode (windowNttPtr 1805) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1805 : Nat) = 1792 + 13 from rfl, windowNttPtr_penult 13]; decide +kernel
theorem decodeNttPtr_266 : decode (windowNttPtr 1811) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1811 : Nat) = 1792 + 19 from rfl, windowNttPtr_penult 19]; decide +kernel
theorem decodeNttPtr_267 : decode (windowNttPtr 1817) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (1817 : Nat) = 1792 + 25 from rfl, windowNttPtr_penult 25]; decide +kernel
theorem decodeNttPtr_268 : decode (windowNttPtr 1824) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 8) := by rw [show (1824 : Nat) = 1792 + 32 from rfl, windowNttPtr_penult 32]; decide +kernel
theorem decodeNttPtr_269 : decode (windowNttPtr 1832) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 8) := by rw [show (1832 : Nat) = 1792 + 40 from rfl, windowNttPtr_penult 40]; decide +kernel
theorem decodeNttPtr_270 : decode (windowNttPtr 1840) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 8) := by rw [show (1840 : Nat) = 1792 + 48 from rfl, windowNttPtr_penult 48]; decide +kernel
theorem decodeNttPtr_271 : decode (windowNttPtr 1848) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.sub) 64 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.imm 18446744073709551488), 4) := by rw [show (1848 : Nat) = 1792 + 56 from rfl, windowNttPtr_penult 56]; decide +kernel
theorem decodeNttPtr_272 : decode (windowNttPtr 1852) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 4), 4) := by rw [show (1852 : Nat) = 1792 + 60 from rfl, windowNttPtr_penult 60]; decide +kernel
theorem decodeNttPtr_273 : decode (windowNttPtr 1856) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 16), 4) := by rw [show (1856 : Nat) = 1856 + 0 from rfl, windowNttPtr_last 0]; decide +kernel
theorem decodeNttPtr_274 : decode (windowNttPtr 1860) = some (Janus.Amd64.Instr.jcc 5 18446744073709550262, 6) := by rw [show (1860 : Nat) = 1856 + 4 from rfl, windowNttPtr_last 4]; decide +kernel
theorem decodeNttPtr_275 : decode (windowNttPtr 1866) = some (Janus.Amd64.Instr.vzeroupper, 3) := by rw [show (1866 : Nat) = 1856 + 10 from rfl, windowNttPtr_last 10]; decide +kernel
theorem decodeNttPtr_276 : decode (windowNttPtr 1869) = some (Janus.Amd64.Instr.ret 0, 1) := by rw [show (1869 : Nat) = 1856 + 13 from rfl, windowNttPtr_last 13]; decide +kernel
end MldsaAvx512X86
