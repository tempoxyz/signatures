import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

theorem decodeNttPtr_0 : decode (windowNttPtr 0) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 18446744073709551360), 7) := by rw [show (0 : Nat) = 64 * 0 + 0 from rfl, windowNttPtr_pair 0 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_1 : decode (windowNttPtr 7) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532319, rip := true, fs := false })
    0
    false), 10) := by rw [show (7 : Nat) = 64 * 0 + 7 from rfl, windowNttPtr_pair 0 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_2 : decode (windowNttPtr 17) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532405, rip := true, fs := false })
    0
    false), 10) := by rw [show (17 : Nat) = 64 * 0 + 17 from rfl, windowNttPtr_pair 0 17 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_3 : decode (windowNttPtr 27) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531647, rip := true, fs := false })
    0
    false), 10) := by rw [show (27 : Nat) = 64 * 0 + 27 from rfl, windowNttPtr_pair 0 27 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_4 : decode (windowNttPtr 37) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    1
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531693, rip := true, fs := false })
    0
    false), 10) := by rw [show (37 : Nat) = 64 * 0 + 37 from rfl, windowNttPtr_pair 0 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_5 : decode (windowNttPtr 47) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532287, rip := true, fs := false })
    0
    false), 10) := by rw [show (47 : Nat) = 64 * 0 + 47 from rfl, windowNttPtr_pair 0 47 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_6 : decode (windowNttPtr 57) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531649, rip := true, fs := false })
    0
    false), 10) := by rw [show (57 : Nat) = 64 * 0 + 57 from rfl, windowNttPtr_pair 0 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_7 : decode (windowNttPtr 67) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532339, rip := true, fs := false })
    0
    false), 10) := by rw [show (67 : Nat) = 64 * 1 + 3 from rfl, windowNttPtr_pair 1 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_8 : decode (windowNttPtr 77) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531617, rip := true, fs := false })
    0
    false), 10) := by rw [show (77 : Nat) = 64 * 1 + 13 from rfl, windowNttPtr_pair 1 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_9 : decode (windowNttPtr 87) = some (Janus.Amd64.Instr.nop, 9) := by rw [show (87 : Nat) = 64 * 1 + 23 from rfl, windowNttPtr_pair 1 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_10 : decode (windowNttPtr 96) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 8) := by rw [show (96 : Nat) = 64 * 1 + 32 from rfl, windowNttPtr_pair 1 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_11 : decode (windowNttPtr 104) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (104 : Nat) = 64 * 1 + 40 from rfl, windowNttPtr_pair 1 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_12 : decode (windowNttPtr 112) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 8) := by rw [show (112 : Nat) = 64 * 1 + 48 from rfl, windowNttPtr_pair 1 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_13 : decode (windowNttPtr 120) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 1024, rip := false, fs := false })
    0
    false), 8) := by rw [show (120 : Nat) = 64 * 1 + 56 from rfl, windowNttPtr_pair 1 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_14 : decode (windowNttPtr 128) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    10
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (128 : Nat) = 64 * 2 + 0 from rfl, windowNttPtr_pair 2 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_15 : decode (windowNttPtr 134) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (134 : Nat) = 64 * 2 + 6 from rfl, windowNttPtr_pair 2 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_16 : decode (windowNttPtr 141) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (141 : Nat) = 64 * 2 + 13 from rfl, windowNttPtr_pair 2 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_17 : decode (windowNttPtr 147) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (147 : Nat) = 64 * 2 + 19 from rfl, windowNttPtr_pair 2 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_18 : decode (windowNttPtr 154) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (154 : Nat) = 64 * 2 + 26 from rfl, windowNttPtr_pair 2 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_19 : decode (windowNttPtr 161) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (161 : Nat) = 64 * 2 + 33 from rfl, windowNttPtr_pair 2 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_20 : decode (windowNttPtr 167) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (167 : Nat) = 64 * 2 + 39 from rfl, windowNttPtr_pair 2 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_21 : decode (windowNttPtr 173) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (173 : Nat) = 64 * 2 + 45 from rfl, windowNttPtr_pair 2 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_22 : decode (windowNttPtr 179) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (179 : Nat) = 64 * 2 + 51 from rfl, windowNttPtr_pair 2 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_23 : decode (windowNttPtr 185) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (185 : Nat) = 64 * 2 + 57 from rfl, windowNttPtr_pair 2 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_24 : decode (windowNttPtr 191) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (191 : Nat) = 64 * 2 + 63 from rfl, windowNttPtr_pair 2 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_25 : decode (windowNttPtr 197) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (197 : Nat) = 64 * 3 + 5 from rfl, windowNttPtr_pair 3 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_26 : decode (windowNttPtr 204) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (204 : Nat) = 64 * 3 + 12 from rfl, windowNttPtr_pair 3 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_27 : decode (windowNttPtr 210) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (210 : Nat) = 64 * 3 + 18 from rfl, windowNttPtr_pair 3 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_28 : decode (windowNttPtr 217) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (217 : Nat) = 64 * 3 + 25 from rfl, windowNttPtr_pair 3 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_29 : decode (windowNttPtr 224) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (224 : Nat) = 64 * 3 + 32 from rfl, windowNttPtr_pair 3 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_30 : decode (windowNttPtr 230) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (230 : Nat) = 64 * 3 + 38 from rfl, windowNttPtr_pair 3 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_31 : decode (windowNttPtr 236) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (236 : Nat) = 64 * 3 + 44 from rfl, windowNttPtr_pair 3 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_32 : decode (windowNttPtr 242) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (242 : Nat) = 64 * 3 + 50 from rfl, windowNttPtr_pair 3 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_33 : decode (windowNttPtr 248) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (248 : Nat) = 64 * 3 + 56 from rfl, windowNttPtr_pair 3 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_34 : decode (windowNttPtr 254) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (254 : Nat) = 64 * 3 + 62 from rfl, windowNttPtr_pair 3 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_35 : decode (windowNttPtr 260) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (260 : Nat) = 64 * 4 + 4 from rfl, windowNttPtr_pair 4 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_36 : decode (windowNttPtr 267) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (267 : Nat) = 64 * 4 + 11 from rfl, windowNttPtr_pair 4 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_37 : decode (windowNttPtr 273) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (273 : Nat) = 64 * 4 + 17 from rfl, windowNttPtr_pair 4 17 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_38 : decode (windowNttPtr 280) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (280 : Nat) = 64 * 4 + 24 from rfl, windowNttPtr_pair 4 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_39 : decode (windowNttPtr 287) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (287 : Nat) = 64 * 4 + 31 from rfl, windowNttPtr_pair 4 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_40 : decode (windowNttPtr 293) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (293 : Nat) = 64 * 4 + 37 from rfl, windowNttPtr_pair 4 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_41 : decode (windowNttPtr 299) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (299 : Nat) = 64 * 4 + 43 from rfl, windowNttPtr_pair 4 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_42 : decode (windowNttPtr 305) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (305 : Nat) = 64 * 4 + 49 from rfl, windowNttPtr_pair 4 49 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_43 : decode (windowNttPtr 311) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    10
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (311 : Nat) = 64 * 4 + 55 from rfl, windowNttPtr_pair 4 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_44 : decode (windowNttPtr 317) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (317 : Nat) = 64 * 4 + 61 from rfl, windowNttPtr_pair 4 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_45 : decode (windowNttPtr 323) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (323 : Nat) = 64 * 5 + 3 from rfl, windowNttPtr_pair 5 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_46 : decode (windowNttPtr 330) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (330 : Nat) = 64 * 5 + 10 from rfl, windowNttPtr_pair 5 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_47 : decode (windowNttPtr 336) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (336 : Nat) = 64 * 5 + 16 from rfl, windowNttPtr_pair 5 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_48 : decode (windowNttPtr 343) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (343 : Nat) = 64 * 5 + 23 from rfl, windowNttPtr_pair 5 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_49 : decode (windowNttPtr 350) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (350 : Nat) = 64 * 5 + 30 from rfl, windowNttPtr_pair 5 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_50 : decode (windowNttPtr 356) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (356 : Nat) = 64 * 5 + 36 from rfl, windowNttPtr_pair 5 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_51 : decode (windowNttPtr 362) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (362 : Nat) = 64 * 5 + 42 from rfl, windowNttPtr_pair 5 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_52 : decode (windowNttPtr 368) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (368 : Nat) = 64 * 5 + 48 from rfl, windowNttPtr_pair 5 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_53 : decode (windowNttPtr 374) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (374 : Nat) = 64 * 5 + 54 from rfl, windowNttPtr_pair 5 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_54 : decode (windowNttPtr 380) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 11)
    0
    false), 8) := by rw [show (380 : Nat) = 64 * 5 + 60 from rfl, windowNttPtr_pair 5 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_55 : decode (windowNttPtr 388) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 8) := by rw [show (388 : Nat) = 64 * 6 + 4 from rfl, windowNttPtr_pair 6 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_56 : decode (windowNttPtr 396) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 12)
    0
    false), 8) := by rw [show (396 : Nat) = 64 * 6 + 12 from rfl, windowNttPtr_pair 6 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_57 : decode (windowNttPtr 404) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 1024, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 8) := by rw [show (404 : Nat) = 64 * 6 + 20 from rfl, windowNttPtr_pair 6 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_58 : decode (windowNttPtr 412) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 64), 4) := by rw [show (412 : Nat) = 64 * 6 + 28 from rfl, windowNttPtr_pair 6 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_59 : decode (windowNttPtr 416) = some (Janus.Amd64.Instr.jcc 5 18446744073709551290, 6) := by rw [show (416 : Nat) = 64 * 6 + 32 from rfl, windowNttPtr_pair 6 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_60 : decode (windowNttPtr 422) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 2) := by rw [show (422 : Nat) = 64 * 6 + 38 from rfl, windowNttPtr_pair 6 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_61 : decode (windowNttPtr 424) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531758, rip := true, fs := false })
    0
    false), 10) := by rw [show (424 : Nat) = 64 * 6 + 40 from rfl, windowNttPtr_pair 6 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_62 : decode (windowNttPtr 434) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531812, rip := true, fs := false })
    0
    false), 10) := by rw [show (434 : Nat) = 64 * 6 + 50 from rfl, windowNttPtr_pair 6 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_63 : decode (windowNttPtr 444) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531234, rip := true, fs := false })
    0
    false), 10) := by rw [show (444 : Nat) = 64 * 6 + 60 from rfl, windowNttPtr_pair 6 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_64 : decode (windowNttPtr 454) = some (Janus.Amd64.Instr.vop (Janus.Amd64.SseOp.xor) 128 5 5 (Janus.Amd64.XLoc.xmm 5), 4) := by rw [show (454 : Nat) = 64 * 7 + 6 from rfl, windowNttPtr_pair 7 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_65 : decode (windowNttPtr 458) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531292, rip := true, fs := false })
    0
    false), 10) := by rw [show (458 : Nat) = 64 * 7 + 10 from rfl, windowNttPtr_pair 7 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_66 : decode (windowNttPtr 468) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 1)), 2) := by rw [show (468 : Nat) = 64 * 7 + 20 from rfl, windowNttPtr_pair 7 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_67 : decode (windowNttPtr 470) = some (Janus.Amd64.Instr.nop, 10) := by rw [show (470 : Nat) = 64 * 7 + 22 from rfl, windowNttPtr_pair 7 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_68 : decode (windowNttPtr 480) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (480 : Nat) = 64 * 7 + 32 from rfl, windowNttPtr_pair 7 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_69 : decode (windowNttPtr 487) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (487 : Nat) = 64 * 7 + 39 from rfl, windowNttPtr_pair 7 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_70 : decode (windowNttPtr 495) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (495 : Nat) = 64 * 7 + 47 from rfl, windowNttPtr_pair 7 47 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_71 : decode (windowNttPtr 503) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    10
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2098408, rip := false, fs := false })
    0
    false), 10) := by rw [show (503 : Nat) = 64 * 7 + 55 from rfl, windowNttPtr_pair 7 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_72 : decode (windowNttPtr 513) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (513 : Nat) = 64 * 8 + 1 from rfl, windowNttPtr_pair 8 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_73 : decode (windowNttPtr 521) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    12
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2099432, rip := false, fs := false })
    0
    false), 10) := by rw [show (521 : Nat) = 64 * 8 + 9 from rfl, windowNttPtr_pair 8 9 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_74 : decode (windowNttPtr 531) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    12
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (531 : Nat) = 64 * 8 + 19 from rfl, windowNttPtr_pair 8 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_75 : decode (windowNttPtr 537) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (537 : Nat) = 64 * 8 + 25 from rfl, windowNttPtr_pair 8 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_76 : decode (windowNttPtr 544) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    14
    12
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (544 : Nat) = 64 * 8 + 32 from rfl, windowNttPtr_pair 8 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_77 : decode (windowNttPtr 550) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 13)
    0
    32
    0
    false), 7) := by rw [show (550 : Nat) = 64 * 8 + 38 from rfl, windowNttPtr_pair 8 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_78 : decode (windowNttPtr 557) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 13 14 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (557 : Nat) = 64 * 8 + 45 from rfl, windowNttPtr_pair 8 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_79 : decode (windowNttPtr 564) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (564 : Nat) = 64 * 8 + 52 from rfl, windowNttPtr_pair 8 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_80 : decode (windowNttPtr 570) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (570 : Nat) = 64 * 8 + 58 from rfl, windowNttPtr_pair 8 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_81 : decode (windowNttPtr 576) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (576 : Nat) = 64 * 9 + 0 from rfl, windowNttPtr_pair 9 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_82 : decode (windowNttPtr 582) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    13
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (582 : Nat) = 64 * 9 + 6 from rfl, windowNttPtr_pair 9 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_83 : decode (windowNttPtr 588) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (588 : Nat) = 64 * 9 + 12 from rfl, windowNttPtr_pair 9 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_84 : decode (windowNttPtr 594) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    12
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (594 : Nat) = 64 * 9 + 18 from rfl, windowNttPtr_pair 9 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_85 : decode (windowNttPtr 600) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (600 : Nat) = 64 * 9 + 24 from rfl, windowNttPtr_pair 9 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_86 : decode (windowNttPtr 607) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (607 : Nat) = 64 * 9 + 31 from rfl, windowNttPtr_pair 9 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_87 : decode (windowNttPtr 613) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (613 : Nat) = 64 * 9 + 37 from rfl, windowNttPtr_pair 9 37 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_88 : decode (windowNttPtr 620) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (620 : Nat) = 64 * 9 + 44 from rfl, windowNttPtr_pair 9 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_89 : decode (windowNttPtr 627) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (627 : Nat) = 64 * 9 + 51 from rfl, windowNttPtr_pair 9 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_90 : decode (windowNttPtr 633) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (633 : Nat) = 64 * 9 + 57 from rfl, windowNttPtr_pair 9 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_91 : decode (windowNttPtr 639) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (639 : Nat) = 64 * 9 + 63 from rfl, windowNttPtr_pair 9 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_92 : decode (windowNttPtr 645) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (645 : Nat) = 64 * 10 + 5 from rfl, windowNttPtr_pair 10 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_93 : decode (windowNttPtr 651) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    11
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099448, rip := false, fs := false })
    0
    false), 11) := by rw [show (651 : Nat) = 64 * 10 + 11 from rfl, windowNttPtr_pair 10 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_94 : decode (windowNttPtr 662) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (662 : Nat) = 64 * 10 + 22 from rfl, windowNttPtr_pair 10 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_95 : decode (windowNttPtr 668) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (668 : Nat) = 64 * 10 + 28 from rfl, windowNttPtr_pair 10 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_96 : decode (windowNttPtr 674) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (674 : Nat) = 64 * 10 + 34 from rfl, windowNttPtr_pair 10 34 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_97 : decode (windowNttPtr 681) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (681 : Nat) = 64 * 10 + 41 from rfl, windowNttPtr_pair 10 41 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_98 : decode (windowNttPtr 687) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (687 : Nat) = 64 * 10 + 47 from rfl, windowNttPtr_pair 10 47 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_99 : decode (windowNttPtr 694) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 8 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (694 : Nat) = 64 * 10 + 54 from rfl, windowNttPtr_pair 10 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_100 : decode (windowNttPtr 701) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098424, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (701 : Nat) = 64 * 10 + 61 from rfl, windowNttPtr_pair 10 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_101 : decode (windowNttPtr 712) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (712 : Nat) = 64 * 11 + 8 from rfl, windowNttPtr_pair 11 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_102 : decode (windowNttPtr 718) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (718 : Nat) = 64 * 11 + 14 from rfl, windowNttPtr_pair 11 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_103 : decode (windowNttPtr 724) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (724 : Nat) = 64 * 11 + 20 from rfl, windowNttPtr_pair 11 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_104 : decode (windowNttPtr 730) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    13
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (730 : Nat) = 64 * 11 + 26 from rfl, windowNttPtr_pair 11 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_105 : decode (windowNttPtr 736) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100952, rip := false, fs := false })
    0
    false), 10) := by rw [show (736 : Nat) = 64 * 11 + 32 from rfl, windowNttPtr_pair 11 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_106 : decode (windowNttPtr 746) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101976, rip := false, fs := false })
    0
    false), 10) := by rw [show (746 : Nat) = 64 * 11 + 42 from rfl, windowNttPtr_pair 11 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_107 : decode (windowNttPtr 756) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103000, rip := false, fs := false })
    0
    false), 10) := by rw [show (756 : Nat) = 64 * 11 + 52 from rfl, windowNttPtr_pair 11 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_108 : decode (windowNttPtr 766) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104024, rip := false, fs := false })
    0
    false), 10) := by rw [show (766 : Nat) = 64 * 11 + 62 from rfl, windowNttPtr_pair 11 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_109 : decode (windowNttPtr 776) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 15 10 (Janus.Amd64.XLoc.xmm 8) 1 0 false), 7) := by rw [show (776 : Nat) = 64 * 12 + 8 from rfl, windowNttPtr_pair 12 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_110 : decode (windowNttPtr 783) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (783 : Nat) = 64 * 12 + 15 from rfl, windowNttPtr_pair 12 15 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_111 : decode (windowNttPtr 790) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (790 : Nat) = 64 * 12 + 22 from rfl, windowNttPtr_pair 12 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_112 : decode (windowNttPtr 796) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    16
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (796 : Nat) = 64 * 12 + 28 from rfl, windowNttPtr_pair 12 28 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_113 : decode (windowNttPtr 803) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    16
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (803 : Nat) = 64 * 12 + 35 from rfl, windowNttPtr_pair 12 35 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_114 : decode (windowNttPtr 809) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (809 : Nat) = 64 * 12 + 41 from rfl, windowNttPtr_pair 12 41 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_115 : decode (windowNttPtr 816) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100440, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (816 : Nat) = 64 * 12 + 48 from rfl, windowNttPtr_pair 12 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_116 : decode (windowNttPtr 826) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (826 : Nat) = 64 * 12 + 58 from rfl, windowNttPtr_pair 12 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_117 : decode (windowNttPtr 833) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (833 : Nat) = 64 * 13 + 1 from rfl, windowNttPtr_pair 13 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_118 : decode (windowNttPtr 839) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (839 : Nat) = 64 * 13 + 7 from rfl, windowNttPtr_pair 13 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_119 : decode (windowNttPtr 845) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 15)
    0
    0
    false), 6) := by rw [show (845 : Nat) = 64 * 13 + 13 from rfl, windowNttPtr_pair 13 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_120 : decode (windowNttPtr 851) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    15
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (851 : Nat) = 64 * 13 + 19 from rfl, windowNttPtr_pair 13 19 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_121 : decode (windowNttPtr 857) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 11 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (857 : Nat) = 64 * 13 + 25 from rfl, windowNttPtr_pair 13 25 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_122 : decode (windowNttPtr 864) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (864 : Nat) = 64 * 13 + 32 from rfl, windowNttPtr_pair 13 32 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_123 : decode (windowNttPtr 871) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (871 : Nat) = 64 * 13 + 39 from rfl, windowNttPtr_pair 13 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_124 : decode (windowNttPtr 877) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    15
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (877 : Nat) = 64 * 13 + 45 from rfl, windowNttPtr_pair 13 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_125 : decode (windowNttPtr 884) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    15
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (884 : Nat) = 64 * 13 + 52 from rfl, windowNttPtr_pair 13 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_126 : decode (windowNttPtr 890) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (890 : Nat) = 64 * 13 + 58 from rfl, windowNttPtr_pair 13 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_127 : decode (windowNttPtr 897) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (897 : Nat) = 64 * 14 + 1 from rfl, windowNttPtr_pair 14 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_128 : decode (windowNttPtr 904) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101464, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (904 : Nat) = 64 * 14 + 8 from rfl, windowNttPtr_pair 14 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_129 : decode (windowNttPtr 914) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (914 : Nat) = 64 * 14 + 18 from rfl, windowNttPtr_pair 14 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_130 : decode (windowNttPtr 920) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (920 : Nat) = 64 * 14 + 24 from rfl, windowNttPtr_pair 14 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_131 : decode (windowNttPtr 926) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (926 : Nat) = 64 * 14 + 30 from rfl, windowNttPtr_pair 14 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_132 : decode (windowNttPtr 932) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (932 : Nat) = 64 * 14 + 36 from rfl, windowNttPtr_pair 14 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_133 : decode (windowNttPtr 938) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (938 : Nat) = 64 * 14 + 42 from rfl, windowNttPtr_pair 14 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_134 : decode (windowNttPtr 944) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    8
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (944 : Nat) = 64 * 14 + 48 from rfl, windowNttPtr_pair 14 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_135 : decode (windowNttPtr 950) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (950 : Nat) = 64 * 14 + 54 from rfl, windowNttPtr_pair 14 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_136 : decode (windowNttPtr 956) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (956 : Nat) = 64 * 14 + 60 from rfl, windowNttPtr_pair 14 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_137 : decode (windowNttPtr 963) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (963 : Nat) = 64 * 15 + 3 from rfl, windowNttPtr_pair 15 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_138 : decode (windowNttPtr 969) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (969 : Nat) = 64 * 15 + 9 from rfl, windowNttPtr_pair 15 9 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_139 : decode (windowNttPtr 976) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (976 : Nat) = 64 * 15 + 16 from rfl, windowNttPtr_pair 15 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_140 : decode (windowNttPtr 983) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102488, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (983 : Nat) = 64 * 15 + 23 from rfl, windowNttPtr_pair 15 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_141 : decode (windowNttPtr 993) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (993 : Nat) = 64 * 15 + 33 from rfl, windowNttPtr_pair 15 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_142 : decode (windowNttPtr 999) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (999 : Nat) = 64 * 15 + 39 from rfl, windowNttPtr_pair 15 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_143 : decode (windowNttPtr 1005) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1005 : Nat) = 64 * 15 + 45 from rfl, windowNttPtr_pair 15 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_144 : decode (windowNttPtr 1011) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1011 : Nat) = 64 * 15 + 51 from rfl, windowNttPtr_pair 15 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_145 : decode (windowNttPtr 1017) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 11 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (1017 : Nat) = 64 * 15 + 57 from rfl, windowNttPtr_pair 15 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_146 : decode (windowNttPtr 1024) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1024 : Nat) = 64 * 16 + 0 from rfl, windowNttPtr_pair 16 0 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_147 : decode (windowNttPtr 1030) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1030 : Nat) = 64 * 16 + 6 from rfl, windowNttPtr_pair 16 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_148 : decode (windowNttPtr 1037) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 14)
    0
    32
    0
    false), 7) := by rw [show (1037 : Nat) = 64 * 16 + 13 from rfl, windowNttPtr_pair 16 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_149 : decode (windowNttPtr 1044) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1044 : Nat) = 64 * 16 + 20 from rfl, windowNttPtr_pair 16 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_150 : decode (windowNttPtr 1050) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1050 : Nat) = 64 * 16 + 26 from rfl, windowNttPtr_pair 16 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_151 : decode (windowNttPtr 1057) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1057 : Nat) = 64 * 16 + 33 from rfl, windowNttPtr_pair 16 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_152 : decode (windowNttPtr 1064) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103512, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1064 : Nat) = 64 * 16 + 40 from rfl, windowNttPtr_pair 16 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_153 : decode (windowNttPtr 1074) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1074 : Nat) = 64 * 16 + 50 from rfl, windowNttPtr_pair 16 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_154 : decode (windowNttPtr 1080) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1080 : Nat) = 64 * 16 + 56 from rfl, windowNttPtr_pair 16 56 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_155 : decode (windowNttPtr 1086) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 8 10 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (1086 : Nat) = 64 * 16 + 62 from rfl, windowNttPtr_pair 16 62 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_156 : decode (windowNttPtr 1093) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1093 : Nat) = 64 * 17 + 5 from rfl, windowNttPtr_pair 17 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_157 : decode (windowNttPtr 1099) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1099 : Nat) = 64 * 17 + 11 from rfl, windowNttPtr_pair 17 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_158 : decode (windowNttPtr 1105) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 11) (Janus.Amd64.XLoc.xmm 10) 0 false), 6) := by rw [show (1105 : Nat) = 64 * 17 + 17 from rfl, windowNttPtr_pair 17 17 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_159 : decode (windowNttPtr 1111) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 11 2 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1111 : Nat) = 64 * 17 + 23 from rfl, windowNttPtr_pair 17 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_160 : decode (windowNttPtr 1117) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 10 3 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1117 : Nat) = 64 * 17 + 29 from rfl, windowNttPtr_pair 17 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_161 : decode (windowNttPtr 1123) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1123 : Nat) = 64 * 17 + 35 from rfl, windowNttPtr_pair 17 35 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_162 : decode (windowNttPtr 1129) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    8
    (Janus.Amd64.XLoc.xmm 8)
    0
    23
    0
    false), 7) := by rw [show (1129 : Nat) = 64 * 17 + 41 from rfl, windowNttPtr_pair 17 41 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_163 : decode (windowNttPtr 1136) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1136 : Nat) = 64 * 17 + 48 from rfl, windowNttPtr_pair 17 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_164 : decode (windowNttPtr 1142) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1142 : Nat) = 64 * 17 + 54 from rfl, windowNttPtr_pair 17 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_165 : decode (windowNttPtr 1148) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 8) 0 0), 6) := by rw [show (1148 : Nat) = 64 * 17 + 60 from rfl, windowNttPtr_pair 17 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_166 : decode (windowNttPtr 1154) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1154 : Nat) = 64 * 18 + 2 from rfl, windowNttPtr_pair 18 2 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_167 : decode (windowNttPtr 1160) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1160 : Nat) = 64 * 18 + 8 from rfl, windowNttPtr_pair 18 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_168 : decode (windowNttPtr 1166) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    8
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1166 : Nat) = 64 * 18 + 14 from rfl, windowNttPtr_pair 18 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_169 : decode (windowNttPtr 1172) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1172 : Nat) = 64 * 18 + 20 from rfl, windowNttPtr_pair 18 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_170 : decode (windowNttPtr 1178) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    23
    0
    false), 7) := by rw [show (1178 : Nat) = 64 * 18 + 26 from rfl, windowNttPtr_pair 18 26 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_171 : decode (windowNttPtr 1185) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1185 : Nat) = 64 * 18 + 33 from rfl, windowNttPtr_pair 18 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_172 : decode (windowNttPtr 1191) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1191 : Nat) = 64 * 18 + 39 from rfl, windowNttPtr_pair 18 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_173 : decode (windowNttPtr 1197) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 10) 0 0), 6) := by rw [show (1197 : Nat) = 64 * 18 + 45 from rfl, windowNttPtr_pair 18 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_174 : decode (windowNttPtr 1203) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1203 : Nat) = 64 * 18 + 51 from rfl, windowNttPtr_pair 18 51 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_175 : decode (windowNttPtr 1209) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1209 : Nat) = 64 * 18 + 57 from rfl, windowNttPtr_pair 18 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_176 : decode (windowNttPtr 1215) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1215 : Nat) = 64 * 18 + 63 from rfl, windowNttPtr_pair 18 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_177 : decode (windowNttPtr 1221) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    11
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099452, rip := false, fs := false })
    0
    false), 11) := by rw [show (1221 : Nat) = 64 * 19 + 5 from rfl, windowNttPtr_pair 19 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_178 : decode (windowNttPtr 1232) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1232 : Nat) = 64 * 19 + 16 from rfl, windowNttPtr_pair 19 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_179 : decode (windowNttPtr 1238) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1238 : Nat) = 64 * 19 + 22 from rfl, windowNttPtr_pair 19 22 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_180 : decode (windowNttPtr 1245) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1245 : Nat) = 64 * 19 + 29 from rfl, windowNttPtr_pair 19 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_181 : decode (windowNttPtr 1251) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1251 : Nat) = 64 * 19 + 35 from rfl, windowNttPtr_pair 19 35 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_182 : decode (windowNttPtr 1258) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098428, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (1258 : Nat) = 64 * 19 + 42 from rfl, windowNttPtr_pair 19 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_183 : decode (windowNttPtr 1269) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1269 : Nat) = 64 * 19 + 53 from rfl, windowNttPtr_pair 19 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_184 : decode (windowNttPtr 1276) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1276 : Nat) = 64 * 19 + 60 from rfl, windowNttPtr_pair 19 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_185 : decode (windowNttPtr 1282) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1282 : Nat) = 64 * 20 + 2 from rfl, windowNttPtr_pair 20 2 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_186 : decode (windowNttPtr 1288) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1288 : Nat) = 64 * 20 + 8 from rfl, windowNttPtr_pair 20 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_187 : decode (windowNttPtr 1294) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1294 : Nat) = 64 * 20 + 14 from rfl, windowNttPtr_pair 20 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_188 : decode (windowNttPtr 1300) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101016, rip := false, fs := false })
    0
    false), 10) := by rw [show (1300 : Nat) = 64 * 20 + 20 from rfl, windowNttPtr_pair 20 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_189 : decode (windowNttPtr 1310) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102040, rip := false, fs := false })
    0
    false), 10) := by rw [show (1310 : Nat) = 64 * 20 + 30 from rfl, windowNttPtr_pair 20 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_190 : decode (windowNttPtr 1320) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103064, rip := false, fs := false })
    0
    false), 10) := by rw [show (1320 : Nat) = 64 * 20 + 40 from rfl, windowNttPtr_pair 20 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_191 : decode (windowNttPtr 1330) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104088, rip := false, fs := false })
    0
    false), 10) := by rw [show (1330 : Nat) = 64 * 20 + 50 from rfl, windowNttPtr_pair 20 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_192 : decode (windowNttPtr 1340) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 15 11 (Janus.Amd64.XLoc.xmm 7) 1 0 false), 7) := by rw [show (1340 : Nat) = 64 * 20 + 60 from rfl, windowNttPtr_pair 20 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_193 : decode (windowNttPtr 1347) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 7 11 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1347 : Nat) = 64 * 21 + 3 from rfl, windowNttPtr_pair 21 3 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_194 : decode (windowNttPtr 1354) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1354 : Nat) = 64 * 21 + 10 from rfl, windowNttPtr_pair 21 10 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_195 : decode (windowNttPtr 1360) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    16
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1360 : Nat) = 64 * 21 + 16 from rfl, windowNttPtr_pair 21 16 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_196 : decode (windowNttPtr 1367) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    16
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1367 : Nat) = 64 * 21 + 23 from rfl, windowNttPtr_pair 21 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_197 : decode (windowNttPtr 1373) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1373 : Nat) = 64 * 21 + 29 from rfl, windowNttPtr_pair 21 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_198 : decode (windowNttPtr 1380) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 11 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1380 : Nat) = 64 * 21 + 36 from rfl, windowNttPtr_pair 21 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_199 : decode (windowNttPtr 1387) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100504, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1387 : Nat) = 64 * 21 + 43 from rfl, windowNttPtr_pair 21 43 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_200 : decode (windowNttPtr 1397) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1397 : Nat) = 64 * 21 + 53 from rfl, windowNttPtr_pair 21 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_201 : decode (windowNttPtr 1403) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1403 : Nat) = 64 * 21 + 59 from rfl, windowNttPtr_pair 21 59 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_202 : decode (windowNttPtr 1409) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 15)
    0
    0
    false), 6) := by rw [show (1409 : Nat) = 64 * 22 + 1 from rfl, windowNttPtr_pair 22 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_203 : decode (windowNttPtr 1415) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    15
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1415 : Nat) = 64 * 22 + 7 from rfl, windowNttPtr_pair 22 7 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_204 : decode (windowNttPtr 1421) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 11 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1421 : Nat) = 64 * 22 + 13 from rfl, windowNttPtr_pair 22 13 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_205 : decode (windowNttPtr 1428) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 7 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1428 : Nat) = 64 * 22 + 20 from rfl, windowNttPtr_pair 22 20 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_206 : decode (windowNttPtr 1435) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1435 : Nat) = 64 * 22 + 27 from rfl, windowNttPtr_pair 22 27 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_207 : decode (windowNttPtr 1441) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    15
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1441 : Nat) = 64 * 22 + 33 from rfl, windowNttPtr_pair 22 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_208 : decode (windowNttPtr 1448) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    15
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1448 : Nat) = 64 * 22 + 40 from rfl, windowNttPtr_pair 22 40 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_209 : decode (windowNttPtr 1454) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1454 : Nat) = 64 * 22 + 46 from rfl, windowNttPtr_pair 22 46 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_210 : decode (windowNttPtr 1461) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1461 : Nat) = 64 * 22 + 53 from rfl, windowNttPtr_pair 22 53 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_211 : decode (windowNttPtr 1468) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101528, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1468 : Nat) = 64 * 22 + 60 from rfl, windowNttPtr_pair 22 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_212 : decode (windowNttPtr 1478) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1478 : Nat) = 64 * 23 + 6 from rfl, windowNttPtr_pair 23 6 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_213 : decode (windowNttPtr 1484) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1484 : Nat) = 64 * 23 + 12 from rfl, windowNttPtr_pair 23 12 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_214 : decode (windowNttPtr 1490) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1490 : Nat) = 64 * 23 + 18 from rfl, windowNttPtr_pair 23 18 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_215 : decode (windowNttPtr 1496) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1496 : Nat) = 64 * 23 + 24 from rfl, windowNttPtr_pair 23 24 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_216 : decode (windowNttPtr 1502) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1502 : Nat) = 64 * 23 + 30 from rfl, windowNttPtr_pair 23 30 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_217 : decode (windowNttPtr 1508) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    7
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1508 : Nat) = 64 * 23 + 36 from rfl, windowNttPtr_pair 23 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_218 : decode (windowNttPtr 1514) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1514 : Nat) = 64 * 23 + 42 from rfl, windowNttPtr_pair 23 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_219 : decode (windowNttPtr 1520) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (1520 : Nat) = 64 * 23 + 48 from rfl, windowNttPtr_pair 23 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_220 : decode (windowNttPtr 1527) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (1527 : Nat) = 64 * 23 + 55 from rfl, windowNttPtr_pair 23 55 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_221 : decode (windowNttPtr 1533) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1533 : Nat) = 64 * 23 + 61 from rfl, windowNttPtr_pair 23 61 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_222 : decode (windowNttPtr 1540) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 12 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1540 : Nat) = 64 * 24 + 4 from rfl, windowNttPtr_pair 24 4 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_223 : decode (windowNttPtr 1547) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102552, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1547 : Nat) = 64 * 24 + 11 from rfl, windowNttPtr_pair 24 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_224 : decode (windowNttPtr 1557) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1557 : Nat) = 64 * 24 + 21 from rfl, windowNttPtr_pair 24 21 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_225 : decode (windowNttPtr 1563) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1563 : Nat) = 64 * 24 + 27 from rfl, windowNttPtr_pair 24 27 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_226 : decode (windowNttPtr 1569) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1569 : Nat) = 64 * 24 + 33 from rfl, windowNttPtr_pair 24 33 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_227 : decode (windowNttPtr 1575) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1575 : Nat) = 64 * 24 + 39 from rfl, windowNttPtr_pair 24 39 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_228 : decode (windowNttPtr 1581) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 11 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1581 : Nat) = 64 * 24 + 45 from rfl, windowNttPtr_pair 24 45 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_229 : decode (windowNttPtr 1588) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1588 : Nat) = 64 * 24 + 52 from rfl, windowNttPtr_pair 24 52 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_230 : decode (windowNttPtr 1594) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1594 : Nat) = 64 * 24 + 58 from rfl, windowNttPtr_pair 24 58 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_231 : decode (windowNttPtr 1601) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    14
    (Janus.Amd64.XLoc.xmm 14)
    0
    32
    0
    false), 7) := by rw [show (1601 : Nat) = 64 * 25 + 1 from rfl, windowNttPtr_pair 25 1 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_232 : decode (windowNttPtr 1608) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 14)
    0
    0
    false), 6) := by rw [show (1608 : Nat) = 64 * 25 + 8 from rfl, windowNttPtr_pair 25 8 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_233 : decode (windowNttPtr 1614) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (1614 : Nat) = 64 * 25 + 14 from rfl, windowNttPtr_pair 25 14 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_234 : decode (windowNttPtr 1621) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103576, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1621 : Nat) = 64 * 25 + 21 from rfl, windowNttPtr_pair 25 21 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_235 : decode (windowNttPtr 1631) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1631 : Nat) = 64 * 25 + 31 from rfl, windowNttPtr_pair 25 31 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_236 : decode (windowNttPtr 1638) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1638 : Nat) = 64 * 25 + 38 from rfl, windowNttPtr_pair 25 38 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_237 : decode (windowNttPtr 1644) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1644 : Nat) = 64 * 25 + 44 from rfl, windowNttPtr_pair 25 44 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_238 : decode (windowNttPtr 1650) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 7 9 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (1650 : Nat) = 64 * 25 + 50 from rfl, windowNttPtr_pair 25 50 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_239 : decode (windowNttPtr 1657) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1657 : Nat) = 64 * 25 + 57 from rfl, windowNttPtr_pair 25 57 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_240 : decode (windowNttPtr 1663) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1663 : Nat) = 64 * 25 + 63 from rfl, windowNttPtr_pair 25 63 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_241 : decode (windowNttPtr 1669) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 11) (Janus.Amd64.XLoc.xmm 9) 0 false), 6) := by rw [show (1669 : Nat) = 64 * 26 + 5 from rfl, windowNttPtr_pair 26 5 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_242 : decode (windowNttPtr 1675) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 11 2 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (1675 : Nat) = 64 * 26 + 11 from rfl, windowNttPtr_pair 26 11 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_243 : decode (windowNttPtr 1681) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 9 3 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (1681 : Nat) = 64 * 26 + 17 from rfl, windowNttPtr_pair 26 17 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_244 : decode (windowNttPtr 1687) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1687 : Nat) = 64 * 26 + 23 from rfl, windowNttPtr_pair 26 23 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_245 : decode (windowNttPtr 1693) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    23
    0
    false), 7) := by rw [show (1693 : Nat) = 64 * 26 + 29 from rfl, windowNttPtr_pair 26 29 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_246 : decode (windowNttPtr 1700) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1700 : Nat) = 64 * 26 + 36 from rfl, windowNttPtr_pair 26 36 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_247 : decode (windowNttPtr 1706) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1706 : Nat) = 64 * 26 + 42 from rfl, windowNttPtr_pair 26 42 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_248 : decode (windowNttPtr 1712) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 7) 0 0), 6) := by rw [show (1712 : Nat) = 64 * 26 + 48 from rfl, windowNttPtr_pair 26 48 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_249 : decode (windowNttPtr 1718) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1718 : Nat) = 64 * 26 + 54 from rfl, windowNttPtr_pair 26 54 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_250 : decode (windowNttPtr 1724) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1724 : Nat) = 64 * 26 + 60 from rfl, windowNttPtr_pair 26 60 (by decide) (by decide)]; decide +kernel
theorem decodeNttPtr_251 : decode (windowNttPtr 1730) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1730 : Nat) = 1728 + 2 from rfl, windowNttPtr_penult 2]; decide +kernel
theorem decodeNttPtr_252 : decode (windowNttPtr 1736) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1736 : Nat) = 1728 + 8 from rfl, windowNttPtr_penult 8]; decide +kernel
theorem decodeNttPtr_253 : decode (windowNttPtr 1742) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    23
    0
    false), 7) := by rw [show (1742 : Nat) = 1728 + 14 from rfl, windowNttPtr_penult 14]; decide +kernel
theorem decodeNttPtr_254 : decode (windowNttPtr 1749) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1749 : Nat) = 1728 + 21 from rfl, windowNttPtr_penult 21]; decide +kernel
theorem decodeNttPtr_255 : decode (windowNttPtr 1755) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1755 : Nat) = 1728 + 27 from rfl, windowNttPtr_penult 27]; decide +kernel
theorem decodeNttPtr_256 : decode (windowNttPtr 1761) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 5 (Janus.Amd64.XLoc.xmm 9) 0 0), 6) := by rw [show (1761 : Nat) = 1728 + 33 from rfl, windowNttPtr_penult 33]; decide +kernel
theorem decodeNttPtr_257 : decode (windowNttPtr 1767) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    1
    false), 6) := by rw [show (1767 : Nat) = 1728 + 39 from rfl, windowNttPtr_penult 39]; decide +kernel
theorem decodeNttPtr_258 : decode (windowNttPtr 1773) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1773 : Nat) = 1728 + 45 from rfl, windowNttPtr_penult 45]; decide +kernel
theorem decodeNttPtr_259 : decode (windowNttPtr 1779) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1779 : Nat) = 1728 + 51 from rfl, windowNttPtr_penult 51]; decide +kernel
theorem decodeNttPtr_260 : decode (windowNttPtr 1785) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (1785 : Nat) = 1728 + 57 from rfl, windowNttPtr_penult 57]; decide +kernel
theorem decodeNttPtr_261 : decode (windowNttPtr 1792) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 8) := by rw [show (1792 : Nat) = 1792 + 0 from rfl, windowNttPtr_last 0]; decide +kernel
theorem decodeNttPtr_262 : decode (windowNttPtr 1800) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 8) := by rw [show (1800 : Nat) = 1792 + 8 from rfl, windowNttPtr_last 8]; decide +kernel
theorem decodeNttPtr_263 : decode (windowNttPtr 1808) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 8) := by rw [show (1808 : Nat) = 1792 + 16 from rfl, windowNttPtr_last 16]; decide +kernel
theorem decodeNttPtr_264 : decode (windowNttPtr 1816) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.sub) 64 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.imm 18446744073709551488), 4) := by rw [show (1816 : Nat) = 1792 + 24 from rfl, windowNttPtr_last 24]; decide +kernel
theorem decodeNttPtr_265 : decode (windowNttPtr 1820) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 4), 4) := by rw [show (1820 : Nat) = 1792 + 28 from rfl, windowNttPtr_last 28]; decide +kernel
theorem decodeNttPtr_266 : decode (windowNttPtr 1824) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 16), 4) := by rw [show (1824 : Nat) = 1792 + 32 from rfl, windowNttPtr_last 32]; decide +kernel
theorem decodeNttPtr_267 : decode (windowNttPtr 1828) = some (Janus.Amd64.Instr.jcc 5 18446744073709550262, 6) := by rw [show (1828 : Nat) = 1792 + 36 from rfl, windowNttPtr_last 36]; decide +kernel
theorem decodeNttPtr_268 : decode (windowNttPtr 1834) = some (Janus.Amd64.Instr.vzeroupper, 3) := by rw [show (1834 : Nat) = 1792 + 42 from rfl, windowNttPtr_last 42]; decide +kernel
theorem decodeNttPtr_269 : decode (windowNttPtr 1837) = some (Janus.Amd64.Instr.ret 0, 1) := by rw [show (1837 : Nat) = 1792 + 45 from rfl, windowNttPtr_last 45]; decide +kernel

end MldsaAvx512X86
