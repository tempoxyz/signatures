import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

theorem decodeUnred_0 : decode (windowUnred 0) = some (Janus.Amd64.Instr.jmp 467, 5) := by decide +kernel
theorem decodeUnredPtr_0 : decode (windowUnredPtr 0) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 18446744073709551360), 7) := by rw [show (0 : Nat) = 64 * 0 + 0 from rfl, windowUnredPtr_pair 0 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_1 : decode (windowUnredPtr 7) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532271, rip := true, fs := false })
    0
    false), 10) := by rw [show (7 : Nat) = 64 * 0 + 7 from rfl, windowUnredPtr_pair 0 7 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_2 : decode (windowUnredPtr 17) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532357, rip := true, fs := false })
    0
    false), 10) := by rw [show (17 : Nat) = 64 * 0 + 17 from rfl, windowUnredPtr_pair 0 17 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_3 : decode (windowUnredPtr 27) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531471, rip := true, fs := false })
    0
    false), 10) := by rw [show (27 : Nat) = 64 * 0 + 27 from rfl, windowUnredPtr_pair 0 27 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_4 : decode (windowUnredPtr 37) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    1
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531517, rip := true, fs := false })
    0
    false), 10) := by rw [show (37 : Nat) = 64 * 0 + 37 from rfl, windowUnredPtr_pair 0 37 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_5 : decode (windowUnredPtr 47) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532239, rip := true, fs := false })
    0
    false), 10) := by rw [show (47 : Nat) = 64 * 0 + 47 from rfl, windowUnredPtr_pair 0 47 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_6 : decode (windowUnredPtr 57) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531473, rip := true, fs := false })
    0
    false), 10) := by rw [show (57 : Nat) = 64 * 0 + 57 from rfl, windowUnredPtr_pair 0 57 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_7 : decode (windowUnredPtr 67) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532291, rip := true, fs := false })
    0
    false), 10) := by rw [show (67 : Nat) = 64 * 1 + 3 from rfl, windowUnredPtr_pair 1 3 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_8 : decode (windowUnredPtr 77) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531441, rip := true, fs := false })
    0
    false), 10) := by rw [show (77 : Nat) = 64 * 1 + 13 from rfl, windowUnredPtr_pair 1 13 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_9 : decode (windowUnredPtr 87) = some (Janus.Amd64.Instr.nop, 9) := by rw [show (87 : Nat) = 64 * 1 + 23 from rfl, windowUnredPtr_pair 1 23 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_10 : decode (windowUnredPtr 96) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 8) := by rw [show (96 : Nat) = 64 * 1 + 32 from rfl, windowUnredPtr_pair 1 32 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_11 : decode (windowUnredPtr 104) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (104 : Nat) = 64 * 1 + 40 from rfl, windowUnredPtr_pair 1 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_12 : decode (windowUnredPtr 112) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 8) := by rw [show (112 : Nat) = 64 * 1 + 48 from rfl, windowUnredPtr_pair 1 48 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_13 : decode (windowUnredPtr 120) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 7, index := some 0, scale := 0, disp := 1024, rip := false, fs := false })
    0
    false), 8) := by rw [show (120 : Nat) = 64 * 1 + 56 from rfl, windowUnredPtr_pair 1 56 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_14 : decode (windowUnredPtr 128) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    10
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (128 : Nat) = 64 * 2 + 0 from rfl, windowUnredPtr_pair 2 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_15 : decode (windowUnredPtr 134) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (134 : Nat) = 64 * 2 + 6 from rfl, windowUnredPtr_pair 2 6 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_16 : decode (windowUnredPtr 141) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (141 : Nat) = 64 * 2 + 13 from rfl, windowUnredPtr_pair 2 13 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_17 : decode (windowUnredPtr 147) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (147 : Nat) = 64 * 2 + 19 from rfl, windowUnredPtr_pair 2 19 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_18 : decode (windowUnredPtr 154) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (154 : Nat) = 64 * 2 + 26 from rfl, windowUnredPtr_pair 2 26 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_19 : decode (windowUnredPtr 161) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (161 : Nat) = 64 * 2 + 33 from rfl, windowUnredPtr_pair 2 33 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_20 : decode (windowUnredPtr 167) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (167 : Nat) = 64 * 2 + 39 from rfl, windowUnredPtr_pair 2 39 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_21 : decode (windowUnredPtr 173) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (173 : Nat) = 64 * 2 + 45 from rfl, windowUnredPtr_pair 2 45 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_22 : decode (windowUnredPtr 179) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (179 : Nat) = 64 * 2 + 51 from rfl, windowUnredPtr_pair 2 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_23 : decode (windowUnredPtr 185) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (185 : Nat) = 64 * 2 + 57 from rfl, windowUnredPtr_pair 2 57 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_24 : decode (windowUnredPtr 191) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (191 : Nat) = 64 * 2 + 63 from rfl, windowUnredPtr_pair 2 63 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_25 : decode (windowUnredPtr 197) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (197 : Nat) = 64 * 3 + 5 from rfl, windowUnredPtr_pair 3 5 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_26 : decode (windowUnredPtr 204) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (204 : Nat) = 64 * 3 + 12 from rfl, windowUnredPtr_pair 3 12 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_27 : decode (windowUnredPtr 210) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (210 : Nat) = 64 * 3 + 18 from rfl, windowUnredPtr_pair 3 18 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_28 : decode (windowUnredPtr 217) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (217 : Nat) = 64 * 3 + 25 from rfl, windowUnredPtr_pair 3 25 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_29 : decode (windowUnredPtr 224) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (224 : Nat) = 64 * 3 + 32 from rfl, windowUnredPtr_pair 3 32 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_30 : decode (windowUnredPtr 230) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (230 : Nat) = 64 * 3 + 38 from rfl, windowUnredPtr_pair 3 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_31 : decode (windowUnredPtr 236) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (236 : Nat) = 64 * 3 + 44 from rfl, windowUnredPtr_pair 3 44 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_32 : decode (windowUnredPtr 242) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (242 : Nat) = 64 * 3 + 50 from rfl, windowUnredPtr_pair 3 50 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_33 : decode (windowUnredPtr 248) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (248 : Nat) = 64 * 3 + 56 from rfl, windowUnredPtr_pair 3 56 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_34 : decode (windowUnredPtr 254) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (254 : Nat) = 64 * 3 + 62 from rfl, windowUnredPtr_pair 3 62 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_35 : decode (windowUnredPtr 260) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (260 : Nat) = 64 * 4 + 4 from rfl, windowUnredPtr_pair 4 4 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_36 : decode (windowUnredPtr 267) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (267 : Nat) = 64 * 4 + 11 from rfl, windowUnredPtr_pair 4 11 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_37 : decode (windowUnredPtr 273) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (273 : Nat) = 64 * 4 + 17 from rfl, windowUnredPtr_pair 4 17 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_38 : decode (windowUnredPtr 280) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (280 : Nat) = 64 * 4 + 24 from rfl, windowUnredPtr_pair 4 24 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_39 : decode (windowUnredPtr 287) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (287 : Nat) = 64 * 4 + 31 from rfl, windowUnredPtr_pair 4 31 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_40 : decode (windowUnredPtr 293) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (293 : Nat) = 64 * 4 + 37 from rfl, windowUnredPtr_pair 4 37 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_41 : decode (windowUnredPtr 299) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (299 : Nat) = 64 * 4 + 43 from rfl, windowUnredPtr_pair 4 43 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_42 : decode (windowUnredPtr 305) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    11
    10
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (305 : Nat) = 64 * 4 + 49 from rfl, windowUnredPtr_pair 4 49 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_43 : decode (windowUnredPtr 311) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    10
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (311 : Nat) = 64 * 4 + 55 from rfl, windowUnredPtr_pair 4 55 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_44 : decode (windowUnredPtr 317) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (317 : Nat) = 64 * 4 + 61 from rfl, windowUnredPtr_pair 4 61 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_45 : decode (windowUnredPtr 323) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (323 : Nat) = 64 * 5 + 3 from rfl, windowUnredPtr_pair 5 3 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_46 : decode (windowUnredPtr 330) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    13
    13
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (330 : Nat) = 64 * 5 + 10 from rfl, windowUnredPtr_pair 5 10 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_47 : decode (windowUnredPtr 336) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (336 : Nat) = 64 * 5 + 16 from rfl, windowUnredPtr_pair 5 16 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_48 : decode (windowUnredPtr 343) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 13 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (343 : Nat) = 64 * 5 + 23 from rfl, windowUnredPtr_pair 5 23 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_49 : decode (windowUnredPtr 350) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (350 : Nat) = 64 * 5 + 30 from rfl, windowUnredPtr_pair 5 30 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_50 : decode (windowUnredPtr 356) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    12
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (356 : Nat) = 64 * 5 + 36 from rfl, windowUnredPtr_pair 5 36 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_51 : decode (windowUnredPtr 362) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (362 : Nat) = 64 * 5 + 42 from rfl, windowUnredPtr_pair 5 42 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_52 : decode (windowUnredPtr 368) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    12
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (368 : Nat) = 64 * 5 + 48 from rfl, windowUnredPtr_pair 5 48 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_53 : decode (windowUnredPtr 374) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (374 : Nat) = 64 * 5 + 54 from rfl, windowUnredPtr_pair 5 54 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_54 : decode (windowUnredPtr 380) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 11)
    0
    false), 8) := by rw [show (380 : Nat) = 64 * 5 + 60 from rfl, windowUnredPtr_pair 5 60 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_55 : decode (windowUnredPtr 388) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 8) := by rw [show (388 : Nat) = 64 * 6 + 4 from rfl, windowUnredPtr_pair 6 4 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_56 : decode (windowUnredPtr 396) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 12)
    0
    false), 8) := by rw [show (396 : Nat) = 64 * 6 + 12 from rfl, windowUnredPtr_pair 6 12 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_57 : decode (windowUnredPtr 404) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 0, scale := 0, disp := 1024, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 8) := by rw [show (404 : Nat) = 64 * 6 + 20 from rfl, windowUnredPtr_pair 6 20 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_58 : decode (windowUnredPtr 412) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 64), 4) := by rw [show (412 : Nat) = 64 * 6 + 28 from rfl, windowUnredPtr_pair 6 28 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_59 : decode (windowUnredPtr 416) = some (Janus.Amd64.Instr.jcc 5 18446744073709551290, 6) := by rw [show (416 : Nat) = 64 * 6 + 32 from rfl, windowUnredPtr_pair 6 32 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_60 : decode (windowUnredPtr 422) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 2) := by rw [show (422 : Nat) = 64 * 6 + 38 from rfl, windowUnredPtr_pair 6 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_61 : decode (windowUnredPtr 424) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531582, rip := true, fs := false })
    0
    false), 10) := by rw [show (424 : Nat) = 64 * 6 + 40 from rfl, windowUnredPtr_pair 6 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_62 : decode (windowUnredPtr 434) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709531636, rip := true, fs := false })
    0
    false), 10) := by rw [show (434 : Nat) = 64 * 6 + 50 from rfl, windowUnredPtr_pair 6 50 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_63 : decode (windowUnredPtr 444) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 1)), 2) := by rw [show (444 : Nat) = 64 * 6 + 60 from rfl, windowUnredPtr_pair 6 60 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_64 : decode (windowUnredPtr 446) = some (Janus.Amd64.Instr.nop, 2) := by rw [show (446 : Nat) = 64 * 6 + 62 from rfl, windowUnredPtr_pair 6 62 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_65 : decode (windowUnredPtr 448) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (448 : Nat) = 64 * 7 + 0 from rfl, windowUnredPtr_pair 7 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_66 : decode (windowUnredPtr 455) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (455 : Nat) = 64 * 7 + 7 from rfl, windowUnredPtr_pair 7 7 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_67 : decode (windowUnredPtr 463) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (463 : Nat) = 64 * 7 + 15 from rfl, windowUnredPtr_pair 7 15 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_68 : decode (windowUnredPtr 471) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2098544, rip := false, fs := false })
    0
    false), 10) := by rw [show (471 : Nat) = 64 * 7 + 23 from rfl, windowUnredPtr_pair 7 23 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_69 : decode (windowUnredPtr 481) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (481 : Nat) = 64 * 7 + 33 from rfl, windowUnredPtr_pair 7 33 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_70 : decode (windowUnredPtr 489) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    9
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2099568, rip := false, fs := false })
    0
    false), 10) := by rw [show (489 : Nat) = 64 * 7 + 41 from rfl, windowUnredPtr_pair 7 41 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_71 : decode (windowUnredPtr 499) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (499 : Nat) = 64 * 7 + 51 from rfl, windowUnredPtr_pair 7 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_72 : decode (windowUnredPtr 505) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (505 : Nat) = 64 * 7 + 57 from rfl, windowUnredPtr_pair 7 57 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_73 : decode (windowUnredPtr 512) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    9
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (512 : Nat) = 64 * 8 + 0 from rfl, windowUnredPtr_pair 8 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_74 : decode (windowUnredPtr 518) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (518 : Nat) = 64 * 8 + 6 from rfl, windowUnredPtr_pair 8 6 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_75 : decode (windowUnredPtr 525) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (525 : Nat) = 64 * 8 + 13 from rfl, windowUnredPtr_pair 8 13 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_76 : decode (windowUnredPtr 532) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    7
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (532 : Nat) = 64 * 8 + 20 from rfl, windowUnredPtr_pair 8 20 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_77 : decode (windowUnredPtr 538) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (538 : Nat) = 64 * 8 + 26 from rfl, windowUnredPtr_pair 8 26 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_78 : decode (windowUnredPtr 544) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (544 : Nat) = 64 * 8 + 32 from rfl, windowUnredPtr_pair 8 32 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_79 : decode (windowUnredPtr 550) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (550 : Nat) = 64 * 8 + 38 from rfl, windowUnredPtr_pair 8 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_80 : decode (windowUnredPtr 556) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (556 : Nat) = 64 * 8 + 44 from rfl, windowUnredPtr_pair 8 44 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_81 : decode (windowUnredPtr 562) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (562 : Nat) = 64 * 8 + 50 from rfl, windowUnredPtr_pair 8 50 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_82 : decode (windowUnredPtr 568) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (568 : Nat) = 64 * 8 + 56 from rfl, windowUnredPtr_pair 8 56 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_83 : decode (windowUnredPtr 575) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (575 : Nat) = 64 * 8 + 63 from rfl, windowUnredPtr_pair 8 63 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_84 : decode (windowUnredPtr 581) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (581 : Nat) = 64 * 9 + 5 from rfl, windowUnredPtr_pair 9 5 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_85 : decode (windowUnredPtr 588) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (588 : Nat) = 64 * 9 + 12 from rfl, windowUnredPtr_pair 9 12 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_86 : decode (windowUnredPtr 595) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (595 : Nat) = 64 * 9 + 19 from rfl, windowUnredPtr_pair 9 19 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_87 : decode (windowUnredPtr 601) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (601 : Nat) = 64 * 9 + 25 from rfl, windowUnredPtr_pair 9 25 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_88 : decode (windowUnredPtr 607) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (607 : Nat) = 64 * 9 + 31 from rfl, windowUnredPtr_pair 9 31 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_89 : decode (windowUnredPtr 613) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    6
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (613 : Nat) = 64 * 9 + 37 from rfl, windowUnredPtr_pair 9 37 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_90 : decode (windowUnredPtr 619) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    8
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099584, rip := false, fs := false })
    0
    false), 11) := by rw [show (619 : Nat) = 64 * 9 + 43 from rfl, windowUnredPtr_pair 9 43 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_91 : decode (windowUnredPtr 630) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    6
    5
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (630 : Nat) = 64 * 9 + 54 from rfl, windowUnredPtr_pair 9 54 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_92 : decode (windowUnredPtr 636) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    8
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (636 : Nat) = 64 * 9 + 60 from rfl, windowUnredPtr_pair 9 60 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_93 : decode (windowUnredPtr 642) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (642 : Nat) = 64 * 10 + 2 from rfl, windowUnredPtr_pair 10 2 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_94 : decode (windowUnredPtr 649) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (649 : Nat) = 64 * 10 + 9 from rfl, windowUnredPtr_pair 10 9 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_95 : decode (windowUnredPtr 655) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (655 : Nat) = 64 * 10 + 15 from rfl, windowUnredPtr_pair 10 15 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_96 : decode (windowUnredPtr 662) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (662 : Nat) = 64 * 10 + 22 from rfl, windowUnredPtr_pair 10 22 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_97 : decode (windowUnredPtr 669) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098560, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (669 : Nat) = 64 * 10 + 29 from rfl, windowUnredPtr_pair 10 29 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_98 : decode (windowUnredPtr 680) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (680 : Nat) = 64 * 10 + 40 from rfl, windowUnredPtr_pair 10 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_99 : decode (windowUnredPtr 686) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (686 : Nat) = 64 * 10 + 46 from rfl, windowUnredPtr_pair 10 46 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_100 : decode (windowUnredPtr 692) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (692 : Nat) = 64 * 10 + 52 from rfl, windowUnredPtr_pair 10 52 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_101 : decode (windowUnredPtr 698) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    10
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (698 : Nat) = 64 * 10 + 58 from rfl, windowUnredPtr_pair 10 58 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_102 : decode (windowUnredPtr 704) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101088, rip := false, fs := false })
    0
    false), 10) := by rw [show (704 : Nat) = 64 * 11 + 0 from rfl, windowUnredPtr_pair 11 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_103 : decode (windowUnredPtr 714) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102112, rip := false, fs := false })
    0
    false), 10) := by rw [show (714 : Nat) = 64 * 11 + 10 from rfl, windowUnredPtr_pair 11 10 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_104 : decode (windowUnredPtr 724) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103136, rip := false, fs := false })
    0
    false), 10) := by rw [show (724 : Nat) = 64 * 11 + 20 from rfl, windowUnredPtr_pair 11 20 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_105 : decode (windowUnredPtr 734) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104160, rip := false, fs := false })
    0
    false), 10) := by rw [show (734 : Nat) = 64 * 11 + 30 from rfl, windowUnredPtr_pair 11 30 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_106 : decode (windowUnredPtr 744) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 12 7 (Janus.Amd64.XLoc.xmm 5) 1 0 false), 7) := by rw [show (744 : Nat) = 64 * 11 + 40 from rfl, windowUnredPtr_pair 11 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_107 : decode (windowUnredPtr 751) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 5 7 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (751 : Nat) = 64 * 11 + 47 from rfl, windowUnredPtr_pair 11 47 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_108 : decode (windowUnredPtr 758) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (758 : Nat) = 64 * 11 + 54 from rfl, windowUnredPtr_pair 11 54 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_109 : decode (windowUnredPtr 764) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (764 : Nat) = 64 * 11 + 60 from rfl, windowUnredPtr_pair 11 60 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_110 : decode (windowUnredPtr 771) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    13
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (771 : Nat) = 64 * 12 + 3 from rfl, windowUnredPtr_pair 12 3 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_111 : decode (windowUnredPtr 777) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (777 : Nat) = 64 * 12 + 9 from rfl, windowUnredPtr_pair 12 9 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_112 : decode (windowUnredPtr 784) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100576, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (784 : Nat) = 64 * 12 + 16 from rfl, windowUnredPtr_pair 12 16 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_113 : decode (windowUnredPtr 794) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (794 : Nat) = 64 * 12 + 26 from rfl, windowUnredPtr_pair 12 26 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_114 : decode (windowUnredPtr 801) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (801 : Nat) = 64 * 12 + 33 from rfl, windowUnredPtr_pair 12 33 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_115 : decode (windowUnredPtr 807) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    7
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (807 : Nat) = 64 * 12 + 39 from rfl, windowUnredPtr_pair 12 39 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_116 : decode (windowUnredPtr 813) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (813 : Nat) = 64 * 12 + 45 from rfl, windowUnredPtr_pair 12 45 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_117 : decode (windowUnredPtr 819) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    12
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (819 : Nat) = 64 * 12 + 51 from rfl, windowUnredPtr_pair 12 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_118 : decode (windowUnredPtr 825) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 8 7 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (825 : Nat) = 64 * 12 + 57 from rfl, windowUnredPtr_pair 12 57 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_119 : decode (windowUnredPtr 832) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 5 7 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (832 : Nat) = 64 * 13 + 0 from rfl, windowUnredPtr_pair 13 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_120 : decode (windowUnredPtr 839) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (839 : Nat) = 64 * 13 + 7 from rfl, windowUnredPtr_pair 13 7 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_121 : decode (windowUnredPtr 845) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (845 : Nat) = 64 * 13 + 13 from rfl, windowUnredPtr_pair 13 13 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_122 : decode (windowUnredPtr 852) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    12
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (852 : Nat) = 64 * 13 + 20 from rfl, windowUnredPtr_pair 13 20 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_123 : decode (windowUnredPtr 858) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (858 : Nat) = 64 * 13 + 26 from rfl, windowUnredPtr_pair 13 26 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_124 : decode (windowUnredPtr 865) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (865 : Nat) = 64 * 13 + 33 from rfl, windowUnredPtr_pair 13 33 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_125 : decode (windowUnredPtr 872) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101600, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (872 : Nat) = 64 * 13 + 40 from rfl, windowUnredPtr_pair 13 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_126 : decode (windowUnredPtr 882) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (882 : Nat) = 64 * 13 + 50 from rfl, windowUnredPtr_pair 13 50 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_127 : decode (windowUnredPtr 888) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (888 : Nat) = 64 * 13 + 56 from rfl, windowUnredPtr_pair 13 56 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_128 : decode (windowUnredPtr 894) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (894 : Nat) = 64 * 13 + 62 from rfl, windowUnredPtr_pair 13 62 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_129 : decode (windowUnredPtr 900) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    8
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (900 : Nat) = 64 * 14 + 4 from rfl, windowUnredPtr_pair 14 4 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_130 : decode (windowUnredPtr 906) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    8
    7
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (906 : Nat) = 64 * 14 + 10 from rfl, windowUnredPtr_pair 14 10 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_131 : decode (windowUnredPtr 912) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    5
    7
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (912 : Nat) = 64 * 14 + 16 from rfl, windowUnredPtr_pair 14 16 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_132 : decode (windowUnredPtr 918) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (918 : Nat) = 64 * 14 + 22 from rfl, windowUnredPtr_pair 14 22 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_133 : decode (windowUnredPtr 924) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (924 : Nat) = 64 * 14 + 28 from rfl, windowUnredPtr_pair 14 28 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_134 : decode (windowUnredPtr 931) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (931 : Nat) = 64 * 14 + 35 from rfl, windowUnredPtr_pair 14 35 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_135 : decode (windowUnredPtr 937) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (937 : Nat) = 64 * 14 + 41 from rfl, windowUnredPtr_pair 14 41 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_136 : decode (windowUnredPtr 944) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (944 : Nat) = 64 * 14 + 48 from rfl, windowUnredPtr_pair 14 48 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_137 : decode (windowUnredPtr 951) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102624, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (951 : Nat) = 64 * 14 + 55 from rfl, windowUnredPtr_pair 14 55 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_138 : decode (windowUnredPtr 961) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (961 : Nat) = 64 * 15 + 1 from rfl, windowUnredPtr_pair 15 1 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_139 : decode (windowUnredPtr 967) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (967 : Nat) = 64 * 15 + 7 from rfl, windowUnredPtr_pair 15 7 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_140 : decode (windowUnredPtr 973) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (973 : Nat) = 64 * 15 + 13 from rfl, windowUnredPtr_pair 15 13 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_141 : decode (windowUnredPtr 979) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    8
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (979 : Nat) = 64 * 15 + 19 from rfl, windowUnredPtr_pair 15 19 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_142 : decode (windowUnredPtr 985) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 8 7 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (985 : Nat) = 64 * 15 + 25 from rfl, windowUnredPtr_pair 15 25 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_143 : decode (windowUnredPtr 992) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (992 : Nat) = 64 * 15 + 32 from rfl, windowUnredPtr_pair 15 32 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_144 : decode (windowUnredPtr 998) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (998 : Nat) = 64 * 15 + 38 from rfl, windowUnredPtr_pair 15 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_145 : decode (windowUnredPtr 1005) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1005 : Nat) = 64 * 15 + 45 from rfl, windowUnredPtr_pair 15 45 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_146 : decode (windowUnredPtr 1012) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1012 : Nat) = 64 * 15 + 52 from rfl, windowUnredPtr_pair 15 52 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_147 : decode (windowUnredPtr 1018) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1018 : Nat) = 64 * 15 + 58 from rfl, windowUnredPtr_pair 15 58 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_148 : decode (windowUnredPtr 1025) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 10 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1025 : Nat) = 64 * 16 + 1 from rfl, windowUnredPtr_pair 16 1 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_149 : decode (windowUnredPtr 1032) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103648, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1032 : Nat) = 64 * 16 + 8 from rfl, windowUnredPtr_pair 16 8 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_150 : decode (windowUnredPtr 1042) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1042 : Nat) = 64 * 16 + 18 from rfl, windowUnredPtr_pair 16 18 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_151 : decode (windowUnredPtr 1048) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1048 : Nat) = 64 * 16 + 24 from rfl, windowUnredPtr_pair 16 24 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_152 : decode (windowUnredPtr 1054) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 7 7 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (1054 : Nat) = 64 * 16 + 30 from rfl, windowUnredPtr_pair 16 30 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_153 : decode (windowUnredPtr 1061) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    8
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1061 : Nat) = 64 * 16 + 37 from rfl, windowUnredPtr_pair 16 37 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_154 : decode (windowUnredPtr 1067) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1067 : Nat) = 64 * 16 + 43 from rfl, windowUnredPtr_pair 16 43 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_155 : decode (windowUnredPtr 1073) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 7) (Janus.Amd64.XLoc.xmm 5) 0 false), 6) := by rw [show (1073 : Nat) = 64 * 16 + 49 from rfl, windowUnredPtr_pair 16 49 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_156 : decode (windowUnredPtr 1079) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 7 2 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1079 : Nat) = 64 * 16 + 55 from rfl, windowUnredPtr_pair 16 55 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_157 : decode (windowUnredPtr 1085) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 5 3 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 6) := by rw [show (1085 : Nat) = 64 * 16 + 61 from rfl, windowUnredPtr_pair 16 61 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_158 : decode (windowUnredPtr 1091) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    8
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2099588, rip := false, fs := false })
    0
    false), 11) := by rw [show (1091 : Nat) = 64 * 17 + 3 from rfl, windowUnredPtr_pair 17 3 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_159 : decode (windowUnredPtr 1102) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1102 : Nat) = 64 * 17 + 14 from rfl, windowUnredPtr_pair 17 14 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_160 : decode (windowUnredPtr 1108) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (1108 : Nat) = 64 * 17 + 20 from rfl, windowUnredPtr_pair 17 20 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_161 : decode (windowUnredPtr 1115) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1115 : Nat) = 64 * 17 + 27 from rfl, windowUnredPtr_pair 17 27 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_162 : decode (windowUnredPtr 1121) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1121 : Nat) = 64 * 17 + 33 from rfl, windowUnredPtr_pair 17 33 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_163 : decode (windowUnredPtr 1128) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.mem { base := some 0, index := some 0, scale := 0, disp := 2098564, rip := false, fs := false })
    32
    0
    false), 11) := by rw [show (1128 : Nat) = 64 * 17 + 40 from rfl, windowUnredPtr_pair 17 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_164 : decode (windowUnredPtr 1139) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1139 : Nat) = 64 * 17 + 51 from rfl, windowUnredPtr_pair 17 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_165 : decode (windowUnredPtr 1146) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1146 : Nat) = 64 * 17 + 58 from rfl, windowUnredPtr_pair 17 58 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_166 : decode (windowUnredPtr 1152) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    8
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1152 : Nat) = 64 * 18 + 0 from rfl, windowUnredPtr_pair 18 0 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_167 : decode (windowUnredPtr 1158) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1158 : Nat) = 64 * 18 + 6 from rfl, windowUnredPtr_pair 18 6 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_168 : decode (windowUnredPtr 1164) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1164 : Nat) = 64 * 18 + 12 from rfl, windowUnredPtr_pair 18 12 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_169 : decode (windowUnredPtr 1170) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101152, rip := false, fs := false })
    0
    false), 10) := by rw [show (1170 : Nat) = 64 * 18 + 18 from rfl, windowUnredPtr_pair 18 18 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_170 : decode (windowUnredPtr 1180) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102176, rip := false, fs := false })
    0
    false), 10) := by rw [show (1180 : Nat) = 64 * 18 + 28 from rfl, windowUnredPtr_pair 18 28 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_171 : decode (windowUnredPtr 1190) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103200, rip := false, fs := false })
    0
    false), 10) := by rw [show (1190 : Nat) = 64 * 18 + 38 from rfl, windowUnredPtr_pair 18 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_172 : decode (windowUnredPtr 1200) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2104224, rip := false, fs := false })
    0
    false), 10) := by rw [show (1200 : Nat) = 64 * 18 + 48 from rfl, windowUnredPtr_pair 18 48 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_173 : decode (windowUnredPtr 1210) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.insert 64 512 256 12 8 (Janus.Amd64.XLoc.xmm 4) 1 0 false), 7) := by rw [show (1210 : Nat) = 64 * 18 + 58 from rfl, windowUnredPtr_pair 18 58 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_174 : decode (windowUnredPtr 1217) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 4 8 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (1217 : Nat) = 64 * 19 + 1 from rfl, windowUnredPtr_pair 19 1 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_175 : decode (windowUnredPtr 1224) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1224 : Nat) = 64 * 19 + 8 from rfl, windowUnredPtr_pair 19 8 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_176 : decode (windowUnredPtr 1230) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (1230 : Nat) = 64 * 19 + 14 from rfl, windowUnredPtr_pair 19 14 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_177 : decode (windowUnredPtr 1237) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    13
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1237 : Nat) = 64 * 19 + 21 from rfl, windowUnredPtr_pair 19 21 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_178 : decode (windowUnredPtr 1243) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (1243 : Nat) = 64 * 19 + 27 from rfl, windowUnredPtr_pair 19 27 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_179 : decode (windowUnredPtr 1250) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 8 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1250 : Nat) = 64 * 19 + 34 from rfl, windowUnredPtr_pair 19 34 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_180 : decode (windowUnredPtr 1257) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2100640, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1257 : Nat) = 64 * 19 + 41 from rfl, windowUnredPtr_pair 19 41 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_181 : decode (windowUnredPtr 1267) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1267 : Nat) = 64 * 19 + 51 from rfl, windowUnredPtr_pair 19 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_182 : decode (windowUnredPtr 1273) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1273 : Nat) = 64 * 19 + 57 from rfl, windowUnredPtr_pair 19 57 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_183 : decode (windowUnredPtr 1279) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (1279 : Nat) = 64 * 19 + 63 from rfl, windowUnredPtr_pair 19 63 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_184 : decode (windowUnredPtr 1285) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    12
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1285 : Nat) = 64 * 20 + 5 from rfl, windowUnredPtr_pair 20 5 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_185 : decode (windowUnredPtr 1291) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 8 6 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (1291 : Nat) = 64 * 20 + 11 from rfl, windowUnredPtr_pair 20 11 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_186 : decode (windowUnredPtr 1298) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 4 6 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (1298 : Nat) = 64 * 20 + 18 from rfl, windowUnredPtr_pair 20 18 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_187 : decode (windowUnredPtr 1305) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1305 : Nat) = 64 * 20 + 25 from rfl, windowUnredPtr_pair 20 25 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_188 : decode (windowUnredPtr 1311) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (1311 : Nat) = 64 * 20 + 31 from rfl, windowUnredPtr_pair 20 31 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_189 : decode (windowUnredPtr 1318) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    12
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1318 : Nat) = 64 * 20 + 38 from rfl, windowUnredPtr_pair 20 38 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_190 : decode (windowUnredPtr 1324) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (1324 : Nat) = 64 * 20 + 44 from rfl, windowUnredPtr_pair 20 44 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_191 : decode (windowUnredPtr 1331) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1331 : Nat) = 64 * 20 + 51 from rfl, windowUnredPtr_pair 20 51 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_192 : decode (windowUnredPtr 1338) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2101664, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1338 : Nat) = 64 * 20 + 58 from rfl, windowUnredPtr_pair 20 58 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_193 : decode (windowUnredPtr 1348) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1348 : Nat) = 64 * 21 + 4 from rfl, windowUnredPtr_pair 21 4 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_194 : decode (windowUnredPtr 1354) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1354 : Nat) = 64 * 21 + 10 from rfl, windowUnredPtr_pair 21 10 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_195 : decode (windowUnredPtr 1360) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1360 : Nat) = 64 * 21 + 16 from rfl, windowUnredPtr_pair 21 16 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_196 : decode (windowUnredPtr 1366) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    8
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1366 : Nat) = 64 * 21 + 22 from rfl, windowUnredPtr_pair 21 22 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_197 : decode (windowUnredPtr 1372) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    8
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1372 : Nat) = 64 * 21 + 28 from rfl, windowUnredPtr_pair 21 28 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_198 : decode (windowUnredPtr 1378) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    4
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1378 : Nat) = 64 * 21 + 34 from rfl, windowUnredPtr_pair 21 34 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_199 : decode (windowUnredPtr 1384) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1384 : Nat) = 64 * 21 + 40 from rfl, windowUnredPtr_pair 21 40 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_200 : decode (windowUnredPtr 1390) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (1390 : Nat) = 64 * 21 + 46 from rfl, windowUnredPtr_pair 21 46 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_201 : decode (windowUnredPtr 1397) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (1397 : Nat) = 64 * 21 + 53 from rfl, windowUnredPtr_pair 21 53 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_202 : decode (windowUnredPtr 1403) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (1403 : Nat) = 64 * 21 + 59 from rfl, windowUnredPtr_pair 21 59 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_203 : decode (windowUnredPtr 1410) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1410 : Nat) = 64 * 22 + 2 from rfl, windowUnredPtr_pair 22 2 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_204 : decode (windowUnredPtr 1417) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2102688, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1417 : Nat) = 64 * 22 + 9 from rfl, windowUnredPtr_pair 22 9 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_205 : decode (windowUnredPtr 1427) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1427 : Nat) = 64 * 22 + 19 from rfl, windowUnredPtr_pair 22 19 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_206 : decode (windowUnredPtr 1433) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1433 : Nat) = 64 * 22 + 25 from rfl, windowUnredPtr_pair 22 25 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_207 : decode (windowUnredPtr 1439) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1439 : Nat) = 64 * 22 + 31 from rfl, windowUnredPtr_pair 22 31 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_208 : decode (windowUnredPtr 1445) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    8
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1445 : Nat) = 64 * 22 + 37 from rfl, windowUnredPtr_pair 22 37 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_209 : decode (windowUnredPtr 1451) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 8 6 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (1451 : Nat) = 64 * 22 + 43 from rfl, windowUnredPtr_pair 22 43 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_210 : decode (windowUnredPtr 1458) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1458 : Nat) = 64 * 22 + 50 from rfl, windowUnredPtr_pair 22 50 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_211 : decode (windowUnredPtr 1464) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (1464 : Nat) = 64 * 22 + 56 from rfl, windowUnredPtr_pair 22 56 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_212 : decode (windowUnredPtr 1471) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (1471 : Nat) = 64 * 22 + 63 from rfl, windowUnredPtr_pair 22 63 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_213 : decode (windowUnredPtr 1478) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (1478 : Nat) = 64 * 23 + 6 from rfl, windowUnredPtr_pair 23 6 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_214 : decode (windowUnredPtr 1484) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (1484 : Nat) = 64 * 23 + 12 from rfl, windowUnredPtr_pair 23 12 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_215 : decode (windowUnredPtr 1491) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.mem { base := some 1, index := none, scale := 0, disp := 2103712, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (1491 : Nat) = 64 * 23 + 19 from rfl, windowUnredPtr_pair 23 19 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_216 : decode (windowUnredPtr 1501) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 10 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1501 : Nat) = 64 * 23 + 29 from rfl, windowUnredPtr_pair 23 29 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_217 : decode (windowUnredPtr 1508) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1508 : Nat) = 64 * 23 + 36 from rfl, windowUnredPtr_pair 23 36 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_218 : decode (windowUnredPtr 1514) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (1514 : Nat) = 64 * 23 + 42 from rfl, windowUnredPtr_pair 23 42 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_219 : decode (windowUnredPtr 1520) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 4 6 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (1520 : Nat) = 64 * 23 + 48 from rfl, windowUnredPtr_pair 23 48 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_220 : decode (windowUnredPtr 1527) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    8
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1527 : Nat) = 64 * 23 + 55 from rfl, windowUnredPtr_pair 23 55 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_221 : decode (windowUnredPtr 1533) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (1533 : Nat) = 64 * 23 + 61 from rfl, windowUnredPtr_pair 23 61 (by decide) (by decide)]; decide +kernel
theorem decodeUnredPtr_222 : decode (windowUnredPtr 1539) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 8) (Janus.Amd64.XLoc.xmm 6) 0 false), 6) := by rw [show (1539 : Nat) = 1536 + 3 from rfl, windowUnredPtr_penult 3]; decide +kernel
theorem decodeUnredPtr_223 : decode (windowUnredPtr 1545) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 8 2 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 6) := by rw [show (1545 : Nat) = 1536 + 9 from rfl, windowUnredPtr_penult 9]; decide +kernel
theorem decodeUnredPtr_224 : decode (windowUnredPtr 1551) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 6 3 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 6) := by rw [show (1551 : Nat) = 1536 + 15 from rfl, windowUnredPtr_penult 15]; decide +kernel
theorem decodeUnredPtr_225 : decode (windowUnredPtr 1557) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 7) := by rw [show (1557 : Nat) = 1536 + 21 from rfl, windowUnredPtr_penult 21]; decide +kernel
theorem decodeUnredPtr_226 : decode (windowUnredPtr 1564) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (1564 : Nat) = 1536 + 28 from rfl, windowUnredPtr_penult 28]; decide +kernel
theorem decodeUnredPtr_227 : decode (windowUnredPtr 1572) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 8) := by rw [show (1572 : Nat) = 1536 + 36 from rfl, windowUnredPtr_penult 36]; decide +kernel
theorem decodeUnredPtr_228 : decode (windowUnredPtr 1580) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := some 1, scale := 1, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (1580 : Nat) = 1536 + 44 from rfl, windowUnredPtr_penult 44]; decide +kernel
theorem decodeUnredPtr_229 : decode (windowUnredPtr 1588) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.sub) 64 (Janus.Amd64.Loc.reg 1) (Janus.Amd64.Src.imm 18446744073709551488), 4) := by rw [show (1588 : Nat) = 1536 + 52 from rfl, windowUnredPtr_penult 52]; decide +kernel
theorem decodeUnredPtr_230 : decode (windowUnredPtr 1592) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 4), 4) := by rw [show (1592 : Nat) = 1536 + 56 from rfl, windowUnredPtr_penult 56]; decide +kernel
theorem decodeUnredPtr_231 : decode (windowUnredPtr 1596) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 16), 4) := by rw [show (1596 : Nat) = 1536 + 60 from rfl, windowUnredPtr_penult 60]; decide +kernel
theorem decodeUnredPtr_232 : decode (windowUnredPtr 1600) = some (Janus.Amd64.Instr.jcc 5 18446744073709550458, 6) := by rw [show (1600 : Nat) = 1600 + 0 from rfl, windowUnredPtr_last 0]; decide +kernel
theorem decodeUnredPtr_233 : decode (windowUnredPtr 1606) = some (Janus.Amd64.Instr.vzeroupper, 3) := by rw [show (1606 : Nat) = 1600 + 6 from rfl, windowUnredPtr_last 6]; decide +kernel
theorem decodeUnredPtr_234 : decode (windowUnredPtr 1609) = some (Janus.Amd64.Instr.ret 0, 1) := by rw [show (1609 : Nat) = 1600 + 9 from rfl, windowUnredPtr_last 9]; decide +kernel

end MldsaAvx512X86
