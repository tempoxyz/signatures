import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

theorem decodeInvNtt_0 : decode (windowInvNtt 0) = some (Janus.Amd64.Instr.push (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 5)), 1) := by rw [show (0 : Nat) = 64 * 0 + 0 from rfl, windowInvNtt_pair 0 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_1 : decode (windowInvNtt 1) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 5) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 4)), 3) := by rw [show (1 : Nat) = 64 * 0 + 1 from rfl, windowInvNtt_pair 0 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_2 : decode (windowInvNtt 4) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.and) 64 (Janus.Amd64.Loc.reg 4) (Janus.Amd64.Src.imm 18446744073709551552), 4) := by rw [show (4 : Nat) = 64 * 0 + 4 from rfl, windowInvNtt_pair 0 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_3 : decode (windowInvNtt 8) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.sub) 64 (Janus.Amd64.Loc.reg 4) (Janus.Amd64.Src.imm 1088), 7) := by rw [show (8 : Nat) = 64 * 0 + 8 from rfl, windowInvNtt_pair 0 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_4 : decode (windowInvNtt 15) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by rw [show (15 : Nat) = 64 * 0 + 15 from rfl, windowInvNtt_pair 0 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_5 : decode (windowInvNtt 21) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 1)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 7) := by rw [show (21 : Nat) = 64 * 0 + 21 from rfl, windowInvNtt_pair 0 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_6 : decode (windowInvNtt 28) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 7) := by rw [show (28 : Nat) = 64 * 0 + 28 from rfl, windowInvNtt_pair 0 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_7 : decode (windowInvNtt 35) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 7) := by rw [show (35 : Nat) = 64 * 0 + 35 from rfl, windowInvNtt_pair 0 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_8 : decode (windowInvNtt 42) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 7) := by rw [show (42 : Nat) = 64 * 0 + 42 from rfl, windowInvNtt_pair 0 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_9 : decode (windowInvNtt 49) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 320, rip := false, fs := false })
    0
    false), 7) := by rw [show (49 : Nat) = 64 * 0 + 49 from rfl, windowInvNtt_pair 0 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_10 : decode (windowInvNtt 56) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 7) := by rw [show (56 : Nat) = 64 * 0 + 56 from rfl, windowInvNtt_pair 0 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_11 : decode (windowInvNtt 63) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 7) := by rw [show (63 : Nat) = 64 * 0 + 63 from rfl, windowInvNtt_pair 0 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_12 : decode (windowInvNtt 70) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 7) := by rw [show (70 : Nat) = 64 * 1 + 6 from rfl, windowInvNtt_pair 1 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_13 : decode (windowInvNtt 77) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 576, rip := false, fs := false })
    0
    false), 7) := by rw [show (77 : Nat) = 64 * 1 + 13 from rfl, windowInvNtt_pair 1 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_14 : decode (windowInvNtt 84) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 640, rip := false, fs := false })
    0
    false), 7) := by rw [show (84 : Nat) = 64 * 1 + 20 from rfl, windowInvNtt_pair 1 20 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_15 : decode (windowInvNtt 91) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 704, rip := false, fs := false })
    0
    false), 7) := by rw [show (91 : Nat) = 64 * 1 + 27 from rfl, windowInvNtt_pair 1 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_16 : decode (windowInvNtt 98) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 7) := by rw [show (98 : Nat) = 64 * 1 + 34 from rfl, windowInvNtt_pair 1 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_17 : decode (windowInvNtt 105) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 832, rip := false, fs := false })
    0
    false), 7) := by rw [show (105 : Nat) = 64 * 1 + 41 from rfl, windowInvNtt_pair 1 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_18 : decode (windowInvNtt 112) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 896, rip := false, fs := false })
    0
    false), 7) := by rw [show (112 : Nat) = 64 * 1 + 48 from rfl, windowInvNtt_pair 1 48 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_19 : decode (windowInvNtt 119) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.xmm 15)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 960, rip := false, fs := false })
    0
    false), 7) := by rw [show (119 : Nat) = 64 * 1 + 55 from rfl, windowInvNtt_pair 1 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_20 : decode (windowInvNtt 126) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 7) := by rw [show (126 : Nat) = 64 * 1 + 62 from rfl, windowInvNtt_pair 1 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_21 : decode (windowInvNtt 133) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 1)
    0
    false), 8) := by rw [show (133 : Nat) = 64 * 2 + 5 from rfl, windowInvNtt_pair 2 5 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_22 : decode (windowInvNtt 141) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (141 : Nat) = 64 * 2 + 13 from rfl, windowInvNtt_pair 2 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_23 : decode (windowInvNtt 149) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 8) := by rw [show (149 : Nat) = 64 * 2 + 21 from rfl, windowInvNtt_pair 2 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_24 : decode (windowInvNtt 157) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (157 : Nat) = 64 * 2 + 29 from rfl, windowInvNtt_pair 2 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_25 : decode (windowInvNtt 165) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (165 : Nat) = 64 * 2 + 37 from rfl, windowInvNtt_pair 2 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_26 : decode (windowInvNtt 173) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (173 : Nat) = 64 * 2 + 45 from rfl, windowInvNtt_pair 2 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_27 : decode (windowInvNtt 181) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 8) := by rw [show (181 : Nat) = 64 * 2 + 53 from rfl, windowInvNtt_pair 2 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_28 : decode (windowInvNtt 189) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 8) := by rw [show (189 : Nat) = 64 * 2 + 61 from rfl, windowInvNtt_pair 2 61 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_29 : decode (windowInvNtt 197) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 8) := by rw [show (197 : Nat) = 64 * 3 + 5 from rfl, windowInvNtt_pair 3 5 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_30 : decode (windowInvNtt 205) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 8) := by rw [show (205 : Nat) = 64 * 3 + 13 from rfl, windowInvNtt_pair 3 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_31 : decode (windowInvNtt 213) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 11)
    0
    false), 8) := by rw [show (213 : Nat) = 64 * 3 + 21 from rfl, windowInvNtt_pair 3 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_32 : decode (windowInvNtt 221) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 12)
    0
    false), 8) := by rw [show (221 : Nat) = 64 * 3 + 29 from rfl, windowInvNtt_pair 3 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_33 : decode (windowInvNtt 229) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 13)
    0
    false), 8) := by rw [show (229 : Nat) = 64 * 3 + 37 from rfl, windowInvNtt_pair 3 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_34 : decode (windowInvNtt 237) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 14)
    0
    false), 8) := by rw [show (237 : Nat) = 64 * 3 + 45 from rfl, windowInvNtt_pair 3 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_35 : decode (windowInvNtt 245) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 15)
    0
    false), 8) := by rw [show (245 : Nat) = 64 * 3 + 53 from rfl, windowInvNtt_pair 3 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_36 : decode (windowInvNtt 253) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.xor) 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 0)), 2) := by rw [show (253 : Nat) = 64 * 3 + 61 from rfl, windowInvNtt_pair 3 61 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_37 : decode (windowInvNtt 255) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709536359, rip := true, fs := false })
    0
    false), 10) := by rw [show (255 : Nat) = 64 * 3 + 63 from rfl, windowInvNtt_pair 3 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_38 : decode (windowInvNtt 265) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    1
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535657, rip := true, fs := false })
    0
    false), 10) := by rw [show (265 : Nat) = 64 * 4 + 9 from rfl, windowInvNtt_pair 4 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_39 : decode (windowInvNtt 275) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535779, rip := true, fs := false })
    0
    false), 10) := by rw [show (275 : Nat) = 64 * 4 + 19 from rfl, windowInvNtt_pair 4 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_40 : decode (windowInvNtt 285) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535833, rip := true, fs := false })
    0
    false), 10) := by rw [show (285 : Nat) = 64 * 4 + 29 from rfl, windowInvNtt_pair 4 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_41 : decode (windowInvNtt 295) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535887, rip := true, fs := false })
    0
    false), 10) := by rw [show (295 : Nat) = 64 * 4 + 39 from rfl, windowInvNtt_pair 4 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_42 : decode (windowInvNtt 305) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535941, rip := true, fs := false })
    0
    false), 10) := by rw [show (305 : Nat) = 64 * 4 + 49 from rfl, windowInvNtt_pair 4 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_43 : decode (windowInvNtt 315) = some (Janus.Amd64.Instr.nop, 5) := by rw [show (315 : Nat) = 64 * 4 + 59 from rfl, windowInvNtt_pair 4 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_44 : decode (windowInvNtt 320) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 1, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (320 : Nat) = 64 * 5 + 0 from rfl, windowInvNtt_pair 5 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_45 : decode (windowInvNtt 327) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 1, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (327 : Nat) = 64 * 5 + 7 from rfl, windowInvNtt_pair 5 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_46 : decode (windowInvNtt 335) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2105088, rip := false, fs := false })
    0
    false), 10) := by rw [show (335 : Nat) = 64 * 5 + 15 from rfl, windowInvNtt_pair 5 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_47 : decode (windowInvNtt 345) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2106112, rip := false, fs := false })
    0
    false), 10) := by rw [show (345 : Nat) = 64 * 5 + 25 from rfl, windowInvNtt_pair 5 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_48 : decode (windowInvNtt 355) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2107136, rip := false, fs := false })
    0
    false), 10) := by rw [show (355 : Nat) = 64 * 5 + 35 from rfl, windowInvNtt_pair 5 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_49 : decode (windowInvNtt 365) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2108160, rip := false, fs := false })
    0
    false), 10) := by rw [show (365 : Nat) = 64 * 5 + 45 from rfl, windowInvNtt_pair 5 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_50 : decode (windowInvNtt 375) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 136) 32 512 12 6 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (375 : Nat) = 64 * 5 + 55 from rfl, windowInvNtt_pair 5 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_51 : decode (windowInvNtt 382) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shufps 221) 32 512 6 6 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 7) := by rw [show (382 : Nat) = 64 * 5 + 62 from rfl, windowInvNtt_pair 5 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_52 : decode (windowInvNtt 389) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    6
    (Janus.Amd64.XLoc.xmm 12)
    0
    0
    false), 6) := by rw [show (389 : Nat) = 64 * 6 + 5 from rfl, windowInvNtt_pair 6 5 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_53 : decode (windowInvNtt 395) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    6
    12
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (395 : Nat) = 64 * 6 + 11 from rfl, windowInvNtt_pair 6 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_54 : decode (windowInvNtt 401) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    12
    11
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (401 : Nat) = 64 * 6 + 17 from rfl, windowInvNtt_pair 6 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_55 : decode (windowInvNtt 407) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    13
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (407 : Nat) = 64 * 6 + 23 from rfl, windowInvNtt_pair 6 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_56 : decode (windowInvNtt 414) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (414 : Nat) = 64 * 6 + 30 from rfl, windowInvNtt_pair 6 30 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_57 : decode (windowInvNtt 421) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 13)
    0
    0
    false), 6) := by rw [show (421 : Nat) = 64 * 6 + 37 from rfl, windowInvNtt_pair 6 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_58 : decode (windowInvNtt 427) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 12)
    0
    32
    0
    false), 7) := by rw [show (427 : Nat) = 64 * 6 + 43 from rfl, windowInvNtt_pair 6 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_59 : decode (windowInvNtt 434) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 12 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (434 : Nat) = 64 * 6 + 50 from rfl, windowInvNtt_pair 6 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_60 : decode (windowInvNtt 441) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2107648, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (441 : Nat) = 64 * 6 + 57 from rfl, windowInvNtt_pair 6 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_61 : decode (windowInvNtt 451) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    11
    12
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (451 : Nat) = 64 * 7 + 3 from rfl, windowInvNtt_pair 7 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_62 : decode (windowInvNtt 457) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    11
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (457 : Nat) = 64 * 7 + 9 from rfl, windowInvNtt_pair 7 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_63 : decode (windowInvNtt 463) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 11) (Janus.Amd64.XLoc.xmm 7) 0 false), 6) := by rw [show (463 : Nat) = 64 * 7 + 15 from rfl, windowInvNtt_pair 7 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_64 : decode (windowInvNtt 469) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 11 2 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 6) := by rw [show (469 : Nat) = 64 * 7 + 21 from rfl, windowInvNtt_pair 7 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_65 : decode (windowInvNtt 475) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 32 512 7 3 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 6) := by rw [show (475 : Nat) = 64 * 7 + 27 from rfl, windowInvNtt_pair 7 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_66 : decode (windowInvNtt 481) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    7
    (Janus.Amd64.XLoc.xmm 11)
    0
    0
    false), 6) := by rw [show (481 : Nat) = 64 * 7 + 33 from rfl, windowInvNtt_pair 7 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_67 : decode (windowInvNtt 487) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    11
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (487 : Nat) = 64 * 7 + 39 from rfl, windowInvNtt_pair 7 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_68 : decode (windowInvNtt 493) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    7
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (493 : Nat) = 64 * 7 + 45 from rfl, windowInvNtt_pair 7 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_69 : decode (windowInvNtt 499) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    12
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (499 : Nat) = 64 * 7 + 51 from rfl, windowInvNtt_pair 7 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_70 : decode (windowInvNtt 506) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    12
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (506 : Nat) = 64 * 7 + 58 from rfl, windowInvNtt_pair 7 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_71 : decode (windowInvNtt 512) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 11)
    0
    32
    0
    false), 7) := by rw [show (512 : Nat) = 64 * 8 + 0 from rfl, windowInvNtt_pair 8 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_72 : decode (windowInvNtt 519) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2106624, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (519 : Nat) = 64 * 8 + 7 from rfl, windowInvNtt_pair 8 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_73 : decode (windowInvNtt 529) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 11 10 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (529 : Nat) = 64 * 8 + 17 from rfl, windowInvNtt_pair 8 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_74 : decode (windowInvNtt 536) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    11
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (536 : Nat) = 64 * 8 + 24 from rfl, windowInvNtt_pair 8 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_75 : decode (windowInvNtt 542) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (542 : Nat) = 64 * 8 + 30 from rfl, windowInvNtt_pair 8 30 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_76 : decode (windowInvNtt 548) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.mov 64 512 true (Janus.Amd64.XLoc.xmm 10) (Janus.Amd64.XLoc.xmm 6) 0 false), 6) := by rw [show (548 : Nat) = 64 * 8 + 36 from rfl, windowInvNtt_pair 8 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_77 : decode (windowInvNtt 554) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 64 512 10 4 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (554 : Nat) = 64 * 8 + 42 from rfl, windowInvNtt_pair 8 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_78 : decode (windowInvNtt 560) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.permt2) 64 512 6 5 (Janus.Amd64.XLoc.xmm 7) 0 0 false), 6) := by rw [show (560 : Nat) = 64 * 8 + 48 from rfl, windowInvNtt_pair 8 48 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_79 : decode (windowInvNtt 566) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    6
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (566 : Nat) = 64 * 8 + 54 from rfl, windowInvNtt_pair 8 54 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_80 : decode (windowInvNtt 572) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    6
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (572 : Nat) = 64 * 8 + 60 from rfl, windowInvNtt_pair 8 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_81 : decode (windowInvNtt 578) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    10
    6
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (578 : Nat) = 64 * 9 + 2 from rfl, windowInvNtt_pair 9 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_82 : decode (windowInvNtt 584) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (584 : Nat) = 64 * 9 + 8 from rfl, windowInvNtt_pair 9 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_83 : decode (windowInvNtt 591) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    11
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (591 : Nat) = 64 * 9 + 15 from rfl, windowInvNtt_pair 9 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_84 : decode (windowInvNtt 597) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (597 : Nat) = 64 * 9 + 21 from rfl, windowInvNtt_pair 9 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_85 : decode (windowInvNtt 604) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 10 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (604 : Nat) = 64 * 9 + 28 from rfl, windowInvNtt_pair 9 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_86 : decode (windowInvNtt 611) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2105600, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (611 : Nat) = 64 * 9 + 35 from rfl, windowInvNtt_pair 9 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_87 : decode (windowInvNtt 621) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (621 : Nat) = 64 * 9 + 45 from rfl, windowInvNtt_pair 9 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_88 : decode (windowInvNtt 627) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (627 : Nat) = 64 * 9 + 51 from rfl, windowInvNtt_pair 9 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_89 : decode (windowInvNtt 633) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 9 7 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (633 : Nat) = 64 * 9 + 57 from rfl, windowInvNtt_pair 9 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_90 : decode (windowInvNtt 640) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 6 7 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (640 : Nat) = 64 * 10 + 0 from rfl, windowInvNtt_pair 10 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_91 : decode (windowInvNtt 647) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    6
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (647 : Nat) = 64 * 10 + 7 from rfl, windowInvNtt_pair 10 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_92 : decode (windowInvNtt 653) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    6
    9
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (653 : Nat) = 64 * 10 + 13 from rfl, windowInvNtt_pair 10 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_93 : decode (windowInvNtt 659) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    6
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (659 : Nat) = 64 * 10 + 19 from rfl, windowInvNtt_pair 10 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_94 : decode (windowInvNtt 665) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (665 : Nat) = 64 * 10 + 25 from rfl, windowInvNtt_pair 10 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_95 : decode (windowInvNtt 672) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    10
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (672 : Nat) = 64 * 10 + 32 from rfl, windowInvNtt_pair 10 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_96 : decode (windowInvNtt 678) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (678 : Nat) = 64 * 10 + 38 from rfl, windowInvNtt_pair 10 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_97 : decode (windowInvNtt 685) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (685 : Nat) = 64 * 10 + 45 from rfl, windowInvNtt_pair 10 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_98 : decode (windowInvNtt 692) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.mem { base := some 0, index := none, scale := 0, disp := 2104576, rip := false, fs := false })
    0
    0
    false), 10) := by rw [show (692 : Nat) = 64 * 10 + 52 from rfl, windowInvNtt_pair 10 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_99 : decode (windowInvNtt 702) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (702 : Nat) = 64 * 10 + 62 from rfl, windowInvNtt_pair 10 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_100 : decode (windowInvNtt 708) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (708 : Nat) = 64 * 11 + 4 from rfl, windowInvNtt_pair 11 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_101 : decode (windowInvNtt 714) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 8 7 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (714 : Nat) = 64 * 11 + 10 from rfl, windowInvNtt_pair 11 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_102 : decode (windowInvNtt 721) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 6 7 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (721 : Nat) = 64 * 11 + 17 from rfl, windowInvNtt_pair 11 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_103 : decode (windowInvNtt 728) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 1, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (728 : Nat) = 64 * 11 + 24 from rfl, windowInvNtt_pair 11 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_104 : decode (windowInvNtt 735) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 1, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (735 : Nat) = 64 * 11 + 31 from rfl, windowInvNtt_pair 11 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_105 : decode (windowInvNtt 743) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 64), 4) := by rw [show (743 : Nat) = 64 * 11 + 39 from rfl, windowInvNtt_pair 11 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_106 : decode (windowInvNtt 747) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 512), 6) := by rw [show (747 : Nat) = 64 * 11 + 43 from rfl, windowInvNtt_pair 11 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_107 : decode (windowInvNtt 753) = some (Janus.Amd64.Instr.jcc 5 18446744073709551177, 6) := by rw [show (753 : Nat) = 64 * 11 + 49 from rfl, windowInvNtt_pair 11 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_108 : decode (windowInvNtt 759) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (759 : Nat) = 64 * 11 + 55 from rfl, windowInvNtt_pair 11 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_109 : decode (windowInvNtt 766) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (766 : Nat) = 64 * 11 + 62 from rfl, windowInvNtt_pair 11 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_110 : decode (windowInvNtt 774) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (774 : Nat) = 64 * 12 + 6 from rfl, windowInvNtt_pair 12 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_111 : decode (windowInvNtt 782) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (782 : Nat) = 64 * 12 + 14 from rfl, windowInvNtt_pair 12 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_112 : decode (windowInvNtt 790) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (790 : Nat) = 64 * 12 + 22 from rfl, windowInvNtt_pair 12 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_113 : decode (windowInvNtt 796) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (796 : Nat) = 64 * 12 + 28 from rfl, windowInvNtt_pair 12 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_114 : decode (windowInvNtt 802) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535836, rip := true, fs := false })
    0
    false), 10) := by rw [show (802 : Nat) = 64 * 12 + 34 from rfl, windowInvNtt_pair 12 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_115 : decode (windowInvNtt 812) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (812 : Nat) = 64 * 12 + 44 from rfl, windowInvNtt_pair 12 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_116 : decode (windowInvNtt 818) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (818 : Nat) = 64 * 12 + 50 from rfl, windowInvNtt_pair 12 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_117 : decode (windowInvNtt 825) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    8
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (825 : Nat) = 64 * 12 + 57 from rfl, windowInvNtt_pair 12 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_118 : decode (windowInvNtt 831) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (831 : Nat) = 64 * 12 + 63 from rfl, windowInvNtt_pair 12 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_119 : decode (windowInvNtt 838) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (838 : Nat) = 64 * 13 + 6 from rfl, windowInvNtt_pair 13 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_120 : decode (windowInvNtt 845) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535065, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (845 : Nat) = 64 * 13 + 13 from rfl, windowInvNtt_pair 13 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_121 : decode (windowInvNtt 855) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (855 : Nat) = 64 * 13 + 23 from rfl, windowInvNtt_pair 13 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_122 : decode (windowInvNtt 861) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (861 : Nat) = 64 * 13 + 29 from rfl, windowInvNtt_pair 13 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_123 : decode (windowInvNtt 867) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 7) := by rw [show (867 : Nat) = 64 * 13 + 35 from rfl, windowInvNtt_pair 13 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_124 : decode (windowInvNtt 874) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (874 : Nat) = 64 * 13 + 42 from rfl, windowInvNtt_pair 13 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_125 : decode (windowInvNtt 882) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    5
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (882 : Nat) = 64 * 13 + 50 from rfl, windowInvNtt_pair 13 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_126 : decode (windowInvNtt 888) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    3
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (888 : Nat) = 64 * 13 + 56 from rfl, windowInvNtt_pair 13 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_127 : decode (windowInvNtt 894) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535656, rip := true, fs := false })
    0
    false), 10) := by rw [show (894 : Nat) = 64 * 13 + 62 from rfl, windowInvNtt_pair 13 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_128 : decode (windowInvNtt 904) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    3
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (904 : Nat) = 64 * 14 + 8 from rfl, windowInvNtt_pair 14 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_129 : decode (windowInvNtt 910) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (910 : Nat) = 64 * 14 + 14 from rfl, windowInvNtt_pair 14 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_130 : decode (windowInvNtt 917) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (917 : Nat) = 64 * 14 + 21 from rfl, windowInvNtt_pair 14 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_131 : decode (windowInvNtt 923) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (923 : Nat) = 64 * 14 + 27 from rfl, windowInvNtt_pair 14 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_132 : decode (windowInvNtt 930) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 4 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (930 : Nat) = 64 * 14 + 34 from rfl, windowInvNtt_pair 14 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_133 : decode (windowInvNtt 937) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534925, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (937 : Nat) = 64 * 14 + 41 from rfl, windowInvNtt_pair 14 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_134 : decode (windowInvNtt 947) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (947 : Nat) = 64 * 14 + 51 from rfl, windowInvNtt_pair 14 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_135 : decode (windowInvNtt 953) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    3
    4
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (953 : Nat) = 64 * 14 + 57 from rfl, windowInvNtt_pair 14 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_136 : decode (windowInvNtt 959) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (959 : Nat) = 64 * 14 + 63 from rfl, windowInvNtt_pair 14 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_137 : decode (windowInvNtt 967) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 8) := by rw [show (967 : Nat) = 64 * 15 + 7 from rfl, windowInvNtt_pair 15 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_138 : decode (windowInvNtt 975) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 8) := by rw [show (975 : Nat) = 64 * 15 + 15 from rfl, windowInvNtt_pair 15 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_139 : decode (windowInvNtt 983) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    0
    false), 8) := by rw [show (983 : Nat) = 64 * 15 + 23 from rfl, windowInvNtt_pair 15 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_140 : decode (windowInvNtt 991) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (991 : Nat) = 64 * 15 + 31 from rfl, windowInvNtt_pair 15 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_141 : decode (windowInvNtt 997) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (997 : Nat) = 64 * 15 + 37 from rfl, windowInvNtt_pair 15 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_142 : decode (windowInvNtt 1003) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535651, rip := true, fs := false })
    0
    false), 10) := by rw [show (1003 : Nat) = 64 * 15 + 43 from rfl, windowInvNtt_pair 15 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_143 : decode (windowInvNtt 1013) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1013 : Nat) = 64 * 15 + 53 from rfl, windowInvNtt_pair 15 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_144 : decode (windowInvNtt 1019) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1019 : Nat) = 64 * 15 + 59 from rfl, windowInvNtt_pair 15 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_145 : decode (windowInvNtt 1026) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1026 : Nat) = 64 * 16 + 2 from rfl, windowInvNtt_pair 16 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_146 : decode (windowInvNtt 1032) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1032 : Nat) = 64 * 16 + 8 from rfl, windowInvNtt_pair 16 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_147 : decode (windowInvNtt 1039) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1039 : Nat) = 64 * 16 + 15 from rfl, windowInvNtt_pair 16 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_148 : decode (windowInvNtt 1046) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534872, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1046 : Nat) = 64 * 16 + 22 from rfl, windowInvNtt_pair 16 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_149 : decode (windowInvNtt 1056) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1056 : Nat) = 64 * 16 + 32 from rfl, windowInvNtt_pair 16 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_150 : decode (windowInvNtt 1062) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1062 : Nat) = 64 * 16 + 38 from rfl, windowInvNtt_pair 16 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_151 : decode (windowInvNtt 1068) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1068 : Nat) = 64 * 16 + 44 from rfl, windowInvNtt_pair 16 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_152 : decode (windowInvNtt 1076) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1076 : Nat) = 64 * 16 + 52 from rfl, windowInvNtt_pair 16 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_153 : decode (windowInvNtt 1084) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 8) := by rw [show (1084 : Nat) = 64 * 16 + 60 from rfl, windowInvNtt_pair 16 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_154 : decode (windowInvNtt 1092) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 8) := by rw [show (1092 : Nat) = 64 * 17 + 4 from rfl, windowInvNtt_pair 17 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_155 : decode (windowInvNtt 1100) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1100 : Nat) = 64 * 17 + 12 from rfl, windowInvNtt_pair 17 12 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_156 : decode (windowInvNtt 1106) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535500, rip := true, fs := false })
    0
    false), 10) := by rw [show (1106 : Nat) = 64 * 17 + 18 from rfl, windowInvNtt_pair 17 18 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_157 : decode (windowInvNtt 1116) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1116 : Nat) = 64 * 17 + 28 from rfl, windowInvNtt_pair 17 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_158 : decode (windowInvNtt 1122) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (1122 : Nat) = 64 * 17 + 34 from rfl, windowInvNtt_pair 17 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_159 : decode (windowInvNtt 1128) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1128 : Nat) = 64 * 17 + 40 from rfl, windowInvNtt_pair 17 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_160 : decode (windowInvNtt 1135) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    6
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (1135 : Nat) = 64 * 17 + 47 from rfl, windowInvNtt_pair 17 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_161 : decode (windowInvNtt 1141) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (1141 : Nat) = 64 * 17 + 53 from rfl, windowInvNtt_pair 17 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_162 : decode (windowInvNtt 1148) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 5 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1148 : Nat) = 64 * 17 + 60 from rfl, windowInvNtt_pair 17 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_163 : decode (windowInvNtt 1155) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534719, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1155 : Nat) = 64 * 18 + 3 from rfl, windowInvNtt_pair 18 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_164 : decode (windowInvNtt 1165) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1165 : Nat) = 64 * 18 + 13 from rfl, windowInvNtt_pair 18 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_165 : decode (windowInvNtt 1171) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1171 : Nat) = 64 * 18 + 19 from rfl, windowInvNtt_pair 18 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_166 : decode (windowInvNtt 1177) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1177 : Nat) = 64 * 18 + 25 from rfl, windowInvNtt_pair 18 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_167 : decode (windowInvNtt 1185) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1185 : Nat) = 64 * 18 + 33 from rfl, windowInvNtt_pair 18 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_168 : decode (windowInvNtt 1193) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (1193 : Nat) = 64 * 18 + 41 from rfl, windowInvNtt_pair 18 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_169 : decode (windowInvNtt 1201) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    0
    false), 8) := by rw [show (1201 : Nat) = 64 * 18 + 49 from rfl, windowInvNtt_pair 18 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_170 : decode (windowInvNtt 1209) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1209 : Nat) = 64 * 18 + 57 from rfl, windowInvNtt_pair 18 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_171 : decode (windowInvNtt 1215) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1215 : Nat) = 64 * 18 + 63 from rfl, windowInvNtt_pair 18 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_172 : decode (windowInvNtt 1221) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535289, rip := true, fs := false })
    0
    false), 10) := by rw [show (1221 : Nat) = 64 * 19 + 5 from rfl, windowInvNtt_pair 19 5 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_173 : decode (windowInvNtt 1231) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1231 : Nat) = 64 * 19 + 15 from rfl, windowInvNtt_pair 19 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_174 : decode (windowInvNtt 1237) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1237 : Nat) = 64 * 19 + 21 from rfl, windowInvNtt_pair 19 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_175 : decode (windowInvNtt 1244) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1244 : Nat) = 64 * 19 + 28 from rfl, windowInvNtt_pair 19 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_176 : decode (windowInvNtt 1250) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1250 : Nat) = 64 * 19 + 34 from rfl, windowInvNtt_pair 19 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_177 : decode (windowInvNtt 1257) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534645, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1257 : Nat) = 64 * 19 + 41 from rfl, windowInvNtt_pair 19 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_178 : decode (windowInvNtt 1267) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1267 : Nat) = 64 * 19 + 51 from rfl, windowInvNtt_pair 19 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_179 : decode (windowInvNtt 1274) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1274 : Nat) = 64 * 19 + 58 from rfl, windowInvNtt_pair 19 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_180 : decode (windowInvNtt 1280) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1280 : Nat) = 64 * 20 + 0 from rfl, windowInvNtt_pair 20 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_181 : decode (windowInvNtt 1286) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1286 : Nat) = 64 * 20 + 6 from rfl, windowInvNtt_pair 20 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_182 : decode (windowInvNtt 1294) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1294 : Nat) = 64 * 20 + 14 from rfl, windowInvNtt_pair 20 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_183 : decode (windowInvNtt 1302) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    0
    false), 8) := by rw [show (1302 : Nat) = 64 * 20 + 22 from rfl, windowInvNtt_pair 20 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_184 : decode (windowInvNtt 1310) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    0
    false), 8) := by rw [show (1310 : Nat) = 64 * 20 + 30 from rfl, windowInvNtt_pair 20 30 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_185 : decode (windowInvNtt 1318) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1318 : Nat) = 64 * 20 + 38 from rfl, windowInvNtt_pair 20 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_186 : decode (windowInvNtt 1324) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1324 : Nat) = 64 * 20 + 44 from rfl, windowInvNtt_pair 20 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_187 : decode (windowInvNtt 1330) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535172, rip := true, fs := false })
    0
    false), 10) := by rw [show (1330 : Nat) = 64 * 20 + 50 from rfl, windowInvNtt_pair 20 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_188 : decode (windowInvNtt 1340) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1340 : Nat) = 64 * 20 + 60 from rfl, windowInvNtt_pair 20 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_189 : decode (windowInvNtt 1346) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1346 : Nat) = 64 * 21 + 2 from rfl, windowInvNtt_pair 21 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_190 : decode (windowInvNtt 1353) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1353 : Nat) = 64 * 21 + 9 from rfl, windowInvNtt_pair 21 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_191 : decode (windowInvNtt 1359) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1359 : Nat) = 64 * 21 + 15 from rfl, windowInvNtt_pair 21 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_192 : decode (windowInvNtt 1366) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1366 : Nat) = 64 * 21 + 22 from rfl, windowInvNtt_pair 21 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_193 : decode (windowInvNtt 1373) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534505, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1373 : Nat) = 64 * 21 + 29 from rfl, windowInvNtt_pair 21 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_194 : decode (windowInvNtt 1383) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1383 : Nat) = 64 * 21 + 39 from rfl, windowInvNtt_pair 21 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_195 : decode (windowInvNtt 1389) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1389 : Nat) = 64 * 21 + 45 from rfl, windowInvNtt_pair 21 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_196 : decode (windowInvNtt 1395) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1395 : Nat) = 64 * 21 + 51 from rfl, windowInvNtt_pair 21 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_197 : decode (windowInvNtt 1403) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1403 : Nat) = 64 * 21 + 59 from rfl, windowInvNtt_pair 21 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_198 : decode (windowInvNtt 1411) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 8) := by rw [show (1411 : Nat) = 64 * 22 + 3 from rfl, windowInvNtt_pair 22 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_199 : decode (windowInvNtt 1419) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    0
    false), 8) := by rw [show (1419 : Nat) = 64 * 22 + 11 from rfl, windowInvNtt_pair 22 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_200 : decode (windowInvNtt 1427) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1427 : Nat) = 64 * 22 + 19 from rfl, windowInvNtt_pair 22 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_201 : decode (windowInvNtt 1433) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1433 : Nat) = 64 * 22 + 25 from rfl, windowInvNtt_pair 22 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_202 : decode (windowInvNtt 1439) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535095, rip := true, fs := false })
    0
    false), 10) := by rw [show (1439 : Nat) = 64 * 22 + 31 from rfl, windowInvNtt_pair 22 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_203 : decode (windowInvNtt 1449) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1449 : Nat) = 64 * 22 + 41 from rfl, windowInvNtt_pair 22 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_204 : decode (windowInvNtt 1455) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1455 : Nat) = 64 * 22 + 47 from rfl, windowInvNtt_pair 22 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_205 : decode (windowInvNtt 1462) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1462 : Nat) = 64 * 22 + 54 from rfl, windowInvNtt_pair 22 54 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_206 : decode (windowInvNtt 1468) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1468 : Nat) = 64 * 22 + 60 from rfl, windowInvNtt_pair 22 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_207 : decode (windowInvNtt 1475) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1475 : Nat) = 64 * 23 + 3 from rfl, windowInvNtt_pair 23 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_208 : decode (windowInvNtt 1482) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534432, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1482 : Nat) = 64 * 23 + 10 from rfl, windowInvNtt_pair 23 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_209 : decode (windowInvNtt 1492) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1492 : Nat) = 64 * 23 + 20 from rfl, windowInvNtt_pair 23 20 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_210 : decode (windowInvNtt 1498) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1498 : Nat) = 64 * 23 + 26 from rfl, windowInvNtt_pair 23 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_211 : decode (windowInvNtt 1504) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1504 : Nat) = 64 * 23 + 32 from rfl, windowInvNtt_pair 23 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_212 : decode (windowInvNtt 1512) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1512 : Nat) = 64 * 23 + 40 from rfl, windowInvNtt_pair 23 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_213 : decode (windowInvNtt 1520) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    0
    false), 8) := by rw [show (1520 : Nat) = 64 * 23 + 48 from rfl, windowInvNtt_pair 23 48 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_214 : decode (windowInvNtt 1528) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    0
    false), 8) := by rw [show (1528 : Nat) = 64 * 23 + 56 from rfl, windowInvNtt_pair 23 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_215 : decode (windowInvNtt 1536) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1536 : Nat) = 64 * 24 + 0 from rfl, windowInvNtt_pair 24 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_216 : decode (windowInvNtt 1542) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535040, rip := true, fs := false })
    0
    false), 10) := by rw [show (1542 : Nat) = 64 * 24 + 6 from rfl, windowInvNtt_pair 24 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_217 : decode (windowInvNtt 1552) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1552 : Nat) = 64 * 24 + 16 from rfl, windowInvNtt_pair 24 16 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_218 : decode (windowInvNtt 1558) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (1558 : Nat) = 64 * 24 + 22 from rfl, windowInvNtt_pair 24 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_219 : decode (windowInvNtt 1564) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1564 : Nat) = 64 * 24 + 28 from rfl, windowInvNtt_pair 24 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_220 : decode (windowInvNtt 1571) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    6
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (1571 : Nat) = 64 * 24 + 35 from rfl, windowInvNtt_pair 24 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_221 : decode (windowInvNtt 1577) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (1577 : Nat) = 64 * 24 + 41 from rfl, windowInvNtt_pair 24 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_222 : decode (windowInvNtt 1584) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 5 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1584 : Nat) = 64 * 24 + 48 from rfl, windowInvNtt_pair 24 48 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_223 : decode (windowInvNtt 1591) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534343, rip := true, fs := false })
    32
    0
    false), 10) := by rw [show (1591 : Nat) = 64 * 24 + 55 from rfl, windowInvNtt_pair 24 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_224 : decode (windowInvNtt 1601) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1601 : Nat) = 64 * 25 + 1 from rfl, windowInvNtt_pair 25 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_225 : decode (windowInvNtt 1607) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1607 : Nat) = 64 * 25 + 7 from rfl, windowInvNtt_pair 25 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_226 : decode (windowInvNtt 1613) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (1613 : Nat) = 64 * 25 + 13 from rfl, windowInvNtt_pair 25 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_227 : decode (windowInvNtt 1621) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1621 : Nat) = 64 * 25 + 21 from rfl, windowInvNtt_pair 25 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_228 : decode (windowInvNtt 1629) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (1629 : Nat) = 64 * 25 + 29 from rfl, windowInvNtt_pair 25 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_229 : decode (windowInvNtt 1636) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (1636 : Nat) = 64 * 25 + 36 from rfl, windowInvNtt_pair 25 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_230 : decode (windowInvNtt 1644) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1644 : Nat) = 64 * 25 + 44 from rfl, windowInvNtt_pair 25 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_231 : decode (windowInvNtt 1650) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1650 : Nat) = 64 * 25 + 50 from rfl, windowInvNtt_pair 25 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_232 : decode (windowInvNtt 1656) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534966, rip := true, fs := false })
    0
    false), 10) := by rw [show (1656 : Nat) = 64 * 25 + 56 from rfl, windowInvNtt_pair 25 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_233 : decode (windowInvNtt 1666) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1666 : Nat) = 64 * 26 + 2 from rfl, windowInvNtt_pair 26 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_234 : decode (windowInvNtt 1672) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1672 : Nat) = 64 * 26 + 8 from rfl, windowInvNtt_pair 26 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_235 : decode (windowInvNtt 1679) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1679 : Nat) = 64 * 26 + 15 from rfl, windowInvNtt_pair 26 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_236 : decode (windowInvNtt 1685) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1685 : Nat) = 64 * 26 + 21 from rfl, windowInvNtt_pair 26 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_237 : decode (windowInvNtt 1692) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534254, rip := true, fs := false })
    0
    false), 10) := by rw [show (1692 : Nat) = 64 * 26 + 28 from rfl, windowInvNtt_pair 26 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_238 : decode (windowInvNtt 1702) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1702 : Nat) = 64 * 26 + 38 from rfl, windowInvNtt_pair 26 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_239 : decode (windowInvNtt 1709) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1709 : Nat) = 64 * 26 + 45 from rfl, windowInvNtt_pair 26 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_240 : decode (windowInvNtt 1715) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1715 : Nat) = 64 * 26 + 51 from rfl, windowInvNtt_pair 26 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_241 : decode (windowInvNtt 1721) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    5
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1721 : Nat) = 64 * 26 + 57 from rfl, windowInvNtt_pair 26 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_242 : decode (windowInvNtt 1727) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 7) := by rw [show (1727 : Nat) = 64 * 26 + 63 from rfl, windowInvNtt_pair 26 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_243 : decode (windowInvNtt 1734) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1734 : Nat) = 64 * 27 + 6 from rfl, windowInvNtt_pair 27 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_244 : decode (windowInvNtt 1742) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (1742 : Nat) = 64 * 27 + 14 from rfl, windowInvNtt_pair 27 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_245 : decode (windowInvNtt 1750) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (1750 : Nat) = 64 * 27 + 22 from rfl, windowInvNtt_pair 27 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_246 : decode (windowInvNtt 1758) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    4
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1758 : Nat) = 64 * 27 + 30 from rfl, windowInvNtt_pair 27 30 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_247 : decode (windowInvNtt 1764) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1764 : Nat) = 64 * 27 + 36 from rfl, windowInvNtt_pair 27 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_248 : decode (windowInvNtt 1770) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1770 : Nat) = 64 * 27 + 42 from rfl, windowInvNtt_pair 27 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_249 : decode (windowInvNtt 1776) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (1776 : Nat) = 64 * 27 + 48 from rfl, windowInvNtt_pair 27 48 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_250 : decode (windowInvNtt 1783) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1783 : Nat) = 64 * 27 + 55 from rfl, windowInvNtt_pair 27 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_251 : decode (windowInvNtt 1789) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    4
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (1789 : Nat) = 64 * 27 + 61 from rfl, windowInvNtt_pair 27 61 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_252 : decode (windowInvNtt 1796) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 4 3 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1796 : Nat) = 64 * 28 + 4 from rfl, windowInvNtt_pair 28 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_253 : decode (windowInvNtt 1803) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1803 : Nat) = 64 * 28 + 11 from rfl, windowInvNtt_pair 28 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_254 : decode (windowInvNtt 1809) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    4
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1809 : Nat) = 64 * 28 + 17 from rfl, windowInvNtt_pair 28 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_255 : decode (windowInvNtt 1815) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (1815 : Nat) = 64 * 28 + 23 from rfl, windowInvNtt_pair 28 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_256 : decode (windowInvNtt 1821) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (1821 : Nat) = 64 * 28 + 29 from rfl, windowInvNtt_pair 28 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_257 : decode (windowInvNtt 1829) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (1829 : Nat) = 64 * 28 + 37 from rfl, windowInvNtt_pair 28 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_258 : decode (windowInvNtt 1837) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 8) := by rw [show (1837 : Nat) = 64 * 28 + 45 from rfl, windowInvNtt_pair 28 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_259 : decode (windowInvNtt 1845) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 8) := by rw [show (1845 : Nat) = 64 * 28 + 53 from rfl, windowInvNtt_pair 28 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_260 : decode (windowInvNtt 1853) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    4
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1853 : Nat) = 64 * 28 + 61 from rfl, windowInvNtt_pair 28 61 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_261 : decode (windowInvNtt 1859) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1859 : Nat) = 64 * 29 + 3 from rfl, windowInvNtt_pair 29 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_262 : decode (windowInvNtt 1865) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534725, rip := true, fs := false })
    0
    false), 10) := by rw [show (1865 : Nat) = 64 * 29 + 9 from rfl, windowInvNtt_pair 29 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_263 : decode (windowInvNtt 1875) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    3
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1875 : Nat) = 64 * 29 + 19 from rfl, windowInvNtt_pair 29 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_264 : decode (windowInvNtt 1881) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (1881 : Nat) = 64 * 29 + 25 from rfl, windowInvNtt_pair 29 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_265 : decode (windowInvNtt 1888) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1888 : Nat) = 64 * 29 + 32 from rfl, windowInvNtt_pair 29 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_266 : decode (windowInvNtt 1894) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1894 : Nat) = 64 * 29 + 38 from rfl, windowInvNtt_pair 29 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_267 : decode (windowInvNtt 1901) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533989, rip := true, fs := false })
    0
    false), 10) := by rw [show (1901 : Nat) = 64 * 29 + 45 from rfl, windowInvNtt_pair 29 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_268 : decode (windowInvNtt 1911) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1911 : Nat) = 64 * 29 + 55 from rfl, windowInvNtt_pair 29 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_269 : decode (windowInvNtt 1918) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (1918 : Nat) = 64 * 29 + 62 from rfl, windowInvNtt_pair 29 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_270 : decode (windowInvNtt 1924) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (1924 : Nat) = 64 * 30 + 4 from rfl, windowInvNtt_pair 30 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_271 : decode (windowInvNtt 1930) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (1930 : Nat) = 64 * 30 + 10 from rfl, windowInvNtt_pair 30 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_272 : decode (windowInvNtt 1936) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 8) := by rw [show (1936 : Nat) = 64 * 30 + 16 from rfl, windowInvNtt_pair 30 16 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_273 : decode (windowInvNtt 1944) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    0
    false), 8) := by rw [show (1944 : Nat) = 64 * 30 + 24 from rfl, windowInvNtt_pair 30 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_274 : decode (windowInvNtt 1952) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 8) := by rw [show (1952 : Nat) = 64 * 30 + 32 from rfl, windowInvNtt_pair 30 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_275 : decode (windowInvNtt 1960) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    3
    6
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (1960 : Nat) = 64 * 30 + 40 from rfl, windowInvNtt_pair 30 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_276 : decode (windowInvNtt 1966) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (1966 : Nat) = 64 * 30 + 46 from rfl, windowInvNtt_pair 30 46 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_277 : decode (windowInvNtt 1972) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    5
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1972 : Nat) = 64 * 30 + 52 from rfl, windowInvNtt_pair 30 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_278 : decode (windowInvNtt 1978) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (1978 : Nat) = 64 * 30 + 58 from rfl, windowInvNtt_pair 30 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_279 : decode (windowInvNtt 1985) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    8
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (1985 : Nat) = 64 * 31 + 1 from rfl, windowInvNtt_pair 31 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_280 : decode (windowInvNtt 1991) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (1991 : Nat) = 64 * 31 + 7 from rfl, windowInvNtt_pair 31 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_281 : decode (windowInvNtt 1998) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 4 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (1998 : Nat) = 64 * 31 + 14 from rfl, windowInvNtt_pair 31 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_282 : decode (windowInvNtt 2005) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    5
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (2005 : Nat) = 64 * 31 + 21 from rfl, windowInvNtt_pair 31 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_283 : decode (windowInvNtt 2011) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2011 : Nat) = 64 * 31 + 27 from rfl, windowInvNtt_pair 31 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_284 : decode (windowInvNtt 2017) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    5
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2017 : Nat) = 64 * 31 + 33 from rfl, windowInvNtt_pair 31 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_285 : decode (windowInvNtt 2023) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (2023 : Nat) = 64 * 31 + 39 from rfl, windowInvNtt_pair 31 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_286 : decode (windowInvNtt 2031) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (2031 : Nat) = 64 * 31 + 47 from rfl, windowInvNtt_pair 31 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_287 : decode (windowInvNtt 2039) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    0
    false), 8) := by rw [show (2039 : Nat) = 64 * 31 + 55 from rfl, windowInvNtt_pair 31 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_288 : decode (windowInvNtt 2047) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    5
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2047 : Nat) = 64 * 31 + 63 from rfl, windowInvNtt_pair 31 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_289 : decode (windowInvNtt 2053) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2053 : Nat) = 64 * 32 + 5 from rfl, windowInvNtt_pair 32 5 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_290 : decode (windowInvNtt 2059) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534483, rip := true, fs := false })
    0
    false), 10) := by rw [show (2059 : Nat) = 64 * 32 + 11 from rfl, windowInvNtt_pair 32 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_291 : decode (windowInvNtt 2069) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2069 : Nat) = 64 * 32 + 21 from rfl, windowInvNtt_pair 32 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_292 : decode (windowInvNtt 2075) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (2075 : Nat) = 64 * 32 + 27 from rfl, windowInvNtt_pair 32 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_293 : decode (windowInvNtt 2082) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2082 : Nat) = 64 * 32 + 34 from rfl, windowInvNtt_pair 32 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_294 : decode (windowInvNtt 2088) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (2088 : Nat) = 64 * 32 + 40 from rfl, windowInvNtt_pair 32 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_295 : decode (windowInvNtt 2095) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2095 : Nat) = 64 * 32 + 47 from rfl, windowInvNtt_pair 32 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_296 : decode (windowInvNtt 2102) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    8
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533836, rip := true, fs := false })
    0
    false), 10) := by rw [show (2102 : Nat) = 64 * 32 + 54 from rfl, windowInvNtt_pair 32 54 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_297 : decode (windowInvNtt 2112) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2112 : Nat) = 64 * 33 + 0 from rfl, windowInvNtt_pair 33 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_298 : decode (windowInvNtt 2118) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2118 : Nat) = 64 * 33 + 6 from rfl, windowInvNtt_pair 33 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_299 : decode (windowInvNtt 2124) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    7
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2124 : Nat) = 64 * 33 + 12 from rfl, windowInvNtt_pair 33 12 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_300 : decode (windowInvNtt 2130) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (2130 : Nat) = 64 * 33 + 18 from rfl, windowInvNtt_pair 33 18 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_301 : decode (windowInvNtt 2138) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (2138 : Nat) = 64 * 33 + 26 from rfl, windowInvNtt_pair 33 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_302 : decode (windowInvNtt 2146) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    0
    false), 8) := by rw [show (2146 : Nat) = 64 * 33 + 34 from rfl, windowInvNtt_pair 33 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_303 : decode (windowInvNtt 2154) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    0
    false), 8) := by rw [show (2154 : Nat) = 64 * 33 + 42 from rfl, windowInvNtt_pair 33 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_304 : decode (windowInvNtt 2162) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2162 : Nat) = 64 * 33 + 50 from rfl, windowInvNtt_pair 33 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_305 : decode (windowInvNtt 2168) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2168 : Nat) = 64 * 33 + 56 from rfl, windowInvNtt_pair 33 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_306 : decode (windowInvNtt 2174) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2174 : Nat) = 64 * 33 + 62 from rfl, windowInvNtt_pair 33 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_307 : decode (windowInvNtt 2180) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by rw [show (2180 : Nat) = 64 * 34 + 4 from rfl, windowInvNtt_pair 34 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_308 : decode (windowInvNtt 2187) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    9
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2187 : Nat) = 64 * 34 + 11 from rfl, windowInvNtt_pair 34 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_309 : decode (windowInvNtt 2193) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (2193 : Nat) = 64 * 34 + 17 from rfl, windowInvNtt_pair 34 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_310 : decode (windowInvNtt 2200) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 5 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2200 : Nat) = 64 * 34 + 24 from rfl, windowInvNtt_pair 34 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_311 : decode (windowInvNtt 2207) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2207 : Nat) = 64 * 34 + 31 from rfl, windowInvNtt_pair 34 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_312 : decode (windowInvNtt 2213) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2213 : Nat) = 64 * 34 + 37 from rfl, windowInvNtt_pair 34 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_313 : decode (windowInvNtt 2219) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    5
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2219 : Nat) = 64 * 34 + 43 from rfl, windowInvNtt_pair 34 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_314 : decode (windowInvNtt 2225) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 8) := by rw [show (2225 : Nat) = 64 * 34 + 49 from rfl, windowInvNtt_pair 34 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_315 : decode (windowInvNtt 2233) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 8) := by rw [show (2233 : Nat) = 64 * 34 + 57 from rfl, windowInvNtt_pair 34 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_316 : decode (windowInvNtt 2241) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 8) := by rw [show (2241 : Nat) = 64 * 35 + 1 from rfl, windowInvNtt_pair 35 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_317 : decode (windowInvNtt 2249) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    0
    false), 8) := by rw [show (2249 : Nat) = 64 * 35 + 9 from rfl, windowInvNtt_pair 35 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_318 : decode (windowInvNtt 2257) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    4
    6
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2257 : Nat) = 64 * 35 + 17 from rfl, windowInvNtt_pair 35 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_319 : decode (windowInvNtt 2263) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2263 : Nat) = 64 * 35 + 23 from rfl, windowInvNtt_pair 35 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_320 : decode (windowInvNtt 2269) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    6
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534361, rip := true, fs := false })
    0
    false), 10) := by rw [show (2269 : Nat) = 64 * 35 + 29 from rfl, windowInvNtt_pair 35 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_321 : decode (windowInvNtt 2279) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    5
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2279 : Nat) = 64 * 35 + 39 from rfl, windowInvNtt_pair 35 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_322 : decode (windowInvNtt 2285) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    8
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (2285 : Nat) = 64 * 35 + 45 from rfl, windowInvNtt_pair 35 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_323 : decode (windowInvNtt 2292) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2292 : Nat) = 64 * 35 + 52 from rfl, windowInvNtt_pair 35 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_324 : decode (windowInvNtt 2298) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (2298 : Nat) = 64 * 35 + 58 from rfl, windowInvNtt_pair 35 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_325 : decode (windowInvNtt 2305) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 7 8 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2305 : Nat) = 64 * 36 + 1 from rfl, windowInvNtt_pair 36 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_326 : decode (windowInvNtt 2312) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    8
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533594, rip := true, fs := false })
    0
    false), 10) := by rw [show (2312 : Nat) = 64 * 36 + 8 from rfl, windowInvNtt_pair 36 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_327 : decode (windowInvNtt 2322) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2322 : Nat) = 64 * 36 + 18 from rfl, windowInvNtt_pair 36 18 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_328 : decode (windowInvNtt 2328) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2328 : Nat) = 64 * 36 + 24 from rfl, windowInvNtt_pair 36 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_329 : decode (windowInvNtt 2334) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    7
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2334 : Nat) = 64 * 36 + 30 from rfl, windowInvNtt_pair 36 30 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_330 : decode (windowInvNtt 2340) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (2340 : Nat) = 64 * 36 + 36 from rfl, windowInvNtt_pair 36 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_331 : decode (windowInvNtt 2348) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    0
    false), 8) := by rw [show (2348 : Nat) = 64 * 36 + 44 from rfl, windowInvNtt_pair 36 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_332 : decode (windowInvNtt 2356) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    0
    false), 8) := by rw [show (2356 : Nat) = 64 * 36 + 52 from rfl, windowInvNtt_pair 36 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_333 : decode (windowInvNtt 2364) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (2364 : Nat) = 64 * 36 + 60 from rfl, windowInvNtt_pair 36 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_334 : decode (windowInvNtt 2370) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (2370 : Nat) = 64 * 37 + 2 from rfl, windowInvNtt_pair 37 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_335 : decode (windowInvNtt 2376) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    7
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2376 : Nat) = 64 * 37 + 8 from rfl, windowInvNtt_pair 37 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_336 : decode (windowInvNtt 2382) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    10
    (Janus.Amd64.XLoc.xmm 7)
    0
    32
    0
    false), 7) := by rw [show (2382 : Nat) = 64 * 37 + 14 from rfl, windowInvNtt_pair 37 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_337 : decode (windowInvNtt 2389) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    10
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2389 : Nat) = 64 * 37 + 21 from rfl, windowInvNtt_pair 37 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_338 : decode (windowInvNtt 2395) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (2395 : Nat) = 64 * 37 + 27 from rfl, windowInvNtt_pair 37 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_339 : decode (windowInvNtt 2402) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2402 : Nat) = 64 * 37 + 34 from rfl, windowInvNtt_pair 37 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_340 : decode (windowInvNtt 2409) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2409 : Nat) = 64 * 37 + 41 from rfl, windowInvNtt_pair 37 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_341 : decode (windowInvNtt 2415) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    7
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2415 : Nat) = 64 * 37 + 47 from rfl, windowInvNtt_pair 37 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_342 : decode (windowInvNtt 2421) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    7
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2421 : Nat) = 64 * 37 + 53 from rfl, windowInvNtt_pair 37 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_343 : decode (windowInvNtt 2427) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (2427 : Nat) = 64 * 37 + 59 from rfl, windowInvNtt_pair 37 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_344 : decode (windowInvNtt 2435) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (2435 : Nat) = 64 * 38 + 3 from rfl, windowInvNtt_pair 38 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_345 : decode (windowInvNtt 2442) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    7
    2
    (Janus.Amd64.XLoc.xmm 6)
    0
    0
    false), 6) := by rw [show (2442 : Nat) = 64 * 38 + 10 from rfl, windowInvNtt_pair 38 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_346 : decode (windowInvNtt 2448) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    8
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709534126, rip := true, fs := false })
    0
    false), 10) := by rw [show (2448 : Nat) = 64 * 38 + 16 from rfl, windowInvNtt_pair 38 16 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_347 : decode (windowInvNtt 2458) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2458 : Nat) = 64 * 38 + 26 from rfl, windowInvNtt_pair 38 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_348 : decode (windowInvNtt 2464) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    2
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2464 : Nat) = 64 * 38 + 32 from rfl, windowInvNtt_pair 38 32 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_349 : decode (windowInvNtt 2470) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2470 : Nat) = 64 * 38 + 38 from rfl, windowInvNtt_pair 38 38 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_350 : decode (windowInvNtt 2477) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2477 : Nat) = 64 * 38 + 45 from rfl, windowInvNtt_pair 38 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_351 : decode (windowInvNtt 2483) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (2483 : Nat) = 64 * 38 + 51 from rfl, windowInvNtt_pair 38 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_352 : decode (windowInvNtt 2490) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 9 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2490 : Nat) = 64 * 38 + 58 from rfl, windowInvNtt_pair 38 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_353 : decode (windowInvNtt 2497) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    9
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533385, rip := true, fs := false })
    0
    false), 10) := by rw [show (2497 : Nat) = 64 * 39 + 1 from rfl, windowInvNtt_pair 39 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_354 : decode (windowInvNtt 2507) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (2507 : Nat) = 64 * 39 + 11 from rfl, windowInvNtt_pair 39 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_355 : decode (windowInvNtt 2513) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2513 : Nat) = 64 * 39 + 17 from rfl, windowInvNtt_pair 39 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_356 : decode (windowInvNtt 2519) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2519 : Nat) = 64 * 39 + 23 from rfl, windowInvNtt_pair 39 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_357 : decode (windowInvNtt 2525) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 7) := by rw [show (2525 : Nat) = 64 * 39 + 29 from rfl, windowInvNtt_pair 39 29 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_358 : decode (windowInvNtt 2532) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (2532 : Nat) = 64 * 39 + 36 from rfl, windowInvNtt_pair 39 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_359 : decode (windowInvNtt 2540) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (2540 : Nat) = 64 * 39 + 44 from rfl, windowInvNtt_pair 39 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_360 : decode (windowInvNtt 2548) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2548 : Nat) = 64 * 39 + 52 from rfl, windowInvNtt_pair 39 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_361 : decode (windowInvNtt 2554) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (2554 : Nat) = 64 * 39 + 58 from rfl, windowInvNtt_pair 39 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_362 : decode (windowInvNtt 2560) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2560 : Nat) = 64 * 40 + 0 from rfl, windowInvNtt_pair 40 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_363 : decode (windowInvNtt 2566) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2566 : Nat) = 64 * 40 + 6 from rfl, windowInvNtt_pair 40 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_364 : decode (windowInvNtt 2573) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2573 : Nat) = 64 * 40 + 13 from rfl, windowInvNtt_pair 40 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_365 : decode (windowInvNtt 2579) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (2579 : Nat) = 64 * 40 + 19 from rfl, windowInvNtt_pair 40 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_366 : decode (windowInvNtt 2586) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 7 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2586 : Nat) = 64 * 40 + 26 from rfl, windowInvNtt_pair 40 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_367 : decode (windowInvNtt 2593) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (2593 : Nat) = 64 * 40 + 33 from rfl, windowInvNtt_pair 40 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_368 : decode (windowInvNtt 2599) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2599 : Nat) = 64 * 40 + 39 from rfl, windowInvNtt_pair 40 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_369 : decode (windowInvNtt 2605) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2605 : Nat) = 64 * 40 + 45 from rfl, windowInvNtt_pair 40 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_370 : decode (windowInvNtt 2611) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (2611 : Nat) = 64 * 40 + 51 from rfl, windowInvNtt_pair 40 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_371 : decode (windowInvNtt 2619) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (2619 : Nat) = 64 * 40 + 59 from rfl, windowInvNtt_pair 40 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_372 : decode (windowInvNtt 2627) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (2627 : Nat) = 64 * 41 + 3 from rfl, windowInvNtt_pair 41 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_373 : decode (windowInvNtt 2635) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 8) := by rw [show (2635 : Nat) = 64 * 41 + 11 from rfl, windowInvNtt_pair 41 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_374 : decode (windowInvNtt 2643) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2643 : Nat) = 64 * 41 + 19 from rfl, windowInvNtt_pair 41 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_375 : decode (windowInvNtt 2649) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (2649 : Nat) = 64 * 41 + 25 from rfl, windowInvNtt_pair 41 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_376 : decode (windowInvNtt 2655) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2655 : Nat) = 64 * 41 + 31 from rfl, windowInvNtt_pair 41 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_377 : decode (windowInvNtt 2661) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2661 : Nat) = 64 * 41 + 37 from rfl, windowInvNtt_pair 41 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_378 : decode (windowInvNtt 2668) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2668 : Nat) = 64 * 41 + 44 from rfl, windowInvNtt_pair 41 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_379 : decode (windowInvNtt 2674) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (2674 : Nat) = 64 * 41 + 50 from rfl, windowInvNtt_pair 41 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_380 : decode (windowInvNtt 2681) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 7 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2681 : Nat) = 64 * 41 + 57 from rfl, windowInvNtt_pair 41 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_381 : decode (windowInvNtt 2688) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (2688 : Nat) = 64 * 42 + 0 from rfl, windowInvNtt_pair 42 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_382 : decode (windowInvNtt 2694) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2694 : Nat) = 64 * 42 + 6 from rfl, windowInvNtt_pair 42 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_383 : decode (windowInvNtt 2700) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2700 : Nat) = 64 * 42 + 12 from rfl, windowInvNtt_pair 42 12 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_384 : decode (windowInvNtt 2706) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (2706 : Nat) = 64 * 42 + 18 from rfl, windowInvNtt_pair 42 18 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_385 : decode (windowInvNtt 2714) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (2714 : Nat) = 64 * 42 + 26 from rfl, windowInvNtt_pair 42 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_386 : decode (windowInvNtt 2722) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (2722 : Nat) = 64 * 42 + 34 from rfl, windowInvNtt_pair 42 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_387 : decode (windowInvNtt 2730) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 8) := by rw [show (2730 : Nat) = 64 * 42 + 42 from rfl, windowInvNtt_pair 42 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_388 : decode (windowInvNtt 2738) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    6
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2738 : Nat) = 64 * 42 + 50 from rfl, windowInvNtt_pair 42 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_389 : decode (windowInvNtt 2744) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (2744 : Nat) = 64 * 42 + 56 from rfl, windowInvNtt_pair 42 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_390 : decode (windowInvNtt 2750) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2750 : Nat) = 64 * 42 + 62 from rfl, windowInvNtt_pair 42 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_391 : decode (windowInvNtt 2756) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2756 : Nat) = 64 * 43 + 4 from rfl, windowInvNtt_pair 43 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_392 : decode (windowInvNtt 2763) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (2763 : Nat) = 64 * 43 + 11 from rfl, windowInvNtt_pair 43 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_393 : decode (windowInvNtt 2769) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (2769 : Nat) = 64 * 43 + 17 from rfl, windowInvNtt_pair 43 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_394 : decode (windowInvNtt 2776) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 7 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2776 : Nat) = 64 * 43 + 24 from rfl, windowInvNtt_pair 43 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_395 : decode (windowInvNtt 2783) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (2783 : Nat) = 64 * 43 + 31 from rfl, windowInvNtt_pair 43 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_396 : decode (windowInvNtt 2789) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2789 : Nat) = 64 * 43 + 37 from rfl, windowInvNtt_pair 43 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_397 : decode (windowInvNtt 2795) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2795 : Nat) = 64 * 43 + 43 from rfl, windowInvNtt_pair 43 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_398 : decode (windowInvNtt 2801) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 8) := by rw [show (2801 : Nat) = 64 * 43 + 49 from rfl, windowInvNtt_pair 43 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_399 : decode (windowInvNtt 2809) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (2809 : Nat) = 64 * 43 + 57 from rfl, windowInvNtt_pair 43 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_400 : decode (windowInvNtt 2817) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (2817 : Nat) = 64 * 44 + 1 from rfl, windowInvNtt_pair 44 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_401 : decode (windowInvNtt 2825) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    3
    4
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2825 : Nat) = 64 * 44 + 9 from rfl, windowInvNtt_pair 44 9 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_402 : decode (windowInvNtt 2831) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2831 : Nat) = 64 * 44 + 15 from rfl, windowInvNtt_pair 44 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_403 : decode (windowInvNtt 2837) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533809, rip := true, fs := false })
    0
    false), 10) := by rw [show (2837 : Nat) = 64 * 44 + 21 from rfl, windowInvNtt_pair 44 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_404 : decode (windowInvNtt 2847) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2847 : Nat) = 64 * 44 + 31 from rfl, windowInvNtt_pair 44 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_405 : decode (windowInvNtt 2853) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    7
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2853 : Nat) = 64 * 44 + 37 from rfl, windowInvNtt_pair 44 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_406 : decode (windowInvNtt 2860) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    7
    7
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2860 : Nat) = 64 * 44 + 44 from rfl, windowInvNtt_pair 44 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_407 : decode (windowInvNtt 2866) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 6)
    0
    32
    0
    false), 7) := by rw [show (2866 : Nat) = 64 * 44 + 50 from rfl, windowInvNtt_pair 44 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_408 : decode (windowInvNtt 2873) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 6 7 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2873 : Nat) = 64 * 44 + 57 from rfl, windowInvNtt_pair 44 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_409 : decode (windowInvNtt 2880) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533046, rip := true, fs := false })
    0
    false), 10) := by rw [show (2880 : Nat) = 64 * 45 + 0 from rfl, windowInvNtt_pair 45 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_410 : decode (windowInvNtt 2890) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (2890 : Nat) = 64 * 45 + 10 from rfl, windowInvNtt_pair 45 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_411 : decode (windowInvNtt 2896) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2896 : Nat) = 64 * 45 + 16 from rfl, windowInvNtt_pair 45 16 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_412 : decode (windowInvNtt 2902) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2902 : Nat) = 64 * 45 + 22 from rfl, windowInvNtt_pair 45 22 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_413 : decode (windowInvNtt 2908) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 8) := by rw [show (2908 : Nat) = 64 * 45 + 28 from rfl, windowInvNtt_pair 45 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_414 : decode (windowInvNtt 2916) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (2916 : Nat) = 64 * 45 + 36 from rfl, windowInvNtt_pair 45 36 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_415 : decode (windowInvNtt 2924) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    0
    false), 8) := by rw [show (2924 : Nat) = 64 * 45 + 44 from rfl, windowInvNtt_pair 45 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_416 : decode (windowInvNtt 2932) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2932 : Nat) = 64 * 45 + 52 from rfl, windowInvNtt_pair 45 52 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_417 : decode (windowInvNtt 2938) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (2938 : Nat) = 64 * 45 + 58 from rfl, windowInvNtt_pair 45 58 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_418 : decode (windowInvNtt 2944) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    5
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2944 : Nat) = 64 * 46 + 0 from rfl, windowInvNtt_pair 46 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_419 : decode (windowInvNtt 2950) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (2950 : Nat) = 64 * 46 + 6 from rfl, windowInvNtt_pair 46 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_420 : decode (windowInvNtt 2957) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (2957 : Nat) = 64 * 46 + 13 from rfl, windowInvNtt_pair 46 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_421 : decode (windowInvNtt 2963) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 5)
    0
    32
    0
    false), 7) := by rw [show (2963 : Nat) = 64 * 46 + 19 from rfl, windowInvNtt_pair 46 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_422 : decode (windowInvNtt 2970) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 5 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (2970 : Nat) = 64 * 46 + 26 from rfl, windowInvNtt_pair 46 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_423 : decode (windowInvNtt 2977) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (2977 : Nat) = 64 * 46 + 33 from rfl, windowInvNtt_pair 46 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_424 : decode (windowInvNtt 2983) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    5
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (2983 : Nat) = 64 * 46 + 39 from rfl, windowInvNtt_pair 46 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_425 : decode (windowInvNtt 2989) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    5
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (2989 : Nat) = 64 * 46 + 45 from rfl, windowInvNtt_pair 46 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_426 : decode (windowInvNtt 2995) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 8) := by rw [show (2995 : Nat) = 64 * 46 + 51 from rfl, windowInvNtt_pair 46 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_427 : decode (windowInvNtt 3003) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (3003 : Nat) = 64 * 46 + 59 from rfl, windowInvNtt_pair 46 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_428 : decode (windowInvNtt 3011) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    0
    false), 8) := by rw [show (3011 : Nat) = 64 * 47 + 3 from rfl, windowInvNtt_pair 47 3 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_429 : decode (windowInvNtt 3019) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    0
    false), 8) := by rw [show (3019 : Nat) = 64 * 47 + 11 from rfl, windowInvNtt_pair 47 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_430 : decode (windowInvNtt 3027) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3027 : Nat) = 64 * 47 + 19 from rfl, windowInvNtt_pair 47 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_431 : decode (windowInvNtt 3033) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (3033 : Nat) = 64 * 47 + 25 from rfl, windowInvNtt_pair 47 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_432 : decode (windowInvNtt 3039) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3039 : Nat) = 64 * 47 + 31 from rfl, windowInvNtt_pair 47 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_433 : decode (windowInvNtt 3045) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (3045 : Nat) = 64 * 47 + 37 from rfl, windowInvNtt_pair 47 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_434 : decode (windowInvNtt 3052) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3052 : Nat) = 64 * 47 + 44 from rfl, windowInvNtt_pair 47 44 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_435 : decode (windowInvNtt 3058) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (3058 : Nat) = 64 * 47 + 50 from rfl, windowInvNtt_pair 47 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_436 : decode (windowInvNtt 3065) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 6 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (3065 : Nat) = 64 * 47 + 57 from rfl, windowInvNtt_pair 47 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_437 : decode (windowInvNtt 3072) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (3072 : Nat) = 64 * 48 + 0 from rfl, windowInvNtt_pair 48 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_438 : decode (windowInvNtt 3078) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3078 : Nat) = 64 * 48 + 6 from rfl, windowInvNtt_pair 48 6 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_439 : decode (windowInvNtt 3084) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3084 : Nat) = 64 * 48 + 12 from rfl, windowInvNtt_pair 48 12 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_440 : decode (windowInvNtt 3090) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (3090 : Nat) = 64 * 48 + 18 from rfl, windowInvNtt_pair 48 18 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_441 : decode (windowInvNtt 3098) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (3098 : Nat) = 64 * 48 + 26 from rfl, windowInvNtt_pair 48 26 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_442 : decode (windowInvNtt 3106) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    0
    false), 8) := by rw [show (3106 : Nat) = 64 * 48 + 34 from rfl, windowInvNtt_pair 48 34 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_443 : decode (windowInvNtt 3114) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    0
    false), 8) := by rw [show (3114 : Nat) = 64 * 48 + 42 from rfl, windowInvNtt_pair 48 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_444 : decode (windowInvNtt 3122) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    5
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3122 : Nat) = 64 * 48 + 50 from rfl, windowInvNtt_pair 48 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_445 : decode (windowInvNtt 3128) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (3128 : Nat) = 64 * 48 + 56 from rfl, windowInvNtt_pair 48 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_446 : decode (windowInvNtt 3134) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    2
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3134 : Nat) = 64 * 48 + 62 from rfl, windowInvNtt_pair 48 62 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_447 : decode (windowInvNtt 3140) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    6
    (Janus.Amd64.XLoc.xmm 2)
    0
    32
    0
    false), 7) := by rw [show (3140 : Nat) = 64 * 49 + 4 from rfl, windowInvNtt_pair 49 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_448 : decode (windowInvNtt 3147) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    6
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3147 : Nat) = 64 * 49 + 11 from rfl, windowInvNtt_pair 49 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_449 : decode (windowInvNtt 3153) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    3
    (Janus.Amd64.XLoc.xmm 3)
    0
    32
    0
    false), 7) := by rw [show (3153 : Nat) = 64 * 49 + 17 from rfl, windowInvNtt_pair 49 17 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_450 : decode (windowInvNtt 3160) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 3 4 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (3160 : Nat) = 64 * 49 + 24 from rfl, windowInvNtt_pair 49 24 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_451 : decode (windowInvNtt 3167) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (3167 : Nat) = 64 * 49 + 31 from rfl, windowInvNtt_pair 49 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_452 : decode (windowInvNtt 3173) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    3
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3173 : Nat) = 64 * 49 + 37 from rfl, windowInvNtt_pair 49 37 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_453 : decode (windowInvNtt 3179) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    3
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3179 : Nat) = 64 * 49 + 43 from rfl, windowInvNtt_pair 49 43 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_454 : decode (windowInvNtt 3185) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 8) := by rw [show (3185 : Nat) = 64 * 49 + 49 from rfl, windowInvNtt_pair 49 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_455 : decode (windowInvNtt 3193) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 8) := by rw [show (3193 : Nat) = 64 * 49 + 57 from rfl, windowInvNtt_pair 49 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_456 : decode (windowInvNtt 3201) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    2
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533357, rip := true, fs := false })
    0
    false), 10) := by rw [show (3201 : Nat) = 64 * 50 + 1 from rfl, windowInvNtt_pair 50 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_457 : decode (windowInvNtt 3211) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532683, rip := true, fs := false })
    0
    false), 10) := by rw [show (3211 : Nat) = 64 * 50 + 11 from rfl, windowInvNtt_pair 50 11 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_458 : decode (windowInvNtt 3221) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    64
    64
    512
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709533345, rip := true, fs := false })
    0
    false), 10) := by rw [show (3221 : Nat) = 64 * 50 + 21 from rfl, windowInvNtt_pair 50 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_459 : decode (windowInvNtt 3231) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    5
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532699, rip := true, fs := false })
    0
    false), 10) := by rw [show (3231 : Nat) = 64 * 50 + 31 from rfl, windowInvNtt_pair 50 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_460 : decode (windowInvNtt 3241) = some (Janus.Amd64.Instr.mov 32 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 512), 5) := by rw [show (3241 : Nat) = 64 * 50 + 41 from rfl, windowInvNtt_pair 50 41 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_461 : decode (windowInvNtt 3246) = some (Janus.Amd64.Instr.vop (Janus.Amd64.SseOp.xor) 128 6 6 (Janus.Amd64.XLoc.xmm 6), 4) := by rw [show (3246 : Nat) = 64 * 50 + 46 from rfl, windowInvNtt_pair 50 46 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_462 : decode (windowInvNtt 3250) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.bcast
    32
    32
    512
    7
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532692, rip := true, fs := false })
    0
    false), 10) := by rw [show (3250 : Nat) = 64 * 50 + 50 from rfl, windowInvNtt_pair 50 50 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_463 : decode (windowInvNtt 3260) = some (Janus.Amd64.Instr.nop, 4) := by rw [show (3260 : Nat) = 64 * 50 + 60 from rfl, windowInvNtt_pair 50 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_464 : decode (windowInvNtt 3264) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem
      { base := some 4, index := some 0, scale := 0, disp := 18446744073709551104, rip := false, fs := false })
    0
    false), 8) := by rw [show (3264 : Nat) = 64 * 51 + 0 from rfl, windowInvNtt_pair 51 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_465 : decode (windowInvNtt 3272) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (3272 : Nat) = 64 * 51 + 8 from rfl, windowInvNtt_pair 51 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_466 : decode (windowInvNtt 3279) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (3279 : Nat) = 64 * 51 + 15 from rfl, windowInvNtt_pair 51 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_467 : decode (windowInvNtt 3285) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (3285 : Nat) = 64 * 51 + 21 from rfl, windowInvNtt_pair 51 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_468 : decode (windowInvNtt 3291) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3291 : Nat) = 64 * 51 + 27 from rfl, windowInvNtt_pair 51 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_469 : decode (windowInvNtt 3297) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 8)
    0
    32
    0
    false), 7) := by rw [show (3297 : Nat) = 64 * 51 + 33 from rfl, windowInvNtt_pair 51 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_470 : decode (windowInvNtt 3304) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 2)
    0
    0
    false), 6) := by rw [show (3304 : Nat) = 64 * 51 + 40 from rfl, windowInvNtt_pair 51 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_471 : decode (windowInvNtt 3310) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (3310 : Nat) = 64 * 51 + 46 from rfl, windowInvNtt_pair 51 46 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_472 : decode (windowInvNtt 3317) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (3317 : Nat) = 64 * 51 + 53 from rfl, windowInvNtt_pair 51 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_473 : decode (windowInvNtt 3324) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (3324 : Nat) = 64 * 51 + 60 from rfl, windowInvNtt_pair 51 60 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_474 : decode (windowInvNtt 3330) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3330 : Nat) = 64 * 52 + 2 from rfl, windowInvNtt_pair 52 2 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_475 : decode (windowInvNtt 3336) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (3336 : Nat) = 64 * 52 + 8 from rfl, windowInvNtt_pair 52 8 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_476 : decode (windowInvNtt 3342) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3342 : Nat) = 64 * 52 + 14 from rfl, windowInvNtt_pair 52 14 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_477 : decode (windowInvNtt 3348) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    11
    (Janus.Amd64.XLoc.xmm 10)
    0
    32
    0
    false), 7) := by rw [show (3348 : Nat) = 64 * 52 + 20 from rfl, windowInvNtt_pair 52 20 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_478 : decode (windowInvNtt 3355) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    11
    11
    (Janus.Amd64.XLoc.xmm 4)
    0
    0
    false), 6) := by rw [show (3355 : Nat) = 64 * 52 + 27 from rfl, windowInvNtt_pair 52 27 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_479 : decode (windowInvNtt 3361) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    9
    (Janus.Amd64.XLoc.xmm 9)
    0
    32
    0
    false), 7) := by rw [show (3361 : Nat) = 64 * 52 + 33 from rfl, windowInvNtt_pair 52 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_480 : decode (windowInvNtt 3368) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.ternlog 248) 32 512 9 11 (Janus.Amd64.XLoc.xmm 0) 0 0 false), 7) := by rw [show (3368 : Nat) = 64 * 52 + 40 from rfl, windowInvNtt_pair 52 40 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_481 : decode (windowInvNtt 3375) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    10
    10
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (3375 : Nat) = 64 * 52 + 47 from rfl, windowInvNtt_pair 52 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_482 : decode (windowInvNtt 3381) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3381 : Nat) = 64 * 52 + 53 from rfl, windowInvNtt_pair 52 53 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_483 : decode (windowInvNtt 3387) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 10)
    0
    0
    false), 6) := by rw [show (3387 : Nat) = 64 * 52 + 59 from rfl, windowInvNtt_pair 52 59 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_484 : decode (windowInvNtt 3393) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 6 (Janus.Amd64.XLoc.xmm 9) 0 0), 6) := by rw [show (3393 : Nat) = 64 * 53 + 1 from rfl, windowInvNtt_pair 53 1 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_485 : decode (windowInvNtt 3399) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    9
    (Janus.Amd64.XLoc.xmm 7)
    0
    1
    false), 6) := by rw [show (3399 : Nat) = 64 * 53 + 7 from rfl, windowInvNtt_pair 53 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_486 : decode (windowInvNtt 3405) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    10
    9
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3405 : Nat) = 64 * 53 + 13 from rfl, windowInvNtt_pair 53 13 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_487 : decode (windowInvNtt 3411) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    9
    10
    (Janus.Amd64.XLoc.xmm 9)
    0
    0
    false), 6) := by rw [show (3411 : Nat) = 64 * 53 + 19 from rfl, windowInvNtt_pair 53 19 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_488 : decode (windowInvNtt 3417) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem
      { base := some 4, index := some 0, scale := 0, disp := 18446744073709551104, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 8) := by rw [show (3417 : Nat) = 64 * 53 + 25 from rfl, windowInvNtt_pair 53 25 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_489 : decode (windowInvNtt 3425) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 6 (Janus.Amd64.XLoc.xmm 8) 0 0), 6) := by rw [show (3425 : Nat) = 64 * 53 + 33 from rfl, windowInvNtt_pair 53 33 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_490 : decode (windowInvNtt 3431) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    8
    8
    (Janus.Amd64.XLoc.xmm 7)
    0
    1
    false), 6) := by rw [show (3431 : Nat) = 64 * 53 + 39 from rfl, windowInvNtt_pair 53 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_491 : decode (windowInvNtt 3437) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    9
    8
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (3437 : Nat) = 64 * 53 + 45 from rfl, windowInvNtt_pair 53 45 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_492 : decode (windowInvNtt 3443) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.minu 32))
    32
    512
    8
    9
    (Janus.Amd64.XLoc.xmm 8)
    0
    0
    false), 6) := by rw [show (3443 : Nat) = 64 * 53 + 51 from rfl, windowInvNtt_pair 53 51 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_493 : decode (windowInvNtt 3449) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    true
    (Janus.Amd64.XLoc.mem { base := some 4, index := some 0, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (3449 : Nat) = 64 * 53 + 57 from rfl, windowInvNtt_pair 53 57 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_494 : decode (windowInvNtt 3456) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.add) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 64), 4) := by rw [show (3456 : Nat) = 64 * 54 + 0 from rfl, windowInvNtt_pair 54 0 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_495 : decode (windowInvNtt 3460) = some (Janus.Amd64.Instr.alu (Janus.Amd64.AluOp.cmp) 64 (Janus.Amd64.Loc.reg 0) (Janus.Amd64.Src.imm 1024), 6) := by rw [show (3460 : Nat) = 64 * 54 + 4 from rfl, windowInvNtt_pair 54 4 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_496 : decode (windowInvNtt 3466) = some (Janus.Amd64.Instr.jcc 5 18446744073709551408, 6) := by rw [show (3466 : Nat) = 64 * 54 + 10 from rfl, windowInvNtt_pair 54 10 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_497 : decode (windowInvNtt 3472) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 7) := by rw [show (3472 : Nat) = 64 * 54 + 16 from rfl, windowInvNtt_pair 54 16 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_498 : decode (windowInvNtt 3479) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 1)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 8) := by rw [show (3479 : Nat) = 64 * 54 + 23 from rfl, windowInvNtt_pair 54 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_499 : decode (windowInvNtt 3487) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 8) := by rw [show (3487 : Nat) = 64 * 54 + 31 from rfl, windowInvNtt_pair 54 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_500 : decode (windowInvNtt 3495) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 8) := by rw [show (3495 : Nat) = 64 * 54 + 39 from rfl, windowInvNtt_pair 54 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_501 : decode (windowInvNtt 3503) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 8) := by rw [show (3503 : Nat) = 64 * 54 + 47 from rfl, windowInvNtt_pair 54 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_502 : decode (windowInvNtt 3511) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 320, rip := false, fs := false })
    0
    false), 8) := by rw [show (3511 : Nat) = 64 * 54 + 55 from rfl, windowInvNtt_pair 54 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_503 : decode (windowInvNtt 3519) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 8) := by rw [show (3519 : Nat) = 64 * 54 + 63 from rfl, windowInvNtt_pair 54 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_504 : decode (windowInvNtt 3527) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 8) := by rw [show (3527 : Nat) = 64 * 55 + 7 from rfl, windowInvNtt_pair 55 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_505 : decode (windowInvNtt 3535) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 8)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 512, rip := false, fs := false })
    0
    false), 8) := by rw [show (3535 : Nat) = 64 * 55 + 15 from rfl, windowInvNtt_pair 55 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_506 : decode (windowInvNtt 3543) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 9)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 576, rip := false, fs := false })
    0
    false), 8) := by rw [show (3543 : Nat) = 64 * 55 + 23 from rfl, windowInvNtt_pair 55 23 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_507 : decode (windowInvNtt 3551) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 10)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 640, rip := false, fs := false })
    0
    false), 8) := by rw [show (3551 : Nat) = 64 * 55 + 31 from rfl, windowInvNtt_pair 55 31 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_508 : decode (windowInvNtt 3559) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 11)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 704, rip := false, fs := false })
    0
    false), 8) := by rw [show (3559 : Nat) = 64 * 55 + 39 from rfl, windowInvNtt_pair 55 39 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_509 : decode (windowInvNtt 3567) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 12)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 768, rip := false, fs := false })
    0
    false), 8) := by rw [show (3567 : Nat) = 64 * 55 + 47 from rfl, windowInvNtt_pair 55 47 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_510 : decode (windowInvNtt 3575) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 13)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 832, rip := false, fs := false })
    0
    false), 8) := by rw [show (3575 : Nat) = 64 * 55 + 55 from rfl, windowInvNtt_pair 55 55 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_511 : decode (windowInvNtt 3583) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 14)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 896, rip := false, fs := false })
    0
    false), 8) := by rw [show (3583 : Nat) = 64 * 55 + 63 from rfl, windowInvNtt_pair 55 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_512 : decode (windowInvNtt 3591) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    true
    (Janus.Amd64.XLoc.xmm 15)
    (Janus.Amd64.XLoc.mem { base := some 4, index := none, scale := 0, disp := 960, rip := false, fs := false })
    0
    false), 8) := by rw [show (3591 : Nat) = 64 * 56 + 7 from rfl, windowInvNtt_pair 56 7 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_513 : decode (windowInvNtt 3599) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 6) := by rw [show (3599 : Nat) = 64 * 56 + 15 from rfl, windowInvNtt_pair 56 15 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_514 : decode (windowInvNtt 3605) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 1)
    0
    false), 7) := by rw [show (3605 : Nat) = 64 * 56 + 21 from rfl, windowInvNtt_pair 56 21 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_515 : decode (windowInvNtt 3612) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 7) := by rw [show (3612 : Nat) = 64 * 56 + 28 from rfl, windowInvNtt_pair 56 28 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_516 : decode (windowInvNtt 3619) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 3)
    0
    false), 7) := by rw [show (3619 : Nat) = 64 * 56 + 35 from rfl, windowInvNtt_pair 56 35 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_517 : decode (windowInvNtt 3626) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 4)
    0
    false), 7) := by rw [show (3626 : Nat) = 64 * 56 + 42 from rfl, windowInvNtt_pair 56 42 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_518 : decode (windowInvNtt 3633) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 320, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 7) := by rw [show (3633 : Nat) = 64 * 56 + 49 from rfl, windowInvNtt_pair 56 49 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_519 : decode (windowInvNtt 3640) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 7) := by rw [show (3640 : Nat) = 64 * 56 + 56 from rfl, windowInvNtt_pair 56 56 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_520 : decode (windowInvNtt 3647) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 7) := by rw [show (3647 : Nat) = 64 * 56 + 63 from rfl, windowInvNtt_pair 56 63 (by decide) (by decide)]; decide +kernel
theorem decodeInvNtt_521 : decode (windowInvNtt 3654) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 512, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (3654 : Nat) = 3648 + 6 from rfl, windowInvNtt_penult 6]; decide +kernel
theorem decodeInvNtt_522 : decode (windowInvNtt 3661) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 576, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 7) := by rw [show (3661 : Nat) = 3648 + 13 from rfl, windowInvNtt_penult 13]; decide +kernel
theorem decodeInvNtt_523 : decode (windowInvNtt 3668) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 640, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 10)
    0
    false), 7) := by rw [show (3668 : Nat) = 3648 + 20 from rfl, windowInvNtt_penult 20]; decide +kernel
theorem decodeInvNtt_524 : decode (windowInvNtt 3675) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 704, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 11)
    0
    false), 7) := by rw [show (3675 : Nat) = 3648 + 27 from rfl, windowInvNtt_penult 27]; decide +kernel
theorem decodeInvNtt_525 : decode (windowInvNtt 3682) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 768, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 12)
    0
    false), 7) := by rw [show (3682 : Nat) = 3648 + 34 from rfl, windowInvNtt_penult 34]; decide +kernel
theorem decodeInvNtt_526 : decode (windowInvNtt 3689) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 832, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 13)
    0
    false), 7) := by rw [show (3689 : Nat) = 3648 + 41 from rfl, windowInvNtt_penult 41]; decide +kernel
theorem decodeInvNtt_527 : decode (windowInvNtt 3696) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 896, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 14)
    0
    false), 7) := by rw [show (3696 : Nat) = 3648 + 48 from rfl, windowInvNtt_penult 48]; decide +kernel
theorem decodeInvNtt_528 : decode (windowInvNtt 3703) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 960, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 15)
    0
    false), 7) := by rw [show (3703 : Nat) = 3648 + 55 from rfl, windowInvNtt_penult 55]; decide +kernel
theorem decodeInvNtt_529 : decode (windowInvNtt 3710) = some (Janus.Amd64.Instr.mov 64 (Janus.Amd64.Loc.reg 4) (Janus.Amd64.Src.loc (Janus.Amd64.Loc.reg 5)), 3) := by rw [show (3710 : Nat) = 3648 + 62 from rfl, windowInvNtt_penult 62]; decide +kernel
theorem decodeInvNtt_530 : decode (windowInvNtt 3713) = some (Janus.Amd64.Instr.pop 5, 1) := by rw [show (3713 : Nat) = 3712 + 1 from rfl, windowInvNtt_last 1]; decide +kernel
theorem decodeInvNtt_531 : decode (windowInvNtt 3714) = some (Janus.Amd64.Instr.vzeroupper, 3) := by rw [show (3714 : Nat) = 3712 + 2 from rfl, windowInvNtt_last 2]; decide +kernel
theorem decodeInvNtt_532 : decode (windowInvNtt 3717) = some (Janus.Amd64.Instr.ret 0, 1) := by rw [show (3717 : Nat) = 3712 + 5 from rfl, windowInvNtt_last 5]; decide +kernel
end MldsaAvx512X86
