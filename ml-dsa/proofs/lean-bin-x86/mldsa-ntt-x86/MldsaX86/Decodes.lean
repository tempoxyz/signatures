/-
Verified Janus x86-64 decodes of all 19 instructions in `mldsa_ntt_butterfly`.
-/
import MldsaX86.Code

namespace MldsaX86
open Janus.Amd64

theorem decode_0 : decode (window 0) = some (.movx true 64 32 0 (.reg 2), 3) := by decide +kernel
theorem decode_1 : decode (window 3) = some (.movx true 64 32 2 (.reg 6), 3) := by decide +kernel
theorem decode_2 : decode (window 6) = some (.imul 64 2 (.reg 2) (.loc (.reg 0)), 4) := by decide +kernel
theorem decode_3 : decode (window 10) = some (.mov 64 (.reg 0) (.imm 0x0380200100000000), 10) := by decide +kernel
theorem decode_4 : decode (window 20) = some (.imul 64 0 (.reg 0) (.loc (.reg 2)), 4) := by decide +kernel
theorem decode_5 : decode (window 24) = some (.shift .sar 64 (.reg 0) (.imm 32), 4) := by decide +kernel
theorem decode_6 : decode (window 28) = some (.imul 64 0 (.reg 0) (.imm 0xffffffffff801fff), 7) := by decide +kernel
theorem decode_7 : decode (window 35) = some (.alu .add 64 (.reg 0) (.loc (.reg 2)), 3) := by decide +kernel
theorem decode_8 : decode (window 38) = some (.shift .shr 64 (.reg 0) (.imm 32), 4) := by decide +kernel
theorem decode_9 : decode (window 42) = some (.lea 32 2 { base := some 7, index := some 0, scale := 0, disp := 0, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_10 : decode (window 45) = some (.lea 32 6 { base := some 7, index := some 0, scale := 0, disp := 0, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_11 : decode (window 48) = some (.alu .add 32 (.reg 6) (.imm 0x400000), 6) := by decide +kernel
theorem decode_12 : decode (window 54) = some (.alu .sub 32 (.reg 7) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_13 : decode (window 56) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_14 : decode (window 58) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 4, rip := false, fs := false }) (.loc (.reg 7)), 3) := by decide +kernel
theorem decode_15 : decode (window 61) = some (.shift .sar 32 (.reg 6) (.imm 23), 3) := by decide +kernel
theorem decode_16 : decode (window 64) = some (.imul 32 0 (.reg 6) (.imm 0xff801fff), 6) := by decide +kernel
theorem decode_17 : decode (window 70) = some (.alu .add 32 (.reg 0) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_18 : decode (window 72) = some (.ret 0, 1) := by decide +kernel

end MldsaX86
