/-
Instruction decode theorems for all 3 AWS-LC ML-DSA x86-64 ELF kernels.
-/
import AwslcMldsaX86.Code

namespace AwslcMldsaX86
open Janus.Amd64

-- awslc_mldsa_butterfly (17 instructions, 61 bytes)
theorem dec_bf_0  : decode (window_butterfly 0)  = some (.movx true 64 32 0 (.reg 6), 3) := by decide +kernel
theorem dec_bf_1  : decode (window_butterfly 3)  = some (.movx true 64 32 6 (.reg 2), 3) := by decide +kernel
theorem dec_bf_2  : decode (window_butterfly 6)  = some (.imul 64 6 (.reg 6) (.loc (.reg 0)), 4) := by decide +kernel
theorem dec_bf_3  : decode (window_butterfly 10) = some (.imul 32 2 (.reg 6) (.imm 58728449), 6) := by decide +kernel
theorem dec_bf_4  : decode (window_butterfly 16) = some (.movx true 64 32 2 (.reg 2), 3) := by decide +kernel
theorem dec_bf_5  : decode (window_butterfly 19) = some (.imul 64 2 (.reg 2) (.imm 18446744073701171199), 7) := by decide +kernel
theorem dec_bf_6  : decode (window_butterfly 26) = some (.alu .add 64 (.reg 2) (.loc (.reg 6)), 3) := by decide +kernel
theorem dec_bf_7  : decode (window_butterfly 29) = some (.shift .sar 64 (.reg 2) (.imm 32), 4) := by decide +kernel
theorem dec_bf_8  : decode (window_butterfly 33) = some (.lea 32 0 { base := some 7, index := some 2, scale := 0, disp := 0, rip := false, fs := false }, 3) := by decide +kernel
theorem dec_bf_9  : decode (window_butterfly 36) = some (.alu .sub 32 (.reg 7) (.loc (.reg 2)), 2) := by decide +kernel
theorem dec_bf_10 : decode (window_butterfly 38) = some (.lea 32 2 { base := some 0, index := none, scale := 0, disp := 4194304, rip := false, fs := false }, 6) := by decide +kernel
theorem dec_bf_11 : decode (window_butterfly 44) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.loc (.reg 0)), 2) := by decide +kernel
theorem dec_bf_12 : decode (window_butterfly 46) = some (.shift .sar 32 (.reg 2) (.imm 23), 3) := by decide +kernel
theorem dec_bf_13 : decode (window_butterfly 49) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 4, rip := false, fs := false }) (.loc (.reg 7)), 3) := by decide +kernel
theorem dec_bf_14 : decode (window_butterfly 52) = some (.imul 32 2 (.reg 2) (.imm 4286586879), 6) := by decide +kernel
theorem dec_bf_15 : decode (window_butterfly 58) = some (.alu .add 32 (.reg 0) (.loc (.reg 2)), 2) := by decide +kernel
theorem dec_bf_16 : decode (window_butterfly 60) = some (.ret 0, 1) := by decide +kernel

-- awslc_mldsa_high_bits_44 (11 instructions, 35 bytes)
theorem dec_hb44_0  : decode (window_highBits44 0)  = some (.lea 32 0 { base := some 7, index := none, scale := 0, disp := 127, rip := false, fs := false }, 3) := by decide +kernel
theorem dec_hb44_1  : decode (window_highBits44 3)  = some (.mov 32 (.reg 2) (.imm 43), 5) := by decide +kernel
theorem dec_hb44_2  : decode (window_highBits44 8)  = some (.shift .shr 32 (.reg 0) (.imm 7), 3) := by decide +kernel
theorem dec_hb44_3  : decode (window_highBits44 11) = some (.imul 32 0 (.reg 0) (.imm 11275), 6) := by decide +kernel
theorem dec_hb44_4  : decode (window_highBits44 17) = some (.alu .add 32 (.reg 0) (.imm 8388608), 5) := by decide +kernel
theorem dec_hb44_5  : decode (window_highBits44 22) = some (.shift .shr 32 (.reg 0) (.imm 24), 3) := by decide +kernel
theorem dec_hb44_6  : decode (window_highBits44 25) = some (.alu .sub 32 (.reg 2) (.loc (.reg 0)), 2) := by decide +kernel
theorem dec_hb44_7  : decode (window_highBits44 27) = some (.shift .sar 32 (.reg 2) (.imm 31), 3) := by decide +kernel
theorem dec_hb44_8  : decode (window_highBits44 30) = some (.unary .not 32 (.reg 2), 2) := by decide +kernel
theorem dec_hb44_9  : decode (window_highBits44 32) = some (.alu .and 32 (.reg 0) (.loc (.reg 2)), 2) := by decide +kernel
theorem dec_hb44_10 : decode (window_highBits44 34) = some (.ret 0, 1) := by decide +kernel

-- awslc_mldsa_high_bits_6587 (8 instructions, 25 bytes)
theorem dec_hb6587_0 : decode (window_highBits6587 0)  = some (.alu .add 32 (.reg 7) (.imm 127), 3) := by decide +kernel
theorem dec_hb6587_1 : decode (window_highBits6587 3)  = some (.shift .shr 32 (.reg 7) (.imm 7), 3) := by decide +kernel
theorem dec_hb6587_2 : decode (window_highBits6587 6)  = some (.mov 32 (.reg 0) (.loc (.reg 7)), 2) := by decide +kernel
theorem dec_hb6587_3 : decode (window_highBits6587 8)  = some (.shift .shl 32 (.reg 0) (.imm 10), 3) := by decide +kernel
theorem dec_hb6587_4 : decode (window_highBits6587 11) = some (.lea 32 0 { base := some 7, index := some 0, scale := 0, disp := 2097152, rip := false, fs := false }, 7) := by decide +kernel
theorem dec_hb6587_5 : decode (window_highBits6587 18) = some (.shift .shr 32 (.reg 0) (.imm 22), 3) := by decide +kernel
theorem dec_hb6587_6 : decode (window_highBits6587 21) = some (.alu .and 32 (.reg 0) (.imm 15), 3) := by decide +kernel
theorem dec_hb6587_7 : decode (window_highBits6587 24) = some (.ret 0, 1) := by decide +kernel

end AwslcMldsaX86
