/-
Verified Janus x86-64 decodes for the 5 manually stepped ML-DSA ELF kernels:
- mldsa_butterfly (19 instructions, 73 bytes)
- mldsa_high_bits_44 (10 instructions, 35 bytes)
- mldsa_high_bits_6587 (9 instructions, 25 bytes)
- mldsa_use_hint_44 (27 instructions, 90 bytes)
- mldsa_use_hint_6587 (26 instructions, 82 bytes)
(Live-linked proof_harness kernels and mldsa_norm_reaches are proved via `janus64_run`.)
-/
import MldsaX86.Code

namespace MldsaX86
open Janus.Amd64

/-! ## mldsa_butterfly (19 instructions, 73 bytes) -/
theorem decode_0 : decode (window_butterfly 0) = some (.movx true 64 32 0 (.reg 2), 3) := by decide +kernel
theorem decode_1 : decode (window_butterfly 3) = some (.movx true 64 32 2 (.reg 6), 3) := by decide +kernel
theorem decode_2 : decode (window_butterfly 6) = some (.imul 64 2 (.reg 2) (.loc (.reg 0)), 4) := by decide +kernel
theorem decode_3 : decode (window_butterfly 10) = some (.mov 64 (.reg 0) (.imm 0x0380200100000000), 10) := by decide +kernel
theorem decode_4 : decode (window_butterfly 20) = some (.imul 64 0 (.reg 0) (.loc (.reg 2)), 4) := by decide +kernel
theorem decode_5 : decode (window_butterfly 24) = some (.shift .sar 64 (.reg 0) (.imm 32), 4) := by decide +kernel
theorem decode_6 : decode (window_butterfly 28) = some (.imul 64 0 (.reg 0) (.imm 0xffffffffff801fff), 7) := by decide +kernel
theorem decode_7 : decode (window_butterfly 35) = some (.alu .add 64 (.reg 0) (.loc (.reg 2)), 3) := by decide +kernel
theorem decode_8 : decode (window_butterfly 38) = some (.shift .shr 64 (.reg 0) (.imm 32), 4) := by decide +kernel
theorem decode_9 : decode (window_butterfly 42) = some (.lea 32 2 { base := some 7, index := some 0, scale := 0, disp := 0, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_10 : decode (window_butterfly 45) = some (.lea 32 6 { base := some 7, index := some 0, scale := 0, disp := 0, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_11 : decode (window_butterfly 48) = some (.alu .add 32 (.reg 6) (.imm 0x400000), 6) := by decide +kernel
theorem decode_12 : decode (window_butterfly 54) = some (.alu .sub 32 (.reg 7) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_13 : decode (window_butterfly 56) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_14 : decode (window_butterfly 58) = some (.mov 32 (.mem { base := some 1, index := none, scale := 0, disp := 4, rip := false, fs := false }) (.loc (.reg 7)), 3) := by decide +kernel
theorem decode_15 : decode (window_butterfly 61) = some (.shift .sar 32 (.reg 6) (.imm 23), 3) := by decide +kernel
theorem decode_16 : decode (window_butterfly 64) = some (.imul 32 0 (.reg 6) (.imm 0xff801fff), 6) := by decide +kernel
theorem decode_17 : decode (window_butterfly 70) = some (.alu .add 32 (.reg 0) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_18 : decode (window_butterfly 72) = some (.ret 0, 1) := by decide +kernel

/-! ## mldsa_high_bits_44 (10 instructions, 35 bytes) -/
theorem decode_hb44_0 : decode (window_highBits44 0) = some (.alu .add 32 (.reg 7) (.imm 127), 3) := by decide +kernel
theorem decode_hb44_1 : decode (window_highBits44 3) = some (.shift .shr 32 (.reg 7) (.imm 7), 3) := by decide +kernel
theorem decode_hb44_2 : decode (window_highBits44 6) = some (.imul 32 1 (.reg 7) (.imm 11275), 6) := by decide +kernel
theorem decode_hb44_3 : decode (window_highBits44 12) = some (.alu .add 32 (.reg 1) (.imm 0x800000), 6) := by decide +kernel
theorem decode_hb44_4 : decode (window_highBits44 18) = some (.mov 32 (.reg 2) (.loc (.reg 1)), 2) := by decide +kernel
theorem decode_hb44_5 : decode (window_highBits44 20) = some (.shift .shr 32 (.reg 2) (.imm 24), 3) := by decide +kernel
theorem decode_hb44_6 : decode (window_highBits44 23) = some (.alu .xor 32 (.reg 0) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_hb44_7 : decode (window_highBits44 25) = some (.alu .cmp 32 (.reg 1) (.imm 0x2c000000), 6) := by decide +kernel
theorem decode_hb44_8 : decode (window_highBits44 31) = some (.cmov 2 32 0 (.reg 2), 3) := by decide +kernel
theorem decode_hb44_9 : decode (window_highBits44 34) = some (.ret 0, 1) := by decide +kernel

/-! ## mldsa_high_bits_6587 (9 instructions, 25 bytes) -/
theorem decode_hb6587_0 : decode (window_highBits6587 0) = some (.alu .add 32 (.reg 7) (.imm 127), 3) := by decide +kernel
theorem decode_hb6587_1 : decode (window_highBits6587 3) = some (.shift .shr 32 (.reg 7) (.imm 7), 3) := by decide +kernel
theorem decode_hb6587_2 : decode (window_highBits6587 6) = some (.mov 32 (.reg 0) (.loc (.reg 7)), 2) := by decide +kernel
theorem decode_hb6587_3 : decode (window_highBits6587 8) = some (.shift .shl 32 (.reg 7) (.imm 10), 3) := by decide +kernel
theorem decode_hb6587_4 : decode (window_highBits6587 11) = some (.alu .add 32 (.reg 0) (.loc (.reg 7)), 2) := by decide +kernel
theorem decode_hb6587_5 : decode (window_highBits6587 13) = some (.alu .add 32 (.reg 0) (.imm 0x200000), 5) := by decide +kernel
theorem decode_hb6587_6 : decode (window_highBits6587 18) = some (.shift .shr 32 (.reg 0) (.imm 22), 3) := by decide +kernel
theorem decode_hb6587_7 : decode (window_highBits6587 21) = some (.alu .and 32 (.reg 0) (.imm 15), 3) := by decide +kernel
theorem decode_hb6587_8 : decode (window_highBits6587 24) = some (.ret 0, 1) := by decide +kernel

/-! ## mldsa_use_hint_44 (27 instructions, 90 bytes) -/
theorem decode_uh44_0 : decode (window_useHint44 0) = some (.lea 32 0 { base := some 6, index := none, scale := 0, disp := 127, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_uh44_1 : decode (window_useHint44 3) = some (.shift .shr 32 (.reg 0) (.imm 7), 3) := by decide +kernel
theorem decode_uh44_2 : decode (window_useHint44 6) = some (.imul 32 0 (.reg 0) (.imm 11275), 6) := by decide +kernel
theorem decode_uh44_3 : decode (window_useHint44 12) = some (.alu .add 32 (.reg 0) (.imm 0x800000), 5) := by decide +kernel
theorem decode_uh44_4 : decode (window_useHint44 17) = some (.mov 32 (.reg 1) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh44_5 : decode (window_useHint44 19) = some (.shift .shr 32 (.reg 1) (.imm 24), 3) := by decide +kernel
theorem decode_uh44_6 : decode (window_useHint44 22) = some (.alu .xor 32 (.reg 2) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_uh44_7 : decode (window_useHint44 24) = some (.alu .cmp 32 (.reg 0) (.imm 0x2c000000), 5) := by decide +kernel
theorem decode_uh44_8 : decode (window_useHint44 29) = some (.cmov 3 32 1 (.reg 2), 3) := by decide +kernel
theorem decode_uh44_9 : decode (window_useHint44 32) = some (.imul 32 0 (.reg 1) (.imm 0xfffd1800), 6) := by decide +kernel
theorem decode_uh44_10 : decode (window_useHint44 38) = some (.alu .add 32 (.reg 0) (.loc (.reg 6)), 2) := by decide +kernel
theorem decode_uh44_11 : decode (window_useHint44 40) = some (.mov 32 (.reg 6) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh44_12 : decode (window_useHint44 42) = some (.shift .sar 32 (.reg 0) (.imm 31), 3) := by decide +kernel
theorem decode_uh44_13 : decode (window_useHint44 45) = some (.alu .and 32 (.reg 0) (.imm 8380417), 5) := by decide +kernel
theorem decode_uh44_14 : decode (window_useHint44 50) = some (.alu .add 32 (.reg 0) (.loc (.reg 6)), 2) := by decide +kernel
theorem decode_uh44_15 : decode (window_useHint44 52) = some (.unary .dec 32 (.reg 0), 2) := by decide +kernel
theorem decode_uh44_16 : decode (window_useHint44 54) = some (.alu .cmp 32 (.reg 0) (.imm 95232), 5) := by decide +kernel
theorem decode_uh44_17 : decode (window_useHint44 59) = some (.mov 32 (.reg 0) (.imm 1), 5) := by decide +kernel
theorem decode_uh44_18 : decode (window_useHint44 64) = some (.mov 32 (.reg 6) (.imm 43), 5) := by decide +kernel
theorem decode_uh44_19 : decode (window_useHint44 69) = some (.cmov 2 32 6 (.reg 0), 3) := by decide +kernel
theorem decode_uh44_20 : decode (window_useHint44 72) = some (.test 8 (.reg 7) (.imm 1), 4) := by decide +kernel
theorem decode_uh44_21 : decode (window_useHint44 76) = some (.cmov 4 32 6 (.reg 2), 3) := by decide +kernel
theorem decode_uh44_22 : decode (window_useHint44 79) = some (.alu .add 32 (.reg 6) (.loc (.reg 1)), 2) := by decide +kernel
theorem decode_uh44_23 : decode (window_useHint44 81) = some (.mov 32 (.reg 0) (.loc (.reg 6)), 2) := by decide +kernel
theorem decode_uh44_24 : decode (window_useHint44 83) = some (.alu .sub 32 (.reg 0) (.imm 44), 3) := by decide +kernel
theorem decode_uh44_25 : decode (window_useHint44 86) = some (.cmov 2 32 0 (.reg 6), 3) := by decide +kernel
theorem decode_uh44_26 : decode (window_useHint44 89) = some (.ret 0, 1) := by decide +kernel

/-! ## mldsa_use_hint_6587 (26 instructions, 82 bytes) -/
theorem decode_uh6587_0 : decode (window_useHint6587 0) = some (.lea 32 0 { base := some 6, index := none, scale := 0, disp := 127, rip := false, fs := false }, 3) := by decide +kernel
theorem decode_uh6587_1 : decode (window_useHint6587 3) = some (.shift .shr 32 (.reg 0) (.imm 7), 3) := by decide +kernel
theorem decode_uh6587_2 : decode (window_useHint6587 6) = some (.mov 32 (.reg 1) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh6587_3 : decode (window_useHint6587 8) = some (.shift .shl 32 (.reg 0) (.imm 10), 3) := by decide +kernel
theorem decode_uh6587_4 : decode (window_useHint6587 11) = some (.alu .add 32 (.reg 1) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh6587_5 : decode (window_useHint6587 13) = some (.alu .add 32 (.reg 1) (.imm 0x200000), 6) := by decide +kernel
theorem decode_uh6587_6 : decode (window_useHint6587 19) = some (.shift .shr 32 (.reg 1) (.imm 22), 3) := by decide +kernel
theorem decode_uh6587_7 : decode (window_useHint6587 22) = some (.mov 32 (.reg 0) (.loc (.reg 1)), 2) := by decide +kernel
theorem decode_uh6587_8 : decode (window_useHint6587 24) = some (.alu .and 32 (.reg 0) (.imm 15), 3) := by decide +kernel
theorem decode_uh6587_9 : decode (window_useHint6587 27) = some (.imul 32 0 (.reg 0) (.imm 0xfff80200), 6) := by decide +kernel
theorem decode_uh6587_10 : decode (window_useHint6587 33) = some (.alu .add 32 (.reg 0) (.loc (.reg 6)), 2) := by decide +kernel
theorem decode_uh6587_11 : decode (window_useHint6587 35) = some (.mov 32 (.reg 2) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh6587_12 : decode (window_useHint6587 37) = some (.shift .sar 32 (.reg 0) (.imm 31), 3) := by decide +kernel
theorem decode_uh6587_13 : decode (window_useHint6587 40) = some (.alu .and 32 (.reg 0) (.imm 8380417), 5) := by decide +kernel
theorem decode_uh6587_14 : decode (window_useHint6587 45) = some (.alu .add 32 (.reg 0) (.loc (.reg 2)), 2) := by decide +kernel
theorem decode_uh6587_15 : decode (window_useHint6587 47) = some (.unary .dec 32 (.reg 0), 2) := by decide +kernel
theorem decode_uh6587_16 : decode (window_useHint6587 49) = some (.alu .cmp 32 (.reg 0) (.imm 261888), 5) := by decide +kernel
theorem decode_uh6587_17 : decode (window_useHint6587 54) = some (.mov 32 (.reg 0) (.imm 1), 5) := by decide +kernel
theorem decode_uh6587_18 : decode (window_useHint6587 59) = some (.mov 32 (.reg 2) (.imm 15), 5) := by decide +kernel
theorem decode_uh6587_19 : decode (window_useHint6587 64) = some (.cmov 2 32 2 (.reg 0), 3) := by decide +kernel
theorem decode_uh6587_20 : decode (window_useHint6587 67) = some (.alu .xor 32 (.reg 0) (.loc (.reg 0)), 2) := by decide +kernel
theorem decode_uh6587_21 : decode (window_useHint6587 69) = some (.test 8 (.reg 7) (.imm 1), 4) := by decide +kernel
theorem decode_uh6587_22 : decode (window_useHint6587 73) = some (.cmov 5 32 0 (.reg 2), 3) := by decide +kernel
theorem decode_uh6587_23 : decode (window_useHint6587 76) = some (.alu .add 32 (.reg 0) (.loc (.reg 1)), 2) := by decide +kernel
theorem decode_uh6587_24 : decode (window_useHint6587 78) = some (.alu .and 32 (.reg 0) (.imm 15), 3) := by decide +kernel
theorem decode_uh6587_25 : decode (window_useHint6587 81) = some (.ret 0, 1) := by decide +kernel

end MldsaX86
