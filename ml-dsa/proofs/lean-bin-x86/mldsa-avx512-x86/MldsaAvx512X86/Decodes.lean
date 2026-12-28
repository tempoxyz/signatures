/-
Verified Janus x86-64 EVEX decodes of all 51 instructions across the 4 live-linked
RustCrypto `ml-dsa` AVX-512 ELF kernels:
  - `mldsa_shoup_butterfly_avx512` (18 instructions, 111 bytes at 0x201340)
  - `mldsa_inv_butterfly_avx512`   (18 instructions, 111 bytes at 0x201290)
  - `mldsa_reduce_avx512`          (8 instructions,  49 bytes at 0x201300)
  - `mldsa_canonical_centered_avx512` (7 instructions, 36 bytes at 0x201260)
-/
import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

/-! ## `mldsa_shoup_butterfly_avx512` (0x201340, 111B) -/
theorem decode_0 : decode (window 0) = some (.evex (.mov 64 512 false (.xmm 0) (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decode_1 : decode (window 6) = some (.evex (.mov 64 512 false (.xmm 1) (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decode_2 : decode (window 12) = some (.evex (.bcastG 32 512 2 2 0 false), 6) := by decide +kernel
theorem decode_3 : decode (window 18) = some (.evex (.bcastG 32 512 3 1 0 false), 6) := by decide +kernel
theorem decode_4 : decode (window 24) = some (.evex (.op (.pint (.muldq true)) 64 512 4 1 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decode_5 : decode (window 30) = some (.evex (.uop (.shift .srl) 64 512 5 (.xmm 1) 0 32 0 false), 7) := by decide +kernel
theorem decode_6 : decode (window 37) = some (.evex (.op (.pint (.muldq true)) 64 512 3 5 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decode_7 : decode (window 43) = some (.evex (.uop (.shift .srl) 64 512 4 (.xmm 4) 0 32 0 false), 7) := by decide +kernel
theorem decode_8 : decode (window 50) = some (.evex (.op (.ternlog 248) 64 512 4 3 (.mem { base := none, index := none, scale := 0, disp := 18446744073709546987, rip := true, fs := false }) 64 0 false), 11) := by decide +kernel
theorem decode_9 : decode (window 61) = some (.evex (.op (.pint (.mull 32)) 32 512 1 2 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_10 : decode (window 67) = some (.evex (.op (.pint (.mull 32)) 32 512 2 4 (.mem { base := none, index := none, scale := 0, disp := 18446744073709546959, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decode_11 : decode (window 77) = some (.evex (.op (.pint (.add 32)) 32 512 1 2 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_12 : decode (window 83) = some (.evex (.op (.pint (.add 32)) 32 512 2 1 (.xmm 0) 0 0 false), 6) := by decide +kernel
theorem decode_13 : decode (window 89) = some (.evex (.op (.pint (.sub 32)) 32 512 0 0 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_14 : decode (window 95) = some (.evex (.mov 64 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 2) 0 false), 6) := by decide +kernel
theorem decode_15 : decode (window 101) = some (.evex (.mov 64 512 false (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 0 false), 6) := by decide +kernel
theorem decode_16 : decode (window 107) = some (.vzeroupper, 3) := by decide +kernel
theorem decode_17 : decode (window 110) = some (.ret 0, 1) := by decide +kernel

/-! ## `mldsa_inv_butterfly_avx512` (0x201290, 111B) -/
theorem decodeInv_0 : decode (windowInv 0) = some (.evex (.mov 64 512 false (.xmm 0) (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decodeInv_1 : decode (windowInv 6) = some (.evex (.mov 64 512 false (.xmm 1) (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decodeInv_2 : decode (windowInv 12) = some (.evex (.op (.pint (.add 32)) 32 512 2 1 (.xmm 0) 0 0 false), 6) := by decide +kernel
theorem decodeInv_3 : decode (windowInv 18) = some (.evex (.op (.pint (.sub 32)) 32 512 0 0 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decodeInv_4 : decode (windowInv 24) = some (.evex (.bcastG 32 512 1 2 0 false), 6) := by decide +kernel
theorem decodeInv_5 : decode (windowInv 30) = some (.evex (.bcastG 32 512 3 1 0 false), 6) := by decide +kernel
theorem decodeInv_6 : decode (windowInv 36) = some (.evex (.op (.pint (.muldq true)) 64 512 4 0 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decodeInv_7 : decode (windowInv 42) = some (.evex (.uop (.shift .srl) 64 512 5 (.xmm 0) 0 32 0 false), 7) := by decide +kernel
theorem decodeInv_8 : decode (windowInv 49) = some (.evex (.op (.pint (.muldq true)) 64 512 3 5 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decodeInv_9 : decode (windowInv 55) = some (.evex (.uop (.shift .srl) 64 512 4 (.xmm 4) 0 32 0 false), 7) := by decide +kernel
theorem decodeInv_10 : decode (windowInv 62) = some (.evex (.op (.ternlog 248) 64 512 4 3 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547151, rip := true, fs := false }) 64 0 false), 11) := by decide +kernel
theorem decodeInv_11 : decode (windowInv 73) = some (.evex (.op (.pint (.mull 32)) 32 512 3 4 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547129, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decodeInv_12 : decode (windowInv 83) = some (.evex (.op (.pint (.mull 32)) 32 512 0 0 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decodeInv_13 : decode (windowInv 89) = some (.evex (.op (.pint (.add 32)) 32 512 0 3 (.xmm 0) 0 0 false), 6) := by decide +kernel
theorem decodeInv_14 : decode (windowInv 95) = some (.evex (.mov 64 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 2) 0 false), 6) := by decide +kernel
theorem decodeInv_15 : decode (windowInv 101) = some (.evex (.mov 64 512 false (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 0 false), 6) := by decide +kernel
theorem decodeInv_16 : decode (windowInv 107) = some (.vzeroupper, 3) := by decide +kernel
theorem decodeInv_17 : decode (windowInv 110) = some (.ret 0, 1) := by decide +kernel

/-! ## `mldsa_reduce_avx512` (0x201300, 49B) -/
theorem decodeRed_0 : decode (windowRed 0) = some (.evex (.mov 64 512 false (.xmm 0) (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decodeRed_1 : decode (windowRed 6) = some (.evex (.op (.pint (.add 32)) 32 512 1 0 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547080, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decodeRed_2 : decode (windowRed 16) = some (.evex (.uop (.shift .sra) 32 512 1 (.xmm 1) 0 23 0 false), 7) := by decide +kernel
theorem decodeRed_3 : decode (windowRed 23) = some (.evex (.op (.pint (.mull 32)) 32 512 1 1 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547067, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decodeRed_4 : decode (windowRed 33) = some (.evex (.op (.pint (.add 32)) 32 512 0 1 (.xmm 0) 0 0 false), 6) := by decide +kernel
theorem decodeRed_5 : decode (windowRed 39) = some (.evex (.mov 64 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 0 false), 6) := by decide +kernel
theorem decodeRed_6 : decode (windowRed 45) = some (.vzeroupper, 3) := by decide +kernel
theorem decodeRed_7 : decode (windowRed 48) = some (.ret 0, 1) := by decide +kernel

/-! ## `mldsa_canonical_centered_avx512` (0x201260, 36B) -/
theorem decodeCan_0 : decode (windowCan 0) = some (.evex (.mov 64 512 false (.xmm 0) (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decodeCan_1 : decode (windowCan 6) = some (.vop .xor 128 1 1 (.xmm 1), 4) := by decide +kernel
theorem decodeCan_2 : decode (windowCan 10) = some (.evex (.cmp (.int true 6) 32 512 1 1 (.xmm 0) 0 0), 6) := by decide +kernel
theorem decodeCan_3 : decode (windowCan 16) = some (.evex (.op (.pint (.add 32)) 32 512 0 0 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547238, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decodeCan_4 : decode (windowCan 26) = some (.evex (.mov 32 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 1 false), 6) := by decide +kernel
theorem decodeCan_5 : decode (windowCan 32) = some (.vzeroupper, 3) := by decide +kernel
theorem decodeCan_6 : decode (windowCan 35) = some (.ret 0, 1) := by decide +kernel

end MldsaAvx512X86
