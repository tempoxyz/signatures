/-
Verified Janus x86-64 EVEX decodes of all 18 instructions of `mldsa_shoup_butterfly_avx512`
(111 bytes at 0x201250..0x2012be).
-/
import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

theorem decode_0 : decode (window 0) = some (.evex (.mov 64 512 false (.xmm 0) (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decode_1 : decode (window 6) = some (.evex (.mov 64 512 false (.xmm 1) (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) 0 false), 6) := by decide +kernel
theorem decode_2 : decode (window 12) = some (.evex (.bcastG 32 512 2 2 0 false), 6) := by decide +kernel
theorem decode_3 : decode (window 18) = some (.evex (.bcastG 32 512 3 1 0 false), 6) := by decide +kernel
theorem decode_4 : decode (window 24) = some (.evex (.op (.pint (.muldq true)) 64 512 4 1 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decode_5 : decode (window 30) = some (.evex (.uop (.shift .srl) 64 512 5 (.xmm 1) 0 32 0 false), 7) := by decide +kernel
theorem decode_6 : decode (window 37) = some (.evex (.op (.pint (.muldq true)) 64 512 3 5 (.xmm 3) 0 0 false), 6) := by decide +kernel
theorem decode_7 : decode (window 43) = some (.evex (.uop (.shift .srl) 64 512 4 (.xmm 4) 0 32 0 false), 7) := by decide +kernel
theorem decode_8 : decode (window 50) = some (.evex (.op (.ternlog 248) 64 512 4 3 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547315, rip := true, fs := false }) 64 0 false), 11) := by decide +kernel
theorem decode_9 : decode (window 61) = some (.evex (.op (.pint (.mull 32)) 32 512 1 2 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_10 : decode (window 67) = some (.evex (.op (.pint (.mull 32)) 32 512 2 4 (.mem { base := none, index := none, scale := 0, disp := 18446744073709547291, rip := true, fs := false }) 32 0 false), 10) := by decide +kernel
theorem decode_11 : decode (window 77) = some (.evex (.op (.pint (.add 32)) 32 512 1 2 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_12 : decode (window 83) = some (.evex (.op (.pint (.add 32)) 32 512 2 1 (.xmm 0) 0 0 false), 6) := by decide +kernel
theorem decode_13 : decode (window 89) = some (.evex (.op (.pint (.sub 32)) 32 512 0 0 (.xmm 1) 0 0 false), 6) := by decide +kernel
theorem decode_14 : decode (window 95) = some (.evex (.mov 64 512 false (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 2) 0 false), 6) := by decide +kernel
theorem decode_15 : decode (window 101) = some (.evex (.mov 64 512 false (.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.xmm 0) 0 false), 6) := by decide +kernel
theorem decode_16 : decode (window 107) = some (.vzeroupper, 3) := by decide +kernel
theorem decode_17 : decode (window 110) = some (.ret 0, 1) := by decide +kernel

end MldsaAvx512X86
