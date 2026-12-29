import MldsaAvx512X86.Code

namespace MldsaAvx512X86
open Janus.Amd64

/-! ## mldsa_shoup_butterfly_avx512 -/
theorem decode_0 : decode (window 0) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decode_1 : decode (window 6) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 1)
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decode_2 : decode (window 12) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.bcastG 32 512 2 2 0 false), 6) := by decide +kernel
theorem decode_3 : decode (window 18) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.bcastG 32 512 3 1 0 false), 6) := by decide +kernel
theorem decode_4 : decode (window 24) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    1
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by decide +kernel
theorem decode_5 : decode (window 30) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 1)
    0
    32
    0
    false), 7) := by decide +kernel
theorem decode_6 : decode (window 37) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by decide +kernel
theorem decode_7 : decode (window 43) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    4
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by decide +kernel
theorem decode_8 : decode (window 50) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.ternlog 248)
    64
    512
    4
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532771, rip := true, fs := false })
    64
    0
    false), 11) := by decide +kernel
theorem decode_9 : decode (window 61) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    1
    2
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by decide +kernel
theorem decode_10 : decode (window 67) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    2
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532063, rip := true, fs := false })
    32
    0
    false), 10) := by decide +kernel
theorem decode_11 : decode (window 77) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    1
    2
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by decide +kernel
theorem decode_12 : decode (window 83) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    1
    (Janus.Amd64.XLoc.xmm 0)
    0
    0
    false), 6) := by decide +kernel
theorem decode_13 : decode (window 89) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    0
    0
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by decide +kernel
theorem decode_14 : decode (window 95) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 6) := by decide +kernel
theorem decode_15 : decode (window 101) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 6) := by decide +kernel
theorem decode_16 : decode (window 107) = some (Janus.Amd64.Instr.vzeroupper, 3) := by decide +kernel
theorem decode_17 : decode (window 110) = some (Janus.Amd64.Instr.ret 0, 1) := by decide +kernel

/-! ## mldsa_inv_butterfly_avx512 -/
theorem decodeInv_0 : decode (windowInv 0) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decodeInv_1 : decode (windowInv 6) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 1)
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decodeInv_2 : decode (windowInv 12) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    2
    1
    (Janus.Amd64.XLoc.xmm 0)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_3 : decode (windowInv 18) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.sub 32))
    32
    512
    0
    0
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_4 : decode (windowInv 24) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.bcastG 32 512 1 2 0 false), 6) := by decide +kernel
theorem decodeInv_5 : decode (windowInv 30) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.bcastG 32 512 3 1 0 false), 6) := by decide +kernel
theorem decodeInv_6 : decode (windowInv 36) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    4
    0
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_7 : decode (windowInv 42) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    5
    (Janus.Amd64.XLoc.xmm 0)
    0
    32
    0
    false), 7) := by decide +kernel
theorem decodeInv_8 : decode (windowInv 49) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.muldq true))
    64
    512
    3
    5
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_9 : decode (windowInv 55) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.srl))
    64
    512
    4
    (Janus.Amd64.XLoc.xmm 4)
    0
    32
    0
    false), 7) := by decide +kernel
theorem decodeInv_10 : decode (windowInv 62) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.ternlog 248)
    64
    512
    4
    3
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709536679, rip := true, fs := false })
    64
    0
    false), 11) := by decide +kernel
theorem decodeInv_11 : decode (windowInv 73) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    3
    4
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709535977, rip := true, fs := false })
    32
    0
    false), 10) := by decide +kernel
theorem decodeInv_12 : decode (windowInv 83) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    0
    0
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_13 : decode (windowInv 89) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    0
    3
    (Janus.Amd64.XLoc.xmm 0)
    0
    0
    false), 6) := by decide +kernel
theorem decodeInv_14 : decode (windowInv 95) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 6) := by decide +kernel
theorem decodeInv_15 : decode (windowInv 101) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 6) := by decide +kernel
theorem decodeInv_16 : decode (windowInv 107) = some (Janus.Amd64.Instr.vzeroupper, 3) := by decide +kernel
theorem decodeInv_17 : decode (windowInv 110) = some (Janus.Amd64.Instr.ret 0, 1) := by decide +kernel

/-! ## mldsa_reduce_avx512 -/
theorem decodeRed_0 : decode (windowRed 0) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decodeRed_1 : decode (windowRed 6) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    1
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532136, rip := true, fs := false })
    32
    0
    false), 10) := by decide +kernel
theorem decodeRed_2 : decode (windowRed 16) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.uop
    (Janus.Amd64.EUOp.shift (Janus.Amd64.PShiftOp.sra))
    32
    512
    1
    (Janus.Amd64.XLoc.xmm 1)
    0
    23
    0
    false), 7) := by decide +kernel
theorem decodeRed_3 : decode (windowRed 23) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.mull 32))
    32
    512
    1
    1
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709532171, rip := true, fs := false })
    32
    0
    false), 10) := by decide +kernel
theorem decodeRed_4 : decode (windowRed 33) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    0
    1
    (Janus.Amd64.XLoc.xmm 0)
    0
    0
    false), 6) := by decide +kernel
theorem decodeRed_5 : decode (windowRed 39) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 6) := by decide +kernel
theorem decodeRed_6 : decode (windowRed 45) = some (Janus.Amd64.Instr.vzeroupper, 3) := by decide +kernel
theorem decodeRed_7 : decode (windowRed 48) = some (Janus.Amd64.Instr.ret 0, 1) := by decide +kernel

/-! ## mldsa_canonical_centered_avx512 -/
theorem decodeCan_0 : decode (windowCan 0) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by decide +kernel
theorem decodeCan_1 : decode (windowCan 6) = some (Janus.Amd64.Instr.vop (Janus.Amd64.SseOp.xor) 128 1 1 (Janus.Amd64.XLoc.xmm 1), 4) := by decide +kernel
theorem decodeCan_2 : decode (windowCan 10) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.cmp (Janus.Amd64.ECmp.int true 6) 32 512 1 1 (Janus.Amd64.XLoc.xmm 0) 0 0), 6) := by decide +kernel
theorem decodeCan_3 : decode (windowCan 16) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.add 32))
    32
    512
    0
    0
    (Janus.Amd64.XLoc.mem
      { base := none, index := none, scale := 0, disp := 18446744073709536102, rip := true, fs := false })
    32
    0
    false), 10) := by decide +kernel
theorem decodeCan_4 : decode (windowCan 26) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    32
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    1
    false), 6) := by decide +kernel
theorem decodeCan_5 : decode (windowCan 32) = some (Janus.Amd64.Instr.vzeroupper, 3) := by decide +kernel
theorem decodeCan_6 : decode (windowCan 35) = some (Janus.Amd64.Instr.ret 0, 1) := by decide +kernel

/-! ## mldsa_transpose_8x8_avx512 -/
theorem decodeTrans_0 : decode (windowTrans 0) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 0)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false })
    0
    false), 6) := by rw [show (0 : Nat) = 64 * 0 + 0 from rfl, windowTrans_pair 0 0 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_1 : decode (windowTrans 6) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 1)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 64, rip := false, fs := false })
    0
    false), 7) := by rw [show (6 : Nat) = 64 * 0 + 6 from rfl, windowTrans_pair 0 6 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_2 : decode (windowTrans 13) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 2)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 128, rip := false, fs := false })
    0
    false), 7) := by rw [show (13 : Nat) = 64 * 0 + 13 from rfl, windowTrans_pair 0 13 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_3 : decode (windowTrans 20) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 3)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 192, rip := false, fs := false })
    0
    false), 7) := by rw [show (20 : Nat) = 64 * 0 + 20 from rfl, windowTrans_pair 0 20 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_4 : decode (windowTrans 27) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 4)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 256, rip := false, fs := false })
    0
    false), 7) := by rw [show (27 : Nat) = 64 * 0 + 27 from rfl, windowTrans_pair 0 27 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_5 : decode (windowTrans 34) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 5)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 320, rip := false, fs := false })
    0
    false), 7) := by rw [show (34 : Nat) = 64 * 0 + 34 from rfl, windowTrans_pair 0 34 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_6 : decode (windowTrans 41) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 6)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 384, rip := false, fs := false })
    0
    false), 7) := by rw [show (41 : Nat) = 64 * 0 + 41 from rfl, windowTrans_pair 0 41 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_7 : decode (windowTrans 48) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.xmm 7)
    (Janus.Amd64.XLoc.mem { base := some 7, index := none, scale := 0, disp := 448, rip := false, fs := false })
    0
    false), 7) := by rw [show (48 : Nat) = 64 * 0 + 48 from rfl, windowTrans_pair 0 48 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_8 : decode (windowTrans 55) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    8
    0
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (55 : Nat) = 64 * 0 + 55 from rfl, windowTrans_pair 0 55 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_9 : decode (windowTrans 61) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    0
    0
    (Janus.Amd64.XLoc.xmm 1)
    0
    0
    false), 6) := by rw [show (61 : Nat) = 64 * 0 + 61 from rfl, windowTrans_pair 0 61 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_10 : decode (windowTrans 67) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    1
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (67 : Nat) = 64 * 1 + 3 from rfl, windowTrans_pair 1 3 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_11 : decode (windowTrans 73) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    2
    2
    (Janus.Amd64.XLoc.xmm 3)
    0
    0
    false), 6) := by rw [show (73 : Nat) = 64 * 1 + 9 from rfl, windowTrans_pair 1 9 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_12 : decode (windowTrans 79) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    3
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (79 : Nat) = 64 * 1 + 15 from rfl, windowTrans_pair 1 15 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_13 : decode (windowTrans 85) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    4
    4
    (Janus.Amd64.XLoc.xmm 5)
    0
    0
    false), 6) := by rw [show (85 : Nat) = 64 * 1 + 21 from rfl, windowTrans_pair 1 21 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_14 : decode (windowTrans 91) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckl 64))
    64
    512
    5
    6
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (91 : Nat) = 64 * 1 + 27 from rfl, windowTrans_pair 1 27 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_15 : decode (windowTrans 97) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op
    (Janus.Amd64.EOp.pint (Janus.Amd64.PIntOp.unpckh 64))
    64
    512
    6
    6
    (Janus.Amd64.XLoc.xmm 7)
    0
    0
    false), 6) := by rw [show (97 : Nat) = 64 * 1 + 33 from rfl, windowTrans_pair 1 33 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_16 : decode (windowTrans 103) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 68) 64 512 7 8 (Janus.Amd64.XLoc.xmm 1) 0 0 false), 7) := by rw [show (103 : Nat) = 64 * 1 + 39 from rfl, windowTrans_pair 1 39 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_17 : decode (windowTrans 110) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 68) 64 512 9 0 (Janus.Amd64.XLoc.xmm 2) 0 0 false), 7) := by rw [show (110 : Nat) = 64 * 1 + 46 from rfl, windowTrans_pair 1 46 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_18 : decode (windowTrans 117) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 1 8 (Janus.Amd64.XLoc.xmm 1) 0 0 false), 7) := by rw [show (117 : Nat) = 64 * 1 + 53 from rfl, windowTrans_pair 1 53 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_19 : decode (windowTrans 124) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 0 0 (Janus.Amd64.XLoc.xmm 2) 0 0 false), 7) := by rw [show (124 : Nat) = 64 * 1 + 60 from rfl, windowTrans_pair 1 60 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_20 : decode (windowTrans 131) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 68) 64 512 2 3 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (131 : Nat) = 64 * 2 + 3 from rfl, windowTrans_pair 2 3 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_21 : decode (windowTrans 138) = some (Janus.Amd64.Instr.evex (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 68) 64 512 8 4 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (138 : Nat) = 64 * 2 + 10 from rfl, windowTrans_pair 2 10 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_22 : decode (windowTrans 145) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 3 3 (Janus.Amd64.XLoc.xmm 5) 0 0 false), 7) := by rw [show (145 : Nat) = 64 * 2 + 17 from rfl, windowTrans_pair 2 17 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_23 : decode (windowTrans 152) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 238) 64 512 4 4 (Janus.Amd64.XLoc.xmm 6) 0 0 false), 7) := by rw [show (152 : Nat) = 64 * 2 + 24 from rfl, windowTrans_pair 2 24 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_24 : decode (windowTrans 159) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 5 7 (Janus.Amd64.XLoc.xmm 2) 0 0 false), 7) := by rw [show (159 : Nat) = 64 * 2 + 31 from rfl, windowTrans_pair 2 31 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_25 : decode (windowTrans 166) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 6 9 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (166 : Nat) = 64 * 2 + 38 from rfl, windowTrans_pair 2 38 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_26 : decode (windowTrans 173) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 2 7 (Janus.Amd64.XLoc.xmm 2) 0 0 false), 7) := by rw [show (173 : Nat) = 64 * 2 + 45 from rfl, windowTrans_pair 2 45 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_27 : decode (windowTrans 180) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 7 9 (Janus.Amd64.XLoc.xmm 8) 0 0 false), 7) := by rw [show (180 : Nat) = 64 * 2 + 52 from rfl, windowTrans_pair 2 52 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_28 : decode (windowTrans 187) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 8 1 (Janus.Amd64.XLoc.xmm 3) 0 0 false), 7) := by rw [show (187 : Nat) = 64 * 2 + 59 from rfl, windowTrans_pair 2 59 (by decide) (by decide)]; decide +kernel
theorem decodeTrans_29 : decode (windowTrans 194) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 136) 64 512 9 0 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (194 : Nat) = 192 + 2 from rfl, windowTrans_penult 2]; decide +kernel
theorem decodeTrans_30 : decode (windowTrans 201) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 1 1 (Janus.Amd64.XLoc.xmm 3) 0 0 false), 7) := by rw [show (201 : Nat) = 192 + 9 from rfl, windowTrans_penult 9]; decide +kernel
theorem decodeTrans_31 : decode (windowTrans 208) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.op (Janus.Amd64.EOp.shuf128 221) 64 512 0 0 (Janus.Amd64.XLoc.xmm 4) 0 0 false), 7) := by rw [show (208 : Nat) = 192 + 16 from rfl, windowTrans_penult 16]; decide +kernel
theorem decodeTrans_32 : decode (windowTrans 215) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 0, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 5)
    0
    false), 6) := by rw [show (215 : Nat) = 192 + 23 from rfl, windowTrans_penult 23]; decide +kernel
theorem decodeTrans_33 : decode (windowTrans 221) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 64, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 6)
    0
    false), 7) := by rw [show (221 : Nat) = 192 + 29 from rfl, windowTrans_penult 29]; decide +kernel
theorem decodeTrans_34 : decode (windowTrans 228) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 128, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 2)
    0
    false), 7) := by rw [show (228 : Nat) = 192 + 36 from rfl, windowTrans_penult 36]; decide +kernel
theorem decodeTrans_35 : decode (windowTrans 235) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 192, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 7)
    0
    false), 7) := by rw [show (235 : Nat) = 192 + 43 from rfl, windowTrans_penult 43]; decide +kernel
theorem decodeTrans_36 : decode (windowTrans 242) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 256, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 8)
    0
    false), 7) := by rw [show (242 : Nat) = 192 + 50 from rfl, windowTrans_penult 50]; decide +kernel
theorem decodeTrans_37 : decode (windowTrans 249) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 320, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 9)
    0
    false), 7) := by rw [show (249 : Nat) = 192 + 57 from rfl, windowTrans_penult 57]; decide +kernel
theorem decodeTrans_38 : decode (windowTrans 256) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 384, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 1)
    0
    false), 7) := by rw [show (256 : Nat) = 256 + 0 from rfl, windowTrans_last 0]; decide +kernel
theorem decodeTrans_39 : decode (windowTrans 263) = some (Janus.Amd64.Instr.evex
  (Janus.Amd64.EvexI.mov
    64
    512
    false
    (Janus.Amd64.XLoc.mem { base := some 6, index := none, scale := 0, disp := 448, rip := false, fs := false })
    (Janus.Amd64.XLoc.xmm 0)
    0
    false), 7) := by rw [show (263 : Nat) = 256 + 7 from rfl, windowTrans_last 7]; decide +kernel
theorem decodeTrans_40 : decode (windowTrans 270) = some (Janus.Amd64.Instr.vzeroupper, 3) := by rw [show (270 : Nat) = 256 + 14 from rfl, windowTrans_last 14]; decide +kernel
theorem decodeTrans_41 : decode (windowTrans 273) = some (Janus.Amd64.Instr.ret 0, 1) := by rw [show (273 : Nat) = 256 + 17 from rfl, windowTrans_last 17]; decide +kernel

/-! ## mldsa_ntt_avx512 -/
theorem decodeNtt_0 : decode (windowNtt 0) = some (Janus.Amd64.Instr.jmp 4203, 5) := by decide +kernel
end MldsaAvx512X86
