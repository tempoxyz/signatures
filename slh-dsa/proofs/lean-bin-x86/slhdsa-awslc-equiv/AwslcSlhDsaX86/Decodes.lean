/-
Instruction decode theorems for AWS-LC PR #3878 and RustCrypto SLH-DSA ADRS ELFs.
-/
import AwslcSlhDsaX86.Code

namespace AwslcSlhDsaX86
open Janus.Amd64

-- AWS-LC awslc_slhdsa_adrs_wots (13 insns, 45 bytes)
theorem dec_aw_0  : decode (win_aws_wots 0)  = some (.bswap 32 6, 2) := by decide +kernel
theorem dec_aw_1  : decode (win_aws_wots 2)  = some (.bswap 64 2, 3) := by decide +kernel
theorem dec_aw_2  : decode (win_aws_wots 5)  = some (.bswap 32 1, 2) := by decide +kernel
theorem dec_aw_3  : decode (win_aws_wots 7)  = some (.bswap 32 8, 3) := by decide +kernel
theorem dec_aw_4  : decode (win_aws_wots 10) = some (.bswap 32 9, 3) := by decide +kernel
theorem dec_aw_5  : decode (win_aws_wots 13) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.loc (.reg 6)), 2) := by decide +kernel
theorem dec_aw_6  : decode (win_aws_wots 15) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 4, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_aw_7  : decode (win_aws_wots 22) = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 8, rip := false, fs := false }) (.loc (.reg 2)), 4) := by decide +kernel
theorem dec_aw_8  : decode (win_aws_wots 26) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 16, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_aw_9  : decode (win_aws_wots 33) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 20, rip := false, fs := false }) (.loc (.reg 1)), 3) := by decide +kernel
theorem dec_aw_10 : decode (win_aws_wots 36) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 24, rip := false, fs := false }) (.loc (.reg 8)), 4) := by decide +kernel
theorem dec_aw_11 : decode (win_aws_wots 40) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 28, rip := false, fs := false }) (.loc (.reg 9)), 4) := by decide +kernel
theorem dec_aw_12 : decode (win_aws_wots 44) = some (.ret 0, 1) := by decide +kernel

-- AWS-LC awslc_slhdsa_adrs_fors (11 insns, 39 bytes)
theorem dec_af_0  : decode (win_aws_fors 0)  = some (.bswap 64 6, 3) := by decide +kernel
theorem dec_af_1  : decode (win_aws_fors 3)  = some (.bswap 32 2, 2) := by decide +kernel
theorem dec_af_2  : decode (win_aws_fors 5)  = some (.bswap 32 1, 2) := by decide +kernel
theorem dec_af_3  : decode (win_aws_fors 7)  = some (.bswap 32 8, 3) := by decide +kernel
theorem dec_af_4  : decode (win_aws_fors 10) = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_af_5  : decode (win_aws_fors 17) = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 8, rip := false, fs := false }) (.loc (.reg 6)), 4) := by decide +kernel
theorem dec_af_6  : decode (win_aws_fors 21) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 16, rip := false, fs := false }) (.imm 50331648), 7) := by decide +kernel
theorem dec_af_7  : decode (win_aws_fors 28) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 20, rip := false, fs := false }) (.loc (.reg 2)), 3) := by decide +kernel
theorem dec_af_8  : decode (win_aws_fors 31) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 24, rip := false, fs := false }) (.loc (.reg 1)), 3) := by decide +kernel
theorem dec_af_9  : decode (win_aws_fors 34) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 28, rip := false, fs := false }) (.loc (.reg 8)), 4) := by decide +kernel
theorem dec_af_10 : decode (win_aws_fors 38) = some (.ret 0, 1) := by decide +kernel

-- RustCrypto rc_slhdsa_adrs_wots (13 insns, 45 bytes)
theorem dec_rw_0  : decode (win_rc_wots 0)  = some (.bswap 32 6, 2) := by decide +kernel
theorem dec_rw_1  : decode (win_rc_wots 2)  = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.loc (.reg 6)), 2) := by decide +kernel
theorem dec_rw_2  : decode (win_rc_wots 4)  = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 4, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_rw_3  : decode (win_rc_wots 11) = some (.bswap 64 2, 3) := by decide +kernel
theorem dec_rw_4  : decode (win_rc_wots 14) = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 8, rip := false, fs := false }) (.loc (.reg 2)), 4) := by decide +kernel
theorem dec_rw_5  : decode (win_rc_wots 18) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 16, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_rw_6  : decode (win_rc_wots 25) = some (.bswap 32 1, 2) := by decide +kernel
theorem dec_rw_7  : decode (win_rc_wots 27) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 20, rip := false, fs := false }) (.loc (.reg 1)), 3) := by decide +kernel
theorem dec_rw_8  : decode (win_rc_wots 30) = some (.bswap 32 8, 3) := by decide +kernel
theorem dec_rw_9  : decode (win_rc_wots 33) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 24, rip := false, fs := false }) (.loc (.reg 8)), 4) := by decide +kernel
theorem dec_rw_10 : decode (win_rc_wots 37) = some (.bswap 32 9, 3) := by decide +kernel
theorem dec_rw_11 : decode (win_rc_wots 40) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 28, rip := false, fs := false }) (.loc (.reg 9)), 4) := by decide +kernel
theorem dec_rw_12 : decode (win_rc_wots 44) = some (.ret 0, 1) := by decide +kernel

-- RustCrypto rc_slhdsa_adrs_fors (11 insns, 39 bytes)
theorem dec_rf_0  : decode (win_rc_fors 0)  = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 0, rip := false, fs := false }) (.imm 0), 7) := by decide +kernel
theorem dec_rf_1  : decode (win_rc_fors 7)  = some (.bswap 64 6, 3) := by decide +kernel
theorem dec_rf_2  : decode (win_rc_fors 10) = some (.mov 64 (.mem { base := some 7, index := none, scale := 0, disp := 8, rip := false, fs := false }) (.loc (.reg 6)), 4) := by decide +kernel
theorem dec_rf_3  : decode (win_rc_fors 14) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 16, rip := false, fs := false }) (.imm 50331648), 7) := by decide +kernel
theorem dec_rf_4  : decode (win_rc_fors 21) = some (.bswap 32 2, 2) := by decide +kernel
theorem dec_rf_5  : decode (win_rc_fors 23) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 20, rip := false, fs := false }) (.loc (.reg 2)), 3) := by decide +kernel
theorem dec_rf_6  : decode (win_rc_fors 26) = some (.bswap 32 1, 2) := by decide +kernel
theorem dec_rf_7  : decode (win_rc_fors 28) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 24, rip := false, fs := false }) (.loc (.reg 1)), 3) := by decide +kernel
theorem dec_rf_8  : decode (win_rc_fors 31) = some (.bswap 32 8, 3) := by decide +kernel
theorem dec_rf_9  : decode (win_rc_fors 34) = some (.mov 32 (.mem { base := some 7, index := none, scale := 0, disp := 28, rip := false, fs := false }) (.loc (.reg 8)), 4) := by decide +kernel
theorem dec_rf_10 : decode (win_rc_fors 38) = some (.ret 0, 1) := by decide +kernel

end AwslcSlhDsaX86
