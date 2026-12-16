import ArmSailSimd.ArmSailSimd
import ArmSailSimd.Sliced

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

-- https://github.com/leanprover/lean4/issues/13858
-- https://github.com/leanprover/lean4/issues/15685
set_option backward.do.legacy true

-- https://github.com/leanprover/lean4/issues/15661
set_option cleanup.letToHave false

open Sail
open Sail.ConcurrencyInterfaceV1

noncomputable section
namespace ArmSailSimd

open ConcurrencyInterfaceV1

namespace Functions

open option
open exception
open __InstrEnc
open VBitOp
open Unpredictable
open TMFailure
open Signal
open SecurityState
open SMEExceptionType
open Register
open PASpace
open OpType
open LogicalOp
open InterruptID
open InstrSet
open Feature
open FPType
open FPRounding
open FPExc
open FPConvOp
open ExceptionalOccurrenceTargetState
open Exception
open CrossTriggerIn
open Constraint
open BranchType
open ArchVersion

def initialize_registers (_ : Unit) : SailM Unit := do
  writeReg FeatureImpl (← (undefined_vector 259 (← (undefined_bool ()))))
  writeReg __cycle_count (← (undefined_int ()))
  writeReg PMUEventAccumulator (← (undefined_vector 31 (← (undefined_int ()))))
  writeReg PSTATE (← (undefined_ProcState ()))
  writeReg R0 (← (undefined_bitvector 64))
  writeReg R1 (← (undefined_bitvector 64))
  writeReg R2 (← (undefined_bitvector 64))
  writeReg R3 (← (undefined_bitvector 64))
  writeReg R4 (← (undefined_bitvector 64))
  writeReg R5 (← (undefined_bitvector 64))
  writeReg R6 (← (undefined_bitvector 64))
  writeReg R7 (← (undefined_bitvector 64))
  writeReg R8 (← (undefined_bitvector 64))
  writeReg R9 (← (undefined_bitvector 64))
  writeReg R10 (← (undefined_bitvector 64))
  writeReg R11 (← (undefined_bitvector 64))
  writeReg R12 (← (undefined_bitvector 64))
  writeReg R13 (← (undefined_bitvector 64))
  writeReg R14 (← (undefined_bitvector 64))
  writeReg R15 (← (undefined_bitvector 64))
  writeReg R16 (← (undefined_bitvector 64))
  writeReg R17 (← (undefined_bitvector 64))
  writeReg R18 (← (undefined_bitvector 64))
  writeReg R19 (← (undefined_bitvector 64))
  writeReg R20 (← (undefined_bitvector 64))
  writeReg R21 (← (undefined_bitvector 64))
  writeReg R22 (← (undefined_bitvector 64))
  writeReg R23 (← (undefined_bitvector 64))
  writeReg R24 (← (undefined_bitvector 64))
  writeReg R25 (← (undefined_bitvector 64))
  writeReg R26 (← (undefined_bitvector 64))
  writeReg R27 (← (undefined_bitvector 64))
  writeReg R28 (← (undefined_bitvector 64))
  writeReg R29 (← (undefined_bitvector 64))
  writeReg R30 (← (undefined_bitvector 64))
  writeReg _PC (← (undefined_bitvector 64))
  writeReg _Z (← (undefined_vector 32 (← (undefined_bitvector 2048))))
  writeReg _P (← (undefined_vector 16 (← (undefined_bitvector 256))))
  writeReg _FFR (← (undefined_bitvector 256))
  writeReg _ZA (← (undefined_vector 256 (← (undefined_bitvector 2048))))
  writeReg FPCR (← (undefined_FPCR_Type ()))
  writeReg FPSR (← (undefined_FPSR_Type ()))
  writeReg ICC_PMR_EL1 (← (undefined_ICC_PMR_EL1_Type ()))
  writeReg TSTATE (← (undefined_TMState ()))
  writeReg SPESampleInFlight (← (undefined_bool ()))
  writeReg SPESamplePreviousBranchAddress (← (undefined_bitvector 64))
  writeReg SPESamplePreviousBranchAddressValid (← (undefined_bool ()))
  writeReg SPESampleOpType (← (undefined_OpType ()))
  writeReg SPESampleClass (← (undefined_bitvector 2))
  writeReg SPESampleSubclass (← (undefined_bitvector 8))
  writeReg SPESampleEvents (← (undefined_bitvector 64))
  writeReg __last_cycle_count (← (undefined_int ()))
  writeReg __last_branch_valid (← (undefined_bool ()))
  writeReg DBGEN (← (undefined_Signal ()))
  writeReg NIDEN (← (undefined_Signal ()))
  writeReg SPIDEN (← (undefined_Signal ()))
  writeReg SPNIDEN (← (undefined_Signal ()))
  writeReg RLPIDEN (← (undefined_Signal ()))
  writeReg RTPIDEN (← (undefined_Signal ()))
  writeReg __ThisInstrEnc (← (undefined___InstrEnc ()))
  writeReg __currentCond (← (undefined_bitvector 4))
  writeReg Branchtypetaken (← (undefined_BranchType ()))
  writeReg __BranchTaken (← (undefined_bool ()))
  writeReg __highest_el_aarch32 (← (undefined_bool ()))
  writeReg SP_mon (← (undefined_bitvector 32))
  writeReg LR_mon (← (undefined_bitvector 32))
  writeReg HCR_EL2 (← (undefined_HCR_EL2_Type ()))
  writeReg SCR_EL3 (← (undefined_SCR_EL3_Type ()))
  writeReg SCR (← (undefined_SCR_Type ()))
  writeReg _FPSCR (← (undefined_FPSCR_Type ()))
  writeReg CTR_EL0 (← (undefined_CTR_EL0_Type ()))
  writeReg MDCR_EL2 (← (undefined_MDCR_EL2_Type ()))
  writeReg _HDCR (← (undefined_HDCR_Type ()))
  writeReg MDCCSR_EL0 (← (undefined_MDCCSR_EL0_Type ()))
  writeReg _EDSCR (← (undefined_EDSCR_Type ()))
  writeReg PMCNTENCLR_EL0 (← (undefined_PMCNTENCLR_EL0_Type ()))
  writeReg _PMCNTENCLR (← (undefined_PMCNTENCLR_Type ()))
  writeReg PMCR_EL0 (← (undefined_PMCR_EL0_Type ()))
  writeReg _PMCR (← (undefined_PMCR_Type ()))
  writeReg PMINTENCLR_EL1 (← (undefined_PMINTENCLR_EL1_Type ()))
  writeReg _PMINTENCLR (← (undefined_PMINTENCLR_Type ()))
  writeReg PMOVSCLR_EL0 (← (undefined_PMOVSCLR_EL0_Type ()))
  writeReg _PMOVSR (← (undefined_PMOVSR_Type ()))
  writeReg MDCR_EL3 (← (undefined_MDCR_EL3_Type ()))
  writeReg PMCCFILTR_EL0 (← (undefined_PMCCFILTR_EL0_Type ()))
  writeReg _PMCCFILTR (← (undefined_PMCCFILTR_Type ()))
  writeReg PMCNTENSET_EL0 (← (undefined_PMCNTENSET_EL0_Type ()))
  writeReg _PMCNTENSET (← (undefined_PMCNTENSET_Type ()))
  writeReg PMEVTYPER_EL0 (← (undefined_vector 32 (← (undefined_PMEVTYPER_EL0_Type ()))))
  writeReg _PMEVTYPER (← (undefined_vector 31 (← (undefined_PMEVTYPER_Type ()))))
  writeReg PMICFILTR_EL0 (← (undefined_PMICFILTR_EL0_Type ()))
  writeReg SDCR (← (undefined_SDCR_Type ()))
  writeReg SDER32_EL2 (← (undefined_SDER32_EL2_Type ()))
  writeReg _SDER32_EL3 (← (undefined_SDER32_EL3_Type ()))
  writeReg _SDER (← (undefined_SDER_Type ()))
  writeReg PMICNTR_EL0 (← (undefined_PMICNTR_EL0_Type ()))
  writeReg PMOVSSET_EL0 (← (undefined_PMOVSSET_EL0_Type ()))
  writeReg BRBCR_EL1 (← (undefined_BRBCR_EL1_Type ()))
  writeReg BRBCR_EL2 (← (undefined_BRBCR_EL2_Type ()))
  writeReg BRBFCR_EL1 (← (undefined_BRBFCR_EL1_Type ()))
  writeReg DLR_EL0 (← (undefined_bitvector 64))
  writeReg _DLR (← (undefined_bitvector 32))
  writeReg DSPSR_EL0 (← (undefined_DSPSR_EL0_Type ()))
  writeReg _DSPSR (← (undefined_DSPSR_Type ()))
  writeReg _DSPSR2 (← (undefined_DSPSR2_Type ()))
  writeReg TCR_EL1 (← (undefined_TCR_EL1_Type ()))
  writeReg TCR_EL2 (← (undefined_TCR_EL2_Type ()))
  writeReg TCR_EL3 (← (undefined_TCR_EL3_Type ()))
  writeReg BRBIDR0_EL1 (← (undefined_BRBIDR0_EL1_Type ()))
  writeReg Records_INF (← (undefined_vector 64 (← (undefined_BRBINFType ()))))
  writeReg Records_SRC (← (undefined_vector 64 (← (undefined_BRBSRCType ()))))
  writeReg Records_TGT (← (undefined_vector 64 (← (undefined_BRBTGTType ()))))
  writeReg PMSIDR_EL1 (← (undefined_PMSIDR_EL1_Type ()))
  writeReg SPESampleAddress (← (undefined_vector 32 (← (undefined_bitvector 64))))
  writeReg SPESampleAddressValid (← (undefined_vector 32 (← (undefined_bool ()))))
  writeReg PMSCR_EL1 (← (undefined_PMSCR_EL1_Type ()))
  writeReg PMSCR_EL2 (← (undefined_PMSCR_EL2_Type ()))
  writeReg PMBLIMITR_EL1 (← (undefined_PMBLIMITR_EL1_Type ()))
  writeReg PMBSR_EL1 (← (undefined_PMBSR_EL1_Type ()))
  writeReg ZCR_EL1 (← (undefined_ZCR_EL1_Type ()))
  writeReg ZCR_EL2 (← (undefined_ZCR_EL2_Type ()))
  writeReg ZCR_EL3 (← (undefined_ZCR_EL3_Type ()))
  writeReg SMCR_EL1 (← (undefined_SMCR_EL1_Type ()))
  writeReg SMCR_EL2 (← (undefined_SMCR_EL2_Type ()))
  writeReg SMCR_EL3 (← (undefined_SMCR_EL3_Type ()))
  writeReg GCSPR_EL0 (← (undefined_GCSPR_EL0_Type ()))
  writeReg GCSPR_EL1 (← (undefined_GCSPR_EL1_Type ()))
  writeReg GCSPR_EL2 (← (undefined_GCSPR_EL2_Type ()))
  writeReg GCSPR_EL3 (← (undefined_GCSPR_EL3_Type ()))
  writeReg CPACR_EL1 (← (undefined_CPACR_EL1_Type ()))
  writeReg CPTR_EL2 (← (undefined_CPTR_EL2_Type ()))
  writeReg CPTR_EL3 (← (undefined_CPTR_EL3_Type ()))
  writeReg _CPACR (← (undefined_CPACR_Type ()))
  writeReg _HCPTR (← (undefined_HCPTR_Type ()))
  writeReg NSACR (← (undefined_NSACR_Type ()))
  writeReg SP_EL0 (← (undefined_bitvector 64))
  writeReg SP_EL1 (← (undefined_bitvector 64))
  writeReg SP_EL2 (← (undefined_bitvector 64))
  writeReg SP_EL3 (← (undefined_bitvector 64))
  writeReg OSDLR_EL1 (← (undefined_OSDLR_EL1_Type ()))
  writeReg _DBGOSDLR (← (undefined_DBGOSDLR_Type ()))
  writeReg DBGPRCR_EL1 (← (undefined_DBGPRCR_EL1_Type ()))
  writeReg _DBGPRCR (← (undefined_DBGPRCR_Type ()))
  writeReg GCSCR_EL1 (← (undefined_GCSCR_EL1_Type ()))
  writeReg GCSCR_EL2 (← (undefined_GCSCR_EL2_Type ()))
  writeReg GCSCR_EL3 (← (undefined_GCSCR_EL3_Type ()))
  writeReg _HCR (← (undefined_HCR_Type ()))
  writeReg SCTLR_EL2 (← (undefined_SCTLR_EL2_Type ()))
  writeReg _HSCTLR (← (undefined_HSCTLR_Type ()))
  writeReg SCTLR_EL1 (← (undefined_SCTLR_EL1_Type ()))
  writeReg SCTLR_EL3 (← (undefined_SCTLR_EL3_Type ()))
  writeReg _SCTLR_NS (← (undefined_SCTLR_Type ()))
  writeReg SCTLR_S (← (undefined_SCTLR_Type ()))
  writeReg ESR_EL1 (← (undefined_ESR_EL1_Type ()))
  writeReg ESR_EL2 (← (undefined_ESR_EL2_Type ()))
  writeReg ESR_EL3 (← (undefined_ESR_EL3_Type ()))
  writeReg FAR_EL1 (← (undefined_bitvector 64))
  writeReg FAR_EL2 (← (undefined_bitvector 64))
  writeReg FAR_EL3 (← (undefined_bitvector 64))
  writeReg HPFAR_EL2 (← (undefined_HPFAR_EL2_Type ()))
  writeReg MFAR_EL3 (← (undefined_MFAR_EL3_Type ()))
  writeReg PFAR_EL1 (← (undefined_PFAR_EL1_Type ()))
  writeReg PFAR_EL2 (← (undefined_PFAR_EL2_Type ()))
  writeReg ELR_EL1 (← (undefined_bitvector 64))
  writeReg ELR_EL2 (← (undefined_bitvector 64))
  writeReg ELR_EL3 (← (undefined_bitvector 64))
  writeReg SPSR_EL1 (← (undefined_SPSR_EL1_Type ()))
  writeReg SPSR_EL2 (← (undefined_SPSR_EL2_Type ()))
  writeReg SPSR_EL3 (← (undefined_SPSR_EL3_Type ()))
  writeReg SPSR_abt (← (undefined_SPSR_abt_Type ()))
  writeReg SPSR_fiq (← (undefined_SPSR_fiq_Type ()))
  writeReg _SPSR_hyp (← (undefined_SPSR_hyp_Type ()))
  writeReg SPSR_irq (← (undefined_SPSR_irq_Type ()))
  writeReg SPSR_mon (← (undefined_SPSR_mon_Type ()))
  writeReg _SPSR_svc (← (undefined_SPSR_svc_Type ()))
  writeReg SPSR_und (← (undefined_SPSR_und_Type ()))
  writeReg OSECCR_EL1 (← (undefined_OSECCR_EL1_Type ()))
  writeReg _EDECCR (← (undefined_EDECCR_Type ()))
  writeReg EDESR (← (undefined_EDESR_Type ()))
  writeReg VBAR_EL1 (← (undefined_bitvector 64))
  writeReg VBAR_EL2 (← (undefined_bitvector 64))
  writeReg VBAR_EL3 (← (undefined_bitvector 64))
  writeReg _VBAR_NS (← (undefined_bitvector 32))
  writeReg VBAR_S (← (undefined_bitvector 32))
  writeReg _HDFAR (← (undefined_bitvector 32))
  writeReg _HIFAR (← (undefined_bitvector 32))
  writeReg _HPFAR (← (undefined_HPFAR_Type ()))
  writeReg _HSR (← (undefined_HSR_Type ()))
  writeReg _ELR_hyp (← (undefined_bitvector 32))
  writeReg _HVBAR (← (undefined_bitvector 32))
  writeReg FPEXC32_EL2 (← (undefined_FPEXC32_EL2_Type ()))
  writeReg _FPEXC (← (undefined_FPEXC_Type ()))

def sail_model_init (x_0 : Unit) : SailM Unit := do
  writeReg FEAT_AES_IMPLEMENTED true
  writeReg FEAT_PMULL_IMPLEMENTED true
  writeReg FEAT_SHA1_IMPLEMENTED true
  writeReg FEAT_SHA256_IMPLEMENTED true
  writeReg FEAT_VMID16_IMPLEMENTED true
  writeReg FEAT_AA32HPD_IMPLEMENTED true
  writeReg FEAT_FP16_IMPLEMENTED true
  writeReg FEAT_MPAM_IMPLEMENTED true
  writeReg FEAT_SHA3_IMPLEMENTED true
  writeReg FEAT_SHA512_IMPLEMENTED true
  writeReg FEAT_SM3_IMPLEMENTED true
  writeReg FEAT_SM4_IMPLEMENTED true
  writeReg FEAT_CONSTPACFIELD_IMPLEMENTED false
  writeReg FEAT_EPAC_IMPLEMENTED false
  writeReg FEAT_NV_IMPLEMENTED true
  writeReg FEAT_PACIMP_IMPLEMENTED false
  writeReg FEAT_PACQARMA3_IMPLEMENTED false
  writeReg FEAT_PACQARMA5_IMPLEMENTED true
  writeReg FEAT_CNTSC_IMPLEMENTED true
  writeReg FEAT_NV2_IMPLEMENTED true
  writeReg FEAT_RNG_IMPLEMENTED true
  writeReg FEAT_LPA2_IMPLEMENTED true
  writeReg FEAT_LS64_IMPLEMENTED true
  writeReg FEAT_LS64_ACCDATA_IMPLEMENTED true
  writeReg FEAT_LS64_V_IMPLEMENTED true
  writeReg FEAT_MTE3_IMPLEMENTED true
  writeReg FEAT_PAN3_IMPLEMENTED true
  writeReg FEAT_WFxT_IMPLEMENTED true
  writeReg FEAT_PMUv3_TH_IMPLEMENTED true
  writeReg FEAT_SCTLR2_IMPLEMENTED true
  writeReg FEAT_TCR2_IMPLEMENTED true
  writeReg FEAT_CLRBHB_IMPLEMENTED true
  writeReg FEAT_MTE4_IMPLEMENTED true
  writeReg FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED true
  writeReg FEAT_MTE_PERM_IMPLEMENTED true
  writeReg FEAT_MTE_STORE_ONLY_IMPLEMENTED true
  writeReg FEAT_S1PIE_IMPLEMENTED true
  writeReg FEAT_S1POE_IMPLEMENTED true
  writeReg FEAT_S2PIE_IMPLEMENTED true
  writeReg FEAT_S2POE_IMPLEMENTED true
  writeReg FEAT_THE_IMPLEMENTED true
  writeReg FEAT_BRBE_IMPLEMENTED true
  writeReg FEAT_RME_IMPLEMENTED true
  writeReg FEAT_SME_IMPLEMENTED true
  writeReg FEAT_SME_FA64_IMPLEMENTED true
  writeReg FEAT_BRBEv1p1_IMPLEMENTED true
  writeReg FEAT_D128_IMPLEMENTED true
  writeReg FEAT_LSE128_IMPLEMENTED true
  writeReg FEAT_LVA3_IMPLEMENTED true
  writeReg FEAT_SYSINSTR128_IMPLEMENTED true
  writeReg FEAT_SYSREG128_IMPLEMENTED true
  writeReg NUM_PMU_COUNTERS 31
  writeReg NUM_BRBE_RECORDS 64
  writeReg __apply_effective_shareability true
  writeReg __cpy_mops_option_a_supported true
  writeReg __cpyf_mops_option_a_supported true
  writeReg __empam_force_ns_RAO false
  writeReg __empam_force_ns_implemented false
  writeReg __empam_sdeflt_implemented false
  writeReg __empam_tidr_implemented false
  writeReg __feat_rpres true
  writeReg __has_sme_priority_control true
  writeReg __isb_is_branch true
  writeReg __mpam_frac CFG_MPAM_frac_none
  writeReg __mpam_major CFG_MPAM_none
  writeReg __mte_implemented 0b0010#4
  writeReg __set_mops_option_a_supported true
  writeReg __setg_mops_option_a_supported true
  writeReg __sme_only false
  writeReg __block_bbm_implemented (BitVec.toNat 0x2#4)
  writeReg __has_sve_extended_bf16 2
  writeReg __max_implemented_smeveclen 512
  writeReg __max_implemented_sveveclen 2048
  writeReg __supported_pa_size 56
  writeReg __GIC_Pending none
  (initialize_registers ())

end ArmSailSimd.Functions
