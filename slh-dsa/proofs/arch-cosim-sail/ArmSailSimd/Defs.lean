import Sail
open PreSail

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

abbrev bit := (BitVec 1)

abbrev bits k_n := (BitVec k_n)

/-- Type quantifiers: k_a : Type -/
inductive option (k_a : Type) where
  | Some (_ : k_a)
  | None (_ : Unit)
  deriving Inhabited, BEq, Repr
  open option

inductive exception where
  | Error_Undefined (_ : Unit)
  | Error_See (_ : String)
  | Error_ImplementationDefined (_ : String)
  | Error_ReservedEncoding (_ : Unit)
  | Error_ExceptionTaken (_ : Unit)
  | Error_Unpredictable (_ : Unit)
  | Error_ConstrainedUnpredictable (_ : Unit)
  | Error_SError (_ : Bool)
  deriving Inhabited, BEq, Repr
  open exception

abbrev is_VL (k_vl : Int) : Bool := List.elem k_vl [128, 256, 512, 1024, 2048]

abbrev is_PL (k_pl : Int) : Bool := List.elem k_pl [16, 32, 64, 128, 256]

inductive Feature where | FEAT_AA32EL0 | FEAT_AA32EL1 | FEAT_AA32EL2 | FEAT_AA32EL3 | FEAT_AA64EL0 | FEAT_AA64EL1 | FEAT_AA64EL2 | FEAT_AA64EL3 | FEAT_EL0 | FEAT_EL1 | FEAT_EL2 | FEAT_EL3 | FEAT_AES | FEAT_AdvSIMD | FEAT_CSV2_1p1 | FEAT_CSV2_1p2 | FEAT_CSV2_2 | FEAT_CSV2_3 | FEAT_DoubleLock | FEAT_ETMv4 | FEAT_ETMv4p1 | FEAT_ETMv4p2 | FEAT_ETMv4p3 | FEAT_ETMv4p4 | FEAT_ETMv4p5 | FEAT_ETMv4p6 | FEAT_ETS2 | FEAT_FP | FEAT_GICv3 | FEAT_GICv3_LEGACY | FEAT_GICv3_TDIR | FEAT_GICv3p1 | FEAT_GICv4 | FEAT_GICv4p1 | FEAT_IVIPT | FEAT_PCSRv8 | FEAT_PMULL | FEAT_PMUv3 | FEAT_PMUv3_EXT | FEAT_PMUv3_EXT32 | FEAT_SHA1 | FEAT_SHA256 | FEAT_TRC_EXT | FEAT_TRC_SR | FEAT_nTLBPA | FEAT_CRC32 | FEAT_Debugv8p1 | FEAT_HAFDBS | FEAT_HPDS | FEAT_LOR | FEAT_LSE | FEAT_PAN | FEAT_PMUv3p1 | FEAT_RDM | FEAT_VHE | FEAT_VMID16 | FEAT_AA32BF16 | FEAT_AA32HPD | FEAT_AA32I8MM | FEAT_ASMv8p2 | FEAT_DPB | FEAT_Debugv8p2 | FEAT_EDHSR | FEAT_F32MM | FEAT_F64MM | FEAT_FP16 | FEAT_HPDS2 | FEAT_I8MM | FEAT_IESB | FEAT_LPA | FEAT_LSMAOC | FEAT_LVA | FEAT_MPAM | FEAT_PAN2 | FEAT_PCSRv8p2 | FEAT_RAS | FEAT_SHA3 | FEAT_SHA512 | FEAT_SM3 | FEAT_SM4 | FEAT_SPE | FEAT_SVE | FEAT_TTCNP | FEAT_UAO | FEAT_VPIPT | FEAT_XNX | FEAT_CCIDX | FEAT_CONSTPACFIELD | FEAT_EPAC | FEAT_FCMA | FEAT_FPAC | FEAT_FPACCOMBINE | FEAT_JSCVT | FEAT_LRCPC | FEAT_NV | FEAT_PACIMP | FEAT_PACQARMA3 | FEAT_PACQARMA5 | FEAT_PAuth | FEAT_SPEv1p1 | FEAT_AMUv1 | FEAT_BBM | FEAT_CNTSC | FEAT_DIT | FEAT_Debugv8p4 | FEAT_DotProd | FEAT_DoubleFault | FEAT_FHM | FEAT_FlagM | FEAT_IDST | FEAT_LRCPC2 | FEAT_LSE2 | FEAT_NV2 | FEAT_PMUv3p4 | FEAT_RASSAv1p1 | FEAT_RASv1p1 | FEAT_S2FWB | FEAT_SEL2 | FEAT_TLBIOS | FEAT_TLBIRANGE | FEAT_TRF | FEAT_TTL | FEAT_TTST | FEAT_BTI | FEAT_CSV2 | FEAT_CSV3 | FEAT_DPB2 | FEAT_E0PD | FEAT_EVT | FEAT_ExS | FEAT_FRINTTS | FEAT_FlagM2 | FEAT_GTG | FEAT_MTE | FEAT_MTE2 | FEAT_PMUv3p5 | FEAT_RNG | FEAT_RNG_TRAP | FEAT_SB | FEAT_SPECRES | FEAT_SSBS | FEAT_SSBS2 | FEAT_AMUv1p1 | FEAT_BF16 | FEAT_DGH | FEAT_ECV | FEAT_FGT | FEAT_HPMN0 | FEAT_MPAMv0p1 | FEAT_MPAMv1p1 | FEAT_MTPMU | FEAT_PAuth2 | FEAT_TWED | FEAT_AFP | FEAT_EBF16 | FEAT_HCX | FEAT_LPA2 | FEAT_LS64 | FEAT_LS64_ACCDATA | FEAT_LS64_V | FEAT_MTE3 | FEAT_PAN3 | FEAT_PMUv3p7 | FEAT_RPRES | FEAT_SPEv1p2 | FEAT_WFxT | FEAT_XS | FEAT_CMOW | FEAT_Debugv8p8 | FEAT_GICv3_NMI | FEAT_HBC | FEAT_MOPS | FEAT_NMI | FEAT_PMUv3_EXT64 | FEAT_PMUv3_TH | FEAT_PMUv3p8 | FEAT_SCTLR2 | FEAT_SPEv1p3 | FEAT_TCR2 | FEAT_TIDCP1 | FEAT_ADERR | FEAT_AIE | FEAT_ANERR | FEAT_CLRBHB | FEAT_CSSC | FEAT_Debugv8p9 | FEAT_DoubleFault2 | FEAT_ECBHB | FEAT_FGT2 | FEAT_HAFT | FEAT_LRCPC3 | FEAT_MTE4 | FEAT_MTE_ASYM_FAULT | FEAT_MTE_ASYNC | FEAT_MTE_CANONICAL_TAGS | FEAT_MTE_NO_ADDRESS_TAGS | FEAT_MTE_PERM | FEAT_MTE_STORE_ONLY | FEAT_MTE_TAGGED_FAR | FEAT_PCSRv8p9 | FEAT_PFAR | FEAT_PMUv3_EDGE | FEAT_PMUv3_ICNTR | FEAT_PMUv3_SS | FEAT_PMUv3p9 | FEAT_PRFMSLC | FEAT_RASSAv2 | FEAT_RASv2 | FEAT_RPRFM | FEAT_S1PIE | FEAT_S1POE | FEAT_S2PIE | FEAT_S2POE | FEAT_SPECRES2 | FEAT_SPE_CRR | FEAT_SPE_FDS | FEAT_SPEv1p4 | FEAT_SPMU | FEAT_THE | FEAT_DoPD | FEAT_ETE | FEAT_SVE2 | FEAT_SVE_AES | FEAT_SVE_BitPerm | FEAT_SVE_PMULL128 | FEAT_SVE_SHA3 | FEAT_SVE_SM4 | FEAT_TME | FEAT_TRBE | FEAT_ETEv1p1 | FEAT_BRBE | FEAT_ETEv1p2 | FEAT_RME | FEAT_SME | FEAT_SME_F64F64 | FEAT_SME_FA64 | FEAT_SME_I16I64 | FEAT_BRBEv1p1 | FEAT_MEC | FEAT_SME2 | FEAT_ABLE | FEAT_CHK | FEAT_D128 | FEAT_EBEP | FEAT_ETEv1p3 | FEAT_GCS | FEAT_ITE | FEAT_LSE128 | FEAT_LVA3 | FEAT_SEBEP | FEAT_SME2p1 | FEAT_SME_F16F16 | FEAT_SVE2p1 | FEAT_SVE_B16B16 | FEAT_SYSINSTR128 | FEAT_SYSREG128 | FEAT_TRBE_EXT | FEAT_TRBE_MPAM
  deriving BEq, Inhabited, Repr
  open Feature

inductive ArchVersion where | v8Ap0 | v8Ap1 | v8Ap2 | v8Ap3 | v8Ap4 | v8Ap5 | v8Ap6 | v8Ap7 | v8Ap8 | v8Ap9 | v9Ap0 | v9Ap1 | v9Ap2 | v9Ap3 | v9Ap4
  deriving BEq, Inhabited, Repr
  open ArchVersion

abbrev SCRType := (BitVec 64)

abbrev SCTLRType := (BitVec 64)

abbrev ESRType := (BitVec 64)

abbrev FPCRType := (BitVec 64)

abbrev BRBSRCType := (BitVec 64)

abbrev BRBTGTType := (BitVec 64)

abbrev BRBINFType := (BitVec 64)

inductive Signal where | Signal_Low | Signal_High
  deriving BEq, Inhabited, Repr
  open Signal

inductive SecurityState where | SS_NonSecure | SS_Root | SS_Realm | SS_Secure
  deriving BEq, Inhabited, Repr
  open SecurityState

structure ProcState where
  N : (BitVec 1)
  Z : (BitVec 1)
  C : (BitVec 1)
  V : (BitVec 1)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  EXLOCK : (BitVec 1)
  PAN : (BitVec 1)
  UAO : (BitVec 1)
  DIT : (BitVec 1)
  TCO : (BitVec 1)
  PM : (BitVec 1)
  PPEND : (BitVec 1)
  BTYPE : (BitVec 2)
  ZA : (BitVec 1)
  SM : (BitVec 1)
  ALLINT : (BitVec 1)
  SS : (BitVec 1)
  IL : (BitVec 1)
  EL : (BitVec 2)
  nRW : (BitVec 1)
  SP : (BitVec 1)
  Q : (BitVec 1)
  GE : (BitVec 4)
  SSBS : (BitVec 1)
  IT : (BitVec 8)
  J : (BitVec 1)
  T : (BitVec 1)
  E : (BitVec 1)
  M : (BitVec 5)
  deriving BEq, Inhabited, Repr

inductive InstrSet where | InstrSet_A64 | InstrSet_A32 | InstrSet_T32
  deriving BEq, Inhabited, Repr
  open InstrSet

inductive ExceptionalOccurrenceTargetState where | AArch32_NonDebugState | AArch64_NonDebugState | DebugState
  deriving BEq, Inhabited, Repr
  open ExceptionalOccurrenceTargetState

inductive PASpace where | PAS_NonSecure | PAS_Secure | PAS_Root | PAS_Realm
  deriving BEq, Inhabited, Repr
  open PASpace

structure FullAddress where
  paspace : PASpace
  address : (BitVec 56)
  deriving BEq, Inhabited, Repr

inductive Unpredictable where | Unpredictable_VMSR | Unpredictable_WBOVERLAPLD | Unpredictable_WBOVERLAPST | Unpredictable_LDPOVERLAP | Unpredictable_BASEOVERLAP | Unpredictable_DATAOVERLAP | Unpredictable_DEVPAGE2 | Unpredictable_INSTRDEVICE | Unpredictable_RESCPACR | Unpredictable_RESMAIR | Unpredictable_S1CTAGGED | Unpredictable_S2RESMEMATTR | Unpredictable_RESTEXCB | Unpredictable_RESPRRR | Unpredictable_RESDACR | Unpredictable_RESVTCRS | Unpredictable_RESTnSZ | Unpredictable_RESTCF | Unpredictable_DEVICETAGSTORE | Unpredictable_OORTnSZ | Unpredictable_LARGEIPA | Unpredictable_ESRCONDPASS | Unpredictable_ILZEROIT | Unpredictable_ILZEROT | Unpredictable_BPVECTORCATCHPRI | Unpredictable_VCMATCHHALF | Unpredictable_VCMATCHDAPA | Unpredictable_WPMASKANDBAS | Unpredictable_WPBASCONTIGUOUS | Unpredictable_RESWPMASK | Unpredictable_WPMASKEDBITS | Unpredictable_RESBPWPCTRL | Unpredictable_BPNOTIMPL | Unpredictable_RESBPTYPE | Unpredictable_RESMDSELR | Unpredictable_BPNOTCTXCMP | Unpredictable_BPMATCHHALF | Unpredictable_BPMISMATCHHALF | Unpredictable_BPLINKINGDISABLED | Unpredictable_RESBPMASK | Unpredictable_BPMASK | Unpredictable_BPMASKEDBITS | Unpredictable_BPLINKEDADDRMATCH | Unpredictable_RESTARTALIGNPC | Unpredictable_RESTARTZEROUPPERPC | Unpredictable_ZEROUPPER | Unpredictable_ERETZEROUPPERPC | Unpredictable_A32FORCEALIGNPC | Unpredictable_SMD | Unpredictable_NONFAULT | Unpredictable_SVEZEROUPPER | Unpredictable_SVELDNFDATA | Unpredictable_SVELDNFZERO | Unpredictable_CHECKSPNONEACTIVE | Unpredictable_SMEZEROUPPER | Unpredictable_NVNV1 | Unpredictable_Shareability | Unpredictable_AFUPDATE | Unpredictable_DBUPDATE | Unpredictable_IESBinDebug | Unpredictable_BADPMSFCR | Unpredictable_ZEROBTYPE | Unpredictable_EL2TIMESTAMP | Unpredictable_EL1TIMESTAMP | Unpredictable_RESERVEDNSxB | Unpredictable_WFxTDEBUG | Unpredictable_LS64UNSUPPORTED | Unpredictable_MISALIGNEDATOMIC | Unpredictable_CLEARERRITEZERO | Unpredictable_ALUEXCEPTIONRETURN | Unpredictable_IGNORETRAPINDEBUG | Unpredictable_DBGxVR_RESS | Unpredictable_PMUEVENTCOUNTER | Unpredictable_PMSCR_PCT | Unpredictable_CounterReservedForEL2 | Unpredictable_BRBFILTRATE | Unpredictable_MOPSOVERLAP31 | Unpredictable_STOREONLYTAGCHECKEDCAS | Unpredictable_RESTC
  deriving BEq, Inhabited, Repr
  open Unpredictable

inductive Constraint where | Constraint_NONE | Constraint_UNKNOWN | Constraint_UNDEF | Constraint_UNDEFEL0 | Constraint_NOP | Constraint_TRUE | Constraint_FALSE | Constraint_DISABLED | Constraint_UNCOND | Constraint_COND | Constraint_ADDITIONAL_DECODE | Constraint_WBSUPPRESS | Constraint_FAULT | Constraint_LIMITED_ATOMICITY | Constraint_NVNV1_00 | Constraint_NVNV1_01 | Constraint_NVNV1_11 | Constraint_EL1TIMESTAMP | Constraint_EL2TIMESTAMP | Constraint_OSH | Constraint_ISH | Constraint_NSH | Constraint_NC | Constraint_WT | Constraint_WB | Constraint_FORCE | Constraint_FORCENOSLCHECK | Constraint_MAPTOALLOCATED | Constraint_PMSCR_PCT_VIRT
  deriving BEq, Inhabited, Repr
  open Constraint

inductive FPExc where | FPExc_InvalidOp | FPExc_DivideByZero | FPExc_Overflow | FPExc_Underflow | FPExc_Inexact | FPExc_InputDenorm
  deriving BEq, Inhabited, Repr
  open FPExc

inductive FPRounding where | FPRounding_TIEEVEN | FPRounding_POSINF | FPRounding_NEGINF | FPRounding_ZERO | FPRounding_TIEAWAY | FPRounding_ODD
  deriving BEq, Inhabited, Repr
  open FPRounding

inductive FPType where | FPType_Zero | FPType_Denormal | FPType_Nonzero | FPType_Infinity | FPType_QNaN | FPType_SNaN
  deriving BEq, Inhabited, Repr
  open FPType

inductive BranchType where | BranchType_DIRCALL | BranchType_INDCALL | BranchType_ERET | BranchType_DBGEXIT | BranchType_RET | BranchType_DIR | BranchType_INDIR | BranchType_EXCEPTION | BranchType_TMFAIL | BranchType_RESET | BranchType_UNKNOWN
  deriving BEq, Inhabited, Repr
  open BranchType

inductive InterruptID where | InterruptID_PMUIRQ | InterruptID_COMMIRQ | InterruptID_CTIIRQ | InterruptID_COMMRX | InterruptID_COMMTX | InterruptID_CNTP | InterruptID_CNTHP | InterruptID_CNTHPS | InterruptID_CNTPS | InterruptID_CNTV | InterruptID_CNTHV | InterruptID_CNTHVS | InterruptID_PMBIRQ
  deriving BEq, Inhabited, Repr
  open InterruptID

inductive Exception where | Exception_Uncategorized | Exception_WFxTrap | Exception_CP15RTTrap | Exception_CP15RRTTrap | Exception_CP14RTTrap | Exception_CP14DTTrap | Exception_CP14RRTTrap | Exception_AdvSIMDFPAccessTrap | Exception_FPIDTrap | Exception_LDST64BTrap | Exception_PACTrap | Exception_IllegalState | Exception_SupervisorCall | Exception_HypervisorCall | Exception_MonitorCall | Exception_SystemRegisterTrap | Exception_ERetTrap | Exception_InstructionAbort | Exception_PCAlignment | Exception_DataAbort | Exception_NV2DataAbort | Exception_PACFail | Exception_SPAlignment | Exception_FPTrappedException | Exception_SError | Exception_Breakpoint | Exception_SoftwareStep | Exception_Watchpoint | Exception_NV2Watchpoint | Exception_SoftwareBreakpoint | Exception_VectorCatch | Exception_IRQ | Exception_SVEAccessTrap | Exception_SMEAccessTrap | Exception_TSTARTAccessTrap | Exception_GPC | Exception_BranchTarget | Exception_MemCpyMemSet | Exception_GCSFail | Exception_SystemRegister128Trap | Exception_FIQ
  deriving BEq, Inhabited, Repr
  open Exception

structure ExceptionRecord where
  exceptype : Exception
  syndrome : (BitVec 25)
  syndrome2 : (BitVec 24)
  paddress : FullAddress
  vaddress : (BitVec 64)
  ipavalid : Bool
  pavalid : Bool
  NS : (BitVec 1)
  ipaddress : (BitVec 56)
  trappedsyscallinst : Bool
  deriving BEq, Inhabited, Repr

abbrev MAX_VL  : Int := 2048

abbrev MAX_PL  : Int := 256

inductive SMEExceptionType where | SMEExceptionType_AccessTrap | SMEExceptionType_Streaming | SMEExceptionType_NotStreaming | SMEExceptionType_InactiveZA | SMEExceptionType_InaccessibleZT0
  deriving BEq, Inhabited, Repr
  open SMEExceptionType

abbrev FPCR_Type := (BitVec 64)

abbrev FPSR_Type := (BitVec 64)

abbrev ICC_PMR_EL1_Type := (BitVec 64)

structure TMState where
  depth : Int
  Rt : Int
  nPC : (BitVec 64)
  X : (Vector (BitVec 64) 31)
  Z : (Vector (BitVec 2048) 32)
  P : (Vector (BitVec 256) 16)
  FFR : (BitVec 256)
  SP : (BitVec 64)
  FPCR : (BitVec 64)
  FPSR : (BitVec 64)
  ICC_PMR_EL1 : (BitVec 64)
  GCSPR_ELx : (BitVec 64)
  nzcv : (BitVec 4)
  D : (BitVec 1)
  A : (BitVec 1)
  I : (BitVec 1)
  F : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive TMFailure where | TMFailure_CNCL | TMFailure_DBG | TMFailure_ERR | TMFailure_NEST | TMFailure_SIZE | TMFailure_MEM | TMFailure_TRIVIAL | TMFailure_IMP
  deriving BEq, Inhabited, Repr
  open TMFailure

inductive OpType where | OpType_Load | OpType_Store | OpType_LoadAtomic | OpType_Branch | OpType_Other
  deriving BEq, Inhabited, Repr
  open OpType

inductive FPConvOp where | FPConvOp_CVT_FtoI | FPConvOp_CVT_ItoF | FPConvOp_MOV_FtoI | FPConvOp_MOV_ItoF | FPConvOp_CVT_FtoI_JS
  deriving BEq, Inhabited, Repr
  open FPConvOp

inductive LogicalOp where | LogicalOp_AND | LogicalOp_EOR | LogicalOp_ORR
  deriving BEq, Inhabited, Repr
  open LogicalOp

inductive VBitOp where | VBitOp_VBIF | VBitOp_VBIT | VBitOp_VBSL | VBitOp_VEOR
  deriving BEq, Inhabited, Repr
  open VBitOp

inductive CrossTriggerIn where | CrossTriggerIn_CrossHalt | CrossTriggerIn_PMUOverflow | CrossTriggerIn_RSVD2 | CrossTriggerIn_RSVD3 | CrossTriggerIn_TraceExtOut0 | CrossTriggerIn_TraceExtOut1 | CrossTriggerIn_TraceExtOut2 | CrossTriggerIn_TraceExtOut3
  deriving BEq, Inhabited, Repr
  open CrossTriggerIn

inductive __InstrEnc where | __A64 | __A32 | __T16 | __T32
  deriving BEq, Inhabited, Repr
  open __InstrEnc

abbrev HCR_EL2_Type := (BitVec 64)

abbrev SCR_EL3_Type := (BitVec 64)

abbrev SCR_Type := (BitVec 32)

abbrev FPSCR_Type := (BitVec 32)

abbrev CTR_EL0_Type := (BitVec 64)

abbrev HDCR_Type := (BitVec 32)

abbrev MDCR_EL2_Type := (BitVec 64)

abbrev EDSCR_Type := (BitVec 32)

abbrev MDCCSR_EL0_Type := (BitVec 64)

abbrev PMCNTENCLR_EL0_Type := (BitVec 64)

abbrev PMCNTENCLR_Type := (BitVec 32)

abbrev PMCR_EL0_Type := (BitVec 64)

abbrev PMCR_Type := (BitVec 32)

abbrev PMINTENCLR_EL1_Type := (BitVec 64)

abbrev PMINTENCLR_Type := (BitVec 32)

abbrev PMOVSCLR_EL0_Type := (BitVec 64)

abbrev PMOVSR_Type := (BitVec 32)

abbrev MDCR_EL3_Type := (BitVec 64)

abbrev PMCCFILTR_EL0_Type := (BitVec 64)

abbrev PMCCFILTR_Type := (BitVec 32)

abbrev PMCNTENSET_EL0_Type := (BitVec 64)

abbrev PMCNTENSET_Type := (BitVec 32)

abbrev PMEVTYPER_EL0_Type := (BitVec 64)

abbrev PMEVTYPER_Type := (BitVec 32)

abbrev PMICFILTR_EL0_Type := (BitVec 64)

abbrev SDCR_Type := (BitVec 32)

abbrev SDER32_EL2_Type := (BitVec 64)

abbrev SDER32_EL3_Type := (BitVec 64)

abbrev SDER_Type := (BitVec 32)

abbrev PMICNTR_EL0_Type := (BitVec 64)

abbrev PMOVSSET_EL0_Type := (BitVec 64)

abbrev BRBCR_EL1_Type := (BitVec 64)

abbrev BRBCR_EL2_Type := (BitVec 64)

abbrev BRBFCR_EL1_Type := (BitVec 64)

abbrev DLR_EL0_Type := (BitVec 64)

abbrev DLR_Type := (BitVec 32)

abbrev DSPSR_EL0_Type := (BitVec 64)

abbrev DSPSR_Type := (BitVec 32)

abbrev DSPSR2_Type := (BitVec 32)

abbrev TCR_EL1_Type := (BitVec 64)

abbrev TCR_EL2_Type := (BitVec 64)

abbrev TCR_EL3_Type := (BitVec 64)

abbrev BRBIDR0_EL1_Type := (BitVec 64)

abbrev PMSIDR_EL1_Type := (BitVec 64)

abbrev PMSCR_EL1_Type := (BitVec 64)

abbrev PMSCR_EL2_Type := (BitVec 64)

abbrev PMBLIMITR_EL1_Type := (BitVec 64)

abbrev PMBSR_EL1_Type := (BitVec 64)

abbrev ZCR_EL1_Type := (BitVec 64)

abbrev ZCR_EL2_Type := (BitVec 64)

abbrev ZCR_EL3_Type := (BitVec 64)

abbrev SMCR_EL1_Type := (BitVec 64)

abbrev SMCR_EL2_Type := (BitVec 64)

abbrev SMCR_EL3_Type := (BitVec 64)

abbrev GCSPR_EL0_Type := (BitVec 64)

abbrev GCSPR_EL1_Type := (BitVec 64)

abbrev GCSPR_EL2_Type := (BitVec 64)

abbrev GCSPR_EL3_Type := (BitVec 64)

abbrev CPACR_EL1_Type := (BitVec 64)

abbrev CPTR_EL2_Type := (BitVec 64)

abbrev CPTR_EL3_Type := (BitVec 64)

abbrev CPACR_Type := (BitVec 32)

abbrev HCPTR_Type := (BitVec 32)

abbrev NSACR_Type := (BitVec 32)

abbrev SP_EL0_Type := (BitVec 64)

abbrev SP_EL1_Type := (BitVec 64)

abbrev SP_EL2_Type := (BitVec 64)

abbrev SP_EL3_Type := (BitVec 64)

abbrev DBGOSDLR_Type := (BitVec 32)

abbrev OSDLR_EL1_Type := (BitVec 64)

abbrev DBGPRCR_EL1_Type := (BitVec 64)

abbrev DBGPRCR_Type := (BitVec 32)

abbrev GCSCR_EL1_Type := (BitVec 64)

abbrev GCSCR_EL2_Type := (BitVec 64)

abbrev GCSCR_EL3_Type := (BitVec 64)

abbrev HCR_Type := (BitVec 32)

abbrev HSCTLR_Type := (BitVec 32)

abbrev SCTLR_EL2_Type := (BitVec 64)

abbrev SCTLR_EL1_Type := (BitVec 64)

abbrev SCTLR_EL3_Type := (BitVec 64)

abbrev SCTLR_Type := (BitVec 32)

abbrev ESR_EL1_Type := (BitVec 64)

abbrev ESR_EL2_Type := (BitVec 64)

abbrev ESR_EL3_Type := (BitVec 64)

abbrev FAR_EL1_Type := (BitVec 64)

abbrev FAR_EL2_Type := (BitVec 64)

abbrev FAR_EL3_Type := (BitVec 64)

abbrev HPFAR_EL2_Type := (BitVec 64)

abbrev MFAR_EL3_Type := (BitVec 64)

abbrev PFAR_EL1_Type := (BitVec 64)

abbrev PFAR_EL2_Type := (BitVec 64)

abbrev ELR_EL1_Type := (BitVec 64)

abbrev ELR_EL2_Type := (BitVec 64)

abbrev ELR_EL3_Type := (BitVec 64)

abbrev SPSR_EL1_Type := (BitVec 64)

abbrev SPSR_EL2_Type := (BitVec 64)

abbrev SPSR_EL3_Type := (BitVec 64)

abbrev SPSR_abt_Type := (BitVec 64)

abbrev SPSR_fiq_Type := (BitVec 64)

abbrev SPSR_hyp_Type := (BitVec 32)

abbrev SPSR_irq_Type := (BitVec 64)

abbrev SPSR_mon_Type := (BitVec 32)

abbrev SPSR_svc_Type := (BitVec 32)

abbrev SPSR_und_Type := (BitVec 64)

abbrev EDECCR_Type := (BitVec 32)

abbrev OSECCR_EL1_Type := (BitVec 64)

abbrev EDESR_Type := (BitVec 32)

abbrev VBAR_EL1_Type := (BitVec 64)

abbrev VBAR_EL2_Type := (BitVec 64)

abbrev VBAR_EL3_Type := (BitVec 64)

abbrev VBAR_Type := (BitVec 32)

abbrev HDFAR_Type := (BitVec 32)

abbrev HIFAR_Type := (BitVec 32)

abbrev HPFAR_Type := (BitVec 32)

abbrev HSR_Type := (BitVec 32)

abbrev ELR_hyp_Type := (BitVec 32)

abbrev HVBAR_Type := (BitVec 32)

abbrev FPEXC32_EL2_Type := (BitVec 64)

abbrev FPEXC_Type := (BitVec 32)

inductive Register : Type where
  | _FPEXC
  | FPEXC32_EL2
  | _HVBAR
  | _ELR_hyp
  | _HSR
  | _HPFAR
  | _HIFAR
  | _HDFAR
  | __GIC_Pending
  | VBAR_S
  | _VBAR_NS
  | VBAR_EL3
  | VBAR_EL2
  | VBAR_EL1
  | EDESR
  | _EDECCR
  | OSECCR_EL1
  | SPSR_und
  | _SPSR_svc
  | SPSR_mon
  | SPSR_irq
  | _SPSR_hyp
  | SPSR_fiq
  | SPSR_abt
  | SPSR_EL3
  | SPSR_EL2
  | SPSR_EL1
  | ELR_EL3
  | ELR_EL2
  | ELR_EL1
  | PFAR_EL2
  | PFAR_EL1
  | MFAR_EL3
  | HPFAR_EL2
  | FAR_EL3
  | FAR_EL2
  | FAR_EL1
  | ESR_EL3
  | ESR_EL2
  | ESR_EL1
  | SCTLR_S
  | _SCTLR_NS
  | SCTLR_EL3
  | SCTLR_EL1
  | _HSCTLR
  | SCTLR_EL2
  | _HCR
  | GCSCR_EL3
  | GCSCR_EL2
  | GCSCR_EL1
  | _DBGPRCR
  | DBGPRCR_EL1
  | _DBGOSDLR
  | OSDLR_EL1
  | SP_EL3
  | SP_EL2
  | SP_EL1
  | SP_EL0
  | NSACR
  | _HCPTR
  | _CPACR
  | CPTR_EL3
  | CPTR_EL2
  | CPACR_EL1
  | GCSPR_EL3
  | GCSPR_EL2
  | GCSPR_EL1
  | GCSPR_EL0
  | SMCR_EL3
  | SMCR_EL2
  | SMCR_EL1
  | ZCR_EL3
  | ZCR_EL2
  | ZCR_EL1
  | PMBSR_EL1
  | PMBLIMITR_EL1
  | PMSCR_EL2
  | PMSCR_EL1
  | SPESampleAddressValid
  | SPESampleAddress
  | PMSIDR_EL1
  | Records_TGT
  | Records_SRC
  | Records_INF
  | BRBIDR0_EL1
  | TCR_EL3
  | TCR_EL2
  | TCR_EL1
  | _DSPSR2
  | _DSPSR
  | DSPSR_EL0
  | _DLR
  | DLR_EL0
  | BRBFCR_EL1
  | BRBCR_EL2
  | BRBCR_EL1
  | PMOVSSET_EL0
  | PMICNTR_EL0
  | _SDER
  | _SDER32_EL3
  | SDER32_EL2
  | SDCR
  | PMICFILTR_EL0
  | _PMEVTYPER
  | PMEVTYPER_EL0
  | _PMCNTENSET
  | PMCNTENSET_EL0
  | _PMCCFILTR
  | PMCCFILTR_EL0
  | MDCR_EL3
  | _PMOVSR
  | PMOVSCLR_EL0
  | _PMINTENCLR
  | PMINTENCLR_EL1
  | _PMCR
  | PMCR_EL0
  | _PMCNTENCLR
  | PMCNTENCLR_EL0
  | _EDSCR
  | MDCCSR_EL0
  | _HDCR
  | MDCR_EL2
  | __supported_pa_size
  | __max_implemented_sveveclen
  | __max_implemented_smeveclen
  | __has_sve_extended_bf16
  | __block_bbm_implemented
  | CTR_EL0
  | _FPSCR
  | __sme_only
  | __setg_mops_option_a_supported
  | __set_mops_option_a_supported
  | __mte_implemented
  | __mpam_major
  | __mpam_frac
  | __isb_is_branch
  | __has_sme_priority_control
  | __feat_rpres
  | __empam_tidr_implemented
  | __empam_sdeflt_implemented
  | __empam_force_ns_implemented
  | __empam_force_ns_RAO
  | __cpyf_mops_option_a_supported
  | __cpy_mops_option_a_supported
  | __apply_effective_shareability
  | SCR
  | SCR_EL3
  | HCR_EL2
  | LR_mon
  | SP_mon
  | __highest_el_aarch32
  | __BranchTaken
  | Branchtypetaken
  | __currentCond
  | __ThisInstrEnc
  | RTPIDEN
  | RLPIDEN
  | SPNIDEN
  | SPIDEN
  | NIDEN
  | DBGEN
  | __last_branch_valid
  | __last_cycle_count
  | SPESampleEvents
  | SPESampleSubclass
  | SPESampleClass
  | SPESampleOpType
  | SPESamplePreviousBranchAddressValid
  | SPESamplePreviousBranchAddress
  | SPESampleInFlight
  | TSTATE
  | ICC_PMR_EL1
  | FPSR
  | FPCR
  | _ZA
  | _FFR
  | _P
  | _Z
  | _PC
  | R30
  | R29
  | R28
  | R27
  | R26
  | R25
  | R24
  | R23
  | R22
  | R21
  | R20
  | R19
  | R18
  | R17
  | R16
  | R15
  | R14
  | R13
  | R12
  | R11
  | R10
  | R9
  | R8
  | R7
  | R6
  | R5
  | R4
  | R3
  | R2
  | R1
  | R0
  | PSTATE
  | PMUEventAccumulator
  | __cycle_count
  | NUM_BRBE_RECORDS
  | NUM_PMU_COUNTERS
  | FeatureImpl
  | FEAT_SYSREG128_IMPLEMENTED
  | FEAT_SYSINSTR128_IMPLEMENTED
  | FEAT_LVA3_IMPLEMENTED
  | FEAT_LSE128_IMPLEMENTED
  | FEAT_D128_IMPLEMENTED
  | FEAT_BRBEv1p1_IMPLEMENTED
  | FEAT_SME_FA64_IMPLEMENTED
  | FEAT_SME_IMPLEMENTED
  | FEAT_RME_IMPLEMENTED
  | FEAT_BRBE_IMPLEMENTED
  | FEAT_THE_IMPLEMENTED
  | FEAT_S2POE_IMPLEMENTED
  | FEAT_S2PIE_IMPLEMENTED
  | FEAT_S1POE_IMPLEMENTED
  | FEAT_S1PIE_IMPLEMENTED
  | FEAT_MTE_STORE_ONLY_IMPLEMENTED
  | FEAT_MTE_PERM_IMPLEMENTED
  | FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED
  | FEAT_MTE4_IMPLEMENTED
  | FEAT_CLRBHB_IMPLEMENTED
  | FEAT_TCR2_IMPLEMENTED
  | FEAT_SCTLR2_IMPLEMENTED
  | FEAT_PMUv3_TH_IMPLEMENTED
  | FEAT_WFxT_IMPLEMENTED
  | FEAT_PAN3_IMPLEMENTED
  | FEAT_MTE3_IMPLEMENTED
  | FEAT_LS64_V_IMPLEMENTED
  | FEAT_LS64_ACCDATA_IMPLEMENTED
  | FEAT_LS64_IMPLEMENTED
  | FEAT_LPA2_IMPLEMENTED
  | FEAT_RNG_IMPLEMENTED
  | FEAT_NV2_IMPLEMENTED
  | FEAT_CNTSC_IMPLEMENTED
  | FEAT_PACQARMA5_IMPLEMENTED
  | FEAT_PACQARMA3_IMPLEMENTED
  | FEAT_PACIMP_IMPLEMENTED
  | FEAT_NV_IMPLEMENTED
  | FEAT_EPAC_IMPLEMENTED
  | FEAT_CONSTPACFIELD_IMPLEMENTED
  | FEAT_SM4_IMPLEMENTED
  | FEAT_SM3_IMPLEMENTED
  | FEAT_SHA512_IMPLEMENTED
  | FEAT_SHA3_IMPLEMENTED
  | FEAT_MPAM_IMPLEMENTED
  | FEAT_FP16_IMPLEMENTED
  | FEAT_AA32HPD_IMPLEMENTED
  | FEAT_VMID16_IMPLEMENTED
  | FEAT_SHA256_IMPLEMENTED
  | FEAT_SHA1_IMPLEMENTED
  | FEAT_PMULL_IMPLEMENTED
  | FEAT_AES_IMPLEMENTED
  deriving DecidableEq, Hashable, Repr
open Register

abbrev RegisterType : Register → Type
  | ._FPEXC => (BitVec 32)
  | .FPEXC32_EL2 => (BitVec 64)
  | ._HVBAR => (BitVec 32)
  | ._ELR_hyp => (BitVec 32)
  | ._HSR => (BitVec 32)
  | ._HPFAR => (BitVec 32)
  | ._HIFAR => (BitVec 32)
  | ._HDFAR => (BitVec 32)
  | .__GIC_Pending => (Option InterruptID)
  | .VBAR_S => (BitVec 32)
  | ._VBAR_NS => (BitVec 32)
  | .VBAR_EL3 => (BitVec 64)
  | .VBAR_EL2 => (BitVec 64)
  | .VBAR_EL1 => (BitVec 64)
  | .EDESR => (BitVec 32)
  | ._EDECCR => (BitVec 32)
  | .OSECCR_EL1 => (BitVec 64)
  | .SPSR_und => (BitVec 64)
  | ._SPSR_svc => (BitVec 32)
  | .SPSR_mon => (BitVec 32)
  | .SPSR_irq => (BitVec 64)
  | ._SPSR_hyp => (BitVec 32)
  | .SPSR_fiq => (BitVec 64)
  | .SPSR_abt => (BitVec 64)
  | .SPSR_EL3 => (BitVec 64)
  | .SPSR_EL2 => (BitVec 64)
  | .SPSR_EL1 => (BitVec 64)
  | .ELR_EL3 => (BitVec 64)
  | .ELR_EL2 => (BitVec 64)
  | .ELR_EL1 => (BitVec 64)
  | .PFAR_EL2 => (BitVec 64)
  | .PFAR_EL1 => (BitVec 64)
  | .MFAR_EL3 => (BitVec 64)
  | .HPFAR_EL2 => (BitVec 64)
  | .FAR_EL3 => (BitVec 64)
  | .FAR_EL2 => (BitVec 64)
  | .FAR_EL1 => (BitVec 64)
  | .ESR_EL3 => (BitVec 64)
  | .ESR_EL2 => (BitVec 64)
  | .ESR_EL1 => (BitVec 64)
  | .SCTLR_S => (BitVec 32)
  | ._SCTLR_NS => (BitVec 32)
  | .SCTLR_EL3 => (BitVec 64)
  | .SCTLR_EL1 => (BitVec 64)
  | ._HSCTLR => (BitVec 32)
  | .SCTLR_EL2 => (BitVec 64)
  | ._HCR => (BitVec 32)
  | .GCSCR_EL3 => (BitVec 64)
  | .GCSCR_EL2 => (BitVec 64)
  | .GCSCR_EL1 => (BitVec 64)
  | ._DBGPRCR => (BitVec 32)
  | .DBGPRCR_EL1 => (BitVec 64)
  | ._DBGOSDLR => (BitVec 32)
  | .OSDLR_EL1 => (BitVec 64)
  | .SP_EL3 => (BitVec 64)
  | .SP_EL2 => (BitVec 64)
  | .SP_EL1 => (BitVec 64)
  | .SP_EL0 => (BitVec 64)
  | .NSACR => (BitVec 32)
  | ._HCPTR => (BitVec 32)
  | ._CPACR => (BitVec 32)
  | .CPTR_EL3 => (BitVec 64)
  | .CPTR_EL2 => (BitVec 64)
  | .CPACR_EL1 => (BitVec 64)
  | .GCSPR_EL3 => (BitVec 64)
  | .GCSPR_EL2 => (BitVec 64)
  | .GCSPR_EL1 => (BitVec 64)
  | .GCSPR_EL0 => (BitVec 64)
  | .SMCR_EL3 => (BitVec 64)
  | .SMCR_EL2 => (BitVec 64)
  | .SMCR_EL1 => (BitVec 64)
  | .ZCR_EL3 => (BitVec 64)
  | .ZCR_EL2 => (BitVec 64)
  | .ZCR_EL1 => (BitVec 64)
  | .PMBSR_EL1 => (BitVec 64)
  | .PMBLIMITR_EL1 => (BitVec 64)
  | .PMSCR_EL2 => (BitVec 64)
  | .PMSCR_EL1 => (BitVec 64)
  | .SPESampleAddressValid => (Vector Bool 32)
  | .SPESampleAddress => (Vector (BitVec 64) 32)
  | .PMSIDR_EL1 => (BitVec 64)
  | .Records_TGT => (Vector (BitVec 64) 64)
  | .Records_SRC => (Vector (BitVec 64) 64)
  | .Records_INF => (Vector (BitVec 64) 64)
  | .BRBIDR0_EL1 => (BitVec 64)
  | .TCR_EL3 => (BitVec 64)
  | .TCR_EL2 => (BitVec 64)
  | .TCR_EL1 => (BitVec 64)
  | ._DSPSR2 => (BitVec 32)
  | ._DSPSR => (BitVec 32)
  | .DSPSR_EL0 => (BitVec 64)
  | ._DLR => (BitVec 32)
  | .DLR_EL0 => (BitVec 64)
  | .BRBFCR_EL1 => (BitVec 64)
  | .BRBCR_EL2 => (BitVec 64)
  | .BRBCR_EL1 => (BitVec 64)
  | .PMOVSSET_EL0 => (BitVec 64)
  | .PMICNTR_EL0 => (BitVec 64)
  | ._SDER => (BitVec 32)
  | ._SDER32_EL3 => (BitVec 64)
  | .SDER32_EL2 => (BitVec 64)
  | .SDCR => (BitVec 32)
  | .PMICFILTR_EL0 => (BitVec 64)
  | ._PMEVTYPER => (Vector (BitVec 32) 31)
  | .PMEVTYPER_EL0 => (Vector (BitVec 64) 32)
  | ._PMCNTENSET => (BitVec 32)
  | .PMCNTENSET_EL0 => (BitVec 64)
  | ._PMCCFILTR => (BitVec 32)
  | .PMCCFILTR_EL0 => (BitVec 64)
  | .MDCR_EL3 => (BitVec 64)
  | ._PMOVSR => (BitVec 32)
  | .PMOVSCLR_EL0 => (BitVec 64)
  | ._PMINTENCLR => (BitVec 32)
  | .PMINTENCLR_EL1 => (BitVec 64)
  | ._PMCR => (BitVec 32)
  | .PMCR_EL0 => (BitVec 64)
  | ._PMCNTENCLR => (BitVec 32)
  | .PMCNTENCLR_EL0 => (BitVec 64)
  | ._EDSCR => (BitVec 32)
  | .MDCCSR_EL0 => (BitVec 64)
  | ._HDCR => (BitVec 32)
  | .MDCR_EL2 => (BitVec 64)
  | .__supported_pa_size => Int
  | .__max_implemented_sveveclen => Int
  | .__max_implemented_smeveclen => Int
  | .__has_sve_extended_bf16 => Int
  | .__block_bbm_implemented => Int
  | .CTR_EL0 => (BitVec 64)
  | ._FPSCR => (BitVec 32)
  | .__sme_only => Bool
  | .__setg_mops_option_a_supported => Bool
  | .__set_mops_option_a_supported => Bool
  | .__mte_implemented => (BitVec 4)
  | .__mpam_major => (BitVec 4)
  | .__mpam_frac => (BitVec 4)
  | .__isb_is_branch => Bool
  | .__has_sme_priority_control => Bool
  | .__feat_rpres => Bool
  | .__empam_tidr_implemented => Bool
  | .__empam_sdeflt_implemented => Bool
  | .__empam_force_ns_implemented => Bool
  | .__empam_force_ns_RAO => Bool
  | .__cpyf_mops_option_a_supported => Bool
  | .__cpy_mops_option_a_supported => Bool
  | .__apply_effective_shareability => Bool
  | .SCR => (BitVec 32)
  | .SCR_EL3 => (BitVec 64)
  | .HCR_EL2 => (BitVec 64)
  | .LR_mon => (BitVec 32)
  | .SP_mon => (BitVec 32)
  | .__highest_el_aarch32 => Bool
  | .__BranchTaken => Bool
  | .Branchtypetaken => BranchType
  | .__currentCond => (BitVec 4)
  | .__ThisInstrEnc => __InstrEnc
  | .RTPIDEN => Signal
  | .RLPIDEN => Signal
  | .SPNIDEN => Signal
  | .SPIDEN => Signal
  | .NIDEN => Signal
  | .DBGEN => Signal
  | .__last_branch_valid => Bool
  | .__last_cycle_count => Int
  | .SPESampleEvents => (BitVec 64)
  | .SPESampleSubclass => (BitVec 8)
  | .SPESampleClass => (BitVec 2)
  | .SPESampleOpType => OpType
  | .SPESamplePreviousBranchAddressValid => Bool
  | .SPESamplePreviousBranchAddress => (BitVec 64)
  | .SPESampleInFlight => Bool
  | .TSTATE => TMState
  | .ICC_PMR_EL1 => (BitVec 64)
  | .FPSR => (BitVec 64)
  | .FPCR => (BitVec 64)
  | ._ZA => (Vector (BitVec 2048) 256)
  | ._FFR => (BitVec 256)
  | ._P => (Vector (BitVec 256) 16)
  | ._Z => (Vector (BitVec 2048) 32)
  | ._PC => (BitVec 64)
  | .R30 => (BitVec 64)
  | .R29 => (BitVec 64)
  | .R28 => (BitVec 64)
  | .R27 => (BitVec 64)
  | .R26 => (BitVec 64)
  | .R25 => (BitVec 64)
  | .R24 => (BitVec 64)
  | .R23 => (BitVec 64)
  | .R22 => (BitVec 64)
  | .R21 => (BitVec 64)
  | .R20 => (BitVec 64)
  | .R19 => (BitVec 64)
  | .R18 => (BitVec 64)
  | .R17 => (BitVec 64)
  | .R16 => (BitVec 64)
  | .R15 => (BitVec 64)
  | .R14 => (BitVec 64)
  | .R13 => (BitVec 64)
  | .R12 => (BitVec 64)
  | .R11 => (BitVec 64)
  | .R10 => (BitVec 64)
  | .R9 => (BitVec 64)
  | .R8 => (BitVec 64)
  | .R7 => (BitVec 64)
  | .R6 => (BitVec 64)
  | .R5 => (BitVec 64)
  | .R4 => (BitVec 64)
  | .R3 => (BitVec 64)
  | .R2 => (BitVec 64)
  | .R1 => (BitVec 64)
  | .R0 => (BitVec 64)
  | .PSTATE => ProcState
  | .PMUEventAccumulator => (Vector Int 31)
  | .__cycle_count => Int
  | .NUM_BRBE_RECORDS => Int
  | .NUM_PMU_COUNTERS => Int
  | .FeatureImpl => (Vector Bool 259)
  | .FEAT_SYSREG128_IMPLEMENTED => Bool
  | .FEAT_SYSINSTR128_IMPLEMENTED => Bool
  | .FEAT_LVA3_IMPLEMENTED => Bool
  | .FEAT_LSE128_IMPLEMENTED => Bool
  | .FEAT_D128_IMPLEMENTED => Bool
  | .FEAT_BRBEv1p1_IMPLEMENTED => Bool
  | .FEAT_SME_FA64_IMPLEMENTED => Bool
  | .FEAT_SME_IMPLEMENTED => Bool
  | .FEAT_RME_IMPLEMENTED => Bool
  | .FEAT_BRBE_IMPLEMENTED => Bool
  | .FEAT_THE_IMPLEMENTED => Bool
  | .FEAT_S2POE_IMPLEMENTED => Bool
  | .FEAT_S2PIE_IMPLEMENTED => Bool
  | .FEAT_S1POE_IMPLEMENTED => Bool
  | .FEAT_S1PIE_IMPLEMENTED => Bool
  | .FEAT_MTE_STORE_ONLY_IMPLEMENTED => Bool
  | .FEAT_MTE_PERM_IMPLEMENTED => Bool
  | .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED => Bool
  | .FEAT_MTE4_IMPLEMENTED => Bool
  | .FEAT_CLRBHB_IMPLEMENTED => Bool
  | .FEAT_TCR2_IMPLEMENTED => Bool
  | .FEAT_SCTLR2_IMPLEMENTED => Bool
  | .FEAT_PMUv3_TH_IMPLEMENTED => Bool
  | .FEAT_WFxT_IMPLEMENTED => Bool
  | .FEAT_PAN3_IMPLEMENTED => Bool
  | .FEAT_MTE3_IMPLEMENTED => Bool
  | .FEAT_LS64_V_IMPLEMENTED => Bool
  | .FEAT_LS64_ACCDATA_IMPLEMENTED => Bool
  | .FEAT_LS64_IMPLEMENTED => Bool
  | .FEAT_LPA2_IMPLEMENTED => Bool
  | .FEAT_RNG_IMPLEMENTED => Bool
  | .FEAT_NV2_IMPLEMENTED => Bool
  | .FEAT_CNTSC_IMPLEMENTED => Bool
  | .FEAT_PACQARMA5_IMPLEMENTED => Bool
  | .FEAT_PACQARMA3_IMPLEMENTED => Bool
  | .FEAT_PACIMP_IMPLEMENTED => Bool
  | .FEAT_NV_IMPLEMENTED => Bool
  | .FEAT_EPAC_IMPLEMENTED => Bool
  | .FEAT_CONSTPACFIELD_IMPLEMENTED => Bool
  | .FEAT_SM4_IMPLEMENTED => Bool
  | .FEAT_SM3_IMPLEMENTED => Bool
  | .FEAT_SHA512_IMPLEMENTED => Bool
  | .FEAT_SHA3_IMPLEMENTED => Bool
  | .FEAT_MPAM_IMPLEMENTED => Bool
  | .FEAT_FP16_IMPLEMENTED => Bool
  | .FEAT_AA32HPD_IMPLEMENTED => Bool
  | .FEAT_VMID16_IMPLEMENTED => Bool
  | .FEAT_SHA256_IMPLEMENTED => Bool
  | .FEAT_SHA1_IMPLEMENTED => Bool
  | .FEAT_PMULL_IMPLEMENTED => Bool
  | .FEAT_AES_IMPLEMENTED => Bool



abbrev SailM := PreSailM RegisterType trivialChoiceSource exception
abbrev SailME := PreSailME RegisterType trivialChoiceSource exception



instance : Inhabited (RegisterRef RegisterType BranchType) where
  default := .Reg Branchtypetaken
instance : Inhabited (RegisterRef RegisterType OpType) where
  default := .Reg SPESampleOpType
instance : Inhabited (RegisterRef RegisterType ProcState) where
  default := .Reg PSTATE
instance : Inhabited (RegisterRef RegisterType Signal) where
  default := .Reg DBGEN
instance : Inhabited (RegisterRef RegisterType TMState) where
  default := .Reg TSTATE
instance : Inhabited (RegisterRef RegisterType __InstrEnc) where
  default := .Reg __ThisInstrEnc
instance : Inhabited (RegisterRef RegisterType (BitVec 2)) where
  default := .Reg SPESampleClass
instance : Inhabited (RegisterRef RegisterType (BitVec 256)) where
  default := .Reg _FFR
instance : Inhabited (RegisterRef RegisterType (BitVec 32)) where
  default := .Reg SP_mon
instance : Inhabited (RegisterRef RegisterType (BitVec 4)) where
  default := .Reg __currentCond
instance : Inhabited (RegisterRef RegisterType (BitVec 64)) where
  default := .Reg R0
instance : Inhabited (RegisterRef RegisterType (BitVec 8)) where
  default := .Reg SPESampleSubclass
instance : Inhabited (RegisterRef RegisterType Bool) where
  default := .Reg FEAT_AES_IMPLEMENTED
instance : Inhabited (RegisterRef RegisterType Int) where
  default := .Reg NUM_PMU_COUNTERS
instance : Inhabited (RegisterRef RegisterType (Option InterruptID)) where
  default := .Reg __GIC_Pending
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 256) 16)) where
  default := .Reg _P
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 2048) 256)) where
  default := .Reg _ZA
instance : Inhabited (RegisterRef RegisterType (Vector Bool 259)) where
  default := .Reg FeatureImpl
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 32) 31)) where
  default := .Reg _PMEVTYPER
instance : Inhabited (RegisterRef RegisterType (Vector Int 31)) where
  default := .Reg PMUEventAccumulator
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 2048) 32)) where
  default := .Reg _Z
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 64) 32)) where
  default := .Reg PMEVTYPER_EL0
instance : Inhabited (RegisterRef RegisterType (Vector Bool 32)) where
  default := .Reg SPESampleAddressValid
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 64) 64)) where
  default := .Reg Records_INF