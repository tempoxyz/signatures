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

namespace Armv9Bridge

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

abbrev vector_length := Int

abbrev CPACR_EL1_Type := (BitVec 64)

abbrev CPTR_EL2_Type := (BitVec 64)

abbrev CPTR_EL3_Type := (BitVec 64)

abbrev EDSCR_Type := (BitVec 32)

abbrev GCSCRE0_EL1_Type := (BitVec 64)

abbrev GCSCR_EL1_Type := (BitVec 64)

abbrev GCSCR_EL2_Type := (BitVec 64)

abbrev GCSCR_EL3_Type := (BitVec 64)

abbrev GCSPR_EL0_Type := (BitVec 64)

abbrev GCSPR_EL1_Type := (BitVec 64)

abbrev GCSPR_EL2_Type := (BitVec 64)

abbrev GCSPR_EL3_Type := (BitVec 64)

abbrev GICC_CTLR_Type := (BitVec 32)

abbrev HCRX_EL2_Type := (BitVec 64)

abbrev HCR_EL2_Type := (BitVec 64)

abbrev HSCTLR_Type := (BitVec 32)

abbrev MAIRType := (BitVec 64)

abbrev MDCCSR_EL0_Type := (BitVec 64)

abbrev MPAM0_EL1_Type := (BitVec 64)

abbrev MPAM1_EL1_Type := (BitVec 64)

abbrev MPAM2_EL2_Type := (BitVec 64)

abbrev MPAM3_EL3_Type := (BitVec 64)

abbrev MPAMHCR_EL2_Type := (BitVec 64)

abbrev MPAMIDR_EL1_Type := (BitVec 64)

abbrev MPAMSM_EL1_Type := (BitVec 64)

abbrev MPAMVPM0_EL2_Type := (BitVec 64)

abbrev MPAMVPM1_EL2_Type := (BitVec 64)

abbrev MPAMVPM2_EL2_Type := (BitVec 64)

abbrev MPAMVPM3_EL2_Type := (BitVec 64)

abbrev MPAMVPM4_EL2_Type := (BitVec 64)

abbrev MPAMVPM5_EL2_Type := (BitVec 64)

abbrev MPAMVPM6_EL2_Type := (BitVec 64)

abbrev MPAMVPM7_EL2_Type := (BitVec 64)

abbrev MPAMVPMV_EL2_Type := (BitVec 64)

abbrev S1PIRType := (BitVec 64)

abbrev S2PIRType := (BitVec 64)

abbrev SCRType := (BitVec 64)

abbrev SCR_EL3_Type := (BitVec 64)

abbrev SCR_Type := (BitVec 32)

abbrev SCTLRType := (BitVec 64)

abbrev SCTLR_EL1_Type := (BitVec 64)

abbrev SCTLR_EL2_Type := (BitVec 64)

abbrev SCTLR_EL3_Type := (BitVec 64)

abbrev SCTLR_Type := (BitVec 32)

abbrev SMCR_EL1_Type := (BitVec 64)

abbrev SMCR_EL2_Type := (BitVec 64)

abbrev SMCR_EL3_Type := (BitVec 64)

abbrev TCR_EL1_Type := (BitVec 64)

abbrev TCR_EL2_Type := (BitVec 64)

abbrev TCR_EL3_Type := (BitVec 64)

abbrev ZCR_EL1_Type := (BitVec 64)

abbrev ZCR_EL2_Type := (BitVec 64)

abbrev ZCR_EL3_Type := (BitVec 64)

inductive Feature where | FEAT_AA32EL0 | FEAT_AA32EL1 | FEAT_AA32EL2 | FEAT_AA32EL3 | FEAT_AA64EL0 | FEAT_AA64EL1 | FEAT_AA64EL2 | FEAT_AA64EL3 | FEAT_EL0 | FEAT_EL1 | FEAT_EL2 | FEAT_EL3 | FEAT_AES | FEAT_AdvSIMD | FEAT_CSV2_1p1 | FEAT_CSV2_1p2 | FEAT_CSV2_2 | FEAT_CSV2_3 | FEAT_DoubleLock | FEAT_ETMv4 | FEAT_ETMv4p1 | FEAT_ETMv4p2 | FEAT_ETMv4p3 | FEAT_ETMv4p4 | FEAT_ETMv4p5 | FEAT_ETMv4p6 | FEAT_ETS2 | FEAT_FP | FEAT_GICv3 | FEAT_GICv3_LEGACY | FEAT_GICv3_TDIR | FEAT_GICv3p1 | FEAT_GICv4 | FEAT_GICv4p1 | FEAT_IVIPT | FEAT_PCSRv8 | FEAT_PMULL | FEAT_PMUv3 | FEAT_PMUv3_EXT | FEAT_PMUv3_EXT32 | FEAT_SHA1 | FEAT_SHA256 | FEAT_TRC_EXT | FEAT_TRC_SR | FEAT_nTLBPA | FEAT_CRC32 | FEAT_Debugv8p1 | FEAT_HAFDBS | FEAT_HPDS | FEAT_LOR | FEAT_LSE | FEAT_PAN | FEAT_PMUv3p1 | FEAT_RDM | FEAT_VHE | FEAT_VMID16 | FEAT_AA32BF16 | FEAT_AA32HPD | FEAT_AA32I8MM | FEAT_ASMv8p2 | FEAT_DPB | FEAT_Debugv8p2 | FEAT_EDHSR | FEAT_F32MM | FEAT_F64MM | FEAT_FP16 | FEAT_HPDS2 | FEAT_I8MM | FEAT_IESB | FEAT_LPA | FEAT_LSMAOC | FEAT_LVA | FEAT_MPAM | FEAT_PAN2 | FEAT_PCSRv8p2 | FEAT_RAS | FEAT_SHA3 | FEAT_SHA512 | FEAT_SM3 | FEAT_SM4 | FEAT_SPE | FEAT_SVE | FEAT_TTCNP | FEAT_UAO | FEAT_VPIPT | FEAT_XNX | FEAT_CCIDX | FEAT_CONSTPACFIELD | FEAT_EPAC | FEAT_FCMA | FEAT_FPAC | FEAT_FPACCOMBINE | FEAT_JSCVT | FEAT_LRCPC | FEAT_NV | FEAT_PACIMP | FEAT_PACQARMA3 | FEAT_PACQARMA5 | FEAT_PAuth | FEAT_SPEv1p1 | FEAT_AMUv1 | FEAT_BBM | FEAT_CNTSC | FEAT_DIT | FEAT_Debugv8p4 | FEAT_DotProd | FEAT_DoubleFault | FEAT_FHM | FEAT_FlagM | FEAT_IDST | FEAT_LRCPC2 | FEAT_LSE2 | FEAT_NV2 | FEAT_PMUv3p4 | FEAT_RASSAv1p1 | FEAT_RASv1p1 | FEAT_S2FWB | FEAT_SEL2 | FEAT_TLBIOS | FEAT_TLBIRANGE | FEAT_TRF | FEAT_TTL | FEAT_TTST | FEAT_BTI | FEAT_CSV2 | FEAT_CSV3 | FEAT_DPB2 | FEAT_E0PD | FEAT_EVT | FEAT_ExS | FEAT_FRINTTS | FEAT_FlagM2 | FEAT_GTG | FEAT_MTE | FEAT_MTE2 | FEAT_PMUv3p5 | FEAT_RNG | FEAT_RNG_TRAP | FEAT_SB | FEAT_SPECRES | FEAT_SSBS | FEAT_SSBS2 | FEAT_AMUv1p1 | FEAT_BF16 | FEAT_DGH | FEAT_ECV | FEAT_FGT | FEAT_HPMN0 | FEAT_MPAMv0p1 | FEAT_MPAMv1p1 | FEAT_MTPMU | FEAT_PAuth2 | FEAT_TWED | FEAT_AFP | FEAT_EBF16 | FEAT_HCX | FEAT_LPA2 | FEAT_LS64 | FEAT_LS64_ACCDATA | FEAT_LS64_V | FEAT_MTE3 | FEAT_PAN3 | FEAT_PMUv3p7 | FEAT_RPRES | FEAT_SPEv1p2 | FEAT_WFxT | FEAT_XS | FEAT_CMOW | FEAT_Debugv8p8 | FEAT_GICv3_NMI | FEAT_HBC | FEAT_MOPS | FEAT_NMI | FEAT_PMUv3_EXT64 | FEAT_PMUv3_TH | FEAT_PMUv3p8 | FEAT_SCTLR2 | FEAT_SPEv1p3 | FEAT_TCR2 | FEAT_TIDCP1 | FEAT_ADERR | FEAT_AIE | FEAT_ANERR | FEAT_CLRBHB | FEAT_CSSC | FEAT_Debugv8p9 | FEAT_DoubleFault2 | FEAT_ECBHB | FEAT_FGT2 | FEAT_HAFT | FEAT_LRCPC3 | FEAT_MTE4 | FEAT_MTE_ASYM_FAULT | FEAT_MTE_ASYNC | FEAT_MTE_CANONICAL_TAGS | FEAT_MTE_NO_ADDRESS_TAGS | FEAT_MTE_PERM | FEAT_MTE_STORE_ONLY | FEAT_MTE_TAGGED_FAR | FEAT_PCSRv8p9 | FEAT_PFAR | FEAT_PMUv3_EDGE | FEAT_PMUv3_ICNTR | FEAT_PMUv3_SS | FEAT_PMUv3p9 | FEAT_PRFMSLC | FEAT_RASSAv2 | FEAT_RASv2 | FEAT_RPRFM | FEAT_S1PIE | FEAT_S1POE | FEAT_S2PIE | FEAT_S2POE | FEAT_SPECRES2 | FEAT_SPE_CRR | FEAT_SPE_FDS | FEAT_SPEv1p4 | FEAT_SPMU | FEAT_THE | FEAT_DoPD | FEAT_ETE | FEAT_SVE2 | FEAT_SVE_AES | FEAT_SVE_BitPerm | FEAT_SVE_PMULL128 | FEAT_SVE_SHA3 | FEAT_SVE_SM4 | FEAT_TME | FEAT_TRBE | FEAT_ETEv1p1 | FEAT_BRBE | FEAT_ETEv1p2 | FEAT_RME | FEAT_SME | FEAT_SME_F64F64 | FEAT_SME_FA64 | FEAT_SME_I16I64 | FEAT_BRBEv1p1 | FEAT_MEC | FEAT_SME2 | FEAT_ABLE | FEAT_CHK | FEAT_D128 | FEAT_EBEP | FEAT_ETEv1p3 | FEAT_GCS | FEAT_ITE | FEAT_LSE128 | FEAT_LVA3 | FEAT_SEBEP | FEAT_SME2p1 | FEAT_SME_F16F16 | FEAT_SVE2p1 | FEAT_SVE_B16B16 | FEAT_SYSINSTR128 | FEAT_SYSREG128 | FEAT_TRBE_EXT | FEAT_TRBE_MPAM
  deriving BEq, Inhabited, Repr
  open Feature

inductive ArchVersion where | v8Ap0 | v8Ap1 | v8Ap2 | v8Ap3 | v8Ap4 | v8Ap5 | v8Ap6 | v8Ap7 | v8Ap8 | v8Ap9 | v9Ap0 | v9Ap1 | v9Ap2 | v9Ap3 | v9Ap4
  deriving BEq, Inhabited, Repr
  open ArchVersion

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

abbrev PARTIDtype := (BitVec 16)

abbrev PMGtype := (BitVec 8)

inductive PARTIDspaceType where | PIdSpace_Secure | PIdSpace_Root | PIdSpace_Realm | PIdSpace_NonSecure
  deriving BEq, Inhabited, Repr
  open PARTIDspaceType

structure MPAMinfo where
  mpam_sp : PARTIDspaceType
  partid : PARTIDtype
  pmg : PMGtype
  deriving BEq, Inhabited, Repr

inductive AccessType where | AccessType_IFETCH | AccessType_GPR | AccessType_ASIMD | AccessType_SVE | AccessType_SME | AccessType_IC | AccessType_DC | AccessType_DCZero | AccessType_AT | AccessType_NV2 | AccessType_SPE | AccessType_GCS | AccessType_GPTW | AccessType_TTW
  deriving BEq, Inhabited, Repr
  open AccessType

inductive MemOp where | MemOp_LOAD | MemOp_STORE | MemOp_PREFETCH
  deriving BEq, Inhabited, Repr
  open MemOp

inductive VARange where | VARange_LOWER | VARange_UPPER
  deriving BEq, Inhabited, Repr
  open VARange

inductive MemAtomicOp where | MemAtomicOp_GCSSS1 | MemAtomicOp_ADD | MemAtomicOp_BIC | MemAtomicOp_EOR | MemAtomicOp_ORR | MemAtomicOp_SMAX | MemAtomicOp_SMIN | MemAtomicOp_UMAX | MemAtomicOp_UMIN | MemAtomicOp_SWP | MemAtomicOp_CAS
  deriving BEq, Inhabited, Repr
  open MemAtomicOp

inductive CacheOp where | CacheOp_Clean | CacheOp_Invalidate | CacheOp_CleanInvalidate
  deriving BEq, Inhabited, Repr
  open CacheOp

inductive CacheOpScope where | CacheOpScope_SetWay | CacheOpScope_PoU | CacheOpScope_PoC | CacheOpScope_PoE | CacheOpScope_PoP | CacheOpScope_PoDP | CacheOpScope_PoPA | CacheOpScope_ALLU | CacheOpScope_ALLUIS
  deriving BEq, Inhabited, Repr
  open CacheOpScope

inductive CacheType where | CacheType_Data | CacheType_Tag | CacheType_Data_Tag | CacheType_Instruction
  deriving BEq, Inhabited, Repr
  open CacheType

structure AccessDescriptor where
  acctype : AccessType
  el : (BitVec 2)
  ss : SecurityState
  acqsc : Bool
  acqpc : Bool
  relsc : Bool
  limitedordered : Bool
  exclusive : Bool
  atomicop : Bool
  modop : MemAtomicOp
  nontemporal : Bool
  read : Bool
  write : Bool
  cacheop : CacheOp
  opscope : CacheOpScope
  cachetype : CacheType
  pan : Bool
  transactional : Bool
  nonfault : Bool
  firstfault : Bool
  first : Bool
  contiguous : Bool
  streamingsve : Bool
  ls64 : Bool
  mops : Bool
  rcw : Bool
  rcws : Bool
  toplevel : Bool
  varange : VARange
  a32lsmd : Bool
  tagchecked : Bool
  tagaccess : Bool
  mpam : MPAMinfo
  deriving BEq, Inhabited, Repr

inductive MemType where | MemType_Normal | MemType_Device
  deriving BEq, Inhabited, Repr
  open MemType

inductive DeviceType where | DeviceType_GRE | DeviceType_nGRE | DeviceType_nGnRE | DeviceType_nGnRnE
  deriving BEq, Inhabited, Repr
  open DeviceType

structure MemAttrHints where
  attrs : (BitVec 2)
  hints : (BitVec 2)
  transient : Bool
  deriving BEq, Inhabited, Repr

inductive Shareability where | Shareability_NSH | Shareability_ISH | Shareability_OSH
  deriving BEq, Inhabited, Repr
  open Shareability

inductive MemTagType where | MemTag_Untagged | MemTag_AllocationTagged | MemTag_CanonicallyTagged
  deriving BEq, Inhabited, Repr
  open MemTagType

structure MemoryAttributes where
  memtype : MemType
  device : DeviceType
  inner : MemAttrHints
  outer : MemAttrHints
  shareability : Shareability
  tags : MemTagType
  notagaccess : Bool
  xs : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive PASpace where | PAS_NonSecure | PAS_Secure | PAS_Root | PAS_Realm
  deriving BEq, Inhabited, Repr
  open PASpace

structure FullAddress where
  paspace : PASpace
  address : (BitVec 56)
  deriving BEq, Inhabited, Repr

inductive GPCF where | GPCF_None | GPCF_AddressSize | GPCF_Walk | GPCF_EABT | GPCF_Fail
  deriving BEq, Inhabited, Repr
  open GPCF

structure GPCFRecord where
  gpf : GPCF
  level : Int
  deriving BEq, Inhabited, Repr

inductive Fault where | Fault_None | Fault_AccessFlag | Fault_Alignment | Fault_Background | Fault_Domain | Fault_Permission | Fault_Translation | Fault_AddressSize | Fault_SyncExternal | Fault_SyncExternalOnWalk | Fault_SyncParity | Fault_SyncParityOnWalk | Fault_GPCFOnWalk | Fault_GPCFOnOutput | Fault_AsyncParity | Fault_AsyncExternal | Fault_TagCheck | Fault_Debug | Fault_TLBConflict | Fault_BranchTarget | Fault_HWUpdateAccessFlag | Fault_Lockdown | Fault_Exclusive | Fault_ICacheMaint
  deriving BEq, Inhabited, Repr
  open Fault

inductive ErrorState where | ErrorState_UC | ErrorState_UEU | ErrorState_UEO | ErrorState_UER | ErrorState_CE | ErrorState_Uncategorized | ErrorState_IMPDEF
  deriving BEq, Inhabited, Repr
  open ErrorState

structure FaultRecord where
  statuscode : Fault
  access : AccessDescriptor
  ipaddress : FullAddress
  gpcf : GPCFRecord
  paddress : FullAddress
  gpcfs2walk : Bool
  s2fs1walk : Bool
  write : Bool
  s1tagnotdata : Bool
  tagaccess : Bool
  level : Int
  extflag : (BitVec 1)
  secondstage : Bool
  assuredonly : Bool
  toplevel : Bool
  overlay : Bool
  dirtybit : Bool
  domain : (BitVec 4)
  merrorstate : ErrorState
  debugmoe : (BitVec 4)
  deriving BEq, Inhabited, Repr

structure PhysMemRetStatus where
  statuscode : Fault
  extflag : (BitVec 1)
  merrorstate : ErrorState
  store64bstatus : (BitVec 64)
  deriving BEq, Inhabited, Repr

inductive Unpredictable where | Unpredictable_VMSR | Unpredictable_WBOVERLAPLD | Unpredictable_WBOVERLAPST | Unpredictable_LDPOVERLAP | Unpredictable_BASEOVERLAP | Unpredictable_DATAOVERLAP | Unpredictable_DEVPAGE2 | Unpredictable_INSTRDEVICE | Unpredictable_RESCPACR | Unpredictable_RESMAIR | Unpredictable_S1CTAGGED | Unpredictable_S2RESMEMATTR | Unpredictable_RESTEXCB | Unpredictable_RESPRRR | Unpredictable_RESDACR | Unpredictable_RESVTCRS | Unpredictable_RESTnSZ | Unpredictable_RESTCF | Unpredictable_DEVICETAGSTORE | Unpredictable_OORTnSZ | Unpredictable_LARGEIPA | Unpredictable_ESRCONDPASS | Unpredictable_ILZEROIT | Unpredictable_ILZEROT | Unpredictable_BPVECTORCATCHPRI | Unpredictable_VCMATCHHALF | Unpredictable_VCMATCHDAPA | Unpredictable_WPMASKANDBAS | Unpredictable_WPBASCONTIGUOUS | Unpredictable_RESWPMASK | Unpredictable_WPMASKEDBITS | Unpredictable_RESBPWPCTRL | Unpredictable_BPNOTIMPL | Unpredictable_RESBPTYPE | Unpredictable_RESMDSELR | Unpredictable_BPNOTCTXCMP | Unpredictable_BPMATCHHALF | Unpredictable_BPMISMATCHHALF | Unpredictable_BPLINKINGDISABLED | Unpredictable_RESBPMASK | Unpredictable_BPMASK | Unpredictable_BPMASKEDBITS | Unpredictable_BPLINKEDADDRMATCH | Unpredictable_RESTARTALIGNPC | Unpredictable_RESTARTZEROUPPERPC | Unpredictable_ZEROUPPER | Unpredictable_ERETZEROUPPERPC | Unpredictable_A32FORCEALIGNPC | Unpredictable_SMD | Unpredictable_NONFAULT | Unpredictable_SVEZEROUPPER | Unpredictable_SVELDNFDATA | Unpredictable_SVELDNFZERO | Unpredictable_CHECKSPNONEACTIVE | Unpredictable_SMEZEROUPPER | Unpredictable_NVNV1 | Unpredictable_Shareability | Unpredictable_AFUPDATE | Unpredictable_DBUPDATE | Unpredictable_IESBinDebug | Unpredictable_BADPMSFCR | Unpredictable_ZEROBTYPE | Unpredictable_EL2TIMESTAMP | Unpredictable_EL1TIMESTAMP | Unpredictable_RESERVEDNSxB | Unpredictable_WFxTDEBUG | Unpredictable_LS64UNSUPPORTED | Unpredictable_MISALIGNEDATOMIC | Unpredictable_CLEARERRITEZERO | Unpredictable_ALUEXCEPTIONRETURN | Unpredictable_IGNORETRAPINDEBUG | Unpredictable_DBGxVR_RESS | Unpredictable_PMUEVENTCOUNTER | Unpredictable_PMSCR_PCT | Unpredictable_CounterReservedForEL2 | Unpredictable_BRBFILTRATE | Unpredictable_MOPSOVERLAP31 | Unpredictable_STOREONLYTAGCHECKEDCAS | Unpredictable_RESTC
  deriving BEq, Inhabited, Repr
  open Unpredictable

inductive Constraint where | Constraint_NONE | Constraint_UNKNOWN | Constraint_UNDEF | Constraint_UNDEFEL0 | Constraint_NOP | Constraint_TRUE | Constraint_FALSE | Constraint_DISABLED | Constraint_UNCOND | Constraint_COND | Constraint_ADDITIONAL_DECODE | Constraint_WBSUPPRESS | Constraint_FAULT | Constraint_LIMITED_ATOMICITY | Constraint_NVNV1_00 | Constraint_NVNV1_01 | Constraint_NVNV1_11 | Constraint_EL1TIMESTAMP | Constraint_EL2TIMESTAMP | Constraint_OSH | Constraint_ISH | Constraint_NSH | Constraint_NC | Constraint_WT | Constraint_WB | Constraint_FORCE | Constraint_FORCENOSLCHECK | Constraint_MAPTOALLOCATED | Constraint_PMSCR_PCT_VIRT
  deriving BEq, Inhabited, Repr
  open Constraint

inductive BranchType where | BranchType_DIRCALL | BranchType_INDCALL | BranchType_ERET | BranchType_DBGEXIT | BranchType_RET | BranchType_DIR | BranchType_INDIR | BranchType_EXCEPTION | BranchType_TMFAIL | BranchType_RESET | BranchType_UNKNOWN
  deriving BEq, Inhabited, Repr
  open BranchType

inductive InterruptID where | InterruptID_PMUIRQ | InterruptID_COMMIRQ | InterruptID_CTIIRQ | InterruptID_COMMRX | InterruptID_COMMTX | InterruptID_CNTP | InterruptID_CNTHP | InterruptID_CNTHPS | InterruptID_CNTPS | InterruptID_CNTV | InterruptID_CNTHV | InterruptID_CNTHVS | InterruptID_PMBIRQ
  deriving BEq, Inhabited, Repr
  open InterruptID

inductive Regime where | Regime_EL3 | Regime_EL30 | Regime_EL2 | Regime_EL20 | Regime_EL10
  deriving BEq, Inhabited, Repr
  open Regime

inductive TGx where | TGx_4KB | TGx_16KB | TGx_64KB
  deriving BEq, Inhabited, Repr
  open TGx

structure S1TTWParams where
  ha : (BitVec 1)
  hd : (BitVec 1)
  tbi : (BitVec 1)
  tbid : (BitVec 1)
  nfd : (BitVec 1)
  e0pd : (BitVec 1)
  d128 : (BitVec 1)
  aie : (BitVec 1)
  mair2 : MAIRType
  ds : (BitVec 1)
  ps : (BitVec 3)
  txsz : (BitVec 6)
  epan : (BitVec 1)
  dct : (BitVec 1)
  nv1 : (BitVec 1)
  cmow : (BitVec 1)
  pnch : (BitVec 1)
  disch : (BitVec 1)
  haft : (BitVec 1)
  mtx : (BitVec 1)
  skl : (BitVec 2)
  pie : (BitVec 1)
  pir : S1PIRType
  pire0 : S1PIRType
  emec : (BitVec 1)
  amec : (BitVec 1)
  t0sz : (BitVec 3)
  t1sz : (BitVec 3)
  uwxn : (BitVec 1)
  tgx : TGx
  irgn : (BitVec 2)
  orgn : (BitVec 2)
  sh : (BitVec 2)
  hpd : (BitVec 1)
  ee : (BitVec 1)
  wxn : (BitVec 1)
  ntlsmd : (BitVec 1)
  dc : (BitVec 1)
  sif : (BitVec 1)
  mair : MAIRType
  deriving BEq, Inhabited, Repr

structure S2TTWParams where
  ha : (BitVec 1)
  hd : (BitVec 1)
  sl2 : (BitVec 1)
  ds : (BitVec 1)
  d128 : (BitVec 1)
  sw : (BitVec 1)
  nsw : (BitVec 1)
  sa : (BitVec 1)
  nsa : (BitVec 1)
  ps : (BitVec 3)
  txsz : (BitVec 6)
  fwb : (BitVec 1)
  cmow : (BitVec 1)
  skl : (BitVec 2)
  s2pie : (BitVec 1)
  s2pir : S2PIRType
  tl0 : (BitVec 1)
  tl1 : (BitVec 1)
  assuredonly : (BitVec 1)
  haft : (BitVec 1)
  emec : (BitVec 1)
  s : (BitVec 1)
  t0sz : (BitVec 4)
  tgx : TGx
  sl0 : (BitVec 2)
  irgn : (BitVec 2)
  orgn : (BitVec 2)
  sh : (BitVec 2)
  ee : (BitVec 1)
  ptw : (BitVec 1)
  vm : (BitVec 1)
  deriving BEq, Inhabited, Repr

structure TLBContext where
  ss : SecurityState
  regime : Regime
  vmid : (BitVec 16)
  asid : (BitVec 16)
  nG : (BitVec 1)
  ipaspace : PASpace
  includes_s1_name : Bool
  includes_s2_name : Bool
  includes_gpt_name : Bool
  ia : (BitVec 64)
  tg : TGx
  cnp : (BitVec 1)
  level : Int
  isd128 : Bool
  xs : (BitVec 1)
  deriving BEq, Inhabited, Repr

structure AddressDescriptor where
  fault : FaultRecord
  memattrs : MemoryAttributes
  paddress : FullAddress
  tlbcontext : TLBContext
  s1assured : Bool
  s2fs1mro : Bool
  mecid : (BitVec 16)
  vaddress : (BitVec 64)
  deriving BEq, Inhabited, Repr

structure TranslationInfo where
  regime : Regime
  vmid : (Option (BitVec 16))
  asid : (Option (BitVec 16))
  va : (BitVec 64)
  s1level : (Option Int)
  s2info : (Option ((BitVec 64) × Int))
  s1params : (Option S1TTWParams)
  s2params : (Option S2TTWParams)
  memattrs : MemoryAttributes
  deriving BEq, Inhabited, Repr

abbrev MAX_VL  : Int := 2048

abbrev MAX_PL  : Int := 256

inductive SMEExceptionType where | SMEExceptionType_AccessTrap | SMEExceptionType_Streaming | SMEExceptionType_NotStreaming | SMEExceptionType_InactiveZA | SMEExceptionType_InaccessibleZT0
  deriving BEq, Inhabited, Repr
  open SMEExceptionType

inductive GCSInstruction where | GCSInstType_PRET | GCSInstType_POPM | GCSInstType_PRETAA | GCSInstType_PRETAB | GCSInstType_SS1 | GCSInstType_SS2 | GCSInstType_POPCX | GCSInstType_POPX
  deriving BEq, Inhabited, Repr
  open GCSInstruction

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

inductive ExtendType where | ExtendType_SXTB | ExtendType_SXTH | ExtendType_SXTW | ExtendType_SXTX | ExtendType_UXTB | ExtendType_UXTH | ExtendType_UXTW | ExtendType_UXTX
  deriving BEq, Inhabited, Repr
  open ExtendType

inductive ShiftType where | ShiftType_LSL | ShiftType_LSR | ShiftType_ASR | ShiftType_ROR
  deriving BEq, Inhabited, Repr
  open ShiftType

inductive LogicalOp where | LogicalOp_AND | LogicalOp_EOR | LogicalOp_ORR
  deriving BEq, Inhabited, Repr
  open LogicalOp

inductive ImmediateOp where | ImmediateOp_MOVI | ImmediateOp_MVNI | ImmediateOp_ORR | ImmediateOp_BIC
  deriving BEq, Inhabited, Repr
  open ImmediateOp

abbrev SP_EL0_Type := (BitVec 64)

abbrev SP_EL1_Type := (BitVec 64)

abbrev SP_EL2_Type := (BitVec 64)

abbrev SP_EL3_Type := (BitVec 64)

inductive arm_acc_type where
  | SAcc_ASIMD (_ : Bool)
  | SAcc_SVE (_ : Bool)
  | SAcc_SME (_ : Bool)
  | SAcc_IC (_ : Unit)
  | SAcc_DC (_ : Unit)
  | SAcc_DCZero (_ : Unit)
  | SAcc_AT (_ : Unit)
  | SAcc_NV2 (_ : Unit)
  | SAcc_SPE (_ : Unit)
  | SAcc_GCS (_ : Unit)
  | SAcc_GPTW (_ : Unit)
  deriving Inhabited, BEq, Repr
  open arm_acc_type

inductive Register : Type where
  | GICC_CTLR
  | MPAMSM_EL1
  | MPAM0_EL1
  | MPAMVPM7_EL2
  | MPAMVPM6_EL2
  | MPAMVPM5_EL2
  | MPAMVPM4_EL2
  | MPAMVPM3_EL2
  | MPAMVPM2_EL2
  | MPAMVPM1_EL2
  | MPAMVPMV_EL2
  | MPAMVPM0_EL2
  | MPAMHCR_EL2
  | MPAMIDR_EL1
  | _MPAM1_EL1
  | _MPAM3_EL3
  | MPAM2_EL2
  | HCRX_EL2
  | GCSCRE0_EL1
  | SCTLR_S
  | _SCTLR_NS
  | SCTLR_EL3
  | SCTLR_EL1
  | _HSCTLR
  | SCTLR_EL2
  | GCSCR_EL3
  | GCSCR_EL2
  | GCSCR_EL1
  | __GIC_Pending
  | __GIC_Active
  | SP_EL3
  | SP_EL2
  | SP_EL1
  | SP_EL0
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
  | TCR_EL3
  | TCR_EL2
  | TCR_EL1
  | _EDSCR
  | MDCCSR_EL0
  | __max_implemented_smeveclen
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
  | __highest_el_aarch32
  | __BranchTaken
  | Branchtypetaken
  | SPESampleSubclassValid
  | SPESampleSubclass
  | SPESampleClass
  | SPESampleInFlight
  | TSTATE
  | _Z
  | BTypeNext
  | InGuardedPage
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
  | SEE
  deriving DecidableEq, Hashable, Repr
open Register

abbrev RegisterType : Register → Type
  | .GICC_CTLR => (BitVec 32)
  | .MPAMSM_EL1 => (BitVec 64)
  | .MPAM0_EL1 => (BitVec 64)
  | .MPAMVPM7_EL2 => (BitVec 64)
  | .MPAMVPM6_EL2 => (BitVec 64)
  | .MPAMVPM5_EL2 => (BitVec 64)
  | .MPAMVPM4_EL2 => (BitVec 64)
  | .MPAMVPM3_EL2 => (BitVec 64)
  | .MPAMVPM2_EL2 => (BitVec 64)
  | .MPAMVPM1_EL2 => (BitVec 64)
  | .MPAMVPMV_EL2 => (BitVec 64)
  | .MPAMVPM0_EL2 => (BitVec 64)
  | .MPAMHCR_EL2 => (BitVec 64)
  | .MPAMIDR_EL1 => (BitVec 64)
  | ._MPAM1_EL1 => (BitVec 64)
  | ._MPAM3_EL3 => (BitVec 64)
  | .MPAM2_EL2 => (BitVec 64)
  | .HCRX_EL2 => (BitVec 64)
  | .GCSCRE0_EL1 => (BitVec 64)
  | .SCTLR_S => (BitVec 32)
  | ._SCTLR_NS => (BitVec 32)
  | .SCTLR_EL3 => (BitVec 64)
  | .SCTLR_EL1 => (BitVec 64)
  | ._HSCTLR => (BitVec 32)
  | .SCTLR_EL2 => (BitVec 64)
  | .GCSCR_EL3 => (BitVec 64)
  | .GCSCR_EL2 => (BitVec 64)
  | .GCSCR_EL1 => (BitVec 64)
  | .__GIC_Pending => (Option InterruptID)
  | .__GIC_Active => (Option InterruptID)
  | .SP_EL3 => (BitVec 64)
  | .SP_EL2 => (BitVec 64)
  | .SP_EL1 => (BitVec 64)
  | .SP_EL0 => (BitVec 64)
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
  | .TCR_EL3 => (BitVec 64)
  | .TCR_EL2 => (BitVec 64)
  | .TCR_EL1 => (BitVec 64)
  | ._EDSCR => (BitVec 32)
  | .MDCCSR_EL0 => (BitVec 64)
  | .__max_implemented_smeveclen => Int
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
  | .__highest_el_aarch32 => Bool
  | .__BranchTaken => Bool
  | .Branchtypetaken => BranchType
  | .SPESampleSubclassValid => Bool
  | .SPESampleSubclass => (BitVec 8)
  | .SPESampleClass => (BitVec 2)
  | .SPESampleInFlight => Bool
  | .TSTATE => TMState
  | ._Z => (Vector (BitVec 2048) 32)
  | .BTypeNext => (BitVec 2)
  | .InGuardedPage => Bool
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
  | .SEE => Int

instance : Arch where
  va_size := 64
  pa := (BitVec 56)
  abort := Fault
  translation := (Option TranslationInfo)
  trans_start := Unit
  trans_end := Unit
  fault := Unit
  tlb_op := Unit
  cache_op := Unit
  barrier := Unit
  arch_ak := arm_acc_type
  sys_reg_id := Unit



abbrev SailM := PreSailM RegisterType trivialChoiceSource exception
abbrev SailME := PreSailME RegisterType trivialChoiceSource exception



instance : Inhabited (RegisterRef RegisterType BranchType) where
  default := .Reg Branchtypetaken
instance : Inhabited (RegisterRef RegisterType ProcState) where
  default := .Reg PSTATE
instance : Inhabited (RegisterRef RegisterType TMState) where
  default := .Reg TSTATE
instance : Inhabited (RegisterRef RegisterType (BitVec 2)) where
  default := .Reg BTypeNext
instance : Inhabited (RegisterRef RegisterType (BitVec 32)) where
  default := .Reg SCR
instance : Inhabited (RegisterRef RegisterType (BitVec 4)) where
  default := .Reg __mpam_frac
instance : Inhabited (RegisterRef RegisterType (BitVec 64)) where
  default := .Reg R0
instance : Inhabited (RegisterRef RegisterType (BitVec 8)) where
  default := .Reg SPESampleSubclass
instance : Inhabited (RegisterRef RegisterType Bool) where
  default := .Reg FEAT_AES_IMPLEMENTED
instance : Inhabited (RegisterRef RegisterType Int) where
  default := .Reg SEE
instance : Inhabited (RegisterRef RegisterType (Option InterruptID)) where
  default := .Reg __GIC_Active
instance : Inhabited (RegisterRef RegisterType (Vector Bool 259)) where
  default := .Reg FeatureImpl
instance : Inhabited (RegisterRef RegisterType (Vector (BitVec 2048) 32)) where
  default := .Reg _Z