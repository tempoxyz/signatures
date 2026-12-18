import Sail
import Armv9Bridge.Defs
import Armv9Bridge.SpecializationV1
import Armv9Bridge.FakeReal
import Armv9Bridge.BridgeExtras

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

open ConcurrencyInterfaceV1

namespace Functions

open option
open exception
open arm_acc_type
open VARange
open Unpredictable
open TMFailure
open TGx
open ShiftType
open Shareability
open SecurityState
open SMEExceptionType
open Register
open Regime
open PASpace
open PARTIDspaceType
open MemType
open MemTagType
open MemOp
open MemAtomicOp
open LogicalOp
open InterruptID
open ImmediateOp
open GPCF
open GCSInstruction
open Feature
open Fault
open ExtendType
open ErrorState
open DeviceType
open Constraint
open CacheType
open CacheOpScope
open CacheOp
open BranchType
open ArchVersion
open AccessType

/-- Type quantifiers: x : Int -/
def __id (x : Int) : Int :=
  x

/-- Type quantifiers: n : Int, m : Int -/
def _shl_int_general (m : Int) (n : Int) : Int :=
  if ((n ≥b 0) : Bool)
  then (Int.shiftl m n)
  else (Int.shiftr m (Neg.neg n))

/-- Type quantifiers: n : Int, m : Int -/
def _shr_int_general (m : Int) (n : Int) : Int :=
  if ((n ≥b 0) : Bool)
  then (Int.shiftr m n)
  else (Int.shiftl m (Neg.neg n))

/-- Type quantifiers: m : Int, n : Int -/
def fdiv_int (n : Int) (m : Int) : Int :=
  if (((n <b 0) && (m >b 0)) : Bool)
  then ((Int.tdiv (n +i 1) m) -i 1)
  else
  (if (((n >b 0) && (m <b 0)) : Bool)
  then ((Int.tdiv (n -i 1) m) -i 1)
  else (Int.tdiv n m))

/-- Type quantifiers: m : Int, n : Int -/
def fmod_int (n : Int) (m : Int) : Int :=
  (n -i (m *i (fdiv_int n m)))

/-- Type quantifiers: len : Nat, k_v : Nat, len ≥ 0 ∧ k_v ≥ 0 -/
def sail_mask (len : Nat) (v : (BitVec k_v)) : (BitVec len) :=
  if ((len ≤b (Sail.BitVec.length v)) : Bool)
  then (Sail.BitVec.truncate v len)
  else (Sail.BitVec.zeroExtend v len)

/-- Type quantifiers: i : Int, hi : Int, lo : Int, lo ≤ hi -/
def integer_subrange (i : Int) (hi : Int) (lo : Int) : (BitVec (hi - lo + 1)) :=
  (get_slice_int ((hi -i lo) +i 1) i lo)

/-- Type quantifiers: i : Int, n : Int -/
def integer_access (i : Int) (n : Int) : (BitVec 1) :=
  (BitVec.access (integer_subrange i n n) 0)

/-- Type quantifiers: i : Int, hi : Nat, lo : Nat, 0 ≤ lo ∧ lo ≤ hi -/
def integer_update_subrange (i : Int) (hi : Nat) (lo : Nat) (x : (BitVec (hi - lo + 1))) : Int :=
  (set_slice_int ((hi -i lo) +i 1) i lo x)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def sail_ones (n : Nat) : (BitVec n) :=
  (Complement.complement (BitVec.zero n))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 128] -/
def reverse_endianness (xs : (BitVec k_n)) : (BitVec k_n) :=
  let len := (Sail.BitVec.length xs)
  if ((len == 8) : Bool)
  then xs
  else
  (if ((len == 16) : Bool)
  then ((Sail.BitVec.extractLsb xs 7 0) +++ (Sail.BitVec.extractLsb xs 15 8))
  else
  (if ((len == 32) : Bool)
  then ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ (Sail.BitVec.extractLsb xs 31 24))))
  else
  (if ((len == 64) : Bool)
  then
    ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs 39 32) +++ ((Sail.BitVec.extractLsb
                  xs 47 40) +++ ((Sail.BitVec.extractLsb xs 55 48) +++ (Sail.BitVec.extractLsb xs 63 56))))))))
  else
    ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs 39 32) +++ ((Sail.BitVec.extractLsb
                  xs 47 40) +++ ((Sail.BitVec.extractLsb xs 55 48) +++ ((Sail.BitVec.extractLsb xs 63 56) +++ ((Sail.BitVec.extractLsb xs 71 64) +++ ((Sail.BitVec.extractLsb xs 79 72) +++ ((Sail.BitVec.extractLsb
                            xs 87 80) +++ ((Sail.BitVec.extractLsb xs 95 88) +++ ((Sail.BitVec.extractLsb xs 103 96) +++ ((Sail.BitVec.extractLsb xs 111 104) +++ ((Sail.BitVec.extractLsb xs 119 112) +++ (Sail.BitVec.extractLsb
                                    xs 127 120)))))))))))))))))))

/-- Type quantifiers: k_a : Type, n : Nat, addrsize : Nat, n ≥ 0 ∧ List.elem addrsize [32, 64] -/
def read_mem_ (x_0 : k_a) (addrsize : Nat) (addr : (BitVec addrsize)) (n : Nat) : SailM (BitVec (8 * n)) := do
  (emulator_read_mem addrsize addr n)

/-- Type quantifiers: k_a : Type, n : Nat, addrsize : Nat, n ≥ 0 ∧ List.elem addrsize [32, 64] -/
def read_mem_ifetch_ (x_0 : k_a) (addrsize : Nat) (addr : (BitVec addrsize)) (n : Nat) : SailM (BitVec (8 * n)) := do
  (emulator_read_mem_ifetch addrsize addr n)

/-- Type quantifiers: k_a : Type, n : Nat, addrsize : Nat, n ≥ 0 ∧ List.elem addrsize [32, 64] -/
def read_mem_exclusive_ (x_0 : k_a) (addrsize : Nat) (addr : (BitVec addrsize)) (n : Nat) : SailM (BitVec (8 * n)) := do
  (emulator_read_mem_exclusive addrsize addr n)

/-- Type quantifiers: k_a : Type, n : Nat, addrsize : Nat, n > 0 ∧ List.elem addrsize [32, 64] -/
def write_mem_ (x_0 : k_a) (addrsize : Nat) (addr : (BitVec addrsize)) (n : Nat) (value : (BitVec (8 * n))) : SailM Bool := do
  (emulator_write_mem addrsize addr n value)

/-- Type quantifiers: k_a : Type, n : Nat, addrsize : Nat, n > 0 ∧ List.elem addrsize [32, 64] -/
def write_mem_exclusive_ (x_0 : k_a) (addrsize : Nat) (addr : (BitVec addrsize)) (n : Nat) (value : (BitVec (8 * n))) : SailM Bool := do
  (emulator_write_mem_exclusive addrsize addr n value)

/-- Type quantifiers: x_0 : Nat, List.elem x_0 [32, 64] -/
def sail_branch_announce (x_0 : Nat) (x_1 : (BitVec x_0)) : Unit :=
  ()

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def __monomorphize (bv : (BitVec k_n)) : (BitVec k_n) :=
  bv

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_read_request_is_exclusive (request : (Mem_read_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_explicit eak =>
    (match eak.variety with
    | .AV_exclusive => true
    | _ => false)
  | _ => false

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_read_request_is_ifetch (request : (Mem_read_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_ifetch () => true
  | _ => false

def __monomorphize_reads : Bool := false

def __monomorphize_writes : Bool := false

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_pa : Type, k_translation_summary : Type, k_arch_ak : Type, k_n > 0 ∧ k_vasize > 0 -/
def mem_write_request_is_exclusive (request : (Mem_write_request k_n k_vasize k_pa k_translation_summary k_arch_ak)) : Bool :=
  match request.access_kind with
  | .AK_explicit eak =>
    (match eak.variety with
    | .AV_exclusive => true
    | _ => false)
  | _ => false

/-- Type quantifiers: k_ex182244_ : Bool, k_ex182243_ : Bool -/
def implies (p : Bool) (q : Bool) : Bool :=
  ((! p) || q)

/-- Type quantifiers: k_ex182246_ : Bool, k_ex182245_ : Bool -/
def iff (p : Bool) (q : Bool) : Bool :=
  ((implies p q) && (implies q p))

def min_real (n : real) (m : real) : real :=
  if ((lteq_real n m) : Bool)
  then n
  else m

def max_real (n : real) (m : real) : real :=
  if ((lteq_real n m) : Bool)
  then m
  else n

/-- Type quantifiers: n : Int -/
def UInt1 (n : Int) (x : (BitVec n)) : Int :=
  (BitVec.toNatInt x)

/-- Type quantifiers: n : Nat, n > 0 -/
def SInt1 (n : Nat) (x : (BitVec n)) : Int :=
  (BitVec.toInt x)

/-- Type quantifiers: n : Nat, k_m : Nat, n ≥ 0 ∧ k_m > 0 ∧ (n % k_m) = 0 -/
def Replicate__1 {n : _} (x : (BitVec k_m)) : (BitVec n) :=
  (BitVec.replicateBits x (Int.ediv n (Sail.BitVec.length x)))

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def Ones {n : _} : (BitVec n) :=
  (sail_ones n)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def Zeros {n : _} : (BitVec n) :=
  (BitVec.zero n)

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def IsZero (x : (BitVec k_n)) : Bool :=
  (x == (BitVec.zero (Sail.BitVec.length x)))

def Bit (b : (BitVec 1)) : (BitVec 1) :=
  (BitVec.access b 0)

/-- Type quantifiers: k_n : Nat, m : Nat, k_n > 0 ∧ m ≥ k_n -/
def SignExtend1 {m : _} (x : (BitVec k_n)) : (BitVec m) :=
  (sign_extend x m)

/-- Type quantifiers: k_n : Nat, m : Nat, k_n ≥ 0 ∧ m ≥ k_n -/
def ZeroExtend1 {m : _} (x : (BitVec k_n)) : (BitVec m) :=
  (Sail.BitVec.zeroExtend x m)

/-- Type quantifiers: l : Int, i : Int, n : Nat, n ≥ 0 -/
def Slice_int (i : Int) (l : Int) (n : Nat) : (BitVec n) :=
  (get_slice_int n i l)

/-- Type quantifiers: y : Int, x : Int -/
def Align_int (x : Int) (y : Int) : Int :=
  ((fdiv_int x y) *i y)

/-- Type quantifiers: y : Int, k_n : Nat, k_n ≥ 0 -/
def Align_bits (x : (BitVec k_n)) (y : Int) : (BitVec k_n) :=
  (Slice_int (Align_int (BitVec.toNatInt x) y) 0 (Sail.BitVec.length x))

def ReservedEncoding (_ : Unit) : SailM Unit := do
  sailThrow ((Error_ReservedEncoding ()))

/-- Type quantifiers: n : Int -/
def append_int (str : String) (n : Int) : String :=
  (String.append str (dec_str n))

/-- Type quantifiers: k_ex182255_ : Bool -/
def append_bool (str : String) (b : Bool) : String :=
  (String.append str
    (if (b : Bool)
    then "true"
    else "false"))

def print_newline (_ : Unit) : Unit :=
  (print_endline "")

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def __UNKNOWN_bits (n : Nat) : SailM (BitVec n) := do
  (undefined_bitvector n)

def __UNKNOWN_boolean (_ : Unit) : SailM Bool := do
  (undefined_bool ())

def EndOfInstruction (_ : Unit) : SailM Unit := do
  sailThrow ((Error_ExceptionTaken ()))

/-- Type quantifiers: k_N : Nat, k_N ≥ 0 -/
def IsZeroBit (x : (BitVec k_N)) : (BitVec 1) :=
  if ((IsZero x) : Bool)
  then 1#1
  else 0#1

/-- Type quantifiers: k_N : Nat, shift : Nat, k_N > 0 ∧ shift ≥ 0 -/
def ROR (x : (BitVec k_N)) (shift : Nat) : (BitVec k_N) :=
  if ((shift == 0) : Bool)
  then x
  else
    (let m := (Nat.mod shift (Sail.BitVec.length x))
    ((x >>> m) ||| (x <<< ((Sail.BitVec.length x) -i m))))

/-- Type quantifiers: k_M : Nat, N : Nat, k_is_unsigned : Bool, k_M ≥ 0 ∧ N ≥ 0 -/
def Extend (x : (BitVec k_M)) (N : Nat) (is_unsigned : Bool) : SailM (BitVec N) := do
  if (is_unsigned : Bool)
  then
    (do
      sail_assert (((Sail.BitVec.length x) ≥b 0) && (N ≥b (Sail.BitVec.length x))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/builtins.sail:121.47-121.48"
      (pure (Sail.BitVec.zeroExtend x N)))
  else
    (do
      sail_assert (((Sail.BitVec.length x) >b 0) && (N ≥b (Sail.BitVec.length x))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/builtins.sail:124.46-124.47"
      (pure (sign_extend x N)))

/-- Type quantifiers: k_N : Nat, k_N ≥ 0 -/
def HighestSetBit (x : (BitVec k_N)) : Int := ExceptM.run do
  let loop_i_lower := 0
  let loop_i_upper := ((Sail.BitVec.length x) -i 1)
  let mut loop_vars := ()
  for i in [loop_i_upper:loop_i_lower:-1]i do
    let () := loop_vars
    loop_vars ← do
      if (((BitVec.join1 [(BitVec.access x i)]) == 1#1) : Bool)
      then throw (i : Int)
      else (pure ())
  (pure loop_vars)
  (pure (Neg.neg 1))

def _get_HCR_EL2_Type_RW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SCR_EL3_Type_RW (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def num_of_Feature (arg_ : Feature) : Int :=
  match arg_ with
  | .FEAT_AA32EL0 => 0
  | .FEAT_AA32EL1 => 1
  | .FEAT_AA32EL2 => 2
  | .FEAT_AA32EL3 => 3
  | .FEAT_AA64EL0 => 4
  | .FEAT_AA64EL1 => 5
  | .FEAT_AA64EL2 => 6
  | .FEAT_AA64EL3 => 7
  | .FEAT_EL0 => 8
  | .FEAT_EL1 => 9
  | .FEAT_EL2 => 10
  | .FEAT_EL3 => 11
  | .FEAT_AES => 12
  | .FEAT_AdvSIMD => 13
  | .FEAT_CSV2_1p1 => 14
  | .FEAT_CSV2_1p2 => 15
  | .FEAT_CSV2_2 => 16
  | .FEAT_CSV2_3 => 17
  | .FEAT_DoubleLock => 18
  | .FEAT_ETMv4 => 19
  | .FEAT_ETMv4p1 => 20
  | .FEAT_ETMv4p2 => 21
  | .FEAT_ETMv4p3 => 22
  | .FEAT_ETMv4p4 => 23
  | .FEAT_ETMv4p5 => 24
  | .FEAT_ETMv4p6 => 25
  | .FEAT_ETS2 => 26
  | .FEAT_FP => 27
  | .FEAT_GICv3 => 28
  | .FEAT_GICv3_LEGACY => 29
  | .FEAT_GICv3_TDIR => 30
  | .FEAT_GICv3p1 => 31
  | .FEAT_GICv4 => 32
  | .FEAT_GICv4p1 => 33
  | .FEAT_IVIPT => 34
  | .FEAT_PCSRv8 => 35
  | .FEAT_PMULL => 36
  | .FEAT_PMUv3 => 37
  | .FEAT_PMUv3_EXT => 38
  | .FEAT_PMUv3_EXT32 => 39
  | .FEAT_SHA1 => 40
  | .FEAT_SHA256 => 41
  | .FEAT_TRC_EXT => 42
  | .FEAT_TRC_SR => 43
  | .FEAT_nTLBPA => 44
  | .FEAT_CRC32 => 45
  | .FEAT_Debugv8p1 => 46
  | .FEAT_HAFDBS => 47
  | .FEAT_HPDS => 48
  | .FEAT_LOR => 49
  | .FEAT_LSE => 50
  | .FEAT_PAN => 51
  | .FEAT_PMUv3p1 => 52
  | .FEAT_RDM => 53
  | .FEAT_VHE => 54
  | .FEAT_VMID16 => 55
  | .FEAT_AA32BF16 => 56
  | .FEAT_AA32HPD => 57
  | .FEAT_AA32I8MM => 58
  | .FEAT_ASMv8p2 => 59
  | .FEAT_DPB => 60
  | .FEAT_Debugv8p2 => 61
  | .FEAT_EDHSR => 62
  | .FEAT_F32MM => 63
  | .FEAT_F64MM => 64
  | .FEAT_FP16 => 65
  | .FEAT_HPDS2 => 66
  | .FEAT_I8MM => 67
  | .FEAT_IESB => 68
  | .FEAT_LPA => 69
  | .FEAT_LSMAOC => 70
  | .FEAT_LVA => 71
  | .FEAT_MPAM => 72
  | .FEAT_PAN2 => 73
  | .FEAT_PCSRv8p2 => 74
  | .FEAT_RAS => 75
  | .FEAT_SHA3 => 76
  | .FEAT_SHA512 => 77
  | .FEAT_SM3 => 78
  | .FEAT_SM4 => 79
  | .FEAT_SPE => 80
  | .FEAT_SVE => 81
  | .FEAT_TTCNP => 82
  | .FEAT_UAO => 83
  | .FEAT_VPIPT => 84
  | .FEAT_XNX => 85
  | .FEAT_CCIDX => 86
  | .FEAT_CONSTPACFIELD => 87
  | .FEAT_EPAC => 88
  | .FEAT_FCMA => 89
  | .FEAT_FPAC => 90
  | .FEAT_FPACCOMBINE => 91
  | .FEAT_JSCVT => 92
  | .FEAT_LRCPC => 93
  | .FEAT_NV => 94
  | .FEAT_PACIMP => 95
  | .FEAT_PACQARMA3 => 96
  | .FEAT_PACQARMA5 => 97
  | .FEAT_PAuth => 98
  | .FEAT_SPEv1p1 => 99
  | .FEAT_AMUv1 => 100
  | .FEAT_BBM => 101
  | .FEAT_CNTSC => 102
  | .FEAT_DIT => 103
  | .FEAT_Debugv8p4 => 104
  | .FEAT_DotProd => 105
  | .FEAT_DoubleFault => 106
  | .FEAT_FHM => 107
  | .FEAT_FlagM => 108
  | .FEAT_IDST => 109
  | .FEAT_LRCPC2 => 110
  | .FEAT_LSE2 => 111
  | .FEAT_NV2 => 112
  | .FEAT_PMUv3p4 => 113
  | .FEAT_RASSAv1p1 => 114
  | .FEAT_RASv1p1 => 115
  | .FEAT_S2FWB => 116
  | .FEAT_SEL2 => 117
  | .FEAT_TLBIOS => 118
  | .FEAT_TLBIRANGE => 119
  | .FEAT_TRF => 120
  | .FEAT_TTL => 121
  | .FEAT_TTST => 122
  | .FEAT_BTI => 123
  | .FEAT_CSV2 => 124
  | .FEAT_CSV3 => 125
  | .FEAT_DPB2 => 126
  | .FEAT_E0PD => 127
  | .FEAT_EVT => 128
  | .FEAT_ExS => 129
  | .FEAT_FRINTTS => 130
  | .FEAT_FlagM2 => 131
  | .FEAT_GTG => 132
  | .FEAT_MTE => 133
  | .FEAT_MTE2 => 134
  | .FEAT_PMUv3p5 => 135
  | .FEAT_RNG => 136
  | .FEAT_RNG_TRAP => 137
  | .FEAT_SB => 138
  | .FEAT_SPECRES => 139
  | .FEAT_SSBS => 140
  | .FEAT_SSBS2 => 141
  | .FEAT_AMUv1p1 => 142
  | .FEAT_BF16 => 143
  | .FEAT_DGH => 144
  | .FEAT_ECV => 145
  | .FEAT_FGT => 146
  | .FEAT_HPMN0 => 147
  | .FEAT_MPAMv0p1 => 148
  | .FEAT_MPAMv1p1 => 149
  | .FEAT_MTPMU => 150
  | .FEAT_PAuth2 => 151
  | .FEAT_TWED => 152
  | .FEAT_AFP => 153
  | .FEAT_EBF16 => 154
  | .FEAT_HCX => 155
  | .FEAT_LPA2 => 156
  | .FEAT_LS64 => 157
  | .FEAT_LS64_ACCDATA => 158
  | .FEAT_LS64_V => 159
  | .FEAT_MTE3 => 160
  | .FEAT_PAN3 => 161
  | .FEAT_PMUv3p7 => 162
  | .FEAT_RPRES => 163
  | .FEAT_SPEv1p2 => 164
  | .FEAT_WFxT => 165
  | .FEAT_XS => 166
  | .FEAT_CMOW => 167
  | .FEAT_Debugv8p8 => 168
  | .FEAT_GICv3_NMI => 169
  | .FEAT_HBC => 170
  | .FEAT_MOPS => 171
  | .FEAT_NMI => 172
  | .FEAT_PMUv3_EXT64 => 173
  | .FEAT_PMUv3_TH => 174
  | .FEAT_PMUv3p8 => 175
  | .FEAT_SCTLR2 => 176
  | .FEAT_SPEv1p3 => 177
  | .FEAT_TCR2 => 178
  | .FEAT_TIDCP1 => 179
  | .FEAT_ADERR => 180
  | .FEAT_AIE => 181
  | .FEAT_ANERR => 182
  | .FEAT_CLRBHB => 183
  | .FEAT_CSSC => 184
  | .FEAT_Debugv8p9 => 185
  | .FEAT_DoubleFault2 => 186
  | .FEAT_ECBHB => 187
  | .FEAT_FGT2 => 188
  | .FEAT_HAFT => 189
  | .FEAT_LRCPC3 => 190
  | .FEAT_MTE4 => 191
  | .FEAT_MTE_ASYM_FAULT => 192
  | .FEAT_MTE_ASYNC => 193
  | .FEAT_MTE_CANONICAL_TAGS => 194
  | .FEAT_MTE_NO_ADDRESS_TAGS => 195
  | .FEAT_MTE_PERM => 196
  | .FEAT_MTE_STORE_ONLY => 197
  | .FEAT_MTE_TAGGED_FAR => 198
  | .FEAT_PCSRv8p9 => 199
  | .FEAT_PFAR => 200
  | .FEAT_PMUv3_EDGE => 201
  | .FEAT_PMUv3_ICNTR => 202
  | .FEAT_PMUv3_SS => 203
  | .FEAT_PMUv3p9 => 204
  | .FEAT_PRFMSLC => 205
  | .FEAT_RASSAv2 => 206
  | .FEAT_RASv2 => 207
  | .FEAT_RPRFM => 208
  | .FEAT_S1PIE => 209
  | .FEAT_S1POE => 210
  | .FEAT_S2PIE => 211
  | .FEAT_S2POE => 212
  | .FEAT_SPECRES2 => 213
  | .FEAT_SPE_CRR => 214
  | .FEAT_SPE_FDS => 215
  | .FEAT_SPEv1p4 => 216
  | .FEAT_SPMU => 217
  | .FEAT_THE => 218
  | .FEAT_DoPD => 219
  | .FEAT_ETE => 220
  | .FEAT_SVE2 => 221
  | .FEAT_SVE_AES => 222
  | .FEAT_SVE_BitPerm => 223
  | .FEAT_SVE_PMULL128 => 224
  | .FEAT_SVE_SHA3 => 225
  | .FEAT_SVE_SM4 => 226
  | .FEAT_TME => 227
  | .FEAT_TRBE => 228
  | .FEAT_ETEv1p1 => 229
  | .FEAT_BRBE => 230
  | .FEAT_ETEv1p2 => 231
  | .FEAT_RME => 232
  | .FEAT_SME => 233
  | .FEAT_SME_F64F64 => 234
  | .FEAT_SME_FA64 => 235
  | .FEAT_SME_I16I64 => 236
  | .FEAT_BRBEv1p1 => 237
  | .FEAT_MEC => 238
  | .FEAT_SME2 => 239
  | .FEAT_ABLE => 240
  | .FEAT_CHK => 241
  | .FEAT_D128 => 242
  | .FEAT_EBEP => 243
  | .FEAT_ETEv1p3 => 244
  | .FEAT_GCS => 245
  | .FEAT_ITE => 246
  | .FEAT_LSE128 => 247
  | .FEAT_LVA3 => 248
  | .FEAT_SEBEP => 249
  | .FEAT_SME2p1 => 250
  | .FEAT_SME_F16F16 => 251
  | .FEAT_SVE2p1 => 252
  | .FEAT_SVE_B16B16 => 253
  | .FEAT_SYSINSTR128 => 254
  | .FEAT_SYSREG128 => 255
  | .FEAT_TRBE_EXT => 256
  | .FEAT_TRBE_MPAM => 257

def IsFeatureImplemented (feat : Feature) : SailM Bool := do
  (pure (GetElem?.getElem! (← readReg FeatureImpl) (num_of_Feature feat)))

def Mk_SCRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_SCRType_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_SCR_EL3_Type_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_SCR_Type_NS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def Mk_SCTLRType (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_HSCTLR_Type_A (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCTLR_EL1_Type_A (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCTLR_EL2_Type_A (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCTLR_EL3_Type_A (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCTLR_Type_A (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_SCTLRType_E0E (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _get_SCTLRType_EE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _get_SCTLR_EL2_Type_EE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _get_SCTLRType_SA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_SCTLRType_SA0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_SCTLRType_nAA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def undefined_SecurityState (_ : Unit) : SailM SecurityState := do
  (internal_pick [SS_NonSecure, SS_Root, SS_Realm, SS_Secure])

def M32_User : (BitVec 5) := 0b10000#5

def M32_FIQ : (BitVec 5) := 0b10001#5

def M32_IRQ : (BitVec 5) := 0b10010#5

def M32_Svc : (BitVec 5) := 0b10011#5

def M32_Monitor : (BitVec 5) := 0b10110#5

def M32_Abort : (BitVec 5) := 0b10111#5

def M32_Hyp : (BitVec 5) := 0b11010#5

def M32_Undef : (BitVec 5) := 0b11011#5

def M32_System : (BitVec 5) := 0b11111#5

def EL3 : (BitVec 2) := 0b11#2

def EL2 : (BitVec 2) := 0b10#2

def EL1 : (BitVec 2) := 0b01#2

def EL0 : (BitVec 2) := 0b00#2

def undefined_ProcState (_ : Unit) : SailM ProcState := do
  (pure { N := ← (do (undefined_bitvector 1))
          Z := ← (do (undefined_bitvector 1))
          C := ← (do (undefined_bitvector 1))
          V := ← (do (undefined_bitvector 1))
          D := ← (do (undefined_bitvector 1))
          A := ← (do (undefined_bitvector 1))
          I := ← (do (undefined_bitvector 1))
          F := ← (do (undefined_bitvector 1))
          EXLOCK := ← (do (undefined_bitvector 1))
          PAN := ← (do (undefined_bitvector 1))
          UAO := ← (do (undefined_bitvector 1))
          DIT := ← (do (undefined_bitvector 1))
          TCO := ← (do (undefined_bitvector 1))
          PM := ← (do (undefined_bitvector 1))
          PPEND := ← (do (undefined_bitvector 1))
          BTYPE := ← (do (undefined_bitvector 2))
          ZA := ← (do (undefined_bitvector 1))
          SM := ← (do (undefined_bitvector 1))
          ALLINT := ← (do (undefined_bitvector 1))
          SS := ← (do (undefined_bitvector 1))
          IL := ← (do (undefined_bitvector 1))
          EL := ← (do (undefined_bitvector 2))
          nRW := ← (do (undefined_bitvector 1))
          SP := ← (do (undefined_bitvector 1))
          Q := ← (do (undefined_bitvector 1))
          GE := ← (do (undefined_bitvector 4))
          SSBS := ← (do (undefined_bitvector 1))
          IT := ← (do (undefined_bitvector 8))
          J := ← (do (undefined_bitvector 1))
          T := ← (do (undefined_bitvector 1))
          E := ← (do (undefined_bitvector 1))
          M := ← (do (undefined_bitvector 5)) })

def __UNKNOWN_PARTIDtype (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def __UNKNOWN_PMGtype (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def undefined_PARTIDspaceType (_ : Unit) : SailM PARTIDspaceType := do
  (internal_pick [PIdSpace_Secure, PIdSpace_Root, PIdSpace_Realm, PIdSpace_NonSecure])

def undefined_MPAMinfo (_ : Unit) : SailM MPAMinfo := do
  (pure { mpam_sp := ← (do (undefined_PARTIDspaceType ()))
          partid := ← (do (undefined_bitvector 16))
          pmg := ← (do (undefined_bitvector 8)) })

def undefined_AccessType (_ : Unit) : SailM AccessType := do
  (internal_pick
    [AccessType_IFETCH, AccessType_GPR, AccessType_ASIMD, AccessType_SVE, AccessType_SME, AccessType_IC, AccessType_DC, AccessType_DCZero, AccessType_AT, AccessType_NV2, AccessType_SPE, AccessType_GCS, AccessType_GPTW, AccessType_TTW])

def undefined_MemOp (_ : Unit) : SailM MemOp := do
  (internal_pick [MemOp_LOAD, MemOp_STORE, MemOp_PREFETCH])

def undefined_VARange (_ : Unit) : SailM VARange := do
  (internal_pick [VARange_LOWER, VARange_UPPER])

def undefined_MemAtomicOp (_ : Unit) : SailM MemAtomicOp := do
  (internal_pick
    [MemAtomicOp_GCSSS1, MemAtomicOp_ADD, MemAtomicOp_BIC, MemAtomicOp_EOR, MemAtomicOp_ORR, MemAtomicOp_SMAX, MemAtomicOp_SMIN, MemAtomicOp_UMAX, MemAtomicOp_UMIN, MemAtomicOp_SWP, MemAtomicOp_CAS])

def undefined_CacheOp (_ : Unit) : SailM CacheOp := do
  (internal_pick [CacheOp_Clean, CacheOp_Invalidate, CacheOp_CleanInvalidate])

def undefined_CacheOpScope (_ : Unit) : SailM CacheOpScope := do
  (internal_pick [CacheOpScope_SetWay, CacheOpScope_PoU, CacheOpScope_PoC, CacheOpScope_PoE, CacheOpScope_PoP, CacheOpScope_PoDP, CacheOpScope_PoPA, CacheOpScope_ALLU, CacheOpScope_ALLUIS])

def undefined_CacheType (_ : Unit) : SailM CacheType := do
  (internal_pick [CacheType_Data, CacheType_Tag, CacheType_Data_Tag, CacheType_Instruction])

def undefined_AccessDescriptor (_ : Unit) : SailM AccessDescriptor := do
  (pure { acctype := ← (do (undefined_AccessType ()))
          el := ← (do (undefined_bitvector 2))
          ss := ← (do (undefined_SecurityState ()))
          acqsc := ← (do (undefined_bool ()))
          acqpc := ← (do (undefined_bool ()))
          relsc := ← (do (undefined_bool ()))
          limitedordered := ← (do (undefined_bool ()))
          exclusive := ← (do (undefined_bool ()))
          atomicop := ← (do (undefined_bool ()))
          modop := ← (do (undefined_MemAtomicOp ()))
          nontemporal := ← (do (undefined_bool ()))
          read := ← (do (undefined_bool ()))
          write := ← (do (undefined_bool ()))
          cacheop := ← (do (undefined_CacheOp ()))
          opscope := ← (do (undefined_CacheOpScope ()))
          cachetype := ← (do (undefined_CacheType ()))
          pan := ← (do (undefined_bool ()))
          transactional := ← (do (undefined_bool ()))
          nonfault := ← (do (undefined_bool ()))
          firstfault := ← (do (undefined_bool ()))
          first := ← (do (undefined_bool ()))
          contiguous := ← (do (undefined_bool ()))
          streamingsve := ← (do (undefined_bool ()))
          ls64 := ← (do (undefined_bool ()))
          mops := ← (do (undefined_bool ()))
          rcw := ← (do (undefined_bool ()))
          rcws := ← (do (undefined_bool ()))
          toplevel := ← (do (undefined_bool ()))
          varange := ← (do (undefined_VARange ()))
          a32lsmd := ← (do (undefined_bool ()))
          tagchecked := ← (do (undefined_bool ()))
          tagaccess := ← (do (undefined_bool ()))
          mpam := ← (do (undefined_MPAMinfo ())) })

def __UNKNOWN_AccessDescriptor (_ : Unit) : SailM AccessDescriptor := do
  (undefined_AccessDescriptor ())

def undefined_MemType (_ : Unit) : SailM MemType := do
  (internal_pick [MemType_Normal, MemType_Device])

def undefined_DeviceType (_ : Unit) : SailM DeviceType := do
  (internal_pick [DeviceType_GRE, DeviceType_nGRE, DeviceType_nGnRE, DeviceType_nGnRnE])

def undefined_MemAttrHints (_ : Unit) : SailM MemAttrHints := do
  (pure { attrs := ← (do (undefined_bitvector 2))
          hints := ← (do (undefined_bitvector 2))
          transient := ← (do (undefined_bool ())) })

def MemAttr_WB : (BitVec 2) := 0b11#2

def MemHint_RWA : (BitVec 2) := 0b11#2

def undefined_Shareability (_ : Unit) : SailM Shareability := do
  (internal_pick [Shareability_NSH, Shareability_ISH, Shareability_OSH])

def undefined_MemTagType (_ : Unit) : SailM MemTagType := do
  (internal_pick [MemTag_Untagged, MemTag_AllocationTagged, MemTag_CanonicallyTagged])

def undefined_MemoryAttributes (_ : Unit) : SailM MemoryAttributes := do
  (pure { memtype := ← (do (undefined_MemType ()))
          device := ← (do (undefined_DeviceType ()))
          inner := ← (do (undefined_MemAttrHints ()))
          outer := ← (do (undefined_MemAttrHints ()))
          shareability := ← (do (undefined_Shareability ()))
          tags := ← (do (undefined_MemTagType ()))
          notagaccess := ← (do (undefined_bool ()))
          xs := ← (do (undefined_bitvector 1)) })

def undefined_PASpace (_ : Unit) : SailM PASpace := do
  (internal_pick [PAS_NonSecure, PAS_Secure, PAS_Root, PAS_Realm])

def undefined_FullAddress (_ : Unit) : SailM FullAddress := do
  (pure { paspace := ← (do (undefined_PASpace ()))
          address := ← (do (undefined_bitvector 56)) })

def undefined_GPCF (_ : Unit) : SailM GPCF := do
  (internal_pick [GPCF_None, GPCF_AddressSize, GPCF_Walk, GPCF_EABT, GPCF_Fail])

def undefined_GPCFRecord (_ : Unit) : SailM GPCFRecord := do
  (pure { gpf := ← (do (undefined_GPCF ()))
          level := ← (do (undefined_int ())) })

def undefined_Fault (_ : Unit) : SailM Fault := do
  (internal_pick
    [Fault_None, Fault_AccessFlag, Fault_Alignment, Fault_Background, Fault_Domain, Fault_Permission, Fault_Translation, Fault_AddressSize, Fault_SyncExternal, Fault_SyncExternalOnWalk, Fault_SyncParity, Fault_SyncParityOnWalk, Fault_GPCFOnWalk, Fault_GPCFOnOutput, Fault_AsyncParity, Fault_AsyncExternal, Fault_TagCheck, Fault_Debug, Fault_TLBConflict, Fault_BranchTarget, Fault_HWUpdateAccessFlag, Fault_Lockdown, Fault_Exclusive, Fault_ICacheMaint])

def undefined_ErrorState (_ : Unit) : SailM ErrorState := do
  (internal_pick [ErrorState_UC, ErrorState_UEU, ErrorState_UEO, ErrorState_UER, ErrorState_CE, ErrorState_Uncategorized, ErrorState_IMPDEF])

def undefined_FaultRecord (_ : Unit) : SailM FaultRecord := do
  (pure { statuscode := ← (do (undefined_Fault ()))
          access := ← (do (undefined_AccessDescriptor ()))
          ipaddress := ← (do (undefined_FullAddress ()))
          gpcf := ← (do (undefined_GPCFRecord ()))
          paddress := ← (do (undefined_FullAddress ()))
          gpcfs2walk := ← (do (undefined_bool ()))
          s2fs1walk := ← (do (undefined_bool ()))
          write := ← (do (undefined_bool ()))
          s1tagnotdata := ← (do (undefined_bool ()))
          tagaccess := ← (do (undefined_bool ()))
          level := ← (do (undefined_int ()))
          extflag := ← (do (undefined_bitvector 1))
          secondstage := ← (do (undefined_bool ()))
          assuredonly := ← (do (undefined_bool ()))
          toplevel := ← (do (undefined_bool ()))
          overlay := ← (do (undefined_bool ()))
          dirtybit := ← (do (undefined_bool ()))
          domain := ← (do (undefined_bitvector 4))
          merrorstate := ← (do (undefined_ErrorState ()))
          debugmoe := ← (do (undefined_bitvector 4)) })

def undefined_PhysMemRetStatus (_ : Unit) : SailM PhysMemRetStatus := do
  (pure { statuscode := ← (do (undefined_Fault ()))
          extflag := ← (do (undefined_bitvector 1))
          merrorstate := ← (do (undefined_ErrorState ()))
          store64bstatus := ← (do (undefined_bitvector 64)) })

def undefined_Constraint (_ : Unit) : SailM Constraint := do
  (internal_pick
    [Constraint_NONE, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_UNDEFEL0, Constraint_NOP, Constraint_TRUE, Constraint_FALSE, Constraint_DISABLED, Constraint_UNCOND, Constraint_COND, Constraint_ADDITIONAL_DECODE, Constraint_WBSUPPRESS, Constraint_FAULT, Constraint_LIMITED_ATOMICITY, Constraint_NVNV1_00, Constraint_NVNV1_01, Constraint_NVNV1_11, Constraint_EL1TIMESTAMP, Constraint_EL2TIMESTAMP, Constraint_OSH, Constraint_ISH, Constraint_NSH, Constraint_NC, Constraint_WT, Constraint_WB, Constraint_FORCE, Constraint_FORCENOSLCHECK, Constraint_MAPTOALLOCATED, Constraint_PMSCR_PCT_VIRT])

def __UNKNOWN_Constraint (_ : Unit) : SailM Constraint := do
  (undefined_Constraint ())

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def read_gpr (n : Nat) : SailM (BitVec 64) := do
  match n with
  | 0 => readReg R0
  | 1 => readReg R1
  | 2 => readReg R2
  | 3 => readReg R3
  | 4 => readReg R4
  | 5 => readReg R5
  | 6 => readReg R6
  | 7 => readReg R7
  | 8 => readReg R8
  | 9 => readReg R9
  | 10 => readReg R10
  | 11 => readReg R11
  | 12 => readReg R12
  | 13 => readReg R13
  | 14 => readReg R14
  | 15 => readReg R15
  | 16 => readReg R16
  | 17 => readReg R17
  | 18 => readReg R18
  | 19 => readReg R19
  | 20 => readReg R20
  | 21 => readReg R21
  | 22 => readReg R22
  | 23 => readReg R23
  | 24 => readReg R24
  | 25 => readReg R25
  | 26 => readReg R26
  | 27 => readReg R27
  | 28 => readReg R28
  | 29 => readReg R29
  | _ => readReg R30

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def write_gpr (n : Nat) (v : (BitVec 64)) : SailM Unit := do
  match n with
  | 0 => writeReg R0 v
  | 1 => writeReg R1 v
  | 2 => writeReg R2 v
  | 3 => writeReg R3 v
  | 4 => writeReg R4 v
  | 5 => writeReg R5 v
  | 6 => writeReg R6 v
  | 7 => writeReg R7 v
  | 8 => writeReg R8 v
  | 9 => writeReg R9 v
  | 10 => writeReg R10 v
  | 11 => writeReg R11 v
  | 12 => writeReg R12 v
  | 13 => writeReg R13 v
  | 14 => writeReg R14 v
  | 15 => writeReg R15 v
  | 16 => writeReg R16 v
  | 17 => writeReg R17 v
  | 18 => writeReg R18 v
  | 19 => writeReg R19 v
  | 20 => writeReg R20 v
  | 21 => writeReg R21 v
  | 22 => writeReg R22 v
  | 23 => writeReg R23 v
  | 24 => writeReg R24 v
  | 25 => writeReg R25 v
  | 26 => writeReg R26 v
  | 27 => writeReg R27 v
  | 28 => writeReg R28 v
  | 29 => writeReg R29 v
  | _ => writeReg R30 v

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def get_R (n : Nat) : SailM (BitVec 64) := do
  (read_gpr n)

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 30 -/
def set_R (n : Nat) (v : (BitVec 64)) : SailM Unit := do
  (write_gpr n v)

def undefined_BranchType (_ : Unit) : SailM BranchType := do
  (internal_pick
    [BranchType_DIRCALL, BranchType_INDCALL, BranchType_ERET, BranchType_DBGEXIT, BranchType_RET, BranchType_DIR, BranchType_INDIR, BranchType_EXCEPTION, BranchType_TMFAIL, BranchType_RESET, BranchType_UNKNOWN])

def DefaultPARTID : PARTIDtype := (integer_subrange 0 15 0)

def DefaultPMG : PMGtype := (integer_subrange 0 7 0)

def undefined_Regime (_ : Unit) : SailM Regime := do
  (internal_pick [Regime_EL3, Regime_EL30, Regime_EL2, Regime_EL20, Regime_EL10])

def undefined_TGx (_ : Unit) : SailM TGx := do
  (internal_pick [TGx_4KB, TGx_16KB, TGx_64KB])

def undefined_TLBContext (_ : Unit) : SailM TLBContext := do
  (pure { ss := ← (do (undefined_SecurityState ()))
          regime := ← (do (undefined_Regime ()))
          vmid := ← (do (undefined_bitvector 16))
          asid := ← (do (undefined_bitvector 16))
          nG := ← (do (undefined_bitvector 1))
          ipaspace := ← (do (undefined_PASpace ()))
          includes_s1_name := ← (do (undefined_bool ()))
          includes_s2_name := ← (do (undefined_bool ()))
          includes_gpt_name := ← (do (undefined_bool ()))
          ia := ← (do (undefined_bitvector 64))
          tg := ← (do (undefined_TGx ()))
          cnp := ← (do (undefined_bitvector 1))
          level := ← (do (undefined_int ()))
          isd128 := ← (do (undefined_bool ()))
          xs := ← (do (undefined_bitvector 1)) })

def undefined_AddressDescriptor (_ : Unit) : SailM AddressDescriptor := do
  (pure { fault := ← (do (undefined_FaultRecord ()))
          memattrs := ← (do (undefined_MemoryAttributes ()))
          paddress := ← (do (undefined_FullAddress ()))
          tlbcontext := ← (do (undefined_TLBContext ()))
          s1assured := ← (do (undefined_bool ()))
          s2fs1mro := ← (do (undefined_bool ()))
          mecid := ← (do (undefined_bitvector 16))
          vaddress := ← (do (undefined_bitvector 64)) })

def MAX_VL : Nat := 2048

def undefined_GCSInstruction (_ : Unit) : SailM GCSInstruction := do
  (internal_pick [GCSInstType_PRET, GCSInstType_POPM, GCSInstType_PRETAA, GCSInstType_PRETAB, GCSInstType_SS1, GCSInstType_SS2, GCSInstType_POPCX, GCSInstType_POPX])

def undefined_TMState (_ : Unit) : SailM TMState := do
  (pure { depth := ← (do (undefined_int ()))
          Rt := ← (do (undefined_int ()))
          nPC := ← (do (undefined_bitvector 64))
          X := ← (do (undefined_vector 31 (← (undefined_bitvector 64))))
          Z := ← (do (undefined_vector 32 (← (undefined_bitvector 2048))))
          P := ← (do (undefined_vector 16 (← (undefined_bitvector 256))))
          FFR := ← (do (undefined_bitvector 256))
          SP := ← (do (undefined_bitvector 64))
          FPCR := ← (do (undefined_bitvector 64))
          FPSR := ← (do (undefined_bitvector 64))
          ICC_PMR_EL1 := ← (do (undefined_bitvector 64))
          GCSPR_ELx := ← (do (undefined_bitvector 64))
          nzcv := ← (do (undefined_bitvector 4))
          D := ← (do (undefined_bitvector 1))
          A := ← (do (undefined_bitvector 1))
          I := ← (do (undefined_bitvector 1))
          F := ← (do (undefined_bitvector 1)) })

def undefined_ExtendType (_ : Unit) : SailM ExtendType := do
  (internal_pick [ExtendType_SXTB, ExtendType_SXTH, ExtendType_SXTW, ExtendType_SXTX, ExtendType_UXTB, ExtendType_UXTH, ExtendType_UXTW, ExtendType_UXTX])

def undefined_ShiftType (_ : Unit) : SailM ShiftType := do
  (internal_pick [ShiftType_LSL, ShiftType_LSR, ShiftType_ASR, ShiftType_ROR])

def undefined_LogicalOp (_ : Unit) : SailM LogicalOp := do
  (internal_pick [LogicalOp_AND, LogicalOp_EOR, LogicalOp_ORR])

def undefined_ImmediateOp (_ : Unit) : SailM ImmediateOp := do
  (internal_pick [ImmediateOp_MOVI, ImmediateOp_MVNI, ImmediateOp_ORR, ImmediateOp_BIC])

def CFG_MPAM_none : (BitVec 4) := 0b0000#4

def CFG_MPAM_frac_none : (BitVec 4) := 0b0000#4

def undefined_HCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_HCR_EL2_Type_E2H (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 34 34)

def _get_HCR_EL2_Type_TGE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 27 27)

def HaveAArch64 (_ : Unit) : SailM Bool := do
  ((((IsFeatureImplemented FEAT_AA64EL0) <||> (do
    (IsFeatureImplemented FEAT_AA64EL1))) <||> (do
    (IsFeatureImplemented FEAT_AA64EL2))) <||> (do
    (IsFeatureImplemented FEAT_AA64EL3)))

def HaveSecureEL2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SEL2)

def HaveVirtHostExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_VHE)

def undefined_SCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_SCR_EL3_Type_EEL2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _get_SCR_EL3_Type_GCSEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 39 39)

def _get_HCRX_EL2_Type_GCSEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _get_SCR_EL3_Type_HXEn (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_SCR_EL3_Type_NSE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)

def HaveAArch32EL (el : (BitVec 2)) : Bool :=
  (el == EL0)

def HaveEL (el : (BitVec 2)) : Bool :=
  true

/-- Type quantifiers: k_secure : Bool -/
def ELStateUsingAArch32K (el : (BitVec 2)) (secure : Bool) : SailM (Bool × Bool) := do
  if ((! (HaveAArch32EL el)) : Bool)
  then (pure (true, false))
  else
  (do
  if ((secure && (el == EL2)) : Bool)
  then (pure (true, false))
  else
  (do
  if ((! (← (HaveAArch64 ()))) : Bool)
  then (pure (true, true))
  else
    (do
      let aarch32 ← (( do (__UNKNOWN_boolean ()) ) : SailM Bool )
      let known : Bool := true
      let aarch32_below_el3 ← (( do
        (((pure (HaveEL EL3)) <&&> (do
          (((pure (! secure)) <||> (do
            (pure (! (← (HaveSecureEL2Ext ())))))) <||> (do
            (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 0#1)))))) <&&> (do
          (pure ((_get_SCR_EL3_Type_RW (← readReg SCR_EL3)) == 0#1)))) ) : SailM Bool )
      let aarch32_at_el1 ← (( do
        ((pure aarch32_below_el3) <||> (do
          ((((pure (HaveEL EL2)) <&&> (do
            ((pure (! secure)) <||> (do
              ((HaveSecureEL2Ext ()) <&&> (do
                (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 1#1)))))))) <&&> (do
            (pure (! (←((HaveVirtHostExt ()) <&&> (do (pure (((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_TGE (← readReg HCR_EL2))) == 0b11#2))))))))) <&&> (do
            (pure ((_get_HCR_EL2_Type_RW (← readReg HCR_EL2)) == 0#1)))))) ) : SailM Bool )
      let (aarch32, known) ← (( do
        if (((el == EL0) && (! aarch32_at_el1)) : Bool)
        then
          (do
            let (aarch32, known) ← (( do
              if (((← readReg PSTATE).EL == EL0) : Bool)
              then
                (do
                  let aarch32 ← do (pure ((← readReg PSTATE).nRW == 1#1))
                  (pure (aarch32, known)))
              else
                (let known : Bool := false
                (pure (aarch32, known))) ) : SailM (Bool × Bool) )
            (pure (aarch32, known)))
        else
          (let aarch32 : Bool := ((aarch32_below_el3 && (el != EL3)) || (aarch32_at_el1 && ((el == EL1) || (el == EL0))))
          (pure (aarch32, known))) ) : SailM (Bool × Bool) )
      let aarch32 ← (( do
        if ((! known) : Bool)
        then (do (__UNKNOWN_boolean ()))
        else (pure aarch32) ) : SailM Bool )
      (pure (known, aarch32)))))

/-- Type quantifiers: k_secure : Bool -/
def ELStateUsingAArch32 (el : (BitVec 2)) (secure : Bool) : SailM Bool := do
  let aarch32 ← (( do (undefined_bool ()) ) : SailM Bool )
  let known ← (( do (undefined_bool ()) ) : SailM Bool )
  let (aarch32, known) ← (( do
    let (tup__0, tup__1) ← do (ELStateUsingAArch32K el secure)
    let known : Bool := tup__0
    let aarch32 : Bool := tup__1
    (pure (aarch32, known)) ) : SailM (Bool × Bool) )
  sail_assert known "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:3453.16-3453.17"
  (pure aarch32)

def undefined_SCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def SCR_GEN_read (_ : Unit) : SailM (BitVec 64) := do
  sail_assert (HaveEL EL3) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:3479.22-3479.23"
  let r ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let r ← (( do
    if ((! (← (HaveAArch64 ()))) : Bool)
    then (do (pure (Sail.BitVec.zeroExtend (← readReg SCR) 64)))
    else (do readReg SCR_EL3) ) : SailM (BitVec 64) )
  (pure (Mk_SCRType r))

def HaveStatisticalProfilingv1p2 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPEv1p2)

def HighestEL (_ : Unit) : (BitVec 2) :=
  if ((HaveEL EL3) : Bool)
  then EL3
  else
  (if ((HaveEL EL2) : Bool)
  then EL2
  else EL1)

def HasArchVersion (version : ArchVersion) : Bool :=
  true

def ImpDefBool (x : String) : SailM Bool := do
  if ((x == "the PE resets into EL2 or EL3") : Bool)
  then (pure ((EL2 == (HighestEL ())) || (EL3 == (HighestEL ()))))
  else
  (do
  if ((x == "the PE resets into EL1") : Bool)
  then (pure (EL1 == (HighestEL ())))
  else
  (do
  if ((x == "the PE resets into EL2") : Bool)
  then (pure (EL2 == (HighestEL ())))
  else
  (do
  if ((x == "the PE resets into EL3") : Bool)
  then (pure (EL3 == (HighestEL ())))
  else
  (do
  if ((x == "IMPLEMENTED_ITD") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_CP15BEN") : Bool)
  then (pure true)
  else
  (do
  if ((x == "in a system that supports only a single Security state") : Bool)
  then (pure false)
  else
  (do
  if ((x == "access is Secure, in a system that supports two Security states") : Bool)
  then (pure false)
  else
  (do
  if ((x == "GICD_CTLR.DS==0, Secure access") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has FP16 extension") : Bool)
  then readReg FEAT_FP16_IMPLEMENTED
  else
  (do
  if ((x == "Edge-triggered SError") : Bool)
  then (pure false)
  else
  (do
  if ((x == "AMEVCNTR1[m] is fixed") : Bool)
  then (pure false)
  else
  (do
  if ((x == "AMEVCNTR1_EL0[m] is fixed") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has LRCPC3 support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "accessed from EL0") : Bool)
  then (pure ((← readReg PSTATE).EL == EL0))
  else
  (do
  if ((x == "Highest EL using AArch64") : Bool)
  then (pure (! (← readReg __highest_el_aarch32)))
  else
  (do
  if ((x == "PE can reset into AArch64 state") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PE can reset into AArch32 state") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ") : Bool)
  then (pure false)
  else
  (do
  if ((x == "System register access to the PE Trace Unit registers is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "AArch32 floating-point is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "the implementation includes a PMU event export bus") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Edge-triggered SError") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Support trapping of floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 16-bit VMID") : Bool)
  then readReg FEAT_VMID16_IMPLEMENTED
  else
  (do
  if ((x == "DC_ZVA tag fault reported with lowest faulting address") : Bool)
  then (pure true)
  else
  (do
  if ((x == "When PoC is before any level of cache, data cache maintenance operations are NOP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "DCIMVAC generates watchpoint") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Trapped by MDCR_EL2.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Trapped by MDCR_EL3.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Trapped by HDCR.TDOSA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "EL3 trap priority when SDD == '1'") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Address Size Fault on LPA descriptor bits [15:12]") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5 trapped by HCR.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR5 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Trace Architecture functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space Supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space Traps Supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Reserved Control Space EL0 Trapped") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Illegal Execution State on return to AArch32") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Floating-Point Traps Information") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Condition valid for trapped T32") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Translation fault on misprogrammed contiguous bit") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Virtual SError syndrome valid") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Have CRC extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Report I-cache maintenance fault in IFSR") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Permission fault on EL0 IC_IVAU execution") : Bool)
  then (pure false)
  else
  (do
  if ((x == "UNDEF unallocated CP15 access at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Align PC on illegal exception return") : Bool)
  then (pure true)
  else
  (do
  if ((x == "EL from SPSR on illegal exception return") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has SHA1 Crypto instructions") : Bool)
  then readReg FEAT_SHA1_IMPLEMENTED
  else
  (do
  if ((x == "Has SHA256 Crypto instructions") : Bool)
  then readReg FEAT_SHA256_IMPLEMENTED
  else
  (do
  if ((x == "Has 128-bit form of PMULL instructions") : Bool)
  then (readReg FEAT_AES_IMPLEMENTED <&&> (do readReg FEAT_PMULL_IMPLEMENTED))
  else
  (do
  if ((x == "vector instructions set TFV to 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JOSCR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JMCR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "JIDR UNDEFINED at EL0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has accumulate FP16 product into FP32 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Dot Product extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SHA512 Crypto instructions") : Bool)
  then readReg FEAT_SHA512_IMPLEMENTED
  else
  (do
  if ((x == "Has SHA3 Crypto instructions") : Bool)
  then readReg FEAT_SHA3_IMPLEMENTED
  else
  (do
  if ((x == "Has SM3 Crypto instructions") : Bool)
  then readReg FEAT_SM3_IMPLEMENTED
  else
  (do
  if ((x == "Has SM4 Crypto instructions") : Bool)
  then readReg FEAT_SM4_IMPLEMENTED
  else
  (do
  if ((x == "CPY* instructions use Option A") : Bool)
  then readReg __cpy_mops_option_a_supported
  else
  (do
  if ((x == "CPYF* instructions use Option A") : Bool)
  then readReg __cpyf_mops_option_a_supported
  else
  (do
  if ((x == "SET* instructions use Option A") : Bool)
  then readReg __set_mops_option_a_supported
  else
  (do
  if ((x == "SETG* instructions use Option A") : Bool)
  then readReg __setg_mops_option_a_supported
  else
  (do
  if ((x == "Has PMUv3 threshold extension") : Bool)
  then readReg FEAT_PMUv3_TH_IMPLEMENTED
  else
  (do
  if ((x == "Has PMUv3 fixed-function instruction counter") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Flag manipulate extension") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Nested Virtualization") : Bool)
  then readReg FEAT_NV_IMPLEMENTED
  else
  (do
  if ((x == "Has support for Enhanced Nested Virtualization") : Bool)
  then readReg FEAT_NV2_IMPLEMENTED
  else
  (do
  if ((x == "BBM level 1 or 2 support nT bit causes Translation Fault") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Apply effective shareability at stage 1") : Bool)
  then readReg __apply_effective_shareability
  else
  (do
  if ((x == "Has MPAM extension") : Bool)
  then readReg FEAT_MPAM_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced MPAMv0p1 extension") : Bool)
  then ((pure ((← readReg __mpam_major) == 0b0000#4)) <&&> (do (pure ((← readReg __mpam_frac) == 0b0001#4))))
  else
  (do
  if ((x == "Has enhanced MPAMv1p1 extension") : Bool)
  then ((pure ((← readReg __mpam_major) == 0b0001#4)) <&&> (do (pure ((← readReg __mpam_frac) == 0b0001#4))))
  else
  (do
  if ((x == "Has EMPAM SDEFLT") : Bool)
  then readReg __empam_sdeflt_implemented
  else
  (do
  if ((x == "Has EMPAM FORCE_NS") : Bool)
  then readReg __empam_force_ns_implemented
  else
  (do
  if ((x == "EMPAM FORCE_NS is RAO") : Bool)
  then readReg __empam_force_ns_RAO
  else
  (do
  if ((x == "Has EMPAM TIDR") : Bool)
  then readReg __empam_tidr_implemented
  else
  (do
  if ((x == "Has AArch32 hierarchical permission disables") : Bool)
  then readReg FEAT_AA32HPD_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced PAC functionality") : Bool)
  then readReg FEAT_EPAC_IMPLEMENTED
  else
  (do
  if ((x == "Has enhanced PAC 2 functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has FPAC functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has FPAC Combined functionality") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has MTE extension") : Bool)
  then (pure ((BitVec.toNat (← readReg __mte_implemented)) == (BitVec.toNat 0b0001#4)))
  else
  (do
  if ((x == "Has MTE2 extension") : Bool)
  then (pure ((BitVec.toNat (← readReg __mte_implemented)) == (BitVec.toNat 0b0010#4)))
  else
  (do
  if ((x == "Has MTE Asynchronous Faulting extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has Store-only Tag Checking support") : Bool)
  then readReg FEAT_MTE_STORE_ONLY_IMPLEMENTED
  else
  (do
  if ((x == "Has CLRBHB instruction") : Bool)
  then readReg FEAT_CLRBHB_IMPLEMENTED
  else
  (do
  if ((x == "SPE PAT for tag unchecked access zero") : Bool)
  then (pure true)
  else
  (do
  if ((x == "SPE non-tbi tag is zero") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch64 DGH extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Performance Monitors extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has RNG extension") : Bool)
  then readReg FEAT_RNG_IMPLEMENTED
  else
  (do
  if ((x == "Has Small Translation Table extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Secure-only implementation") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Non-secure only implementation") : Bool)
  then (pure false)
  else
  (do
  if ((x == "OS Double Lock is implemented") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Have Common Short Sequence Compression instructions extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE ISA") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE FP32 Matrix Multiply extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE FP64 Matrix Multiply extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 AES extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 128 bit PMULL extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA3 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA256 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SHA512 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SM4 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2 SM3 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2GF  extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SVE2.1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME extension") : Bool)
  then readReg FEAT_SME_IMPLEMENTED
  else
  (do
  if ((x == "SME only") : Bool)
  then readReg __sme_only
  else
  (do
  if ((x == "Has SME priority control") : Bool)
  then readReg __has_sme_priority_control
  else
  (do
  if ((x == "Have SME FA64 extension") : Bool)
  then readReg FEAT_SME_FA64_IMPLEMENTED
  else
  (do
  if ((x == "No tag checking of SME LDR & STR instructions") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Shared SMCU") : Bool)
  then (pure true)
  else
  (do
  if ((x == "MPAMSM_EL1 label precedence") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have EBF16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2.1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have SME2.1 half-precision floating-point instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Have non-widening BFloat16 instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Transactional Memory extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Memory Region does not support Transactional access") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has AArch64 BFloat16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has TWED extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch32 BFloat16 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch64 Int8 Mat Mul extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has AArch32 Int8 Mat Mul extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_MMFR4_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_ISAR6_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_AA64MMFR4_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_AA64SMFR0_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Branch Record Buffer Extension") : Bool)
  then readReg FEAT_BRBE_IMPLEMENTED
  else
  (do
  if ((x == "ISB generates Branch records") : Bool)
  then readReg __isb_is_branch
  else
  (do
  if ((x == "Has BRBEv1p1 extension") : Bool)
  then readReg FEAT_BRBEv1p1_IMPLEMENTED
  else
  (do
  if ((x == "ID_AA64ZFR0_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_DFR1_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_DFR1 trapped by HCR.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "ID_PFR2_EL1 trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Unallocated encodings trapped by HCR_EL2.TID3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Report abort using Long-descriptor format") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Fault on TxSZ value above maximum") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Fault on TxSZ value below minimum") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has 52-bit IPA and PA support") : Bool)
  then readReg FEAT_LPA2_IMPLEMENTED
  else
  (do
  if ((x == "Has 56-bit PA support") : Bool)
  then readReg FEAT_D128_IMPLEMENTED
  else
  (do
  if ((x == "Has 56-bit VA support") : Bool)
  then readReg FEAT_LVA3_IMPLEMENTED
  else
  (do
  if ((x == "Has 128-bit Descriptor support") : Bool)
  then readReg FEAT_D128_IMPLEMENTED
  else
  (do
  if ((x == "Has S1 Permission Indirection support") : Bool)
  then readReg FEAT_S1PIE_IMPLEMENTED
  else
  (do
  if ((x == "Has S1 Permission Overlay support") : Bool)
  then readReg FEAT_S1POE_IMPLEMENTED
  else
  (do
  if ((x == "Has S2 Permission Indirection support") : Bool)
  then readReg FEAT_S2PIE_IMPLEMENTED
  else
  (do
  if ((x == "Has S2 Permission Overlay support") : Bool)
  then readReg FEAT_S2POE_IMPLEMENTED
  else
  (do
  if ((x == "Has Translation Hardening Extension") : Bool)
  then readReg FEAT_THE_IMPLEMENTED
  else
  (do
  if ((x == "Has LSE128") : Bool)
  then readReg FEAT_LSE128_IMPLEMENTED
  else
  (do
  if ((x == "Has SysReg128") : Bool)
  then readReg FEAT_SYSREG128_IMPLEMENTED
  else
  (do
  if ((x == "Has SysInstr128") : Bool)
  then readReg FEAT_SYSINSTR128_IMPLEMENTED
  else
  (do
  if ((x == "Arch has TCR2") : Bool)
  then readReg FEAT_TCR2_IMPLEMENTED
  else
  (do
  if ((x == "Arch has SCTLR2") : Bool)
  then readReg FEAT_SCTLR2_IMPLEMENTED
  else
  (do
  if ((x == "Has 4K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 16K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has 64K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 4K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 16K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Stage 2 64K Translation Granule") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has PAN3 extension") : Bool)
  then readReg FEAT_PAN3_IMPLEMENTED
  else
  (do
  if ((x == "SCR_EL3.SIF affects EPAN") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has MTE3 extension") : Bool)
  then readReg FEAT_MTE3_IMPLEMENTED
  else
  (do
  if ((x == "Has MTE Asymmetric Faults extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has MTE tag access permission extension") : Bool)
  then readReg FEAT_MTE_PERM_IMPLEMENTED
  else
  (do
  if ((x == "Has Load Store 64-Byte instruction support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Memory location supports ST64B and LD64B") : Bool)
  then readReg FEAT_LS64_IMPLEMENTED
  else
  (do
  if ((x == "Has Store 64-Byte with return instruction support") : Bool)
  then readReg FEAT_LS64_V_IMPLEMENTED
  else
  (do
  if ((x == "Has Store 64-Byte EL0 with return instruction support") : Bool)
  then readReg FEAT_LS64_ACCDATA_IMPLEMENTED
  else
  (do
  if ((x == "Has increased Reciprocal Estimate and Square Root Estimate precision support") : Bool)
  then readReg __feat_rpres
  else
  (do
  if ((x == "Has SPEv1p1 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "SPE SyncExternal as SError") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE async External abort") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Implicit Error Synchronization Barrier before Exception") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE TTW fault External abort") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPEv1p2 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event [x] is not implemented, or filtering on event [x] is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 63 is not implemented, or filtering on event 63 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 62 is not implemented, or filtering on event 62 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 61 is not implemented, or filtering on event 61 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 60 is not implemented, or filtering on event 60 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 59 is not implemented, or filtering on event 59 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 58 is not implemented, or filtering on event 58 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 57 is not implemented, or filtering on event 57 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 56 is not implemented, or filtering on event 56 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 55 is not implemented, or filtering on event 55 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 54 is not implemented, or filtering on event 54 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 53 is not implemented, or filtering on event 53 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 52 is not implemented, or filtering on event 52 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 51 is not implemented, or filtering on event 51 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 50 is not implemented, or filtering on event 50 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 49 is not implemented, or filtering on event 49 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 48 is not implemented, or filtering on event 48 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 31 is not implemented, or filtering on event 31 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 30 is not implemented, or filtering on event 30 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 29 is not implemented, or filtering on event 29 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 28 is not implemented, or filtering on event 28 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 27 is not implemented, or filtering on event 27 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 26 is not implemented, or filtering on event 26 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 25 is not implemented, or filtering on event 25 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 24 is not implemented, or filtering on event 24 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 23 is not implemented, or filtering on event 23 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 22 is not implemented, or filtering on event 22 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 21 is not implemented, or filtering on event 21 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 20 is not implemented, or filtering on event 20 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 19 is not implemented, or filtering on event 19 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 18 is not implemented, or filtering on event 18 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 17 is not implemented, or filtering on event 17 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 16 is not implemented, or filtering on event 16 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 15 is not implemented, or filtering on event 15 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 14 is not implemented, or filtering on event 14 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 13 is not implemented, or filtering on event 13 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "event 12 is not implemented, or filtering on event 12 is not supported") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE get prev br if not br") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on eret") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on isb") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE prev br on exception") : Bool)
  then (pure false)
  else
  (do
  if ((x == "SPE 16bit counters") : Bool)
  then (HaveStatisticalProfilingv1p2 ())
  else
  (do
  if ((x == "filtering on event 2 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 4 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 8 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 9 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "filtering on event 10 is optionally supported") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 8 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 9 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 10 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 19 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 20 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 21 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 22 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "event 23 is implemented") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPEv1p4 extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has SPE_FDS extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has RME extension") : Bool)
  then readReg FEAT_RME_IMPLEMENTED
  else
  (do
  if ((x == "GPC Fault on DC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Realm EL2&0 regime affects EPAN") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has feature WFxT") : Bool)
  then readReg FEAT_WFxT_IMPLEMENTED
  else
  (do
  if ((x == "Has large 52-bit PA/IPA support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has Enhanced Counter Virtualization extension") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Has large 52-bit VA support") : Bool)
  then (pure true)
  else
  (do
  if ((x == "the PE supports sampling of speculative instructions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Debug has Software Lock") : Bool)
  then (pure (! (HasArchVersion v8Ap4)))
  else
  (do
  if ((x == "External abort signaled in-band synchronously") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PMU has Software Lock") : Bool)
  then (pure false)
  else
  (do
  if ((x == "CTI has Software Lock") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has PAC QARMA3 functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMP functionality") : Bool)
  then (pure (! (←(readReg FEAT_PACQARMA3_IMPLEMENTED <||> (do readReg FEAT_PACQARMA5_IMPLEMENTED)))))
  else
  (do
  if ((x == "Has PAC QARMA3 Auth functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA3 Generic functionality") : Bool)
  then readReg FEAT_PACQARMA3_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 Auth functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC QARMA5 Generic functionality") : Bool)
  then readReg FEAT_PACQARMA5_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMPDEF Auth functionality") : Bool)
  then readReg FEAT_PACIMP_IMPLEMENTED
  else
  (do
  if ((x == "Has PAC IMPDEF Generic functionality") : Bool)
  then readReg FEAT_PACIMP_IMPLEMENTED
  else
  (do
  if ((x == "Bit 55 determines the size of the PAC field") : Bool)
  then readReg FEAT_CONSTPACFIELD_IMPLEMENTED
  else
  (do
  if ((x == "FEAT_LSE2: access is atomic") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has Generic Counter Scaling support") : Bool)
  then readReg FEAT_CNTSC_IMPLEMENTED
  else
  (do
  if ((x == "No tag checking of SIMD&FP loads and stores in Streaming SVE mode") : Bool)
  then (pure false)
  else
  (do
  if ((x == "No tag checking of ZA loads and stores") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Has MTE4 extension") : Bool)
  then readReg FEAT_MTE4_IMPLEMENTED
  else
  (do
  if ((x == "Has Canonical Tag Checking support") : Bool)
  then readReg FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 2") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 4") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 5") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 6") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 7") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 8") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 9") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 10") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 11") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 12") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 13") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 14") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor is implemented for counter 15") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 0") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 1") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 2") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 3") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 4") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 5") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 6") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 7") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 8") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 9") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 10") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 11") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 12") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 13") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 14") : Bool)
  then (pure true)
  else
  (do
  if ((x == "G1 activity monitor offset is implemented for counter 15") : Bool)
  then (pure true)
  else
  (do
  if ((x == "No fault generated for DC operations if PoC is before any level of cache") : Bool)
  then (pure false)
  else
  (do
  if ((x == "No fault generated for DC operations if PoU is before any level of cache") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Generate access flag fault on IC/DC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate translation fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate access flag fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Generate address size fault on IC operations") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IC_IVAU generates Permission fault at EL0 without read permission") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Instruction Cache needs translation") : Bool)
  then (pure true)
  else
  (do
  if ((x == "reset into AArch32") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Memory system does not supports PoP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Memory system does not supports PoDP") : Bool)
  then (pure false)
  else
  (do
  if ((x == "Arch has AIE") : Bool)
  then (pure true)
  else
  (do
  if ((x == "read") : Bool)
  then (pure true)
  else
  (do
  if ((x == "written") : Bool)
  then (pure true)
  else
  (do
  if ((x == "PFAR_ELx is valid") : Bool)
  then (pure true)
  else
  (do
  if ((x == "Apply granule protection check on DC to PoE") : Bool)
  then (pure false)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Input Denormal floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Inexact floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Underflow floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Overflow floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions") : Bool)
  then (pure true)
  else
  (do
  if ((x == "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions") : Bool)
  then (pure true)
  else
    (do
      let _ : Unit := (print_endline (String.append x "is an unrecognized IMPLEMENTATION_DEFINED boolean"))
      sail_assert false "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/impdefs.sail:694.20-694.21"
      throw Error.Exit))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def __IMPDEF_boolean (x : String) : SailM Bool := do
  (ImpDefBool x)

def IsSecureBelowEL3 (_ : Unit) : SailM Bool := do
  if ((HaveEL EL3) : Bool)
  then (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 0#1))
  else
  (do
  if ((←((pure (HaveEL EL2)) <&&> (do
       ((pure (! (← (HaveSecureEL2Ext ())))) <||> (do
         (pure (! (← (HaveAArch64 ()))))))))) : Bool)
  then (pure false)
  else (__IMPDEF_boolean "Secure-only implementation"))

def ELUsingAArch32 (el : (BitVec 2)) : SailM Bool := do
  (ELStateUsingAArch32 el (← (IsSecureBelowEL3 ())))

def SecureOnlyImplementation (_ : Unit) : SailM Bool := do
  (__IMPDEF_boolean "Secure-only implementation")

def IsSecureEL2Enabled (_ : Unit) : SailM Bool := do
  if ((←((pure (HaveEL EL2)) <&&> (do
       (HaveSecureEL2Ext ())))) : Bool)
  then
    (do
      if ((HaveEL EL3) : Bool)
      then
        (do
          if ((←((pure (! (← (ELUsingAArch32 EL3)))) <&&> (do
               (pure ((_get_SCR_EL3_Type_EEL2 (← readReg SCR_EL3)) == 1#1))))) : Bool)
          then (pure true)
          else (pure false))
      else (SecureOnlyImplementation ()))
  else (pure false)

def EL2Enabled (_ : Unit) : SailM Bool := do
  ((pure (HaveEL EL2)) <&&> (do
    (((pure (! (HaveEL EL3))) <||> (do
      (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 1#1)))) <||> (do
      (IsSecureEL2Enabled ())))))

def HaveAArch32 (_ : Unit) : Bool :=
  true

def UsingAArch32 (_ : Unit) : SailM Bool := do
  let aarch32 ← (( do (pure ((← readReg PSTATE).nRW == 1#1)) ) : SailM Bool )
  let _ ← (( do
    if ((! (HaveAArch32 ())) : Bool)
    then sail_assert (! aarch32) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4029.32-4029.33"
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((! (← (HaveAArch64 ()))) : Bool)
    then sail_assert aarch32 "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4032.22-4032.23"
    else (pure ()) ) : SailM Unit )
  (pure aarch32)

def HaveRME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_RME)

def HaveSecureState (_ : Unit) : SailM Bool := do
  if ((! (HaveEL EL3)) : Bool)
  then (SecureOnlyImplementation ())
  else
  (do
  if ((←((HaveRME ()) <&&> (do
       (pure (! (← (HaveSecureEL2Ext ()))))))) : Bool)
  then (pure false)
  else (pure true))

def EffectiveSCR_EL3_NS (_ : Unit) : SailM (BitVec 1) := do
  if ((! (← (HaveSecureState ()))) : Bool)
  then (pure 1#1)
  else
  (do
  if ((! (HaveEL EL3)) : Bool)
  then (pure 0#1)
  else (pure (_get_SCR_EL3_Type_NS (← readReg SCR_EL3))))

def Unreachable (_ : Unit) : SailM Unit := do
  sail_assert false "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4096.16-4096.17"

def SecurityStateAtEL (EL : (BitVec 2)) : SailM SecurityState := SailME.run do
  let effective_nse_ns ← (( do (undefined_bitvector 2) ) : SailME SecurityState (BitVec 2) )
  let _ ← (( do
    if ((← (HaveRME ())) : Bool)
    then
      (do
        if ((EL == EL3) : Bool)
        then SailME.throw (SS_Root : SecurityState)
        else
          (do
            let effective_nse_ns ← (( do (pure ((_get_SCR_EL3_Type_NSE (← readReg SCR_EL3)) +++ (← (EffectiveSCR_EL3_NS ())))) ) : SailME SecurityState (BitVec 2) )
            match (effective_nse_ns : BitVec 2) with
            | 0b00 =>
              (do
                if ((← (HaveSecureEL2Ext ())) : Bool)
                then SailME.throw (SS_Secure : SecurityState)
                else (Unreachable ()))
            | 0b01 => SailME.throw (SS_NonSecure : SecurityState)
            | 0b11 => SailME.throw (SS_Realm : SecurityState)
            | _ => (Unreachable ())))
    else (pure ()) ) : SailME SecurityState Unit )
  if ((! (HaveEL EL3)) : Bool)
  then
    (do
      if ((← (SecureOnlyImplementation ())) : Bool)
      then (pure SS_Secure)
      else (pure SS_NonSecure))
  else
  (do
  if ((EL == EL3) : Bool)
  then (pure SS_Secure)
  else
    (do
      sail_assert (←((pure (EL != EL2)) <||> (do
        (EL2Enabled ())))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:4136.39-4136.40"
      if ((! (← (ELUsingAArch32 EL3))) : Bool)
      then
        (do
          if (((_get_SCR_EL3_Type_NS (← readReg SCR_EL3)) == 1#1) : Bool)
          then (pure SS_NonSecure)
          else (pure SS_Secure))
      else
      (do
      if (((_get_SCR_Type_NS (← readReg SCR)) == 1#1) : Bool)
      then (pure SS_NonSecure)
      else (pure SS_Secure))))

def CurrentSecurityState (_ : Unit) : SailM SecurityState := do
  (SecurityStateAtEL (← readReg PSTATE).EL)

def undefined_EDSCR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_EDSCR_Type_SDD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _get_EDSCR_Type_STATUS (v : (BitVec 32)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 5 0)

def undefined_MDCCSR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def EDSCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _EDSCR ) : SailM EDSCR_Type )
  (pure (Sail.BitVec.updateSubrange r 30 29 (BitVec.slice (← readReg MDCCSR_EL0) 29 2)))

def Halted (_ : Unit) : SailM Bool := do
  (pure (! (←((pure ((_get_EDSCR_Type_STATUS (← (EDSCR_read ()))) == 0b000001#6)) <||> (do (pure ((_get_EDSCR_Type_STATUS (← (EDSCR_read ()))) == 0b000010#6)))))))

def ConstrainUnpredictableBool (which : Unpredictable) : SailM Bool := do
  (__UNKNOWN_boolean ())

def ELIsInHost (el : (BitVec 2)) : SailM Bool := do
  if ((←((pure (! (← (HaveVirtHostExt ())))) <||> (do
       (ELUsingAArch32 EL2)))) : Bool)
  then (pure false)
  else
    (do
      let questionMark := el
      if ((questionMark == EL3) : Bool)
      then (pure false)
      else
      (do
      if ((questionMark == EL2) : Bool)
      then ((EL2Enabled ()) <&&> (do (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))
      else
      (do
      if ((questionMark == EL1) : Bool)
      then (pure false)
      else
      (do
      if ((questionMark == EL0) : Bool)
      then ((EL2Enabled ()) <&&> (do (pure (((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) +++ (_get_HCR_EL2_Type_TGE (← readReg HCR_EL2))) == 0b11#2))))
      else
        (do
          (Unreachable ())
          (undefined_bool ()))))))

def HavePACExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_PAuth)

def S1TranslationRegime (el : (BitVec 2)) : SailM (BitVec 2) := do
  if ((el != EL0) : Bool)
  then (pure el)
  else
  (do
  if ((←(((pure (HaveEL EL3)) <&&> (do
       (ELUsingAArch32 EL3))) <&&> (do
       (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
  then (pure EL3)
  else
  (do
  if ((←((HaveVirtHostExt ()) <&&> (do
       (ELIsInHost el)))) : Bool)
  then (pure EL2)
  else (pure EL1)))

def S1TranslationRegime__1 (_ : Unit) : SailM (BitVec 2) := do
  (S1TranslationRegime (← readReg PSTATE).EL)

def undefined_TCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_TCR_EL1_Type_TBI0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _get_TCR_EL2_Type_TBI0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)

def _get_TCR_EL1_Type_TBI1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_TCR_EL2_Type_TBI1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 38 38)

def _get_TCR_EL1_Type_TBID0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)

def _get_TCR_EL2_Type_TBID0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 51 51)

def _get_TCR_EL1_Type_TBID1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _get_TCR_EL2_Type_TBID1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def undefined_TCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_TCR_EL2_Type_TBI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_TCR_EL3_Type_TBI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_TCR_EL2_Type_TBID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def _get_TCR_EL3_Type_TBID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def undefined_TCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: k_IsInstr : Bool -/
def EffectiveTBI (address : (BitVec 64)) (IsInstr : Bool) (el : (BitVec 2)) : SailM (BitVec 1) := do
  let tbi ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let tbid ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  sail_assert (HaveEL el) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6080.21-6080.22"
  let regime ← (( do (S1TranslationRegime el) ) : SailM (BitVec 2) )
  sail_assert (! (← (ELUsingAArch32 regime))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6082.43-6082.44"
  let (tbi, tbid) ← (( do
    let questionMark := regime
    let (tbi, tbid) ← (( do
      if ((questionMark == EL1) : Bool)
      then
        (do
          let tbi ← do
            if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
            then (pure (_get_TCR_EL1_Type_TBI1 (← readReg TCR_EL1)))
            else (pure (_get_TCR_EL1_Type_TBI0 (← readReg TCR_EL1)))
          let tbid ← (( do
            if ((← (HavePACExt ())) : Bool)
            then
              (do
                if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                then (pure (_get_TCR_EL1_Type_TBID1 (← readReg TCR_EL1)))
                else (pure (_get_TCR_EL1_Type_TBID0 (← readReg TCR_EL1))))
            else (pure tbid) ) : SailM (BitVec 1) )
          (pure (tbi, tbid)))
      else
        (do
          let (tbi, tbid) ← (( do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let (tbi, tbid) ← (( do
                  if ((←((HaveVirtHostExt ()) <&&> (do
                       (ELIsInHost el)))) : Bool)
                  then
                    (do
                      let tbi ← do
                        if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                        then (pure (_get_TCR_EL2_Type_TBI1 (← readReg TCR_EL2)))
                        else (pure (_get_TCR_EL2_Type_TBI0 (← readReg TCR_EL2)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then
                          (do
                            if (((BitVec.join1 [(BitVec.access address 55)]) == 1#1) : Bool)
                            then (pure (_get_TCR_EL2_Type_TBID1 (← readReg TCR_EL2)))
                            else (pure (_get_TCR_EL2_Type_TBID0 (← readReg TCR_EL2))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid)))
                  else
                    (do
                      let tbi ← do (pure (_get_TCR_EL2_Type_TBI (← readReg TCR_EL2)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then (do (pure (_get_TCR_EL2_Type_TBID (← readReg TCR_EL2))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
                (pure (tbi, tbid)))
            else
              (do
                let (tbi, tbid) ← (( do
                  if ((questionMark == EL3) : Bool)
                  then
                    (do
                      let tbi ← do (pure (_get_TCR_EL3_Type_TBI (← readReg TCR_EL3)))
                      let tbid ← (( do
                        if ((← (HavePACExt ())) : Bool)
                        then (do (pure (_get_TCR_EL3_Type_TBID (← readReg TCR_EL3))))
                        else (pure tbid) ) : SailM (BitVec 1) )
                      (pure (tbi, tbid)))
                  else (pure (tbi, tbid)) ) : SailM ((BitVec 1) × (BitVec 1)) )
                (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
          (pure (tbi, tbid))) ) : SailM ((BitVec 1) × (BitVec 1)) )
    (pure (tbi, tbid)) ) : SailM ((BitVec 1) × (BitVec 1)) )
  if ((←((pure (tbi == 1#1)) <&&> (do
       (pure (((! (← (HavePACExt ()))) || (tbid == 0#1)) || (! IsInstr)))))) : Bool)
  then (pure 1#1)
  else (pure 0#1)

/-- Type quantifiers: k_IsInstr : Bool -/
def AddrTop (address : (BitVec 64)) (IsInstr : Bool) (el : (BitVec 2)) : SailM Int := do
  sail_assert (HaveEL el) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6128.21-6128.22"
  let regime ← (( do (S1TranslationRegime el) ) : SailM (BitVec 2) )
  if ((← (ELUsingAArch32 regime)) : Bool)
  then (pure 31)
  else
  (do
  if (((← (EffectiveTBI address IsInstr el)) == 1#1) : Bool)
  then (pure 55)
  else (pure 63))

def IsInHost (_ : Unit) : SailM Bool := do
  (ELIsInHost (← readReg PSTATE).EL)

def AArch64_BranchAddr (vaddress : (BitVec 64)) (el : (BitVec 2)) : SailM (BitVec 64) := do
  sail_assert (! (← (UsingAArch32 ()))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6150.35-6150.36"
  let msbit ← do (AddrTop vaddress true el)
  if ((msbit == 63) : Bool)
  then (pure vaddress)
  else
    (do
      sail_assert ((0 ≤b msbit) && (msbit <b 64)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6155.54-6155.55"
      if (((←((pure ((el == EL0) || (el == EL1))) <||> (do
             (IsInHost ())))) && ((BitVec.join1 [(BitVec.access vaddress msbit)]) == 1#1)) : Bool)
      then (pure (sign_extend (Sail.BitVec.extractLsb vaddress msbit 0) 64))
      else (pure (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb vaddress msbit 0) 64)))

def HaveTME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_TME)

def BadMode (mode : (BitVec 5)) : SailM Bool := do
  let valid_name ← (( do (undefined_bool ()) ) : SailM Bool )
  let valid_name : Bool :=
    let questionMark := mode
    if ((questionMark == M32_Monitor) : Bool)
    then (HaveAArch32EL EL3)
    else
    (if ((questionMark == M32_Hyp) : Bool)
    then (HaveAArch32EL EL2)
    else
    (if ((questionMark == M32_FIQ) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_IRQ) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Svc) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Abort) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_Undef) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_System) : Bool)
    then (HaveAArch32EL EL1)
    else
    (if ((questionMark == M32_User) : Bool)
    then (HaveAArch32EL EL0)
    else false))))))))
  let valid_name := valid_name
  (pure (! valid_name))

def PC_read (_ : Unit) : SailM (BitVec 64) := do
  readReg _PC

/-- Type quantifiers: k_cond : Bool -/
def BRBEBranch (br_type : BranchType) (cond : Bool) (target_address : (BitVec 64)) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut BRBEBranch"))

def HaveBRBExt (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_BRBE)

def HaveStatisticalProfiling (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SPE)

/-- Type quantifiers: k_N : Nat, k_conditional : Bool, k_taken_flag : Bool, k_N ≥ 0 -/
def SPEBranch (target : (BitVec k_N)) (branch_type : BranchType) (conditional : Bool) (taken_flag : Bool) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut SPEBranch"))

def Hint_Branch (hint : BranchType) : SailM Unit := do
  writeReg Branchtypetaken hint

/-- Type quantifiers: k_N : Nat, k_branch_conditional : Bool, k_N ≥ 0 -/
def BranchTo (target : (BitVec k_N)) (branch_type : BranchType) (branch_conditional : Bool) : SailM Unit := do
  (Hint_Branch branch_type)
  let _ ← (( do
    if (((Sail.BitVec.length target) == 32) : Bool)
    then
      (do
        sail_assert (← (UsingAArch32 ())) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6804.29-6804.30"
        writeReg _PC (Sail.BitVec.zeroExtend target 64))
    else
      (do
        sail_assert (←((pure ((Sail.BitVec.length target) == 64)) <&&> (do
          (pure (! (← (UsingAArch32 ()))))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6807.50-6807.51"
        let target_vaddress ← (( do (AArch64_BranchAddr (Sail.BitVec.extractLsb target 63 0) (← readReg PSTATE).EL) ) : SailM (BitVec 64) )
        let _ ← (( do
          if (((← (HaveBRBExt ())) && ((BEq.beq branch_type BranchType_DIR) || ((BEq.beq branch_type BranchType_INDIR) || ((BEq.beq branch_type BranchType_DIRCALL) || ((BEq.beq branch_type
                         BranchType_INDCALL) || (BEq.beq branch_type BranchType_RET)))))) : Bool)
          then (BRBEBranch branch_type branch_conditional target_vaddress)
          else (pure ()) ) : SailM Unit )
        let branch_taken : Bool := true
        let _ ← (( do
          if ((← (HaveStatisticalProfiling ())) : Bool)
          then (SPEBranch target branch_type branch_conditional branch_taken)
          else (pure ()) ) : SailM Unit )
        let _ : Unit := (sail_branch_announce 64 target_vaddress)
        writeReg _PC target_vaddress) ) : SailM Unit )
  writeReg __BranchTaken true

/-- Type quantifiers: x : Int -/
def FloorPow2 (x : Int) : SailM Nat := do
  sail_assert (x ≥b 0) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6832.17-6832.18"
  let n : Nat := 1
  if ((x == 0) : Bool)
  then (pure 0)
  else
    (do
      let n ← (( do
        let mut loop_vars := n
        while (λ n => (x ≥b (2 ^i n))) loop_vars do
          let n := loop_vars
          loop_vars := ((n +i 1) : Int)
        (pure loop_vars) ) : SailM Int )
      let n := n
      let r := (2 ^i (n -i 1))
      sail_assert (r ≥b 0) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6842.17-6842.18"
      (pure r))

/-- Type quantifiers: x : Int -/
def CeilPow2 (x : Int) : SailM Nat := do
  if ((x == 0) : Bool)
  then (pure 0)
  else
  (do
  if ((x == 1) : Bool)
  then (pure 2)
  else (pure ((← (FloorPow2 (x -i 1))) *i 2)))

/-- Type quantifiers: x : Int -/
def IsPow2 (x : Int) : SailM Bool := do
  if ((x ≤b 0) : Bool)
  then (pure false)
  else (pure ((← (FloorPow2 x)) == (← (CeilPow2 x))))

def MaxImplementedVL (_ : Unit) : Int :=
  MAX_VL

/-- Type quantifiers: nbits_in : Int -/
def ImplementedSVEVectorLength (nbits_in : Int) : SailM Int := SailME.run do
  let maxbits := (MaxImplementedVL ())
  sail_assert (←((pure ((128 ≤b maxbits) && (maxbits ≤b 2048))) <&&> (do
    (IsPow2 maxbits)))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6873.63-6873.64"
  let nbits : Int := (Min.min nbits_in maxbits)
  sail_assert (((128 ≤b nbits) && (nbits ≤b 2048)) && ((Align_int nbits 128) == nbits)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6875.70-6875.71"
  let nbits ← (( do
    let mut loop_vars := nbits
    while (λ nbits => (nbits >b 128)) loop_vars do
      let nbits := loop_vars
      loop_vars ← do
        if ((← (IsPow2 nbits)) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6879.44-6879.45"
              (pure nbits)))
        else (pure (nbits -i 128))
    (pure loop_vars) ) : SailME Int Int )
  let nbits := nbits
  sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6885.36-6885.37"
  (pure nbits)

def undefined_ZCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_ZCR_EL1_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL1_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL2_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_SMCR_EL3_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_ZCR_EL2_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_ZCR_EL3_Type_LEN (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def undefined_ZCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_ZCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def CurrentNSVL_read (_ : Unit) : SailM Int := do
  let vl ← (( do (undefined_int ()) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL1)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (pure (! (← (IsInHost ()))))))))) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL1_Type_LEN (← readReg ZCR_EL1)))))
    else (pure vl) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL2)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (IsInHost ())))))) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL2_Type_LEN (← readReg ZCR_EL2)))))
    else
    (do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_ZCR_EL2_Type_LEN (← readReg ZCR_EL2))))))
    else (pure vl)) ) : SailM Int )
  let vl ← (( do
    if (((← readReg PSTATE).EL == EL3) : Bool)
    then (do (pure (BitVec.toNat (_get_ZCR_EL3_Type_LEN (← readReg ZCR_EL3)))))
    else
    (do
    if ((HaveEL EL3) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_ZCR_EL3_Type_LEN (← readReg ZCR_EL3))))))
    else (pure vl)) ) : SailM Int )
  let vl : Int := ((vl +i 1) *i 128)
  let vl ← do (ImplementedSVEVectorLength vl)
  (pure vl)

def MaxImplementedSVL (_ : Unit) : SailM Int := do
  readReg __max_implemented_smeveclen

/-- Type quantifiers: nbits : Int -/
def SupportedPowerTwoSVL (nbits : Int) : Bool :=
  true

/-- Type quantifiers: nbits_in : Int -/
def ImplementedSMEVectorLength (nbits_in : Int) : SailM Int := SailME.run do
  let maxbits ← do (MaxImplementedSVL ())
  sail_assert (((((maxbits == 128) || (maxbits == 256)) || (maxbits == 512)) || (maxbits == 1024)) || (maxbits == 2048)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6932.38-6932.39"
  let nbits : Int := (Min.min nbits_in maxbits)
  sail_assert (((128 ≤b nbits) && (nbits ≤b 2048)) && ((Align_int nbits 128) == nbits)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6934.70-6934.71"
  let nbits ← (( do
    let mut loop_vars := nbits
    while (λ nbits => (nbits >b 128)) loop_vars do
      let nbits := loop_vars
      loop_vars ← do
        if (((← (IsPow2 nbits)) && (SupportedPowerTwoSVL nbits)) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6938.44-6938.45"
              (pure nbits)))
        else (pure (nbits -i 128))
    (pure loop_vars) ) : SailME Int Int )
  let nbits : Int := 128
  let nbits ← (( do
    let mut loop_vars_1 := nbits
    while (λ nbits => (nbits <b maxbits)) loop_vars_1 do
      let nbits := loop_vars_1
      loop_vars_1 ← do
        if ((SupportedPowerTwoSVL nbits) : Bool)
        then
          SailME.throw (← (do
              let nbits := nbits
              sail_assert (((((nbits == 128) || (nbits == 256)) || (nbits == 512)) || (nbits == 1024)) || (nbits == 2048)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:6947.44-6947.45"
              (pure nbits)))
        else (pure (nbits *i 2))
    (pure loop_vars_1) ) : SailME Int Int )
  (pure maxbits)

def undefined_SMCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_SMCR_EL1_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SMCR_EL2_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _get_SMCR_EL3_Type_FA64 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def undefined_SMCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SMCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def CurrentSVL_read (_ : Unit) : SailM Int := do
  let vl ← (( do (undefined_int ()) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL1)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (pure (! (← (IsInHost ()))))))))) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL1_Type_LEN (← readReg SMCR_EL1)))))
    else (pure vl) ) : SailM Int )
  let vl ← (( do
    if ((←((pure ((← readReg PSTATE).EL == EL2)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do
           (IsInHost ())))))) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL2_Type_LEN (← readReg SMCR_EL2)))))
    else
    (do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_SMCR_EL2_Type_LEN (← readReg SMCR_EL2))))))
    else (pure vl)) ) : SailM Int )
  let vl ← (( do
    if (((← readReg PSTATE).EL == EL3) : Bool)
    then (do (pure (BitVec.toNat (_get_SMCR_EL3_Type_LEN (← readReg SMCR_EL3)))))
    else
    (do
    if ((HaveEL EL3) : Bool)
    then (do (pure (Min.min vl (BitVec.toNat (_get_SMCR_EL3_Type_LEN (← readReg SMCR_EL3))))))
    else (pure vl)) ) : SailM Int )
  let vl : Int := ((vl +i 1) *i 128)
  let vl ← do (ImplementedSMEVectorLength vl)
  (pure vl)

def HaveSME (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SME)

def CurrentVL_read (_ : Unit) : SailM Int := do
  let SVL ← do (CurrentSVL_read ())
  if ((←((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
  then (pure SVL)
  else (CurrentNSVL_read ())

def undefined_GCSPR_EL0_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_GCSPR_EL0_Type_PTR (v : (BitVec 64)) : (BitVec 61) :=
  (Sail.BitVec.extractLsb v 63 3)

def _get_GCSPR_EL1_Type_PTR (v : (BitVec 64)) : (BitVec 61) :=
  (Sail.BitVec.extractLsb v 63 3)

def _get_GCSPR_EL2_Type_PTR (v : (BitVec 64)) : (BitVec 61) :=
  (Sail.BitVec.extractLsb v 63 3)

def _get_GCSPR_EL3_Type_PTR (v : (BitVec 64)) : (BitVec 61) :=
  (Sail.BitVec.extractLsb v 63 3)

def undefined_GCSPR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_GCSPR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_GCSPR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def HaveGCS (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_GCS)

def undefined_CPACR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPACR_EL1_Type_FPEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 21 20)

def _get_CPTR_EL2_Type_FPEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 21 20)

def _get_CPACR_EL1_Type_SMEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)

def _get_CPTR_EL2_Type_SMEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)

def _get_CPACR_EL1_Type_ZEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 17 16)

def _get_CPTR_EL2_Type_ZEN (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 17 16)

def undefined_CPTR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPTR_EL2_Type_TFP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_CPTR_EL3_Type_TFP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_CPTR_EL2_Type_TSM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_CPTR_EL2_Type_TZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def undefined_CPTR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_CPTR_EL3_Type_ESM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_CPTR_EL3_Type_EZ (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def HaveSVE (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SVE)

def IsOriginalSVEEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
  if ((← (ELUsingAArch32 el)) : Bool)
  then (pure false)
  else
    (do
      let disabled ← (( do
        if ((←((pure ((el == EL0) || (el == EL1))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPACR_EL1_Type_ZEN (← readReg CPACR_EL1)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (pure (el == EL0))
              else (pure false)) ) : SailME Bool Bool )
            let _ ← (( do
              if (disabled : Bool)
              then SailME.throw (false : Bool)
              else (pure ()) ) : SailME Bool Unit )
            (pure disabled))
        else (pure disabled) ) : SailME Bool Bool )
      let _ ← (( do
        if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((←((HaveVirtHostExt ()) <&&> (do
                 (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
            then
              (do
                let disabled ← (( do
                  let b__2 ← do (pure (_get_CPTR_EL2_Type_ZEN (← readReg CPTR_EL2)))
                  if (((Sail.BitVec.extractLsb b__2 0 0) == (0#1 : (BitVec 1))) : Bool)
                  then (pure true)
                  else
                  (do
                  if ((b__2 == (0b01#2 : (BitVec 2))) : Bool)
                  then (do ((pure (el == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
                  else (pure false)) ) : SailME Bool Bool )
                if (disabled : Bool)
                then SailME.throw (false : Bool)
                else (pure ()))
            else
            (do
            if (((_get_CPTR_EL2_Type_TZ (← readReg CPTR_EL2)) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ())))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_CPTR_EL3_Type_EZ (← readReg CPTR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsSMEEnabled (el : (BitVec 2)) : SailM Bool := SailME.run do
  let disabled ← (( do (undefined_bool ()) ) : SailME Bool Bool )
  if ((← (ELUsingAArch32 el)) : Bool)
  then (pure false)
  else
    (do
      let disabled ← (( do
        if ((←((pure ((el == EL0) || (el == EL1))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPACR_EL1_Type_SMEN (← readReg CPACR_EL1)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (pure (el == EL0))
              else (pure false)) ) : SailME Bool Bool )
            let _ ← (( do
              if (disabled : Bool)
              then SailME.throw (false : Bool)
              else (pure ()) ) : SailME Bool Unit )
            (pure disabled))
        else (pure disabled) ) : SailME Bool Bool )
      let _ ← (( do
        if ((←((pure ((el == EL0) || ((el == EL1) || (el == EL2)))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if ((←((HaveVirtHostExt ()) <&&> (do
                 (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
            then
              (do
                let disabled ← (( do
                  let b__2 ← do (pure (_get_CPTR_EL2_Type_SMEN (← readReg CPTR_EL2)))
                  if (((Sail.BitVec.extractLsb b__2 0 0) == (0#1 : (BitVec 1))) : Bool)
                  then (pure true)
                  else
                  (do
                  if ((b__2 == (0b01#2 : (BitVec 2))) : Bool)
                  then (do ((pure (el == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
                  else (pure false)) ) : SailME Bool Bool )
                if (disabled : Bool)
                then SailME.throw (false : Bool)
                else (pure ()))
            else
            (do
            if (((_get_CPTR_EL2_Type_TSM (← readReg CPTR_EL2)) == 1#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ())))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_CPTR_EL3_Type_ESM (← readReg CPTR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsSVEEnabled (el : (BitVec 2)) : SailM Bool := do
  if ((←((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1))))) : Bool)
  then (IsSMEEnabled el)
  else
  (do
  if ((← (HaveSVE ())) : Bool)
  then (IsOriginalSVEEnabled el)
  else (pure false))

def SP_set (value_name : (BitVec 64)) : SailM Unit := do
  if (((← readReg PSTATE).SP == 0#1) : Bool)
  then writeReg SP_EL0 value_name
  else
    (do
      let questionMark ← do (pure (← readReg PSTATE).EL)
      if ((questionMark == EL0) : Bool)
      then writeReg SP_EL0 value_name
      else
      (do
      if ((questionMark == EL1) : Bool)
      then writeReg SP_EL1 value_name
      else
      (do
      if ((questionMark == EL2) : Bool)
      then writeReg SP_EL2 value_name
      else
      (do
      if ((questionMark == EL3) : Bool)
      then writeReg SP_EL3 value_name
      else (pure ())))))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64, 128] -/
def V_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  let VL ← do (CurrentVL_read ())
  sail_assert ((n ≥b 0) && (n ≤b 31)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7420.27-7420.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || ((width == 64) || (width == 128))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7421.78-7421.79"
  let vlen ← do
    if ((← (IsSVEEnabled (← readReg PSTATE).EL)) : Bool)
    then (pure VL)
    else (pure 128)
  if ((← (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER)) : Bool)
  then writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.zeroExtend value_name MAX_VL))
  else writeReg _Z (vectorUpdate (← readReg _Z) n (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg _Z) n) (vlen -i 1) 0 (Sail.BitVec.zeroExtend value_name vlen)))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [32, 64] -/
def X_set (n : Int) (width : Nat) (value_name : (BitVec width)) : SailM Unit := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7435.27-7435.28"
  sail_assert ((width == 32) || (width == 64)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:7436.36-7436.37"
  if ((n != 31) : Bool)
  then (set_R n (Sail.BitVec.zeroExtend value_name 64))
  else (pure ())

/-- Type quantifiers: k_retry : Bool -/
def FailTransaction (cause : TMFailure) (retry : Bool) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut FailTransaction"))

def ProcessorID (_ : Unit) : Int :=
  0

/-- Type quantifiers: k_N : Nat, y : Int, k_N ≥ 0 -/
def IsAligned__1 (x : (BitVec k_N)) (y : Int) : Bool :=
  (x == (Align_bits x y))

def EffectiveSCR_EL3_NSE (_ : Unit) : SailM (BitVec 1) := do
  if ((! (← (HaveRME ()))) : Bool)
  then (pure 0#1)
  else (pure (_get_SCR_EL3_Type_NSE (← readReg SCR_EL3)))

def ELFromM32 (mode : (BitVec 5)) : SailM (Bool × (BitVec 2)) := do
  let el ← (( do (undefined_bitvector 2) ) : SailM (BitVec 2) )
  let valid_name ← (( do (pure (! (← (BadMode mode)))) ) : SailM Bool )
  let effective_nse_ns ← (( do (pure ((← (EffectiveSCR_EL3_NSE ())) +++ (← (EffectiveSCR_EL3_NS ())))) ) : SailM (BitVec 2) )
  let (el, valid_name) ← (( do
    let questionMark := mode
    let (el, valid_name) ← (( do
      if ((questionMark == M32_Monitor) : Bool)
      then
        (let el : (BitVec 2) := EL3
        (pure (el, valid_name)))
      else
        (do
          let (el, valid_name) ← (( do
            if ((questionMark == M32_Hyp) : Bool)
            then
              (let el : (BitVec 2) := EL2
              (pure (el, valid_name)))
            else
              (do
                let (el, valid_name) ← (( do
                  if ((questionMark == M32_FIQ) : Bool)
                  then
                    (do
                      let el ← do
                        if ((←(((pure (HaveEL EL3)) <&&> (do
                             (pure (! (← (HaveAArch64 ())))))) <&&> (do
                             (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                        then (pure EL3)
                        else (pure EL1)
                      (pure (el, valid_name)))
                  else
                    (do
                      let (el, valid_name) ← (( do
                        if ((questionMark == M32_IRQ) : Bool)
                        then
                          (do
                            let el ← do
                              if ((←(((pure (HaveEL EL3)) <&&> (do
                                   (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                   (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                              then (pure EL3)
                              else (pure EL1)
                            (pure (el, valid_name)))
                        else
                          (do
                            let (el, valid_name) ← (( do
                              if ((questionMark == M32_Svc) : Bool)
                              then
                                (do
                                  let el ← do
                                    if ((←(((pure (HaveEL EL3)) <&&> (do
                                         (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                         (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                    then (pure EL3)
                                    else (pure EL1)
                                  (pure (el, valid_name)))
                              else
                                (do
                                  let (el, valid_name) ← (( do
                                    if ((questionMark == M32_Abort) : Bool)
                                    then
                                      (do
                                        let el ← do
                                          if ((←(((pure (HaveEL EL3)) <&&> (do
                                               (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                               (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                          then (pure EL3)
                                          else (pure EL1)
                                        (pure (el, valid_name)))
                                    else
                                      (do
                                        let (el, valid_name) ← (( do
                                          if ((questionMark == M32_Undef) : Bool)
                                          then
                                            (do
                                              let el ← do
                                                if ((←(((pure (HaveEL EL3)) <&&> (do
                                                     (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                                     (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                                then (pure EL3)
                                                else (pure EL1)
                                              (pure (el, valid_name)))
                                          else
                                            (do
                                              let (el, valid_name) ← (( do
                                                if ((questionMark == M32_System) : Bool)
                                                then
                                                  (do
                                                    let el ← do
                                                      if ((←(((pure (HaveEL EL3)) <&&> (do
                                                           (pure (! (← (HaveAArch64 ())))))) <&&> (do
                                                           (pure ((_get_SCR_Type_NS (← readReg SCR)) == 0#1))))) : Bool)
                                                      then (pure EL3)
                                                      else (pure EL1)
                                                    (pure (el, valid_name)))
                                                else
                                                  (let (el, valid_name) : ((BitVec 2) × Bool) :=
                                                    if ((questionMark == M32_User) : Bool)
                                                    then
                                                      (let el : (BitVec 2) := EL0
                                                      (el, valid_name))
                                                    else
                                                      (let valid_name : Bool := false
                                                      (el, valid_name))
                                                  (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                              (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                        (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                                  (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                            (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                      (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
                (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
          (pure (el, valid_name))) ) : SailM ((BitVec 2) × Bool) )
    (pure (el, valid_name)) ) : SailM ((BitVec 2) × Bool) )
  let valid_name ← (( do
    if ((←((pure ((valid_name && (el == EL2)) && (HaveEL EL3))) <&&> (do
         (pure ((_get_SCRType_NS (← (SCR_GEN_read ()))) == 0#1))))) : Bool)
    then (pure false)
    else
    (do
    if (((←((pure valid_name) <&&> (do
           (HaveRME ())))) && (effective_nse_ns == 0b10#2)) : Bool)
    then (pure false)
    else (pure valid_name)) ) : SailM Bool )
  let el ← (( do
    if ((! valid_name) : Bool)
    then (do (__UNKNOWN_bits 2))
    else (pure el) ) : SailM (BitVec 2) )
  let el := el
  (pure (valid_name, el))

def undefined_GCSCR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_GCSCR_EL1_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_GCSCRE0_EL1_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_GCSCR_EL2_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_GCSCR_EL3_Type_PCRSEL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_GCSCR_EL1_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_GCSCRE0_EL1_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_GCSCR_EL2_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_GCSCR_EL3_Type_RVCHKEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def undefined_GCSCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_GCSCR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_HSCTLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def undefined_SCTLR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def HSCTLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HSCTLR ) : SailM HSCTLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SCTLR_EL2) 0 32)))

def undefined_SCTLR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SCTLR_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_SCTLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def SCTLR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _SCTLR_NS ) : SailM SCTLR_Type )
  (pure (Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (← readReg SCTLR_EL1) 0 32)))

def SCTLR_read__2 (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do (undefined_SCTLR_Type ()) ) : SailM SCTLR_Type )
  if ((←((ELUsingAArch32 EL3) <&&> (do
       (pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure))))) : Bool)
  then
    (do
      let r ← do readReg SCTLR_S
      let r : SCTLR_Type := (BitVec.update r 11 (Bit 1#1))
      (pure (BitVec.update r 22 (Bit 1#1))))
  else
    (do
      let r ← do (SCTLR_NS_read ())
      let r : SCTLR_Type := (BitVec.update r 11 (Bit 1#1))
      (pure (BitVec.update r 22 (Bit 1#1))))

def SCTLR_read (regime : (BitVec 2)) : SailM (BitVec 64) := do
  let r ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let r ← (( do
    let questionMark := regime
    if ((questionMark == EL1) : Bool)
    then (do readReg SCTLR_EL1)
    else
    (do
    if ((questionMark == EL2) : Bool)
    then (do readReg SCTLR_EL2)
    else
    (do
    if ((questionMark == EL3) : Bool)
    then (do readReg SCTLR_EL3)
    else
      (do
        (Unreachable ())
        (pure r)))) ) : SailM (BitVec 64) )
  (pure (Mk_SCTLRType r))

def SCTLR_read__1 (_ : Unit) : SailM (BitVec 64) := do
  (SCTLR_read (← (S1TranslationRegime__1 ())))

def ConditionHolds (cond : (BitVec 4)) : SailM Bool := do
  let result ← (( do (undefined_bool ()) ) : SailM Bool )
  let result ← (( do
    match ((Sail.BitVec.extractLsb cond 3 1) : BitVec 3) with
    | 0b000 => (do (pure ((← readReg PSTATE).Z == 1#1)))
    | 0b001 => (do (pure ((← readReg PSTATE).C == 1#1)))
    | 0b010 => (do (pure ((← readReg PSTATE).N == 1#1)))
    | 0b011 => (do (pure ((← readReg PSTATE).V == 1#1)))
    | 0b100 => (do ((pure ((← readReg PSTATE).C == 1#1)) <&&> (do (pure ((← readReg PSTATE).Z == 0#1)))))
    | 0b101 => (do (pure ((← readReg PSTATE).N == (← readReg PSTATE).V)))
    | 0b110 => (do ((pure ((← readReg PSTATE).N == (← readReg PSTATE).V)) <&&> (do (pure ((← readReg PSTATE).Z == 0#1)))))
    | _ => (pure true) ) : SailM Bool )
  if ((((BitVec.join1 [(BitVec.access cond 0)]) == 1#1) && (cond != 0b1111#4)) : Bool)
  then (pure (! result))
  else (pure result)

def HaveNV2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_NV2)

def EL3SDDUndefPriority (_ : Unit) : SailM Bool := do
  (((Halted ()) <&&> (do
    (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 1#1)))) <&&> (do
    (__IMPDEF_boolean "EL3 trap priority when SDD == '1'")))

def EL3SDDUndef (_ : Unit) : SailM Bool := do
  ((Halted ()) <&&> (do
    (pure ((_get_EDSCR_Type_SDD (← (EDSCR_read ()))) == 1#1))))

def undefined_GCSCRE0_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def GCSPCRSelected (el : (BitVec 2)) : SailM Bool := SailME.run do
  let questionMark := el
  if ((questionMark == EL0) : Bool)
  then SailME.throw (← (do (pure ((_get_GCSCRE0_EL1_Type_PCRSEL (← readReg GCSCRE0_EL1)) == 1#1))))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then SailME.throw (← (do (pure ((_get_GCSCR_EL1_Type_PCRSEL (← readReg GCSCR_EL1)) == 1#1))))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then SailME.throw (← (do (pure ((_get_GCSCR_EL2_Type_PCRSEL (← readReg GCSCR_EL2)) == 1#1))))
  else
  (do
  if ((questionMark == EL3) : Bool)
  then SailME.throw (← (do (pure ((_get_GCSCR_EL3_Type_PCRSEL (← readReg GCSCR_EL3)) == 1#1))))
  else (pure ()))))
  (Unreachable ())
  (pure true)

def undefined_HCRX_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def HaveFeatHCX (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_HCX)

def IsHCRXEL2Enabled (_ : Unit) : SailM Bool := do
  if ((! (← (HaveFeatHCX ()))) : Bool)
  then (pure false)
  else
  (do
  if ((←((pure (HaveEL EL3)) <&&> (do
       (pure ((_get_SCR_EL3_Type_HXEn (← readReg SCR_EL3)) == 0#1))))) : Bool)
  then (pure false)
  else (EL2Enabled ()))

def GCSEnabled (el : (BitVec 2)) : SailM Bool := do
  if ((← (UsingAArch32 ())) : Bool)
  then (pure false)
  else
  (do
  if ((←((pure ((HaveEL EL3) && (el != EL3))) <&&> (do
       (pure ((_get_SCR_EL3_Type_GCSEn (← readReg SCR_EL3)) == 0#1))))) : Bool)
  then (pure false)
  else
  (do
  if ((←((((pure ((el == EL0) || (el == EL1))) <&&> (do
       (EL2Enabled ()))) <&&> (do
       ((pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 0#1)) <||> (do
         (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 0#1)))))) <&&> (do
       ((pure (! (← (IsHCRXEL2Enabled ())))) <||> (do
         (pure ((_get_HCRX_EL2_Type_GCSEn (← readReg HCRX_EL2)) == 0#1))))))) : Bool)
  then (pure false)
  else (GCSPCRSelected el)))

def BigEndian (acctype : AccessType) : SailM Bool := do
  let bigend ← (( do (undefined_bool ()) ) : SailM Bool )
  if (((← (HaveNV2Ext ())) && (BEq.beq acctype AccessType_NV2)) : Bool)
  then (pure ((_get_SCTLR_EL2_Type_EE (← readReg SCTLR_EL2)) == 1#1))
  else
  (do
  if ((← (UsingAArch32 ())) : Bool)
  then (do (pure ((← readReg PSTATE).E != 0#1)))
  else
  (do
  if (((← readReg PSTATE).EL == EL0) : Bool)
  then (do (pure ((_get_SCTLRType_E0E (← (SCTLR_read__1 ()))) != 0#1)))
  else (do (pure ((_get_SCTLRType_EE (← (SCTLR_read__1 ()))) != 0#1)))))

def undefined_MPAM2_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MPAM2_EL2_Type_ALTSP_EL2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)

def _get_MPAM2_EL2_Type_ALTSP_HFC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)

def _get_MPAM3_EL3_Type_ALTSP_HFC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)

def _get_MPAM2_EL2_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_MPAM1_EL1_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_MPAM3_EL3_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_MPAM2_EL2_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_MPAM0_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_MPAM1_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_MPAM3_EL3_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_MPAMSM_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_MPAM2_EL2_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_MPAM0_EL1_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_MPAM1_EL1_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_MPAM3_EL3_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_MPAM2_EL2_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)

def _get_MPAM0_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)

def _get_MPAM1_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)

def _get_MPAM3_EL3_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)

def _get_MPAMSM_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)

def _get_MPAM2_EL2_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_MPAM0_EL1_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_MPAM1_EL1_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_MPAM3_EL3_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def undefined_MPAM3_EL3_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MPAM3_EL3_Type_ALTSP_EL3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)

def _get_MPAM3_EL3_Type_ALTSP_HEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)

def _get_MPAM3_EL3_Type_FORCE_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)

def _get_MPAM3_EL3_Type_RT_ALTSP_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _get_MPAM3_EL3_Type_SDEFLT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)

def MPAM3_EL3_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _MPAM3_EL3 ) : SailM MPAM3_EL3_Type )
  (pure (BitVec.update r 63 (Bit (BitVec.slice (← readReg MPAM2_EL2) 63 1))))

def undefined_MPAM1_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def MPAM1_EL1_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _MPAM1_EL1 ) : SailM MPAM1_EL1_Type )
  if ((HaveEL EL3) : Bool)
  then (do (pure (BitVec.update r 63 (Bit (BitVec.slice (← (MPAM3_EL3_read ())) 63 1)))))
  else (do (pure (BitVec.update r 63 (Bit (BitVec.slice (← readReg MPAM2_EL2) 63 1)))))

def MPAMisEnabled (_ : Unit) : SailM Bool := do
  let el : (BitVec 2) := (HighestEL ())
  let questionMark := el
  if ((questionMark == EL3) : Bool)
  then (pure ((_get_MPAM3_EL3_Type_MPAMEN (← (MPAM3_EL3_read ()))) == 1#1))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then (pure ((_get_MPAM2_EL2_Type_MPAMEN (← readReg MPAM2_EL2)) == 1#1))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then (pure ((_get_MPAM1_EL1_Type_MPAMEN (← (MPAM1_EL1_read ()))) == 1#1))
  else (do (undefined_bool ()))))

def UsePrimarySpaceEL10 (_ : Unit) : SailM Bool := do
  if (((_get_MPAM3_EL3_Type_ALTSP_HEN (← (MPAM3_EL3_read ()))) == 0#1) : Bool)
  then (pure ((_get_MPAM3_EL3_Type_ALTSP_HFC (← (MPAM3_EL3_read ()))) == 0#1))
  else (((pure (! (← (MPAMisEnabled ())))) <||> (do (pure (! (← (EL2Enabled ())))))) <||> (do (pure ((_get_MPAM2_EL2_Type_ALTSP_HFC (← readReg MPAM2_EL2)) == 0#1))))

def UsePrimarySpaceEL2 (_ : Unit) : SailM Bool := do
  if (((_get_MPAM3_EL3_Type_ALTSP_HEN (← (MPAM3_EL3_read ()))) == 0#1) : Bool)
  then (pure ((_get_MPAM3_EL3_Type_ALTSP_HFC (← (MPAM3_EL3_read ()))) == 0#1))
  else ((pure (! (← (MPAMisEnabled ())))) <||> (do (pure ((_get_MPAM2_EL2_Type_ALTSP_EL2 (← readReg MPAM2_EL2)) == 0#1))))

def AltPIdRealm (el : (BitVec 2)) (primaryPIdSpace : PARTIDspaceType) : SailM PARTIDspaceType := do
  let PIdSpace : PARTIDspaceType := primaryPIdSpace
  let questionMark := el
  if ((questionMark == EL0) : Bool)
  then
    (do
      if ((← (ELIsInHost EL0)) : Bool)
      then
        (do
          if ((! (← (UsePrimarySpaceEL2 ()))) : Bool)
          then (pure PIdSpace_NonSecure)
          else (pure PIdSpace))
      else
      (do
      if ((! (← (UsePrimarySpaceEL10 ()))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace)))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then
    (do
      if ((! (← (UsePrimarySpaceEL10 ()))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then
    (do
      if ((! (← (UsePrimarySpaceEL2 ()))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace))
  else
    (do
      (Unreachable ())
      (pure PIdSpace))))

def AltPIdSecure (el : (BitVec 2)) (primaryPIdSpace : PARTIDspaceType) : SailM PARTIDspaceType := do
  let PIdSpace : PARTIDspaceType := primaryPIdSpace
  let el2en ← (( do (EL2Enabled ()) ) : SailM Bool )
  let questionMark := el
  if ((questionMark == EL0) : Bool)
  then
    (do
      if (el2en : Bool)
      then
        (do
          if ((← (ELIsInHost EL0)) : Bool)
          then
            (do
              if ((! (← (UsePrimarySpaceEL2 ()))) : Bool)
              then (pure PIdSpace_NonSecure)
              else (pure PIdSpace))
          else
          (do
          if ((! (← (UsePrimarySpaceEL10 ()))) : Bool)
          then (pure PIdSpace_NonSecure)
          else (pure PIdSpace)))
      else
      (do
      if ((←((pure ((_get_MPAM3_EL3_Type_ALTSP_HEN (← (MPAM3_EL3_read ()))) == 0#1)) <&&> (do
           (pure ((_get_MPAM3_EL3_Type_ALTSP_HFC (← (MPAM3_EL3_read ()))) == 1#1))))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace)))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then
    (do
      if (el2en : Bool)
      then
        (do
          if ((! (← (UsePrimarySpaceEL10 ()))) : Bool)
          then (pure PIdSpace_NonSecure)
          else (pure PIdSpace))
      else
      (do
      if ((←((pure ((_get_MPAM3_EL3_Type_ALTSP_HEN (← (MPAM3_EL3_read ()))) == 0#1)) <&&> (do
           (pure ((_get_MPAM3_EL3_Type_ALTSP_HFC (← (MPAM3_EL3_read ()))) == 1#1))))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace)))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then
    (do
      if ((! (← (UsePrimarySpaceEL2 ()))) : Bool)
      then (pure PIdSpace_NonSecure)
      else (pure PIdSpace))
  else
    (do
      (Unreachable ())
      (pure PIdSpace))))

def AltPARTIDspace (el : (BitVec 2)) (security : SecurityState) (primaryPIdSpace : PARTIDspaceType) : SailM PARTIDspaceType := do
  match security with
  | .SS_NonSecure =>
    (do
      sail_assert (el != EL3) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11334.26-11334.27"
      (pure primaryPIdSpace))
  | .SS_Secure =>
    (do
      sail_assert (el != EL3) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11338.26-11338.27"
      if ((BEq.beq primaryPIdSpace PIdSpace_NonSecure) : Bool)
      then (pure primaryPIdSpace)
      else (AltPIdSecure el primaryPIdSpace))
  | .SS_Root =>
    (do
      sail_assert (el == EL3) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11345.26-11345.27"
      if (((_get_MPAM3_EL3_Type_ALTSP_EL3 (← (MPAM3_EL3_read ()))) == 1#1) : Bool)
      then
        (do
          if (((_get_MPAM3_EL3_Type_RT_ALTSP_NS (← (MPAM3_EL3_read ()))) == 1#1) : Bool)
          then (pure PIdSpace_NonSecure)
          else (pure PIdSpace_Secure))
      else (pure primaryPIdSpace))
  | .SS_Realm =>
    (do
      sail_assert (el != EL3) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11357.26-11357.27"
      (AltPIdRealm el primaryPIdSpace))

def DefaultMPAMinfo (partidspace : PARTIDspaceType) : SailM MPAMinfo := do
  let DefaultInfo ← (( do (undefined_MPAMinfo ()) ) : SailM MPAMinfo )
  let DefaultInfo : MPAMinfo := { DefaultInfo with mpam_sp := partidspace }
  let DefaultInfo : MPAMinfo := { DefaultInfo with partid := DefaultPARTID }
  (pure { DefaultInfo with pmg := DefaultPMG })

def HaveMPAMv0p1Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_MPAMv0p1)

def HaveMPAMv1p1Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_MPAMv1p1)

def undefined_MPAMIDR_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MPAMIDR_EL1_Type_HAS_ALTSP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)

def _get_MPAMIDR_EL1_Type_HAS_FORCE_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)

def _get_MPAMIDR_EL1_Type_HAS_HCR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_MPAMIDR_EL1_Type_HAS_SDEFLT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)

def _get_MPAMIDR_EL1_Type_PARTID_MAX (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_MPAMIDR_EL1_Type_PMG_MAX (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_MPAMIDR_EL1_Type_VPMR_MAX (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 20 18)

def PARTIDspaceFromSS (security : SecurityState) : PARTIDspaceType :=
  match security with
  | .SS_NonSecure => PIdSpace_NonSecure
  | .SS_Root => PIdSpace_Root
  | .SS_Realm => PIdSpace_Realm
  | .SS_Secure => PIdSpace_Secure

def undefined_MPAMHCR_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_MPAMHCR_EL2_Type_EL0_VPMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_MPAMHCR_EL2_Type_EL1_VPMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_MPAMHCR_EL2_Type_GSTAPP_PLK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def undefined_MPAMVPM0_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPMV_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM1_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM2_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM3_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM4_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM5_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM6_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMVPM7_EL2_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: vpartid : Int -/
def mapvpmw (vpartid : Int) : SailM (BitVec 16) := do
  let vpmw ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let wd := (fdiv_int vpartid 4)
  let vpmw ← (( do
    match wd with
    | 0 => (do readReg MPAMVPM0_EL2)
    | 1 => (do readReg MPAMVPM1_EL2)
    | 2 => (do readReg MPAMVPM2_EL2)
    | 3 => (do readReg MPAMVPM3_EL2)
    | 4 => (do readReg MPAMVPM4_EL2)
    | 5 => (do readReg MPAMVPM5_EL2)
    | 6 => (do readReg MPAMVPM6_EL2)
    | 7 => (do readReg MPAMVPM7_EL2)
    | _ => (pure (Zeros (n := 64))) ) : SailM (BitVec 64) )
  let vpmw := vpmw
  let vpme_lsb := ((fmod_int vpartid 4) *i 16)
  (pure (BitVec.slice vpmw vpme_lsb 16))

def MAP_vPARTID (vpartid : (BitVec 16)) : SailM ((BitVec 16) × Bool) := do
  let ret ← (( do (undefined_bitvector 16) ) : SailM PARTIDtype )
  let err ← (( do (undefined_bool ()) ) : SailM Bool )
  let virt : Int := (BitVec.toNat vpartid)
  let vpmrmax ← do (pure (BitVec.toNat (_get_MPAMIDR_EL1_Type_VPMR_MAX (← readReg MPAMIDR_EL1))))
  let vpartid_max := ((Int.shiftl vpmrmax 2) +i 3)
  let virt : Int :=
    if (((BitVec.toNat vpartid) >b vpartid_max) : Bool)
    then (fmod_int virt (vpartid_max +i 1))
    else virt
  let virt := virt
  sail_assert ((0 ≤b virt) && (virt <b 64)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:11606.48-11606.49"
  let (err, ret) ← (( do
    if (((BitVec.join1 [(BitVec.access (← readReg MPAMVPMV_EL2) virt)]) == 1#1) : Bool)
    then
      (do
        let ret ← do (mapvpmw virt)
        let err : Bool := false
        (pure (err, ret)))
    else
      (do
        let (err, ret) ← (( do
          if (((BitVec.join1 [(BitVec.access (← readReg MPAMVPMV_EL2) 0)]) == 1#1) : Bool)
          then
            (do
              let ret ← do (pure (BitVec.slice (← readReg MPAMVPM0_EL2) 0 16))
              let err : Bool := false
              (pure (err, ret)))
          else
            (let ret : PARTIDtype := DefaultPARTID
            let err : Bool := true
            (pure (err, ret))) ) : SailM (Bool × (BitVec 16)) )
        (pure (err, ret))) ) : SailM (Bool × (BitVec 16)) )
  let partid_max ← do (pure (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (← readReg MPAMIDR_EL1))))
  let (err, ret) : (Bool × (BitVec 16)) :=
    if (((BitVec.toNat ret) >b partid_max) : Bool)
    then
      (let ret : PARTIDtype := DefaultPARTID
      let err : Bool := true
      (err, ret))
    else (err, ret)
  let err := err
  let ret := ret
  (pure (ret, err))

def MPAMisVirtual (el : (BitVec 2)) : SailM Bool := do
  (((pure ((_get_MPAMIDR_EL1_Type_HAS_HCR (← readReg MPAMIDR_EL1)) == 1#1)) <&&> (do
    (EL2Enabled ()))) <&&> (do
    ((((pure (el == EL0)) <&&> (do
      (pure ((_get_MPAMHCR_EL2_Type_EL0_VPMEN (← readReg MPAMHCR_EL2)) == 1#1)))) <&&> (do
      ((pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 0#1)) <||> (do
        (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 0#1)))))) <||> (do
      ((pure (el == EL1)) <&&> (do
        (pure ((_get_MPAMHCR_EL2_Type_EL1_VPMEN (← readReg MPAMHCR_EL2)) == 1#1))))))))

def undefined_MPAM0_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_MPAMSM_EL1_Type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

/-- Type quantifiers: k_InD : Bool, k_InSM : Bool -/
def getMPAM_PARTID (MPAMn : (BitVec 2)) (InD : Bool) (InSM : Bool) : SailM (BitVec 16) := do
  let partid ← (( do (undefined_bitvector 16) ) : SailM PARTIDtype )
  let el2avail ← (( do (EL2Enabled ()) ) : SailM Bool )
  if (InSM : Bool)
  then (do (pure (_get_MPAMSM_EL1_Type_PARTID_D (← readReg MPAMSM_EL1))))
  else
  (do
  if (InD : Bool)
  then
    (do
      match (MPAMn : BitVec 2) with
      | 0b11 => (do (pure (_get_MPAM3_EL3_Type_PARTID_I (← (MPAM3_EL3_read ())))))
      | 0b10 =>
        (do
          if (el2avail : Bool)
          then (pure (_get_MPAM2_EL2_Type_PARTID_I (← readReg MPAM2_EL2)))
          else (pure (Zeros (n := 16))))
      | 0b01 => (do (pure (_get_MPAM1_EL1_Type_PARTID_I (← (MPAM1_EL1_read ())))))
      | 0b00 => (do (pure (_get_MPAM0_EL1_Type_PARTID_I (← readReg MPAM0_EL1))))
      | _ => (do (__UNKNOWN_PARTIDtype ())))
  else
    (do
      match (MPAMn : BitVec 2) with
      | 0b11 => (do (pure (_get_MPAM3_EL3_Type_PARTID_D (← (MPAM3_EL3_read ())))))
      | 0b10 =>
        (do
          if (el2avail : Bool)
          then (pure (_get_MPAM2_EL2_Type_PARTID_D (← readReg MPAM2_EL2)))
          else (pure (Zeros (n := 16))))
      | 0b01 => (do (pure (_get_MPAM1_EL1_Type_PARTID_D (← (MPAM1_EL1_read ())))))
      | 0b00 => (do (pure (_get_MPAM0_EL1_Type_PARTID_D (← readReg MPAM0_EL1))))
      | _ => (do (__UNKNOWN_PARTIDtype ()))))

/-- Type quantifiers: k_InD : Bool, k_InSM : Bool -/
def genPARTID (el : (BitVec 2)) (InD : Bool) (InSM : Bool) : SailM ((BitVec 16) × Bool) := do
  let partidel ← (( do (getMPAM_PARTID el InD InSM) ) : SailM PARTIDtype )
  let partid_max ← (( do (pure (_get_MPAMIDR_EL1_Type_PARTID_MAX (← readReg MPAMIDR_EL1))) ) : SailM PARTIDtype )
  if (((BitVec.toNat partidel) >b (BitVec.toNat partid_max)) : Bool)
  then (pure (DefaultPARTID, true))
  else
  (do
  if ((← (MPAMisVirtual el)) : Bool)
  then (MAP_vPARTID partidel)
  else (pure (partidel, false)))

/-- Type quantifiers: k_InD : Bool, k_InSM : Bool -/
def getMPAM_PMG (MPAMn : (BitVec 2)) (InD : Bool) (InSM : Bool) : SailM (BitVec 8) := do
  let pmg ← (( do (undefined_bitvector 8) ) : SailM PMGtype )
  let el2avail ← (( do (EL2Enabled ()) ) : SailM Bool )
  if (InSM : Bool)
  then (do (pure (_get_MPAMSM_EL1_Type_PMG_D (← readReg MPAMSM_EL1))))
  else
  (do
  if (InD : Bool)
  then
    (do
      match (MPAMn : BitVec 2) with
      | 0b11 => (do (pure (_get_MPAM3_EL3_Type_PMG_I (← (MPAM3_EL3_read ())))))
      | 0b10 =>
        (do
          if (el2avail : Bool)
          then (pure (_get_MPAM2_EL2_Type_PMG_I (← readReg MPAM2_EL2)))
          else (pure (Zeros (n := 8))))
      | 0b01 => (do (pure (_get_MPAM1_EL1_Type_PMG_I (← (MPAM1_EL1_read ())))))
      | 0b00 => (do (pure (_get_MPAM0_EL1_Type_PMG_I (← readReg MPAM0_EL1))))
      | _ => (do (__UNKNOWN_PMGtype ())))
  else
    (do
      match (MPAMn : BitVec 2) with
      | 0b11 => (do (pure (_get_MPAM3_EL3_Type_PMG_D (← (MPAM3_EL3_read ())))))
      | 0b10 =>
        (do
          if (el2avail : Bool)
          then (pure (_get_MPAM2_EL2_Type_PMG_D (← readReg MPAM2_EL2)))
          else (pure (Zeros (n := 8))))
      | 0b01 => (do (pure (_get_MPAM1_EL1_Type_PMG_D (← (MPAM1_EL1_read ())))))
      | 0b00 => (do (pure (_get_MPAM0_EL1_Type_PMG_D (← readReg MPAM0_EL1))))
      | _ => (do (__UNKNOWN_PMGtype ()))))

/-- Type quantifiers: k_InD : Bool, k_InSM : Bool, k_partid_err : Bool -/
def genPMG (el : (BitVec 2)) (InD : Bool) (InSM : Bool) (partid_err : Bool) : SailM (BitVec 8) := do
  let pmg_max ← do (pure (BitVec.toNat (_get_MPAMIDR_EL1_Type_PMG_MAX (← readReg MPAMIDR_EL1))))
  if (partid_err : Bool)
  then (pure DefaultPMG)
  else
    (do
      let groupel ← (( do (getMPAM_PMG el InD InSM) ) : SailM PMGtype )
      if (((BitVec.toNat groupel) ≤b pmg_max) : Bool)
      then (pure groupel)
      else (pure DefaultPMG))

/-- Type quantifiers: k_InD : Bool, k_InSM : Bool -/
def genMPAM (el : (BitVec 2)) (InD : Bool) (InSM : Bool) (pspace : PARTIDspaceType) : SailM MPAMinfo := do
  let returninfo ← (( do (undefined_MPAMinfo ()) ) : SailM MPAMinfo )
  let partidel ← (( do (undefined_bitvector 16) ) : SailM PARTIDtype )
  let perr ← (( do (undefined_bool ()) ) : SailM Bool )
  let gstplk ← (( do
    ((((pure (el == EL0)) <&&> (do
      (EL2Enabled ()))) <&&> (do
      (pure ((_get_MPAMHCR_EL2_Type_GSTAPP_PLK (← readReg MPAMHCR_EL2)) == 1#1)))) <&&> (do
      (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 0#1)))) ) : SailM Bool )
  let eff_el : (BitVec 2) :=
    if (gstplk : Bool)
    then EL1
    else el
  let (partidel, perr) ← (( do
    let (tup__0, tup__1) ← do (genPARTID eff_el InD InSM)
    let partidel : PARTIDtype := tup__0
    let perr : Bool := tup__1
    (pure (partidel, perr)) ) : SailM ((BitVec 16) × Bool) )
  let groupel ← (( do (genPMG eff_el InD InSM perr) ) : SailM PMGtype )
  let returninfo : MPAMinfo := { returninfo with mpam_sp := pspace }
  let returninfo : MPAMinfo := { returninfo with partid := partidel }
  (pure { returninfo with pmg := groupel })

def GenMPAMatEL (acctype : AccessType) (el : (BitVec 2)) : SailM MPAMinfo := SailME.run do
  let mpamEL ← (( do (undefined_bitvector 2) ) : SailME MPAMinfo (BitVec 2) )
  let validEL_name : Bool := false
  let security ← (( do (SecurityStateAtEL el) ) : SailME MPAMinfo SecurityState )
  let InD : Bool := false
  let InSM : Bool := false
  let pspace : PARTIDspaceType := (PARTIDspaceFromSS security)
  if ((←((pure (BEq.beq pspace PIdSpace_NonSecure)) <&&> (do
       (pure (! (← (MPAMisEnabled ()))))))) : Bool)
  then (DefaultMPAMinfo pspace)
  else
    (do
      let (mpamEL, validEL_name) ← (( do
        if ((← (UsingAArch32 ())) : Bool)
        then
          (do
            let (tup__0, tup__1) ← do (ELFromM32 (← readReg PSTATE).M)
            let validEL_name : Bool := tup__0
            let mpamEL : (BitVec 2) := tup__1
            (pure (mpamEL, validEL_name)))
        else
          (let mpamEL : (BitVec 2) :=
            if ((BEq.beq acctype AccessType_NV2) : Bool)
            then EL2
            else el
          let validEL_name : Bool := true
          (pure (mpamEL, validEL_name))) ) : SailME MPAMinfo ((BitVec 2) × Bool) )
      let (InD, InSM) ← (( do
        match acctype with
        | .AccessType_IFETCH =>
          (let InD : Bool := true
          (pure (InD, InSM)))
        | .AccessType_IC =>
          (let InD : Bool := true
          (pure (InD, InSM)))
        | .AccessType_SME =>
          (do
            let InSM ← do ((__IMPDEF_boolean "Shared SMCU") <||> (do (__IMPDEF_boolean "MPAMSM_EL1 label precedence")))
            (pure (InD, InSM)))
        | .AccessType_ASIMD =>
          (do
            let InSM ← do (((HaveSME ()) <&&> (do (pure ((← readReg PSTATE).SM == 1#1)))) <&&> (do ((__IMPDEF_boolean "Shared SMCU") <||> (do (__IMPDEF_boolean "MPAMSM_EL1 label precedence")))))
            (pure (InD, InSM)))
        | .AccessType_SVE =>
          (do
            let InSM ← do (((HaveSME ()) <&&> (do (pure ((← readReg PSTATE).SM == 1#1)))) <&&> (do ((__IMPDEF_boolean "Shared SMCU") <||> (do (__IMPDEF_boolean "MPAMSM_EL1 label precedence")))))
            (pure (InD, InSM)))
        | _ =>
          (let InD : Bool := false
          (pure (InD, InSM))) ) : SailME MPAMinfo (Bool × Bool) )
      if ((! validEL_name) : Bool)
      then (DefaultMPAMinfo pspace)
      else
        (do
          let pspace ← (( do
            if ((←((HaveRME ()) <&&> (do
                 (pure ((_get_MPAMIDR_EL1_Type_HAS_ALTSP (← readReg MPAMIDR_EL1)) == 1#1))))) : Bool)
            then (do (AltPARTIDspace mpamEL security pspace))
            else (pure pspace) ) : SailME MPAMinfo PARTIDspaceType )
          let pspace ← (( do
            if ((←((HaveMPAMv0p1Ext ()) <&&> (do
                 (pure ((_get_MPAMIDR_EL1_Type_HAS_FORCE_NS (← readReg MPAMIDR_EL1)) == 1#1))))) : Bool)
            then
              (do
                if ((((_get_MPAM3_EL3_Type_FORCE_NS (← (MPAM3_EL3_read ()))) == 1#1) && (BEq.beq security SS_Secure)) : Bool)
                then (pure PIdSpace_NonSecure)
                else (pure pspace))
            else (pure pspace) ) : SailME MPAMinfo PARTIDspaceType )
          let _ ← (( do
            if ((←(((HaveMPAMv0p1Ext ()) <||> (do
                 (HaveMPAMv1p1Ext ()))) <&&> (do
                 (pure ((_get_MPAMIDR_EL1_Type_HAS_SDEFLT (← readReg MPAMIDR_EL1)) == 1#1))))) : Bool)
            then
              (do
                if ((((_get_MPAM3_EL3_Type_SDEFLT (← (MPAM3_EL3_read ()))) == 1#1) && (BEq.beq security SS_Secure)) : Bool)
                then SailME.throw (← (do (DefaultMPAMinfo pspace)))
                else (pure ()))
            else (pure ()) ) : SailME MPAMinfo Unit )
          if ((! (← (MPAMisEnabled ()))) : Bool)
          then (DefaultMPAMinfo pspace)
          else (genMPAM mpamEL InD InSM pspace)))

def GenMPAMcurEL (acctype : AccessType) : SailM MPAMinfo := do
  (GenMPAMatEL acctype (← readReg PSTATE).EL)

def NewAccDesc (acctype : AccessType) : SailM AccessDescriptor := do
  let accdesc ← (( do (undefined_AccessDescriptor ()) ) : SailM AccessDescriptor )
  let accdesc : AccessDescriptor := { accdesc with acctype := acctype }
  let accdesc ← do (pure { accdesc with el := ← (do (pure (← readReg PSTATE).EL)) })
  let accdesc ← do (pure { accdesc with ss := ← (do (SecurityStateAtEL (← readReg PSTATE).EL)) })
  let accdesc : AccessDescriptor := { accdesc with acqsc := false }
  let accdesc : AccessDescriptor := { accdesc with acqpc := false }
  let accdesc : AccessDescriptor := { accdesc with relsc := false }
  let accdesc : AccessDescriptor := { accdesc with limitedordered := false }
  let accdesc : AccessDescriptor := { accdesc with exclusive := false }
  let accdesc : AccessDescriptor := { accdesc with rcw := false }
  let accdesc : AccessDescriptor := { accdesc with rcws := false }
  let accdesc : AccessDescriptor := { accdesc with atomicop := false }
  let accdesc : AccessDescriptor := { accdesc with nontemporal := false }
  let accdesc : AccessDescriptor := { accdesc with read := false }
  let accdesc : AccessDescriptor := { accdesc with write := false }
  let accdesc : AccessDescriptor := { accdesc with pan := false }
  let accdesc : AccessDescriptor := { accdesc with nonfault := false }
  let accdesc : AccessDescriptor := { accdesc with firstfault := false }
  let accdesc : AccessDescriptor := { accdesc with first := false }
  let accdesc : AccessDescriptor := { accdesc with contiguous := false }
  let accdesc : AccessDescriptor := { accdesc with streamingsve := false }
  let accdesc : AccessDescriptor := { accdesc with ls64 := false }
  let accdesc : AccessDescriptor := { accdesc with mops := false }
  let accdesc : AccessDescriptor := { accdesc with a32lsmd := false }
  let accdesc : AccessDescriptor := { accdesc with tagchecked := false }
  let accdesc : AccessDescriptor := { accdesc with tagaccess := false }
  let accdesc : AccessDescriptor := { accdesc with transactional := false }
  (pure { accdesc with mpam := ← (do (GenMPAMcurEL acctype)) })

/-- Type quantifiers: k_nontemporal : Bool, k_privileged : Bool, k_tagchecked : Bool -/
def CreateAccDescGPR (memop : MemOp) (nontemporal : Bool) (privileged : Bool) (tagchecked : Bool) : SailM AccessDescriptor := do
  let accdesc ← (( do (NewAccDesc AccessType_GPR) ) : SailM AccessDescriptor )
  let accdesc ← do
    (pure { accdesc with el := ← (do 
        if ((! privileged) : Bool)
        then (pure EL0)
        else (pure (← readReg PSTATE).EL)) })
  let accdesc : AccessDescriptor := { accdesc with nontemporal := nontemporal }
  let accdesc : AccessDescriptor := { accdesc with read := (BEq.beq memop MemOp_LOAD) }
  let accdesc : AccessDescriptor := { accdesc with write := (BEq.beq memop MemOp_STORE) }
  let accdesc : AccessDescriptor := { accdesc with pan := true }
  let accdesc : AccessDescriptor := { accdesc with tagchecked := tagchecked }
  (pure { accdesc with transactional := ← (do ((HaveTME ()) <&&> (do (pure ((← readReg TSTATE).depth >b 0))))) })

def InStreamingMode (_ : Unit) : SailM Bool := do
  ((HaveSME ()) <&&> (do
    (pure ((← readReg PSTATE).SM == 1#1))))

/-- Type quantifiers: k_nontemporal : Bool, k_tagchecked : Bool -/
def CreateAccDescASIMD (memop : MemOp) (nontemporal : Bool) (tagchecked : Bool) : SailM AccessDescriptor := do
  let accdesc ← (( do (NewAccDesc AccessType_ASIMD) ) : SailM AccessDescriptor )
  let accdesc : AccessDescriptor := { accdesc with nontemporal := nontemporal }
  let accdesc : AccessDescriptor := { accdesc with read := (BEq.beq memop MemOp_LOAD) }
  let accdesc : AccessDescriptor := { accdesc with write := (BEq.beq memop MemOp_STORE) }
  let accdesc : AccessDescriptor := { accdesc with pan := true }
  let accdesc ← do (pure { accdesc with streamingsve := ← (do (InStreamingMode ())) })
  let accdesc ← (( do
    if ((←((pure accdesc.streamingsve) <&&> (do
         (__IMPDEF_boolean "No tag checking of SIMD&FP loads and stores in Streaming SVE mode")))) : Bool)
    then (pure { accdesc with tagchecked := false })
    else (pure { accdesc with tagchecked := tagchecked }) ) : SailM AccessDescriptor )
  (pure { accdesc with transactional := ← (do ((HaveTME ()) <&&> (do (pure ((← readReg TSTATE).depth >b 0))))) })

def CreateAccDescGCS (el : (BitVec 2)) (memop : MemOp) : SailM AccessDescriptor := do
  let accdesc ← (( do (NewAccDesc AccessType_GCS) ) : SailM AccessDescriptor )
  let accdesc : AccessDescriptor := { accdesc with el := el }
  let accdesc : AccessDescriptor := { accdesc with read := (BEq.beq memop MemOp_LOAD) }
  (pure { accdesc with write := (BEq.beq memop MemOp_STORE) })

def TranslationRegime (el : (BitVec 2)) : SailM Regime := do
  if ((el == EL3) : Bool)
  then
    (do
      if ((← (ELUsingAArch32 EL3)) : Bool)
      then (pure Regime_EL30)
      else (pure Regime_EL3))
  else
  (do
  if ((el == EL2) : Bool)
  then
    (do
      if ((← (ELIsInHost EL2)) : Bool)
      then (pure Regime_EL20)
      else (pure Regime_EL2))
  else
  (do
  if ((el == EL1) : Bool)
  then (pure Regime_EL10)
  else
  (do
  if ((el == EL0) : Bool)
  then
    (do
      if ((←((pure (BEq.beq (← (CurrentSecurityState ())) SS_Secure)) <&&> (do
           (ELUsingAArch32 EL3)))) : Bool)
      then (pure Regime_EL30)
      else
      (do
      if ((← (ELIsInHost EL0)) : Bool)
      then (pure Regime_EL20)
      else (pure Regime_EL10)))
  else
    (do
      (Unreachable ())
      (undefined_Regime ())))))

def AlignmentEnforced (_ : Unit) : SailM Bool := do
  let regime ← (( do (TranslationRegime (← readReg PSTATE).EL) ) : SailM Regime )
  let A ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let A ← (( do
    match regime with
    | .Regime_EL3 => (do (pure (_get_SCTLR_EL3_Type_A (← readReg SCTLR_EL3))))
    | .Regime_EL30 => (do (pure (_get_SCTLR_Type_A (← (SCTLR_read__2 ())))))
    | .Regime_EL2 =>
      (do
        if ((← (ELUsingAArch32 EL2)) : Bool)
        then (pure (_get_HSCTLR_Type_A (← (HSCTLR_read ()))))
        else (pure (_get_SCTLR_EL2_Type_A (← readReg SCTLR_EL2))))
    | .Regime_EL20 => (do (pure (_get_SCTLR_EL2_Type_A (← readReg SCTLR_EL2))))
    | .Regime_EL10 =>
      (do
        if ((← (ELUsingAArch32 EL1)) : Bool)
        then (pure (_get_SCTLR_Type_A (← (SCTLR_read__2 ()))))
        else (pure (_get_SCTLR_EL1_Type_A (← readReg SCTLR_EL1)))) ) : SailM (BitVec 1) )
  (pure (A == 1#1))

def AdvSIMDExpandImm (op : (BitVec 1)) (cmode : (BitVec 4)) (imm8 : (BitVec 8)) : SailM (BitVec 64) := do
  let imm32 ← (( do (undefined_bitvector 32) ) : SailM (BitVec 32) )
  let imm8a ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8b ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8c ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8d ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8e ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8f ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8g ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm8h ← (( do (undefined_bitvector 8) ) : SailM (BitVec 8) )
  let imm64 ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  match ((Sail.BitVec.extractLsb cmode 3 1) : BitVec 3) with
  | 0b000 => (pure (BitVec.replicateBits ((Zeros (n := 24)) +++ imm8) 2))
  | 0b001 => (pure (BitVec.replicateBits (((Zeros (n := 16)) +++ imm8) +++ (Zeros (n := 8))) 2))
  | 0b010 => (pure (BitVec.replicateBits (((Zeros (n := 8)) +++ imm8) +++ (Zeros (n := 16))) 2))
  | 0b011 => (pure (BitVec.replicateBits (imm8 +++ (Zeros (n := 24))) 2))
  | 0b100 => (pure (BitVec.replicateBits ((Zeros (n := 8)) +++ imm8) 4))
  | 0b101 => (pure (BitVec.replicateBits (imm8 +++ (Zeros (n := 8))) 4))
  | 0b110 =>
    (if (((BitVec.join1 [(BitVec.access cmode 0)]) == 0#1) : Bool)
    then (pure (BitVec.replicateBits (((Zeros (n := 16)) +++ imm8) +++ (Ones (n := 8))) 2))
    else (pure (BitVec.replicateBits (((Zeros (n := 8)) +++ imm8) +++ (Ones (n := 16))) 2)))
  | _ =>
    (do
      let imm64 : (BitVec 64) :=
        if ((((BitVec.join1 [(BitVec.access cmode 0)]) == 0#1) && (op == 0#1)) : Bool)
        then (BitVec.replicateBits imm8 8)
        else imm64
      let imm64 : (BitVec 64) :=
        if ((((BitVec.join1 [(BitVec.access cmode 0)]) == 0#1) && (op == 1#1)) : Bool)
        then
          (let imm8a : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 7)]) 8)
          let imm8b : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 6)]) 8)
          let imm8c : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 5)]) 8)
          let imm8d : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 4)]) 8)
          let imm8e : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 3)]) 8)
          let imm8f : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 2)]) 8)
          let imm8g : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 1)]) 8)
          let imm8h : (BitVec 8) := (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 0)]) 8)
          (((((((imm8a +++ imm8b) +++ imm8c) +++ imm8d) +++ imm8e) +++ imm8f) +++ imm8g) +++ imm8h))
        else imm64
      let imm64 : (BitVec 64) :=
        if ((((BitVec.join1 [(BitVec.access cmode 0)]) == 1#1) && (op == 0#1)) : Bool)
        then
          (let imm32 : (BitVec 32) :=
            (((((BitVec.join1 [(BitVec.access imm8 7)]) +++ (Complement.complement (BitVec.join1 [(BitVec.access imm8 6)]))) +++ (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 6)]) 5)) +++ (Sail.BitVec.extractLsb
                  imm8 5 0)) +++ (Zeros (n := 19)))
          (BitVec.replicateBits imm32 2))
        else imm64
      if ((((BitVec.join1 [(BitVec.access cmode 0)]) == 1#1) && (op == 1#1)) : Bool)
      then
        (do
          let _ ← (( do
            if ((← (UsingAArch32 ())) : Bool)
            then (ReservedEncoding ())
            else (pure ()) ) : SailM Unit )
          (pure (((((BitVec.join1 [(BitVec.access imm8 7)]) +++ (Complement.complement (BitVec.join1 [(BitVec.access imm8 6)]))) +++ (BitVec.replicateBits (BitVec.join1 [(BitVec.access imm8 6)]) 8)) +++ (Sail.BitVec.extractLsb
                  imm8 5 0)) +++ (Zeros (n := 48)))))
      else (pure imm64))

/-- Type quantifiers: k_N : Nat, k_N > 0 -/
def AddWithCarry (x : (BitVec k_N)) (y : (BitVec k_N)) (carry_in : (BitVec 1)) : ((BitVec k_N) × (BitVec 4)) :=
  let unsigned_sum := (((BitVec.toNat x) +i (BitVec.toNat y)) +i (BitVec.toNat carry_in))
  let signed_sum := (((BitVec.toInt x) +i (BitVec.toInt y)) +i (BitVec.toNat carry_in))
  let result : (BitVec k_N) := (integer_subrange unsigned_sum ((Sail.BitVec.length y) -i 1) 0)
  let n : (BitVec 1) := (BitVec.join1 [(BitVec.access result ((Sail.BitVec.length y) -i 1))])
  let z : (BitVec 1) :=
    if ((IsZero result) : Bool)
    then 1#1
    else 0#1
  let c : (BitVec 1) :=
    if (((BitVec.toNat result) == unsigned_sum) : Bool)
    then 0#1
    else 1#1
  let v : (BitVec 1) :=
    if (((BitVec.toInt result) == signed_sum) : Bool)
    then 0#1
    else 1#1
  (result, (((n +++ z) +++ c) +++ v))

def HaveMTE2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_MTE2)

def AArch64_Abort (vaddress : (BitVec 64)) (fault : FaultRecord) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_Abort"))

def GPCNoFault (_ : Unit) : SailM GPCFRecord := do
  let result ← (( do (undefined_GPCFRecord ()) ) : SailM GPCFRecord )
  (pure { result with gpf := GPCF_None })

def NoFault (_ : Unit) : SailM FaultRecord := do
  let fault ← (( do (undefined_FaultRecord ()) ) : SailM FaultRecord )
  let fault : FaultRecord := { fault with statuscode := Fault_None }
  let fault ← do (pure { fault with access := ← (do (__UNKNOWN_AccessDescriptor ())) })
  let fault : FaultRecord := { fault with secondstage := false }
  let fault : FaultRecord := { fault with s2fs1walk := false }
  let fault : FaultRecord := { fault with dirtybit := false }
  let fault : FaultRecord := { fault with overlay := false }
  let fault : FaultRecord := { fault with toplevel := false }
  let fault : FaultRecord := { fault with assuredonly := false }
  let fault : FaultRecord := { fault with s1tagnotdata := false }
  let fault : FaultRecord := { fault with tagaccess := false }
  let fault : FaultRecord := { fault with gpcfs2walk := false }
  (pure { fault with gpcf := ← (do (GPCNoFault ())) })

/-- Type quantifiers: size : Int -/
def HandleExternalReadAbort (memstatus : PhysMemRetStatus) (memaddrdesc : AddressDescriptor) (size : Int) (accdesc : AccessDescriptor) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut HandleExternalReadAbort"))

/-- Type quantifiers: size : Int -/
def HandleExternalWriteAbort (memstatus : PhysMemRetStatus) (memaddrdesc : AddressDescriptor) (size : Int) (accdesc : AccessDescriptor) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut HandleExternalWriteAbort"))

def HaveSMEFullA64 (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_SME_FA64)

def IsFullA64Enabled (_ : Unit) : SailM Bool := SailME.run do
  if ((! (← (HaveSMEFullA64 ()))) : Bool)
  then (pure false)
  else
    (do
      let _ ← (( do
        if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
             (pure (! (← (IsInHost ()))))))) : Bool)
        then
          (do
            if (((_get_SMCR_EL1_Type_FA64 (← readReg SMCR_EL1)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
             ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
               (pure ((← readReg PSTATE).EL == EL2)))))) <&&> (do
             (EL2Enabled ())))) : Bool)
        then
          (do
            if (((_get_SMCR_EL2_Type_FA64 (← readReg SMCR_EL2)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      let _ ← (( do
        if ((HaveEL EL3) : Bool)
        then
          (do
            if (((_get_SMCR_EL3_Type_FA64 (← readReg SMCR_EL3)) == 0#1) : Bool)
            then SailME.throw (false : Bool)
            else (pure ()))
        else (pure ()) ) : SailME Bool Unit )
      (pure true))

def IsFault (addrdesc : AddressDescriptor) : Bool :=
  (bne addrdesc.fault.statuscode Fault_None)

def IsFault__2 (retstatus : PhysMemRetStatus) : Bool :=
  (bne retstatus.statuscode Fault_None)

def HaveLSE2Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_LSE2)

def HaveLRCPC3Ext (_ : Unit) : SailM Bool := do
  (IsFeatureImplemented FEAT_LRCPC3)

def ConstrainUnpredictable (which : Unpredictable) : SailM Constraint := do
  (__UNKNOWN_Constraint ())

def CreatePhysMemRetStatus (fault : Fault) : PhysMemRetStatus :=
  { statuscode := fault
    extflag := 0#1
    merrorstate := ErrorState_Uncategorized
    store64bstatus := (Zeros (n := 64)) }

def undefined_GICC_CTLR_Type (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def GIC_PENDING_NONE : (BitVec 32) := 0x000003FF#32

def __GIC_InterruptID (intid : InterruptID) : (BitVec 32) :=
  let PPI_OFFSET := 16
  match intid with
  | .InterruptID_CNTP => (BitVec.addInt 0x0000000D#32 PPI_OFFSET)
  | .InterruptID_CNTHP => (BitVec.addInt 0x0000000A#32 PPI_OFFSET)
  | .InterruptID_CNTV => (BitVec.addInt 0x0000000B#32 PPI_OFFSET)
  | _ => GIC_PENDING_NONE

def __GIC_AcknowledgeInterrupt (_ : Unit) : SailM (BitVec 32) := do
  match (← readReg __GIC_Pending) with
  | .some intid =>
    (do
      writeReg __GIC_Pending none
      writeReg __GIC_Active (some intid)
      (pure (__GIC_InterruptID intid)))
  | none => (pure GIC_PENDING_NONE)

def AccessDescriptor_to_Access_kind (accdesc : AccessDescriptor) : (Access_kind arm_acc_type) :=
  match accdesc.acctype with
  | .AccessType_IFETCH => (AK_ifetch ())
  | .AccessType_GPR =>
    (let variety :=
      if (accdesc.exclusive : Bool)
      then AV_exclusive
      else
      (if (accdesc.atomicop : Bool)
      then AV_atomic_rmw
      else AV_plain)
    let strength :=
      if (accdesc.acqpc : Bool)
      then AS_acq_rcpc
      else
      (if ((accdesc.acqsc || accdesc.relsc) : Bool)
      then AS_rel_or_acq
      else AS_normal)
    (AK_explicit
      { variety := variety
        strength := strength }))
  | .AccessType_TTW => (AK_ttw ())
  | .AccessType_ASIMD => (AK_arch (SAcc_ASIMD accdesc.streamingsve))
  | .AccessType_SVE => (AK_arch (SAcc_SVE accdesc.streamingsve))
  | .AccessType_SME => (AK_arch (SAcc_SME accdesc.streamingsve))
  | .AccessType_IC => (AK_arch (SAcc_IC ()))
  | .AccessType_DC => (AK_arch (SAcc_DC ()))
  | .AccessType_DCZero => (AK_arch (SAcc_DCZero ()))
  | .AccessType_AT => (AK_arch (SAcc_AT ()))
  | .AccessType_NV2 => (AK_arch (SAcc_NV2 ()))
  | .AccessType_SPE => (AK_arch (SAcc_SPE ()))
  | .AccessType_GCS => (AK_arch (SAcc_GCS ()))
  | .AccessType_GPTW => (AK_arch (SAcc_GPTW ()))

/-- Type quantifiers: size : Nat, size > 0 -/
def read_request (accdesc : AccessDescriptor) (ti : (Option TranslationInfo)) (size : Nat) (va : (BitVec 64)) (pa : (BitVec 56)) : (Mem_read_request size 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :=
  { access_kind := (AccessDescriptor_to_Access_kind accdesc)
    va := (some va)
    pa := pa
    translation := ti
    size := size
    tag := false }

def pa_bits (bv : (BitVec 56)) : (BitVec 64) :=
  (Sail.BitVec.zeroExtend bv 64)

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_n > 0 ∧ k_vasize > 0 -/
def sail_mem_read (request : (Mem_read_request k_n k_vasize (BitVec 56) (Option TranslationInfo) arm_acc_type)) : SailM (Result ((BitVec (8 * k_n)) × (Option Bool)) Fault) := do
  let pa := (pa_bits request.pa)
  let pa :=
    if (((mem_read_request_is_ifetch request) || __monomorphize_reads) : Bool)
    then (__monomorphize pa)
    else pa
  let tag ← (( do
    if (request.tag : Bool)
    then (pure (some (← (emulator_read_tag 64 pa))))
    else (pure none) ) : SailM (Option Bool) )
  if ((mem_read_request_is_exclusive request) : Bool)
  then (pure (Ok ((← (read_mem_exclusive_ request 64 pa request.size)), tag)))
  else
  (do
  if ((mem_read_request_is_ifetch request) : Bool)
  then (pure (Ok ((← (read_mem_ifetch_ request 64 pa request.size)), tag)))
  else (pure (Ok ((← (read_mem_ request 64 pa request.size)), tag))))

def GIC_BASE := 0x2C00#16

def gic_read_ram (offset : (BitVec 16)) : SailM (BitVec 32) := do
  let accdesc ← do (CreateAccDescGPR MemOp_LOAD false true false)
  let pa := (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56)
  match (← (sail_mem_read (read_request accdesc none 4 (Sail.BitVec.zeroExtend pa 64) pa))) with
  | .Ok (value, _) => (pure value)
  | .Err _ =>
    (do
      sail_assert false "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/devices.sail:134.18-134.19"
      throw Error.Exit)

def __GICC_IIDR := 0x0002043B#32

def __GICD_TYPER := (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange (Zeros (n := 32)) 10 10 1#1) 4 0 0b00111#5)

def __ReadGIC (offset : (BitVec 16)) : SailM (BitVec 32) := do
  match (offset : BitVec 16) with
  | 0x1004 => (pure __GICD_TYPER)
  | 0x1800 => (pure 0xFFFFFFFF#32)
  | 0x1C04 =>
    (do
      (pure (prerr_bits "[GIC] Read 1C04: " (← (gic_read_ram 0x1C04#16))))
      (gic_read_ram 0x1C04#16))
  | 0x2000 =>
    (do
      (pure (prerr_bits "[GIC] Read GICC_CTLR " (← readReg GICC_CTLR)))
      readReg GICC_CTLR)
  | 0x200C =>
    (do
      let intid ← (( do (__GIC_AcknowledgeInterrupt ()) ) : SailM (BitVec 32) )
      let _ : Unit := (prerr_bits "[GIC] Acknowledged interrupt " intid)
      (pure intid))
  | 0x20FC => (pure __GICC_IIDR)
  | _ =>
    (let _ : Unit := (prerr_bits "[GIC] Read offset: " offset)
    (pure (Zeros (n := 32))))

/-- Type quantifiers: n : Nat, n > 0 -/
def __ReadUART (offset : (BitVec 16)) (n : Nat) : (BitVec (8 * n)) :=
  match (offset : BitVec 16) with
  | _ =>
    (let _ : Unit := (prerr_bits "[UART] Unknown read offset: " offset)
    (Zeros (n := (8 *i n))))

def UART_BASE := 0x3C00#16

/-- Type quantifiers: size : Nat, size > 0 -/
def PhysMemRead (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor) (translation_info : (Option TranslationInfo)) : SailM (PhysMemRetStatus × (BitVec (8 * size))) := do
  let paddress := desc.paddress.address
  if (((size ≥b 4) && ((Sail.BitVec.extractLsb paddress ((Sail.BitVec.length paddress) -i 1) 16) == (ZeroExtend1 (m := (((56 -i 1) -i 16) +i 1)) GIC_BASE))) : Bool)
  then (pure ((CreatePhysMemRetStatus Fault_None), (Sail.BitVec.zeroExtend (← (__ReadGIC (Sail.BitVec.extractLsb paddress 15 0))) (8 *i size))))
  else
  (do
  if (((Sail.BitVec.extractLsb paddress ((Sail.BitVec.length paddress) -i 1) 16) == (ZeroExtend1 (m := (((56 -i 1) -i 16) +i 1)) UART_BASE)) : Bool)
  then (pure ((CreatePhysMemRetStatus Fault_None), (__ReadUART (Sail.BitVec.extractLsb paddress 15 0) size)))
  else
    (do
      match (← (sail_mem_read (read_request accdesc translation_info size desc.vaddress desc.paddress.address))) with
      | .Ok (value, _) => (pure ((CreatePhysMemRetStatus Fault_None), value))
      | .Err statuscode => (pure ((CreatePhysMemRetStatus statuscode), (BitVec.zero (8 *i size))))))

def CreateAddressDescriptor (va : (BitVec 64)) (pa : FullAddress) (memattrs : MemoryAttributes) : SailM AddressDescriptor := do
  let addrdesc ← (( do (undefined_AddressDescriptor ()) ) : SailM AddressDescriptor )
  let addrdesc : AddressDescriptor := { addrdesc with paddress := pa }
  let addrdesc : AddressDescriptor := { addrdesc with vaddress := va }
  let addrdesc : AddressDescriptor := { addrdesc with memattrs := memattrs }
  let addrdesc ← do (pure { addrdesc with fault := ← (do (NoFault ())) })
  (pure { addrdesc with s1assured := false })

def AlignmentFault (accdesc : AccessDescriptor) : SailM FaultRecord := do
  let fault ← (( do (undefined_FaultRecord ()) ) : SailM FaultRecord )
  let fault : FaultRecord := { fault with statuscode := Fault_Alignment }
  let fault : FaultRecord := { fault with access := accdesc }
  let fault : FaultRecord := { fault with secondstage := false }
  let fault : FaultRecord := { fault with s2fs1walk := false }
  let fault : FaultRecord := { fault with write := ((! accdesc.read) && accdesc.write) }
  let fault : FaultRecord := { fault with gpcfs2walk := false }
  (pure { fault with gpcf := ← (do (GPCNoFault ())) })

/-- Type quantifiers: k_is_combined : Bool -/
def AuthIA (x : (BitVec 64)) (y : (BitVec 64)) (is_combined : Bool) : SailM (BitVec 64) := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AuthIA"))

/-- Type quantifiers: k_is_combined : Bool -/
def AuthIB (x : (BitVec 64)) (y : (BitVec 64)) (is_combined : Bool) : SailM (BitVec 64) := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AuthIB"))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64] -/
def X_read (n : Int) (width : Nat) : SailM (BitVec width) := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22319.27-22319.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || (width == 64)))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22320.63-22320.64"
  if ((n != 31) : Bool)
  then (pure (Sail.BitVec.extractLsb (← (get_R n)) (width -i 1) 0))
  else (pure (Zeros (n := width)))

/-- Type quantifiers: n : Int, width : Nat, List.elem width [8, 16, 32, 64, 128] -/
def V_read (n : Int) (width : Nat) : SailM (BitVec width) := do
  sail_assert ((n ≥b 0) && (n ≤b 31)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22333.27-22333.28"
  sail_assert ((width == 8) || ((width == 16) || ((width == 32) || ((width == 64) || (width == 128))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22334.78-22334.79"
  (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg _Z) n) (width -i 1) 0))

/-- Type quantifiers: alignment : Int, size : Int -/
def AllInAlignedQuantity (address : (BitVec 64)) (size : Int) (alignment : Int) : SailM Bool := do
  sail_assert (size ≤b alignment) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:22735.28-22735.29"
  (pure ((Align_bits (BitVec.subInt (BitVec.addInt address size) 1) alignment) == (Align_bits address alignment)))

def AArch64_SPAlignmentFault (_ : Unit) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_SPAlignmentFault"))

def SP_read (_ : Unit) : SailM (BitVec 64) := do
  if (((← readReg PSTATE).SP == 0#1) : Bool)
  then readReg SP_EL0
  else
    (do
      let questionMark ← do (pure (← readReg PSTATE).EL)
      if ((questionMark == EL0) : Bool)
      then readReg SP_EL0
      else
      (do
      if ((questionMark == EL1) : Bool)
      then readReg SP_EL1
      else
      (do
      if ((questionMark == EL2) : Bool)
      then readReg SP_EL2
      else
      (do
      if ((questionMark == EL3) : Bool)
      then readReg SP_EL3
      else (do (undefined_bitvector 64))))))

def CheckSPAlignment (_ : Unit) : SailM Unit := do
  let sp ← (( do (SP_read ()) ) : SailM (BitVec 64) )
  let stack_align_check ← (( do (undefined_bool ()) ) : SailM Bool )
  let stack_align_check ← (( do
    if (((← readReg PSTATE).EL == EL0) : Bool)
    then (do (pure ((_get_SCTLRType_SA0 (← (SCTLR_read__1 ()))) != 0#1)))
    else (do (pure ((_get_SCTLRType_SA (← (SCTLR_read__1 ()))) != 0#1))) ) : SailM Bool )
  if ((stack_align_check && (sp != (Align_bits sp 16))) : Bool)
  then (AArch64_SPAlignmentFault ())
  else (pure ())

/-- Type quantifiers: size : Int -/
def AArch64_UnalignedAccessFaults (accdesc : AccessDescriptor) (address : (BitVec 64)) (size : Int) : SailM Bool := do
  if ((← (AlignmentEnforced ())) : Bool)
  then (pure true)
  else
  (do
  if ((BEq.beq accdesc.acctype AccessType_GCS) : Bool)
  then (pure true)
  else
  (do
  if (accdesc.rcw : Bool)
  then (pure true)
  else
  (do
  if (accdesc.ls64 : Bool)
  then (pure true)
  else
  (do
  if ((accdesc.exclusive || accdesc.atomicop) : Bool)
  then ((pure (! (← (HaveLSE2Ext ())))) <||> (do (pure (! (← (AllInAlignedQuantity address size 16))))))
  else
  (do
  if (((accdesc.acqsc || accdesc.acqpc) || accdesc.relsc) : Bool)
  then ((pure (! (← (HaveLSE2Ext ())))) <||> (do ((pure ((_get_SCTLRType_nAA (← (SCTLR_read__1 ()))) == 0#1)) <&&> (do (pure (! (← (AllInAlignedQuantity address size 16))))))))
  else (pure false))))))

def AArch64_AccessIsTagChecked (vaddr : (BitVec 64)) (accdesc : AccessDescriptor) : SailM Bool := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_AccessIsTagChecked"))

def AArch64_CheckTag (memaddrdesc : AddressDescriptor) (accdesc : AccessDescriptor) (ptag : (BitVec 4)) : SailM Bool := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_CheckTag"))

def AArch64_PhysicalTag (vaddr : (BitVec 64)) : SailM (BitVec 4) := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_PhysicalTag"))

def AArch64_TagCheckFault (vaddress : (BitVec 64)) (accdesc : AccessDescriptor) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_TagCheckFault"))

def __GIC_ClearActiveInterrupt (intid : (BitVec 32)) : SailM Unit := do
  match (← readReg __GIC_Active) with
  | .some active_intid =>
    (do
      if (((__GIC_InterruptID active_intid) == intid) : Bool)
      then writeReg __GIC_Active none
      else (pure ()))
  | _ => (pure ())

def gic_readonly (offset : (BitVec 16)) : Unit :=
  (prerr_bits "[GIC] Write to RO offset: " offset)

def __WriteGIC (offset : (BitVec 16)) (data : (BitVec 32)) : SailM Unit := do
  match (offset : BitVec 16) with
  | 0x1004 => (pure (gic_readonly offset))
  | 0x1100 =>
    (let _ : Unit := (prerr_bits "[GIC] Registering interrupts " data)
    let intID := (HighestSetBit data)
    (pure (prerr_int "[GIC] Registering interrupt " intID)))
  | 0x1800 => (pure (gic_readonly offset))
  | 0x2000 =>
    (do
      let _ : Unit := (prerr_bits "[GIC] GICC_CTLR = " data)
      writeReg GICC_CTLR data)
  | 0x200C => (pure (gic_readonly offset))
  | 0x20FC => (pure (gic_readonly offset))
  | 0x2010 =>
    (do
      let _ : Unit := (prerr_bits "[GIC] End of interrupt = " data)
      (__GIC_ClearActiveInterrupt data))
  | 0x3000 =>
    (do
      let _ : Unit := (prerr_bits "[GIC] Deactivating interrupt " data)
      (__GIC_ClearActiveInterrupt data))
  | _ =>
    (let _ : Unit := (prerr_bits "[GIC] Unknown write offset: " offset)
    (pure (prerr_bits "[GIC] Unknown write data: " data)))

/-- Type quantifiers: n : Nat, n > 0 -/
def __WriteUART (offset : (BitVec 16)) (n : Nat) (data : (BitVec (8 * n))) : Unit :=
  match (offset : BitVec 16) with
  | 0x0000 => (putchar (BitVec.toNat (Sail.BitVec.extractLsb data 7 0)))
  | _ =>
    (let _ : Unit := (prerr_bits "[UART] Unknown write offset: " offset)
    (prerr_bits "[UART] Unknown write data: " data))

/-- Type quantifiers: k_n : Nat, k_vasize : Nat, k_n > 0 ∧ k_vasize > 0 -/
def sail_mem_write (request : (Mem_write_request k_n k_vasize (BitVec 56) (Option TranslationInfo) arm_acc_type)) : SailM (Result (Option Bool) Fault) := do
  let pa := (pa_bits request.pa)
  let pa :=
    if (__monomorphize_writes : Bool)
    then (__monomorphize pa)
    else pa
  let b ← (( do
    match request.value with
    | .some value =>
      (do
        if ((mem_write_request_is_exclusive request) : Bool)
        then (write_mem_exclusive_ request 64 pa request.size value)
        else (write_mem_ request 64 pa request.size value))
    | none => (pure true) ) : SailM Bool )
  let _ ← (( do
    match request.tag with
    | .some tag => (emulator_write_tag 64 pa tag)
    | none => (pure ()) ) : SailM Unit )
  (pure (Ok (some b)))

/-- Type quantifiers: size : Nat, size > 0 -/
def write_request (accdesc : AccessDescriptor) (ti : (Option TranslationInfo)) (size : Nat) (va : (BitVec 64)) (pa : (BitVec 56)) (value : (BitVec (8 * size))) : (Mem_write_request size 64 (BitVec 56) (Option TranslationInfo) arm_acc_type) :=
  { access_kind := (AccessDescriptor_to_Access_kind accdesc)
    va := (some va)
    pa := pa
    translation := ti
    size := size
    value := (some value)
    tag := none }

/-- Type quantifiers: size : Nat, size > 0 -/
def PhysMemWrite (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor) (translation_info : (Option TranslationInfo)) (data : (BitVec (8 * size))) : SailM PhysMemRetStatus := do
  let paddress := desc.paddress.address
  if (((size == 4) && ((Sail.BitVec.extractLsb paddress ((Sail.BitVec.length paddress) -i 1) 16) == (ZeroExtend1 (m := (((56 -i 1) -i 16) +i 1)) GIC_BASE))) : Bool)
  then
    (do
      (__WriteGIC (Sail.BitVec.extractLsb paddress 15 0) data)
      (pure (CreatePhysMemRetStatus Fault_None)))
  else
  (do
  if (((Sail.BitVec.extractLsb paddress ((Sail.BitVec.length paddress) -i 1) 16) == (ZeroExtend1 (m := (((56 -i 1) -i 16) +i 1)) UART_BASE)) : Bool)
  then
    (let _ : Unit := (__WriteUART (Sail.BitVec.extractLsb paddress 15 0) size data)
    (pure (CreatePhysMemRetStatus Fault_None)))
  else
    (do
      match (← (sail_mem_write (write_request accdesc translation_info size desc.vaddress desc.paddress.address data))) with
      | .Ok _ => (pure (CreatePhysMemRetStatus Fault_None))
      | .Err statuscode => (pure (CreatePhysMemRetStatus statuscode))))

/-- Type quantifiers: k_aligned : Bool, size : Int -/
def AArch64_TranslateAddress (va : (BitVec 64)) (accdesc : AccessDescriptor) (aligned : Bool) (size : Int) : SailM AddressDescriptor := do
  let wb ← (( do (undefined_MemAttrHints ()) ) : SailM MemAttrHints )
  let wb : MemAttrHints := { wb with attrs := MemAttr_WB }
  let wb : MemAttrHints := { wb with hints := MemHint_RWA }
  let wb : MemAttrHints := { wb with transient := false }
  let memattrs ← (( do (undefined_MemoryAttributes ()) ) : SailM MemoryAttributes )
  let memattrs : MemoryAttributes := { memattrs with memtype := MemType_Normal }
  let memattrs : MemoryAttributes := { memattrs with inner := wb }
  let memattrs : MemoryAttributes := { memattrs with outer := wb }
  let memattrs : MemoryAttributes := { memattrs with shareability := Shareability_ISH }
  let memattrs : MemoryAttributes := { memattrs with tags := MemTag_Untagged }
  let memattrs : MemoryAttributes := { memattrs with notagaccess := false }
  let memattrs : MemoryAttributes := { memattrs with xs := 0#1 }
  let pa ← (( do (undefined_FullAddress ()) ) : SailM FullAddress )
  let pa : FullAddress := { pa with paspace := PAS_NonSecure }
  let pa : FullAddress := { pa with address := (Sail.BitVec.extractLsb va 55 0) }
  (CreateAddressDescriptor va pa memattrs)

def MemHasTransactionalAccess (memattrs : MemoryAttributes) : SailM Bool := do
  if ((((((((((BEq.beq memattrs.shareability Shareability_ISH) || (BEq.beq memattrs.shareability Shareability_OSH)) && (BEq.beq memattrs.memtype MemType_Normal)) && (memattrs.inner.attrs == MemAttr_WB)) && (memattrs.inner.hints == MemHint_RWA)) && (memattrs.inner.transient == false)) && (memattrs.outer.hints == MemHint_RWA)) && (memattrs.outer.attrs == MemAttr_WB)) && (memattrs.outer.transient == false)) : Bool)
  then (pure true)
  else (__IMPDEF_boolean "Memory Region does not support Transactional access")

/-- Type quantifiers: k_is_load : Bool -/
def SPESampleLoadStore (is_load : Bool) (accdesc : AccessDescriptor) (addrdesc : AddressDescriptor) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut SPESampleLoadStore"))

/-- Type quantifiers: k_aligned : Bool, k_ispair : Bool, size : Nat, List.elem size [1, 2, 4, 8, 16] -/
def AArch64_MemSingle_read__1 (address : (BitVec 64)) (size : Nat) (accdesc_in : AccessDescriptor) (aligned : Bool) (ispair : Bool) : SailM (BitVec (size * 8)) := do
  sail_assert ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27977.69-27977.70"
  let value_name ← (( do (undefined_bitvector (size *i 8)) ) : SailM (BitVec (size * 8)) )
  let accdesc : AccessDescriptor := accdesc_in
  let _ ← (( do
    if ((← (HaveLSE2Ext ())) : Bool)
    then sail_assert (← (AllInAlignedQuantity address size 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27981.54-27981.55"
    else sail_assert (IsAligned__1 address size) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:27983.42-27983.43" ) : SailM Unit )
  let accdesc ← (( do
    if (((← (HaveMTE2Ext ())) && accdesc.tagchecked) : Bool)
    then (do (pure { accdesc with tagchecked := ← (do (AArch64_AccessIsTagChecked address accdesc)) }))
    else (pure accdesc) ) : SailM AccessDescriptor )
  let memaddrdesc ← (( do (AArch64_TranslateAddress address accdesc aligned size) ) : SailM AddressDescriptor )
  let _ ← (( do
    if ((IsFault memaddrdesc) : Bool)
    then (AArch64_Abort address memaddrdesc.fault)
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← (HaveTME ())) : Bool)
    then
      (do
        if ((←((pure accdesc.transactional) <&&> (do
             (pure (! (← (MemHasTransactionalAccess memaddrdesc.memattrs))))))) : Bool)
        then (FailTransaction TMFailure_IMP false)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((← (HaveMTE2Ext ())) && accdesc.tagchecked) : Bool)
    then
      (do
        let ptag ← (( do (AArch64_PhysicalTag address) ) : SailM (BitVec 4) )
        if ((! (← (AArch64_CheckTag memaddrdesc accdesc ptag))) : Bool)
        then (AArch64_TagCheckFault address accdesc)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← readReg SPESampleInFlight) : Bool)
    then
      (do
        let is_load : Bool := true
        (SPESampleLoadStore is_load accdesc memaddrdesc))
    else (pure ()) ) : SailM Unit )
  let atomic ← (( do (undefined_bool ()) ) : SailM Bool )
  let atomic ← (( do
    if ((((BEq.beq memaddrdesc.memattrs.memtype MemType_Normal) && (memaddrdesc.memattrs.inner.attrs == MemAttr_WB)) && (memaddrdesc.memattrs.outer.attrs == MemAttr_WB)) : Bool)
    then (pure true)
    else
    (do
    if (((((accdesc.exclusive || accdesc.atomicop) || accdesc.acqsc) || accdesc.acqpc) || accdesc.relsc) : Bool)
    then
      (do
        if ((←((pure (! aligned)) <&&> (do
             (pure (! (← (ConstrainUnpredictableBool Unpredictable_MISALIGNEDATOMIC))))))) : Bool)
        then
          (do
            (AArch64_Abort address (← (AlignmentFault accdesc)))
            (pure atomic))
        else (pure true))
    else
    (do
    if (aligned : Bool)
    then (pure (! ispair))
    else (do (__IMPDEF_boolean "FEAT_LSE2: access is atomic")))) ) : SailM Bool )
  let memstatus ← (( do (undefined_PhysMemRetStatus ()) ) : SailM PhysMemRetStatus )
  if (atomic : Bool)
  then
    (do
      let (memstatus, value_name) ← (( do
        let (tup__0, tup__1) ← do (PhysMemRead memaddrdesc size accdesc none)
        let memstatus : PhysMemRetStatus := tup__0
        let value_name : (BitVec (size * 8)) := tup__1
        (pure (memstatus, value_name)) ) : SailM (PhysMemRetStatus × (BitVec (size * 8))) )
      let _ ← (( do
        if ((IsFault__2 memstatus) : Bool)
        then (HandleExternalReadAbort memstatus memaddrdesc size accdesc)
        else (pure ()) ) : SailM Unit )
      (pure value_name))
  else
  (do
  if ((aligned && ispair) : Bool)
  then
    (do
      sail_assert ((size == 8) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28031.37-28031.38"
      let halfsize := (Int.ediv size 2)
      let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let (lowhalf, memstatus) ← (( do
        let (tup__0, tup__1) ← do (PhysMemRead memaddrdesc halfsize accdesc none)
        let memstatus : PhysMemRetStatus := tup__0
        let lowhalf : (BitVec (halfsize * 8)) := tup__1
        (pure (lowhalf, memstatus)) ) : SailM ((BitVec (halfsize * 8)) × PhysMemRetStatus) )
      let _ ← (( do
        if ((IsFault__2 memstatus) : Bool)
        then (HandleExternalReadAbort memstatus memaddrdesc halfsize accdesc)
        else (pure ()) ) : SailM Unit )
      let memaddrdesc : AddressDescriptor := { memaddrdesc with paddress := { memaddrdesc.paddress with address := (BitVec.addInt memaddrdesc.paddress.address halfsize) } }
      let (highhalf, memstatus) ← (( do
        let (tup__0, tup__1) ← do (PhysMemRead memaddrdesc halfsize accdesc none)
        let memstatus : PhysMemRetStatus := tup__0
        let highhalf : (BitVec (halfsize * 8)) := tup__1
        (pure (highhalf, memstatus)) ) : SailM ((BitVec (halfsize * 8)) × PhysMemRetStatus) )
      let _ ← (( do
        if ((IsFault__2 memstatus) : Bool)
        then (HandleExternalReadAbort memstatus memaddrdesc halfsize accdesc)
        else (pure ()) ) : SailM Unit )
      (pure (highhalf +++ lowhalf)))
  else
    (do
      let (memaddrdesc, memstatus, value_name) ← (( do
        let loop_i_lower := 0
        let loop_i_upper := (size -i 1)
        let mut loop_vars := (memaddrdesc, memstatus, value_name)
        for i in [loop_i_lower:loop_i_upper:1]i do
          let (memaddrdesc, memstatus, value_name) := loop_vars
          loop_vars ← do
            let (memstatus, value_name) ← (( do
              let (tup__0, tup__1) ← do (PhysMemRead memaddrdesc 1 accdesc none)
              let memstatus : PhysMemRetStatus := tup__0
              let value_name : (BitVec (size * 8)) := (Sail.BitVec.updateSubrange value_name ((8 *i i) +i 7) (8 *i i) tup__1)
              (pure (memstatus, value_name)) ) : SailM (PhysMemRetStatus × (BitVec (size * 8))) )
            let _ ← (( do
              if ((IsFault__2 memstatus) : Bool)
              then (HandleExternalReadAbort memstatus memaddrdesc 1 accdesc)
              else (pure ()) ) : SailM Unit )
            let memaddrdesc : AddressDescriptor := { memaddrdesc with paddress := { memaddrdesc.paddress with address := (BitVec.addInt memaddrdesc.paddress.address 1) } }
            (pure (memaddrdesc, memstatus, value_name))
        (pure loop_vars) ) : SailM (AddressDescriptor × PhysMemRetStatus × (BitVec (size * 8))) )
      (pure value_name)))

/-- Type quantifiers: k_aligned : Bool, size : Nat, List.elem size [1, 2, 4, 8, 16] -/
def AArch64_MemSingle_read (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (aligned : Bool) : SailM (BitVec (size * 8)) := do
  let ispair : Bool := false
  (AArch64_MemSingle_read__1 address size accdesc aligned ispair)

/-- Type quantifiers: processorid : Int, size : Int -/
def ClearExclusiveByAddress (paddress : FullAddress) (processorid : Int) (size : Int) : Unit :=
  ()

/-- Type quantifiers: k_aligned : Bool, k_ispair : Bool, size : Nat, List.elem size [1, 2, 4, 8, 16] -/
def AArch64_MemSingle_set__1 (address : (BitVec 64)) (size : Nat) (accdesc_in : AccessDescriptor) (aligned : Bool) (ispair : Bool) (value_name : (BitVec (size * 8))) : SailM Unit := do
  sail_assert ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28072.69-28072.70"
  let accdesc : AccessDescriptor := accdesc_in
  let _ ← (( do
    if ((← (HaveLSE2Ext ())) : Bool)
    then sail_assert (← (AllInAlignedQuantity address size 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28075.54-28075.55"
    else sail_assert (IsAligned__1 address size) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28077.42-28077.43" ) : SailM Unit )
  let accdesc ← (( do
    if (((← (HaveMTE2Ext ())) && accdesc.tagchecked) : Bool)
    then (do (pure { accdesc with tagchecked := ← (do (AArch64_AccessIsTagChecked address accdesc)) }))
    else (pure accdesc) ) : SailM AccessDescriptor )
  let memaddrdesc ← (( do (AArch64_TranslateAddress address accdesc aligned size) ) : SailM AddressDescriptor )
  let _ ← (( do
    if ((IsFault memaddrdesc) : Bool)
    then (AArch64_Abort address memaddrdesc.fault)
    else (pure ()) ) : SailM Unit )
  let _ : Unit :=
    if ((bne memaddrdesc.memattrs.shareability Shareability_NSH) : Bool)
    then (ClearExclusiveByAddress memaddrdesc.paddress (ProcessorID ()) size)
    else ()
  let _ ← (( do
    if ((← (HaveTME ())) : Bool)
    then
      (do
        if ((←((pure accdesc.transactional) <&&> (do
             (pure (! (← (MemHasTransactionalAccess memaddrdesc.memattrs))))))) : Bool)
        then (FailTransaction TMFailure_IMP false)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((← (HaveMTE2Ext ())) && accdesc.tagchecked) : Bool)
    then
      (do
        let ptag ← (( do (AArch64_PhysicalTag address) ) : SailM (BitVec 4) )
        if ((! (← (AArch64_CheckTag memaddrdesc accdesc ptag))) : Bool)
        then (AArch64_TagCheckFault address accdesc)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((← readReg SPESampleInFlight) : Bool)
    then
      (do
        let is_load : Bool := false
        (SPESampleLoadStore is_load accdesc memaddrdesc))
    else (pure ()) ) : SailM Unit )
  let memstatus ← (( do (undefined_PhysMemRetStatus ()) ) : SailM PhysMemRetStatus )
  let atomic ← (( do (undefined_bool ()) ) : SailM Bool )
  let atomic ← (( do
    if ((((BEq.beq memaddrdesc.memattrs.memtype MemType_Normal) && (memaddrdesc.memattrs.inner.attrs == MemAttr_WB)) && (memaddrdesc.memattrs.outer.attrs == MemAttr_WB)) : Bool)
    then (pure true)
    else
    (do
    if (((((accdesc.exclusive || accdesc.atomicop) || accdesc.acqsc) || accdesc.acqpc) || accdesc.relsc) : Bool)
    then
      (do
        if ((←((pure (! aligned)) <&&> (do
             (pure (! (← (ConstrainUnpredictableBool Unpredictable_MISALIGNEDATOMIC))))))) : Bool)
        then
          (do
            (AArch64_Abort address (← (AlignmentFault accdesc)))
            (pure atomic))
        else (pure true))
    else
    (do
    if (aligned : Bool)
    then (pure (! ispair))
    else (do (__IMPDEF_boolean "FEAT_LSE2: access is atomic")))) ) : SailM Bool )
  if (atomic : Bool)
  then
    (do
      let memstatus ← (( do (PhysMemWrite memaddrdesc size accdesc none value_name) ) : SailM PhysMemRetStatus )
      if ((IsFault__2 memstatus) : Bool)
      then (HandleExternalWriteAbort memstatus memaddrdesc size accdesc)
      else (pure ()))
  else
  (do
  if ((aligned && ispair) : Bool)
  then
    (do
      sail_assert ((size == 8) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28128.37-28128.38"
      let halfsize := (Int.ediv size 2)
      let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let (highhalf, lowhalf) : ((BitVec (halfsize * 8)) × (BitVec (halfsize * 8))) :=
        let highhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name ((size *i 8) -i 1) ((((size *i 8) -i 1) -i (halfsize *i 8)) +i 1))
        let lowhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name (((size *i 8) -i 1) -i (halfsize *i 8)) (((((size *i 8) -i 1) -i (halfsize *i 8)) -i (halfsize *i 8)) +i 1))
        (highhalf, lowhalf)
      let memstatus ← (( do (PhysMemWrite memaddrdesc halfsize accdesc none lowhalf) ) : SailM PhysMemRetStatus )
      let _ ← (( do
        if ((IsFault__2 memstatus) : Bool)
        then (HandleExternalWriteAbort memstatus memaddrdesc halfsize accdesc)
        else (pure ()) ) : SailM Unit )
      let memaddrdesc : AddressDescriptor := { memaddrdesc with paddress := { memaddrdesc.paddress with address := (BitVec.addInt memaddrdesc.paddress.address halfsize) } }
      let memstatus ← (( do (PhysMemWrite memaddrdesc halfsize accdesc none highhalf) ) : SailM PhysMemRetStatus )
      if ((IsFault__2 memstatus) : Bool)
      then (HandleExternalWriteAbort memstatus memaddrdesc halfsize accdesc)
      else (pure ()))
  else
    (do
      let (memaddrdesc, memstatus) ← (( do
        let loop_i_lower := 0
        let loop_i_upper := (size -i 1)
        let mut loop_vars := (memaddrdesc, memstatus)
        for i in [loop_i_lower:loop_i_upper:1]i do
          let (memaddrdesc, memstatus) := loop_vars
          loop_vars ← do
            let memstatus ← do (PhysMemWrite memaddrdesc 1 accdesc none (Sail.BitVec.extractLsb value_name ((8 *i i) +i 7) (8 *i i)))
            let _ ← (( do
              if ((IsFault__2 memstatus) : Bool)
              then (HandleExternalWriteAbort memstatus memaddrdesc 1 accdesc)
              else (pure ()) ) : SailM Unit )
            let memaddrdesc : AddressDescriptor := { memaddrdesc with paddress := { memaddrdesc.paddress with address := (BitVec.addInt memaddrdesc.paddress.address 1) } }
            (pure (memaddrdesc, memstatus))
        (pure loop_vars) ) : SailM (AddressDescriptor × PhysMemRetStatus) )
      (pure ())))

/-- Type quantifiers: k_aligned : Bool, size : Nat, List.elem size [1, 2, 4, 8, 16] -/
def AArch64_MemSingle_set (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (aligned : Bool) (value_name : (BitVec (size * 8))) : SailM Unit := do
  let ispair : Bool := false
  (AArch64_MemSingle_set__1 address size accdesc aligned ispair value_name)

/-- Type quantifiers: k_highestAddressfirst : Bool, k_ispair : Bool, size : Nat, List.elem size [1, 2, 4, 8, 16] -/
def Mem_read__2 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) (highestAddressfirst : Bool) : SailM (BitVec (size * 8)) := do
  let c ← (( do (undefined_Constraint ()) ) : SailM Constraint )
  let halfsize := (Int.ediv size 2)
  let value_name ← (( do (undefined_bitvector (size *i 8)) ) : SailM (BitVec (size * 8)) )
  let alignment :=
    if (ispair : Bool)
    then halfsize
    else size
  let aligned : Bool := (IsAligned__1 address alignment)
  let _ ← (( do
    if ((←((pure (! aligned)) <&&> (do
         (AArch64_UnalignedAccessFaults accdesc address size)))) : Bool)
    then (AArch64_Abort address (← (AlignmentFault accdesc)))
    else (pure ()) ) : SailM Unit )
  let value_name ← (( do
    if ((((BEq.beq accdesc.acctype AccessType_ASIMD) && (size == 16)) && (IsAligned__1 address 8)) : Bool)
    then
      (do
        let lowhalf ← (( do (AArch64_MemSingle_read__1 address halfsize accdesc aligned ispair) ) : SailM (BitVec (halfsize * 8)) )
        let highhalf ← (( do (AArch64_MemSingle_read__1 (BitVec.addInt address halfsize) halfsize accdesc aligned ispair) ) : SailM (BitVec (halfsize * 8)) )
        (pure (highhalf +++ lowhalf)))
    else
    (do
    if ((←((HaveLSE2Ext ()) <&&> (do
         (AllInAlignedQuantity address size 16)))) : Bool)
    then (do (AArch64_MemSingle_read__1 address size accdesc aligned ispair))
    else
    (do
    if ((ispair && aligned) : Bool)
    then
      (do
        sail_assert ((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28194.52-28194.53"
        let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
        let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
        let (highhalf, lowhalf) ← (( do
          if (((← (HaveLRCPC3Ext ())) && highestAddressfirst) : Bool)
          then
            (do
              let highhalf ← do (AArch64_MemSingle_read (BitVec.addInt address halfsize) halfsize accdesc aligned)
              let lowhalf ← do (AArch64_MemSingle_read address halfsize accdesc aligned)
              (pure (highhalf, lowhalf)))
          else
            (do
              let lowhalf ← do (AArch64_MemSingle_read address halfsize accdesc aligned)
              let highhalf ← do (AArch64_MemSingle_read (BitVec.addInt address halfsize) halfsize accdesc aligned)
              (pure (highhalf, lowhalf))) ) : SailM ((BitVec (halfsize * 8)) × (BitVec (halfsize * 8))) )
        (pure (highhalf +++ lowhalf)))
    else
    (do
    if (aligned : Bool)
    then (do (AArch64_MemSingle_read__1 address size accdesc aligned ispair))
    else
      (do
        sail_assert (size >b 1) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28208.23-28208.24"
        sail_assert ((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28209.52-28209.53"
        let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
        let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
        if ((((← (HaveLRCPC3Ext ())) && ispair) && highestAddressfirst) : Bool)
        then
          (do
            let highhalf ← (( do
              let loop_i_lower := 0
              let loop_i_upper := (halfsize -i 1)
              let mut loop_vars_1 := highhalf
              for i in [loop_i_lower:loop_i_upper:1]i do
                let highhalf := loop_vars_1
                loop_vars_1 ← do
                  (pure (Sail.BitVec.updateSubrange highhalf ((8 *i i) +i 7) (8 *i i) (← (AArch64_MemSingle_read (BitVec.addInt (BitVec.addInt address halfsize) i) 1 accdesc aligned))))
              (pure loop_vars_1) ) : SailM (BitVec (halfsize * 8)) )
            let lowhalf ← (( do
              let loop_i_lower := 0
              let loop_i_upper := (halfsize -i 1)
              let mut loop_vars_2 := lowhalf
              for i in [loop_i_lower:loop_i_upper:1]i do
                let lowhalf := loop_vars_2
                loop_vars_2 ← do (pure (Sail.BitVec.updateSubrange lowhalf ((8 *i i) +i 7) (8 *i i) (← (AArch64_MemSingle_read (BitVec.addInt address i) 1 accdesc aligned))))
              (pure loop_vars_2) ) : SailM (BitVec (halfsize * 8)) )
            (pure (highhalf +++ lowhalf)))
        else
          (do
            let value_name ← do (pure (Sail.BitVec.updateSubrange value_name 7 0 (← (AArch64_MemSingle_read address 1 accdesc aligned))))
            let c ← (( do (ConstrainUnpredictable Unpredictable_DEVPAGE2) ) : SailM Constraint )
            sail_assert ((BEq.beq c Constraint_FAULT) || (BEq.beq c Constraint_NONE)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28223.63-28223.64"
            let aligned : Bool :=
              if ((BEq.beq c Constraint_NONE) : Bool)
              then true
              else aligned
            let loop_i_lower := 1
            let loop_i_upper := (size -i 1)
            let mut loop_vars := value_name
            for i in [loop_i_lower:loop_i_upper:1]i do
              let value_name := loop_vars
              loop_vars ← do (pure (Sail.BitVec.updateSubrange value_name ((8 *i i) +i 7) (8 *i i) (← (AArch64_MemSingle_read (BitVec.addInt address i) 1 accdesc aligned))))
            (pure loop_vars)))))) ) : SailM (BitVec (size * 8)) )
  if ((← (BigEndian accdesc.acctype)) : Bool)
  then (pure (reverse_endianness value_name))
  else (pure value_name)

/-- Type quantifiers: size : Nat, (size * 8) ≥ 0 -/
def Mem_read (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) : SailM (BitVec (size * 8)) := do
  let ispair : Bool := false
  let highestAddressfirst : Bool := false
  sail_assert (((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28168.48-28168.49"
  (Mem_read__2 address size accdesc ispair highestAddressfirst)

/-- Type quantifiers: k_ispair : Bool, size : Nat, (size * 8) ≥ 0 -/
def Mem_read__1 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) : SailM (BitVec (size * 8)) := do
  let highestAddressfirst : Bool := false
  sail_assert (((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28174.48-28174.49"
  (Mem_read__2 address size accdesc ispair highestAddressfirst)

/-- Type quantifiers: k_highestAddressfirst : Bool, k_ispair : Bool, size : Nat, (size * 8) ≥ 0 -/
def Mem_set__2 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) (highestAddressfirst : Bool) (value_in_name : (BitVec (size * 8))) : SailM Unit := do
  let c ← (( do (undefined_Constraint ()) ) : SailM Constraint )
  let joinedpair ← (( do (undefined_bool ()) ) : SailM Bool )
  let halfsize := (Int.ediv size 2)
  let value_name : (BitVec (size * 8)) := value_in_name
  let alignment :=
    if (ispair : Bool)
    then halfsize
    else size
  let aligned : Bool := (IsAligned__1 address alignment)
  let _ ← (( do
    if ((←((pure (! aligned)) <&&> (do
         (AArch64_UnalignedAccessFaults accdesc address size)))) : Bool)
    then (AArch64_Abort address (← (AlignmentFault accdesc)))
    else (pure ()) ) : SailM Unit )
  let value_name ← (( do
    if ((← (BigEndian accdesc.acctype)) : Bool)
    then
      (do
        sail_assert (((size *i 8) == 8) || (((size *i 8) == 16) || (((size *i 8) == 32) || (((size *i 8) == 64) || ((size *i 8) == 128))))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28271.116-28271.117"
        (pure (reverse_endianness value_name)))
    else (pure value_name) ) : SailM (BitVec (size * 8)) )
  if ((((BEq.beq accdesc.acctype AccessType_ASIMD) && (size == 16)) && (IsAligned__1 address 8)) : Bool)
  then
    (do
      sail_assert (halfsize >b 0) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28275.27-28275.28"
      let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let (highhalf, lowhalf) : ((BitVec (halfsize * 8)) × (BitVec (halfsize * 8))) :=
        let highhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name 127 64)
        let lowhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name 63 0)
        (highhalf, lowhalf)
      (AArch64_MemSingle_set__1 address halfsize accdesc aligned ispair lowhalf)
      (AArch64_MemSingle_set__1 (BitVec.addInt address halfsize) halfsize accdesc aligned ispair highhalf))
  else
  (do
  if ((←((HaveLSE2Ext ()) <&&> (do
       (AllInAlignedQuantity address size 16)))) : Bool)
  then
    (do
      sail_assert (((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28282.52-28282.53"
      (AArch64_MemSingle_set__1 address size accdesc aligned ispair value_name))
  else
  (do
  if ((ispair && aligned) : Bool)
  then
    (do
      let joinedpair : Bool := false
      sail_assert (halfsize >b 0) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28286.27-28286.28"
      let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      sail_assert ((size *i 8) == ((halfsize *i 8) +i (halfsize *i 8))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28289.69-28289.70"
      let (highhalf, lowhalf) : ((BitVec (halfsize * 8)) × (BitVec (halfsize * 8))) :=
        let highhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name ((size *i 8) -i 1) ((((size *i 8) -i 1) -i (halfsize *i 8)) +i 1))
        let lowhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name (((size *i 8) -i 1) -i (halfsize *i 8)) (((((size *i 8) -i 1) -i (halfsize *i 8)) -i (halfsize *i 8)) +i 1))
        (highhalf, lowhalf)
      if (((← (HaveLRCPC3Ext ())) && highestAddressfirst) : Bool)
      then
        (do
          sail_assert (((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8)) || (halfsize == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28292.60-28292.61"
          (AArch64_MemSingle_set__1 (BitVec.addInt address halfsize) halfsize accdesc aligned joinedpair highhalf)
          (AArch64_MemSingle_set__1 address halfsize accdesc aligned joinedpair lowhalf))
      else
        (do
          sail_assert (((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8)) || (halfsize == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28296.60-28296.61"
          (AArch64_MemSingle_set__1 address halfsize accdesc aligned joinedpair lowhalf)
          (AArch64_MemSingle_set__1 (BitVec.addInt address halfsize) halfsize accdesc aligned joinedpair highhalf)))
  else
  (do
  if (aligned : Bool)
  then
    (do
      sail_assert (((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28301.52-28301.53"
      (AArch64_MemSingle_set__1 address size accdesc aligned ispair value_name))
  else
    (do
      sail_assert (size >b 1) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28304.23-28304.24"
      let highhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      let lowhalf ← (( do (undefined_bitvector (halfsize *i 8)) ) : SailM (BitVec (halfsize * 8)) )
      if ((((← (HaveLRCPC3Ext ())) && ispair) && highestAddressfirst) : Bool)
      then
        (do
          sail_assert ((size *i 8) == ((halfsize *i 8) +i (halfsize *i 8))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28308.73-28308.74"
          let (highhalf, lowhalf) : ((BitVec (halfsize * 8)) × (BitVec (halfsize * 8))) :=
            let highhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name ((size *i 8) -i 1) ((((size *i 8) -i 1) -i (halfsize *i 8)) +i 1))
            let lowhalf : (BitVec (halfsize * 8)) := (Sail.BitVec.extractLsb value_name (((size *i 8) -i 1) -i (halfsize *i 8)) (((((size *i 8) -i 1) -i (halfsize *i 8)) -i (halfsize *i 8)) +i 1))
            (highhalf, lowhalf)
          let loop_i_lower := 0
          let loop_i_upper := (halfsize -i 1)
          let mut loop_vars_1 := ()
          for i in [loop_i_lower:loop_i_upper:1]i do
            let () := loop_vars_1
            loop_vars_1 ← do (AArch64_MemSingle_set (BitVec.addInt (BitVec.addInt address halfsize) i) 1 accdesc aligned (Sail.BitVec.extractLsb highhalf ((8 *i i) +i 7) (8 *i i)))
          (pure loop_vars_1)
          let loop_i_lower := 0
          let loop_i_upper := (halfsize -i 1)
          let mut loop_vars_2 := ()
          for i in [loop_i_lower:loop_i_upper:1]i do
            let () := loop_vars_2
            loop_vars_2 ← do (AArch64_MemSingle_set (BitVec.addInt address i) 1 accdesc aligned (Sail.BitVec.extractLsb lowhalf ((8 *i i) +i 7) (8 *i i)))
          (pure loop_vars_2))
      else
        (do
          (AArch64_MemSingle_set address 1 accdesc aligned (Sail.BitVec.extractLsb value_name 7 0))
          let c ← (( do (ConstrainUnpredictable Unpredictable_DEVPAGE2) ) : SailM Constraint )
          sail_assert ((BEq.beq c Constraint_FAULT) || (BEq.beq c Constraint_NONE)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:28319.63-28319.64"
          let aligned : Bool :=
            if ((BEq.beq c Constraint_NONE) : Bool)
            then true
            else aligned
          let loop_i_lower := 1
          let loop_i_upper := (size -i 1)
          let mut loop_vars := ()
          for i in [loop_i_lower:loop_i_upper:1]i do
            let () := loop_vars
            loop_vars ← do (AArch64_MemSingle_set (BitVec.addInt address i) 1 accdesc aligned (Sail.BitVec.extractLsb value_name ((8 *i i) +i 7) (8 *i i)))
          (pure loop_vars))))))

/-- Type quantifiers: size : Nat, (size * 8) ≥ 0 -/
def Mem_set (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (value_in_name : (BitVec (size * 8))) : SailM Unit := do
  let ispair : Bool := false
  let highestAddressfirst : Bool := false
  (Mem_set__2 address size accdesc ispair highestAddressfirst value_in_name)

/-- Type quantifiers: k_ispair : Bool, size : Nat, (size * 8) ≥ 0 -/
def Mem_set__1 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) (value_in_name : (BitVec (size * 8))) : SailM Unit := do
  let highestAddressfirst : Bool := false
  (Mem_set__2 address size accdesc ispair highestAddressfirst value_in_name)

def AArch64_AdvSIMDFPAccessTrap (target_el : (BitVec 2)) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut AArch64_AdvSIMDFPAccessTrap"))

def SMEAccessTrap (etype : SMEExceptionType) (target_el_in : (BitVec 2)) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut SMEAccessTrap"))

def GCSPCREnabled (el : (BitVec 2)) : SailM Bool := do
  ((GCSPCRSelected el) <&&> (do
    (GCSEnabled el)))

def GCSReturnValueCheckEnabled (el : (BitVec 2)) : SailM Bool := do
  if ((← (UsingAArch32 ())) : Bool)
  then (pure false)
  else
    (do
      let questionMark := el
      if ((questionMark == EL0) : Bool)
      then (pure ((_get_GCSCRE0_EL1_Type_RVCHKEN (← readReg GCSCRE0_EL1)) == 1#1))
      else
      (do
      if ((questionMark == EL1) : Bool)
      then (pure ((_get_GCSCR_EL1_Type_RVCHKEN (← readReg GCSCR_EL1)) == 1#1))
      else
      (do
      if ((questionMark == EL2) : Bool)
      then (pure ((_get_GCSCR_EL2_Type_RVCHKEN (← readReg GCSCR_EL2)) == 1#1))
      else
      (do
      if ((questionMark == EL3) : Bool)
      then (pure ((_get_GCSCR_EL3_Type_RVCHKEN (← readReg GCSCR_EL3)) == 1#1))
      else (do (undefined_bool ()))))))

def GetCurrentGCSPointer (_ : Unit) : SailM (BitVec 64) := do
  let ptr ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let questionMark ← do (pure (← readReg PSTATE).EL)
  if ((questionMark == EL0) : Bool)
  then (do (pure ((_get_GCSPR_EL0_Type_PTR (← readReg GCSPR_EL0)) +++ 0b000#3)))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then (do (pure ((_get_GCSPR_EL1_Type_PTR (← readReg GCSPR_EL1)) +++ 0b000#3)))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then (do (pure ((_get_GCSPR_EL2_Type_PTR (← readReg GCSPR_EL2)) +++ 0b000#3)))
  else
  (do
  if ((questionMark == EL3) : Bool)
  then (do (pure ((_get_GCSPR_EL3_Type_PTR (← readReg GCSPR_EL3)) +++ 0b000#3)))
  else (pure ptr))))

def SetCurrentGCSPointer (ptr : (BitVec 64)) : SailM Unit := do
  let questionMark ← do (pure (← readReg PSTATE).EL)
  if ((questionMark == EL0) : Bool)
  then writeReg GCSPR_EL0 (Sail.BitVec.updateSubrange (← readReg GCSPR_EL0) 63 3 (Sail.BitVec.extractLsb ptr 63 3))
  else
  (do
  if ((questionMark == EL1) : Bool)
  then writeReg GCSPR_EL1 (Sail.BitVec.updateSubrange (← readReg GCSPR_EL1) 63 3 (Sail.BitVec.extractLsb ptr 63 3))
  else
  (do
  if ((questionMark == EL2) : Bool)
  then writeReg GCSPR_EL2 (Sail.BitVec.updateSubrange (← readReg GCSPR_EL2) 63 3 (Sail.BitVec.extractLsb ptr 63 3))
  else
  (do
  if ((questionMark == EL3) : Bool)
  then writeReg GCSPR_EL3 (Sail.BitVec.updateSubrange (← readReg GCSPR_EL3) 63 3 (Sail.BitVec.extractLsb ptr 63 3))
  else (pure ()))))

def AddGCSRecord (vaddress : (BitVec 64)) : SailM Unit := do
  let accdesc ← (( do (CreateAccDescGCS (← readReg PSTATE).EL MemOp_STORE) ) : SailM AccessDescriptor )
  let ptr ← (( do (GetCurrentGCSPointer ()) ) : SailM (BitVec 64) )
  (Mem_set (BitVec.subInt ptr 8) 8 accdesc vaddress)
  let ptr : (BitVec 64) := (BitVec.subInt ptr 8)
  (SetCurrentGCSPointer ptr)

def GCSDataCheckException (gcsinst_type : GCSInstruction) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut GCSDataCheckException"))

def LoadCheckGCSRecord (vaddress : (BitVec 64)) (gcsinst_type : GCSInstruction) : SailM (BitVec 64) := do
  let accdesc ← (( do (CreateAccDescGCS (← readReg PSTATE).EL MemOp_LOAD) ) : SailM AccessDescriptor )
  let ptr ← (( do (GetCurrentGCSPointer ()) ) : SailM (BitVec 64) )
  let recorded_va ← (( do (Mem_read ptr 8 accdesc) ) : SailM (BitVec 64) )
  let _ ← (( do
    if (((← (GCSReturnValueCheckEnabled (← readReg PSTATE).EL)) && (recorded_va != vaddress)) : Bool)
    then (GCSDataCheckException gcsinst_type)
    else (pure ()) ) : SailM Unit )
  (pure recorded_va)

def AArch64_CheckFPAdvSIMDTrap (_ : Unit) : SailM Unit := do
  let _ ← (( do
    if ((←(((pure (HaveEL EL3)) <&&> (do
         (pure ((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1)))) <&&> (do
         (EL3SDDUndefPriority ())))) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         ((pure ((← readReg PSTATE).EL == EL1)) <||> (do
           (pure ((← readReg PSTATE).EL == EL2)))))) <&&> (do
         (EL2Enabled ())))) : Bool)
    then
      (do
        if ((←((HaveVirtHostExt ()) <&&> (do
             (pure ((_get_HCR_EL2_Type_E2H (← readReg HCR_EL2)) == 1#1))))) : Bool)
        then
          (do
            let disabled ← (( do (undefined_bool ()) ) : SailM Bool )
            let disabled ← (( do
              let b__0 ← do (pure (_get_CPTR_EL2_Type_FPEN (← readReg CPTR_EL2)))
              if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
              then (pure true)
              else
              (do
              if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
              then (do ((pure ((← readReg PSTATE).EL == EL0)) <&&> (do (pure ((_get_HCR_EL2_Type_TGE (← readReg HCR_EL2)) == 1#1)))))
              else (pure false)) ) : SailM Bool )
            let disabled := disabled
            if (disabled : Bool)
            then (AArch64_AdvSIMDFPAccessTrap EL2)
            else (pure ()))
        else
          (do
            if (((_get_CPTR_EL2_Type_TFP (← readReg CPTR_EL2)) == 1#1) : Bool)
            then (AArch64_AdvSIMDFPAccessTrap EL2)
            else (pure ())))
    else (pure ()) ) : SailM Unit )
  if ((HaveEL EL3) : Bool)
  then
    (do
      if (((_get_CPTR_EL3_Type_TFP (← readReg CPTR_EL3)) == 1#1) : Bool)
      then
        (do
          if ((← (EL3SDDUndef ())) : Bool)
          then sailThrow ((Error_Undefined ()))
          else (AArch64_AdvSIMDFPAccessTrap EL3))
      else (pure ()))
  else (pure ())

def AArch64_CheckFPEnabled (_ : Unit) : SailM Unit := do
  let _ ← (( do
    if ((←(((pure ((← readReg PSTATE).EL == EL0)) <||> (do
         (pure ((← readReg PSTATE).EL == EL1)))) <&&> (do
         (pure (! (← (IsInHost ()))))))) : Bool)
    then
      (do
        let disabled ← (( do (undefined_bool ()) ) : SailM Bool )
        let disabled ← (( do
          let b__0 ← do (pure (_get_CPACR_EL1_Type_FPEN (← readReg CPACR_EL1)))
          if (((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1))) : Bool)
          then (pure true)
          else
          (do
          if ((b__0 == (0b01#2 : (BitVec 2))) : Bool)
          then (do (pure ((← readReg PSTATE).EL == EL0)))
          else (pure false)) ) : SailM Bool )
        let disabled := disabled
        if (disabled : Bool)
        then (AArch64_AdvSIMDFPAccessTrap EL1)
        else (pure ()))
    else (pure ()) ) : SailM Unit )
  (AArch64_CheckFPAdvSIMDTrap ())

def AArch64_CheckFPAdvSIMDEnabled (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPEnabled ())
  if ((←(((HaveSME ()) <&&> (do
       (pure ((← readReg PSTATE).SM == 1#1)))) <&&> (do
       (pure (! (← (IsFullA64Enabled ()))))))) : Bool)
  then (SMEAccessTrap SMEExceptionType_Streaming (← readReg PSTATE).EL)
  else (pure ())

def CheckFPEnabled64 (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPEnabled ())

def CheckFPAdvSIMDEnabled64 (_ : Unit) : SailM Unit := do
  (AArch64_CheckFPAdvSIMDEnabled ())

def SPESampleGeneralPurposeLoadStore (_ : Unit) : SailM Unit := do
  writeReg SPESampleClass 0b01#2
  writeReg SPESampleSubclass (Sail.BitVec.updateSubrange (← readReg SPESampleSubclass) 7 1 (Zeros (n := 7)))
  writeReg SPESampleSubclassValid true

def SPESampleSIMDFPLoadStore (_ : Unit) : SailM Unit := do
  writeReg SPESampleClass 0b01#2
  writeReg SPESampleSubclass (Sail.BitVec.updateSubrange (← readReg SPESampleSubclass) 7 1 0b0000010#7)
  writeReg SPESampleSubclassValid true

/-- Type quantifiers: k_branch_conditional : Bool -/
def BranchNotTaken (branchtype : BranchType) (branch_conditional : Bool) : SailM Unit := do
  let branchtaken : Bool := false
  if ((← (HaveStatisticalProfiling ())) : Bool)
  then (SPEBranch (← (__UNKNOWN_bits 64)) branchtype branch_conditional branchtaken)
  else (pure ())

def DecodeRegExtend (op : (BitVec 3)) : SailM ExtendType := do
  match (op : BitVec 3) with
  | 0b000 => (pure ExtendType_UXTB)
  | 0b001 => (pure ExtendType_UXTH)
  | 0b010 => (pure ExtendType_UXTW)
  | 0b011 => (pure ExtendType_UXTX)
  | 0b100 => (pure ExtendType_SXTB)
  | 0b101 => (pure ExtendType_SXTH)
  | 0b110 => (pure ExtendType_SXTW)
  | 0b111 => (pure ExtendType_SXTX)
  | _ => (do (undefined_ExtendType ()))

/-- Type quantifiers: N : Nat, reg : Int, shift : Int, N ≥ 0 ∧ N = 8 ∨ N = 16 ∨ N = 32 ∨ N = 64 ∨ (not (shift ≥ 0 ∧ shift ≤ 4)) -/
def ExtendReg (reg : Int) (exttype : ExtendType) (shift : Int) (N : Nat) : SailM (BitVec N) := do
  sail_assert ((shift ≥b 0) && (shift ≤b 4)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35782.34-35782.35"
  let val_name ← (( do (X_read reg N) ) : SailM (BitVec N) )
  let is_unsigned ← (( do (undefined_bool ()) ) : SailM Bool )
  let len ← (( do (undefined_int ()) ) : SailM Int )
  let (is_unsigned, len) : (Bool × Int) :=
    match exttype with
    | .ExtendType_SXTB =>
      (let is_unsigned : Bool := false
      let len : Int := 8
      (is_unsigned, len))
    | .ExtendType_SXTH =>
      (let is_unsigned : Bool := false
      let len : Int := 16
      (is_unsigned, len))
    | .ExtendType_SXTW =>
      (let is_unsigned : Bool := false
      let len : Int := 32
      (is_unsigned, len))
    | .ExtendType_SXTX =>
      (let is_unsigned : Bool := false
      let len : Int := 64
      (is_unsigned, len))
    | .ExtendType_UXTB =>
      (let is_unsigned : Bool := true
      let len : Int := 8
      (is_unsigned, len))
    | .ExtendType_UXTH =>
      (let is_unsigned : Bool := true
      let len : Int := 16
      (is_unsigned, len))
    | .ExtendType_UXTW =>
      (let is_unsigned : Bool := true
      let len : Int := 32
      (is_unsigned, len))
    | .ExtendType_UXTX =>
      (let is_unsigned : Bool := true
      let len : Int := 64
      (is_unsigned, len))
  let is_unsigned := is_unsigned
  let len := (Min.min len (N -i shift))
  sail_assert ((0 ≤b (len -i 1)) || (! ((shift ≥b 0) && (shift ≤b 4)))) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35822.73-35822.74"
  (Extend ((Sail.BitVec.extractLsb val_name (len -i 1) 0) +++ (Zeros (n := shift))) N is_unsigned)

def DecodeShift (op : (BitVec 2)) : SailM ShiftType := do
  match (op : BitVec 2) with
  | 0b00 => (pure ShiftType_LSL)
  | 0b01 => (pure ShiftType_LSR)
  | 0b10 => (pure ShiftType_ASR)
  | 0b11 => (pure ShiftType_ROR)
  | _ => (do (undefined_ShiftType ()))

/-- Type quantifiers: N : Nat, amount : Int, reg : Int, List.elem N [8, 16, 32, 64] -/
def ShiftReg (reg : Int) (shiftype : ShiftType) (amount : Int) (N : Nat) : SailM (BitVec N) := do
  let result ← (( do (X_read reg N) ) : SailM (BitVec N) )
  match shiftype with
  | .ShiftType_LSL => (pure (result <<< amount))
  | .ShiftType_LSR => (pure (result >>> amount))
  | .ShiftType_ASR => (pure (BitVec.sshiftRight result amount))
  | .ShiftType_ROR =>
    (do
      sail_assert ((N >b 0) && (amount ≥b 0)) "/home/ubuntu/work/sail-arm/arm-v9.4-a/src/v8_base.sail:35865.52-35865.53"
      (pure (ROR result amount)))

def Prefetch (address : (BitVec 64)) (prfop : (BitVec 5)) : SailM Unit := do
  sailThrow ((Error_ImplementationDefined "bridge-cut Prefetch"))

/-- Type quantifiers: Rt : Int, k_acq_rel : Bool, k_sign_extend : Bool, k_sixty_four : Bool, size : Int -/
def AArch64_SetLSInstructionSyndrome (size : Int) (sign_extend : Bool) (Rt : Int) (sixty_four : Bool) (acq_rel : Bool) : Unit :=
  ()

/-- Type quantifiers: d : Nat, datasize : Nat, m : Nat, n : Nat, k_setflags : Bool, shift_amount : Nat, k_sub_op : Bool, 0 ≤ shift_amount ∧
  shift_amount ≤ 63 ∧ 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (d : Nat) (datasize : Nat) (m : Nat) (n : Nat) (setflags : Bool) (shift_amount : Nat) (shift_type : ShiftType) (sub_op : Bool) : SailM Unit := do
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand1 ← (( do (X_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (ShiftReg m shift_type shift_amount datasize) ) : SailM (BitVec datasize) )
  let nzcv ← (( do (undefined_bitvector 4) ) : SailM (BitVec 4) )
  let carry_in ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let (carry_in, operand2) : ((BitVec 1) × (BitVec datasize)) :=
    if (sub_op : Bool)
    then
      (let operand2 : (BitVec datasize) := (Complement.complement operand2)
      let carry_in : (BitVec 1) := 1#1
      (carry_in, operand2))
    else
      (let carry_in : (BitVec 1) := 0#1
      (carry_in, operand2))
  let (nzcv, result) : ((BitVec 4) × (BitVec datasize)) :=
    let (tup__0, tup__1) := ((AddWithCarry operand1 operand2 carry_in) : ((BitVec datasize) × (BitVec 4)))
    let result : (BitVec datasize) := tup__0
    let nzcv : (BitVec 4) := tup__1
    (nzcv, result)
  let _ ← (( do
    if (setflags : Bool)
    then
      (do
        writeReg PSTATE { (← readReg PSTATE) with N := (Sail.BitVec.extractLsb nzcv 3 3) }
        writeReg PSTATE { (← readReg PSTATE) with Z := (Sail.BitVec.extractLsb nzcv 2 2) }
        writeReg PSTATE { (← readReg PSTATE) with C := (Sail.BitVec.extractLsb nzcv 1 1) }
        writeReg PSTATE { (← readReg PSTATE) with V := (Sail.BitVec.extractLsb nzcv 0 0) })
    else (pure ()) ) : SailM Unit )
  (X_set d datasize result)

def decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (shift : (BitVec 2)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let _ ← (( do
    if ((shift == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d datasize m n setflags shift_amount shift_type sub_op)

def decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (shift : (BitVec 2)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let _ ← (( do
    if ((shift == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d datasize m n setflags shift_amount shift_type sub_op)

def decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (shift : (BitVec 2)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let _ ← (( do
    if ((shift == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d datasize m n setflags shift_amount shift_type sub_op)

def decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (shift : (BitVec 2)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let _ ← (( do
    if ((shift == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d datasize m n setflags shift_amount shift_type sub_op)

/-- Type quantifiers: d : Nat, datasize : Nat, n : Nat, k_setflags : Bool, k_sub_op : Bool, 0 ≤ n ∧ n ≤ 31 ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_integer_arithmetic_add_sub_immediate (d : Nat) (datasize : Nat) (imm : (BitVec datasize)) (n : Nat) (setflags : Bool) (sub_op : Bool) : SailM Unit := do
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand1 ← (( do
    if ((n == 31) : Bool)
    then (pure (Sail.BitVec.extractLsb (← (SP_read ())) (datasize -i 1) 0))
    else (X_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 : (BitVec datasize) := imm
  let nzcv ← (( do (undefined_bitvector 4) ) : SailM (BitVec 4) )
  let carry_in ← (( do (undefined_bitvector 1) ) : SailM (BitVec 1) )
  let (carry_in, operand2) : ((BitVec 1) × (BitVec datasize)) :=
    if (sub_op : Bool)
    then
      (let operand2 : (BitVec datasize) := (Complement.complement operand2)
      let carry_in : (BitVec 1) := 1#1
      (carry_in, operand2))
    else
      (let carry_in : (BitVec 1) := 0#1
      (carry_in, operand2))
  let (nzcv, result) : ((BitVec 4) × (BitVec datasize)) :=
    let (tup__0, tup__1) := ((AddWithCarry operand1 operand2 carry_in) : ((BitVec datasize) × (BitVec 4)))
    let result : (BitVec datasize) := tup__0
    let nzcv : (BitVec 4) := tup__1
    (nzcv, result)
  let _ ← (( do
    if (setflags : Bool)
    then
      (do
        writeReg PSTATE { (← readReg PSTATE) with N := (Sail.BitVec.extractLsb nzcv 3 3) }
        writeReg PSTATE { (← readReg PSTATE) with Z := (Sail.BitVec.extractLsb nzcv 2 2) }
        writeReg PSTATE { (← readReg PSTATE) with C := (Sail.BitVec.extractLsb nzcv 1 1) }
        writeReg PSTATE { (← readReg PSTATE) with V := (Sail.BitVec.extractLsb nzcv 0 0) })
    else (pure ()) ) : SailM Unit )
  if (((d == 31) && (! setflags)) : Bool)
  then (SP_set (Sail.BitVec.zeroExtend result 64))
  else (X_set d datasize result)

def decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (sh : (BitVec 1)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let imm ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let imm : (BitVec datasize) :=
    match (sh : BitVec 1) with
    | 0 => (Sail.BitVec.zeroExtend imm12 datasize)
    | _ => (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12))) datasize)
  let imm := imm
  (execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d datasize imm n setflags sub_op)

def decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (sh : (BitVec 1)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let imm ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let imm : (BitVec datasize) :=
    match (sh : BitVec 1) with
    | 0 => (Sail.BitVec.zeroExtend imm12 datasize)
    | _ => (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12))) datasize)
  let imm := imm
  (execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d datasize imm n setflags sub_op)

def decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (sh : (BitVec 1)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let imm ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let imm : (BitVec datasize) :=
    match (sh : BitVec 1) with
    | 0 => (Sail.BitVec.zeroExtend imm12 datasize)
    | _ => (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12))) datasize)
  let imm := imm
  (execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d datasize imm n setflags sub_op)

def decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (sh : (BitVec 1)) (S : (BitVec 1)) (op : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let sub_op : Bool := (op == 1#1)
  let setflags : Bool := (S == 1#1)
  let imm ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let imm : (BitVec datasize) :=
    match (sh : BitVec 1) with
    | 0 => (Sail.BitVec.zeroExtend imm12 datasize)
    | _ => (Sail.BitVec.zeroExtend (imm12 +++ (Zeros (n := 12))) datasize)
  let imm := imm
  (execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d datasize imm n setflags sub_op)

/-- Type quantifiers: d : Nat, k_page : Bool, 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_integer_arithmetic_address_pc_rel (d : Nat) (imm : (BitVec 64)) (page : Bool) : SailM Unit := do
  let base ← (( do (PC_read ()) ) : SailM (BitVec 64) )
  let base : (BitVec 64) :=
    if (page : Bool)
    then (Sail.BitVec.updateSubrange base 11 0 (Zeros (n := 12)))
    else base
  (X_set d 64 (base + imm))

def decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel (Rd : (BitVec 5)) (immhi : (BitVec 19)) (immlo : (BitVec 2)) (op : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let page : Bool := (op == 1#1)
  let imm ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let imm : (BitVec 64) :=
    if (page : Bool)
    then (sign_extend ((immhi +++ immlo) +++ (Zeros (n := 12))) 64)
    else (sign_extend (immhi +++ immlo) 64)
  (execute_aarch64_instrs_integer_arithmetic_address_pc_rel d imm page)

/-- Type quantifiers: d : Nat, datasize : Nat, k_invert : Bool, m : Nat, n : Nat, k_setflags : Bool, shift_amount : Nat, 0 ≤ shift_amount ∧
  shift_amount ≤ 63 ∧ 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_integer_logical_shiftedreg (d : Nat) (datasize : Nat) (invert : Bool) (m : Nat) (n : Nat) (op : LogicalOp) (setflags : Bool) (shift_amount : Nat) (shift_type : ShiftType) : SailM Unit := do
  let operand1 ← (( do (X_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (ShiftReg m shift_type shift_amount datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let operand2 : (BitVec datasize) :=
    if (invert : Bool)
    then (Complement.complement operand2)
    else operand2
  let result : (BitVec datasize) :=
    match op with
    | .LogicalOp_AND => (operand1 &&& operand2)
    | .LogicalOp_ORR => (operand1 ||| operand2)
    | .LogicalOp_EOR => (operand1 ^^^ operand2)
  let result := result
  let _ ← (( do
    if (setflags : Bool)
    then
      (do
        let split_vec := (((BitVec.join1 [(BitVec.access result (datasize -i 1))]) +++ (IsZeroBit result)) +++ 0b00#2)
        writeReg PSTATE { (← readReg PSTATE) with N := (Sail.BitVec.extractLsb split_vec 3 3) }
        writeReg PSTATE { (← readReg PSTATE) with Z := (Sail.BitVec.extractLsb split_vec 2 2) }
        writeReg PSTATE { (← readReg PSTATE) with C := (Sail.BitVec.extractLsb split_vec 1 1) }
        writeReg PSTATE { (← readReg PSTATE) with V := (Sail.BitVec.extractLsb split_vec 0 0) })
    else (pure ()) ) : SailM Unit )
  (X_set d datasize result)

def decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (shift : (BitVec 2)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let setflags ← (( do (undefined_bool ()) ) : SailM Bool )
  let op ← (( do (undefined_LogicalOp ()) ) : SailM LogicalOp )
  let (op, setflags) : (LogicalOp × Bool) :=
    match (opc : BitVec 2) with
    | 0b00 =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := false
      (op, setflags))
    | 0b01 =>
      (let op : LogicalOp := LogicalOp_ORR
      let setflags : Bool := false
      (op, setflags))
    | 0b10 =>
      (let op : LogicalOp := LogicalOp_EOR
      let setflags : Bool := false
      (op, setflags))
    | _ =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := true
      (op, setflags))
  let op := op
  let setflags := setflags
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  let invert : Bool := (N == 1#1)
  (execute_aarch64_instrs_integer_logical_shiftedreg d datasize invert m n op setflags shift_amount shift_type)

def decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (shift : (BitVec 2)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let setflags ← (( do (undefined_bool ()) ) : SailM Bool )
  let op ← (( do (undefined_LogicalOp ()) ) : SailM LogicalOp )
  let (op, setflags) : (LogicalOp × Bool) :=
    match (opc : BitVec 2) with
    | 0b00 =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := false
      (op, setflags))
    | 0b01 =>
      (let op : LogicalOp := LogicalOp_ORR
      let setflags : Bool := false
      (op, setflags))
    | 0b10 =>
      (let op : LogicalOp := LogicalOp_EOR
      let setflags : Bool := false
      (op, setflags))
    | _ =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := true
      (op, setflags))
  let op := op
  let setflags := setflags
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  let invert : Bool := (N == 1#1)
  (execute_aarch64_instrs_integer_logical_shiftedreg d datasize invert m n op setflags shift_amount shift_type)

def decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (shift : (BitVec 2)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let setflags ← (( do (undefined_bool ()) ) : SailM Bool )
  let op ← (( do (undefined_LogicalOp ()) ) : SailM LogicalOp )
  let (op, setflags) : (LogicalOp × Bool) :=
    match (opc : BitVec 2) with
    | 0b00 =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := false
      (op, setflags))
    | 0b01 =>
      (let op : LogicalOp := LogicalOp_ORR
      let setflags : Bool := false
      (op, setflags))
    | 0b10 =>
      (let op : LogicalOp := LogicalOp_EOR
      let setflags : Bool := false
      (op, setflags))
    | _ =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := true
      (op, setflags))
  let op := op
  let setflags := setflags
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  let invert : Bool := (N == 1#1)
  (execute_aarch64_instrs_integer_logical_shiftedreg d datasize invert m n op setflags shift_amount shift_type)

def decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (shift : (BitVec 2)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let setflags ← (( do (undefined_bool ()) ) : SailM Bool )
  let op ← (( do (undefined_LogicalOp ()) ) : SailM LogicalOp )
  let (op, setflags) : (LogicalOp × Bool) :=
    match (opc : BitVec 2) with
    | 0b00 =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := false
      (op, setflags))
    | 0b01 =>
      (let op : LogicalOp := LogicalOp_ORR
      let setflags : Bool := false
      (op, setflags))
    | 0b10 =>
      (let op : LogicalOp := LogicalOp_EOR
      let setflags : Bool := false
      (op, setflags))
    | _ =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := true
      (op, setflags))
  let op := op
  let setflags := setflags
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  let invert : Bool := (N == 1#1)
  (execute_aarch64_instrs_integer_logical_shiftedreg d datasize invert m n op setflags shift_amount shift_type)

def decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imm6 : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (shift : (BitVec 2)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let setflags ← (( do (undefined_bool ()) ) : SailM Bool )
  let op ← (( do (undefined_LogicalOp ()) ) : SailM LogicalOp )
  let (op, setflags) : (LogicalOp × Bool) :=
    match (opc : BitVec 2) with
    | 0b00 =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := false
      (op, setflags))
    | 0b01 =>
      (let op : LogicalOp := LogicalOp_ORR
      let setflags : Bool := false
      (op, setflags))
    | 0b10 =>
      (let op : LogicalOp := LogicalOp_EOR
      let setflags : Bool := false
      (op, setflags))
    | _ =>
      (let op : LogicalOp := LogicalOp_AND
      let setflags : Bool := true
      (op, setflags))
  let op := op
  let setflags := setflags
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imm6 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let shift_type ← (( do (DecodeShift shift) ) : SailM ShiftType )
  let shift_amount := (BitVec.toNat imm6)
  let invert : Bool := (N == 1#1)
  (execute_aarch64_instrs_integer_logical_shiftedreg d datasize invert m n op setflags shift_amount shift_type)

def execute_aarch64_instrs_branch_unconditional_immediate (branch_type : BranchType) (offset : (BitVec 64)) : SailM Unit := do
  let _ ← (( do
    if ((BEq.beq branch_type BranchType_DIRCALL) : Bool)
    then
      (do
        let _ ← (( do
          if ((←((HaveGCS ()) <&&> (do
               (GCSPCREnabled (← readReg PSTATE).EL)))) : Bool)
          then (AddGCSRecord (BitVec.addInt (← (PC_read ())) 4))
          else (pure ()) ) : SailM Unit )
        (X_set 30 64 (BitVec.addInt (← (PC_read ())) 4)))
    else (pure ()) ) : SailM Unit )
  let branch_conditional : Bool := false
  (BranchTo ((← (PC_read ())) + offset) branch_type branch_conditional)

def decode_bl_aarch64_instrs_branch_unconditional_immediate (imm26 : (BitVec 26)) (op : (BitVec 1)) : SailM Unit := do
  let branch_type : BranchType :=
    if ((op == 1#1) : Bool)
    then BranchType_DIRCALL
    else BranchType_DIR
  let offset : (BitVec 64) := (sign_extend (imm26 +++ 0b00#2) 64)
  (execute_aarch64_instrs_branch_unconditional_immediate branch_type offset)

def execute_aarch64_instrs_branch_conditional_cond (condition : (BitVec 4)) (offset : (BitVec 64)) : SailM Unit := do
  let branch_conditional : Bool := true
  if ((← (ConditionHolds condition)) : Bool)
  then (BranchTo ((← (PC_read ())) + offset) BranchType_DIR branch_conditional)
  else (BranchNotTaken BranchType_DIR branch_conditional)

def decode_b_cond_aarch64_instrs_branch_conditional_cond (cond : (BitVec 4)) (imm19 : (BitVec 19)) : SailM Unit := do
  let offset : (BitVec 64) := (sign_extend (imm19 +++ 0b00#2) 64)
  let condition : (BitVec 4) := cond
  (execute_aarch64_instrs_branch_conditional_cond condition offset)

/-- Type quantifiers: datasize : Nat, rd : Nat, 0 ≤ rd ∧ rd ≤ 31 ∧ List.elem datasize [64, 128] -/
def execute_aarch64_instrs_vector_logical (datasize : Nat) (imm : (BitVec datasize)) (operation : ImmediateOp) (rd : Nat) : SailM Unit := do
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let result ← (( do
    match operation with
    | .ImmediateOp_MOVI => (pure imm)
    | .ImmediateOp_MVNI => (pure (Complement.complement imm))
    | .ImmediateOp_ORR =>
      (do
        let operand ← (( do (V_read rd datasize) ) : SailM (BitVec datasize) )
        (pure (operand ||| imm)))
    | .ImmediateOp_BIC =>
      (do
        let operand ← (( do (V_read rd datasize) ) : SailM (BitVec datasize) )
        (pure (operand &&& (Complement.complement imm)))) ) : SailM (BitVec datasize) )
  (V_set rd datasize result)

def decode_movi_advsimd_aarch64_instrs_vector_logical (Rd : (BitVec 5)) (h : (BitVec 1)) (g : (BitVec 1)) (f : (BitVec 1)) (e : (BitVec 1)) (d : (BitVec 1)) (cmode : (BitVec 4)) (c : (BitVec 1)) (b : (BitVec 1)) (a : (BitVec 1)) (op : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let rd := (BitVec.toNat Rd)
  let datasize :=
    if ((Q == 1#1) : Bool)
    then 128
    else 64
  let operation ← (( do (undefined_ImmediateOp ()) ) : SailM ImmediateOp )
  let operation ← (( do
    let b__0 := (cmode +++ op)
    if ((((Sail.BitVec.extractLsb b__0 4 4) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b00#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_MOVI)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 4) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b01#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_MVNI)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 4) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b10#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_ORR)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 4) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b11#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_BIC)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 3) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b00#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_MOVI)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 3) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b01#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_MVNI)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 3) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b10#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_ORR)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 3) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb b__0 1 0) == (0b11#2 : (BitVec 2)))) : Bool)
    then (pure ImmediateOp_BIC)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 2) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb b__0 0 0) == (0#1 : (BitVec 1)))) : Bool)
    then (pure ImmediateOp_MOVI)
    else
    (do
    if ((((Sail.BitVec.extractLsb b__0 4 2) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb b__0 0 0) == (1#1 : (BitVec 1)))) : Bool)
    then (pure ImmediateOp_MVNI)
    else
    (do
    if (((Sail.BitVec.extractLsb b__0 4 1) == (0xE#4 : (BitVec 4))) : Bool)
    then (pure ImmediateOp_MOVI)
    else
    (do
    if ((b__0 == (0b11110#5 : (BitVec 5))) : Bool)
    then (pure ImmediateOp_MOVI)
    else
      (do
        let _ ← (( do
          if ((Q == 0#1) : Bool)
          then sailThrow ((Error_Undefined ()))
          else (pure ()) ) : SailM Unit )
        (pure ImmediateOp_MOVI))))))))))))) ) : SailM ImmediateOp )
  let operation := operation
  let imm64 ← (( do (AdvSIMDExpandImm op cmode (((((((a +++ b) +++ c) +++ d) +++ e) +++ f) +++ g) +++ h)) ) : SailM (BitVec 64) )
  let imm : (BitVec datasize) := (BitVec.replicateBits imm64 (Int.ediv datasize 64))
  (execute_aarch64_instrs_vector_logical datasize imm operation rd)

/-- Type quantifiers: m : Nat, n : Nat, k_pac : Bool, k_source_is_sp : Bool, k_use_key_a : Bool, 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 -/
def execute_aarch64_instrs_branch_unconditional_register (branch_type : BranchType) (m : Nat) (n : Nat) (pac : Bool) (source_is_sp : Bool) (use_key_a : Bool) : SailM Unit := do
  let inst_type ← (( do (undefined_GCSInstruction ()) ) : SailM GCSInstruction )
  let target ← (( do (X_read n 64) ) : SailM (BitVec 64) )
  let auth_then_branch : Bool := true
  let target ← (( do
    if (pac : Bool)
    then
      (do
        let modifier ← (( do
          if (source_is_sp : Bool)
          then (SP_read ())
          else (X_read m 64) ) : SailM (BitVec 64) )
        if (use_key_a : Bool)
        then (do (AuthIA target modifier auth_then_branch))
        else (do (AuthIB target modifier auth_then_branch)))
    else (pure target) ) : SailM (BitVec 64) )
  let target ← (( do
    if ((←(((pure (BEq.beq branch_type BranchType_RET)) <&&> (do
         (HaveGCS ()))) <&&> (do
         (GCSPCREnabled (← readReg PSTATE).EL)))) : Bool)
    then
      (do
        let inst_type : GCSInstruction :=
          if ((! pac) : Bool)
          then GCSInstType_PRET
          else
          (if (use_key_a : Bool)
          then GCSInstType_PRETAA
          else GCSInstType_PRETAB)
        let target ← do (LoadCheckGCSRecord target inst_type)
        (SetCurrentGCSPointer (BitVec.addInt (← (GetCurrentGCSPointer ())) 8))
        (pure target))
    else (pure target) ) : SailM (BitVec 64) )
  let _ ← (( do
    if ((BEq.beq branch_type BranchType_INDCALL) : Bool)
    then
      (do
        let _ ← (( do
          if ((←((HaveGCS ()) <&&> (do
               (GCSPCREnabled (← readReg PSTATE).EL)))) : Bool)
          then (AddGCSRecord (BitVec.addInt (← (PC_read ())) 4))
          else (pure ()) ) : SailM Unit )
        (X_set 30 64 (BitVec.addInt (← (PC_read ())) 4)))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    match branch_type with
    | .BranchType_INDIR =>
      (do
        if ((← readReg InGuardedPage) : Bool)
        then
          (do
            if (((n == 16) || (n == 17)) : Bool)
            then writeReg BTypeNext 0b01#2
            else writeReg BTypeNext 0b11#2)
        else writeReg BTypeNext 0b01#2)
    | .BranchType_INDCALL => writeReg BTypeNext 0b10#2
    | .BranchType_RET => writeReg BTypeNext 0b00#2
    | _ => (pure ()) ) : SailM Unit )
  let branch_conditional : Bool := false
  (BranchTo target branch_type branch_conditional)

def decode_ret_aarch64_instrs_branch_unconditional_register (Rm : (BitVec 5)) (Rn : (BitVec 5)) (M : (BitVec 1)) (A : (BitVec 1)) (op : (BitVec 2)) (Z : (BitVec 1)) : SailM Unit := do
  let n : Nat := (BitVec.toNat Rn)
  let branch_type ← (( do (undefined_BranchType ()) ) : SailM BranchType )
  let m := (BitVec.toNat Rm)
  let pac : Bool := (A == 1#1)
  let use_key_a : Bool := (M == 0#1)
  let source_is_sp : Bool := ((Z == 1#1) && (m == 31))
  let _ ← (( do
    if (((! pac) && (m != 0)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else
    (do
    if ((←((pure pac) <&&> (do
         (pure (! (← (HavePACExt ()))))))) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ())) ) : SailM Unit )
  let branch_type ← (( do
    match (op : BitVec 2) with
    | 0b00 => (pure BranchType_INDIR)
    | 0b01 => (pure BranchType_INDCALL)
    | 0b10 => (pure BranchType_RET)
    | _ => sailThrow ((Error_Undefined ())) ) : SailM BranchType )
  let branch_type := branch_type
  let (n, source_is_sp) ← (( do
    if (pac : Bool)
    then
      (do
        let _ ← (( do
          if (((Z == 0#1) && (m != 31)) : Bool)
          then sailThrow ((Error_Undefined ()))
          else (pure ()) ) : SailM Unit )
        let (n, source_is_sp) ← (( do
          if ((BEq.beq branch_type BranchType_RET) : Bool)
          then
            (do
              let _ ← (( do
                if ((n != 31) : Bool)
                then sailThrow ((Error_Undefined ()))
                else (pure ()) ) : SailM Unit )
              let n : Nat := 30
              let source_is_sp : Bool := true
              (pure (n, source_is_sp)))
          else (pure (n, source_is_sp)) ) : SailM (Nat × Bool) )
        (pure (n, source_is_sp)))
    else (pure (n, source_is_sp)) ) : SailM (Nat × Bool) )
  let n := n
  (execute_aarch64_instrs_branch_unconditional_register branch_type m n pac source_is_sp use_key_a)

/-- Type quantifiers: d : Nat, datasize : Nat, lsb : Nat, m : Nat, n : Nat, 0 ≤ n ∧
  n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ 0 ≤ lsb ∧ lsb ≤ 63 ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 -/
def execute_aarch64_instrs_integer_ins_ext_extract_immediate (d : Nat) (datasize : Nat) (lsb : Nat) (m : Nat) (n : Nat) : SailM Unit := do
  let operand1 ← (( do (X_read n datasize) ) : SailM (BitVec datasize) )
  let operand2 ← (( do (X_read m datasize) ) : SailM (BitVec datasize) )
  let concat : (BitVec (2 * datasize)) := (operand1 +++ operand2)
  sail_assert (((lsb +i datasize) -i 1) <b (2 *i datasize)) "gen/instrs64_bridge.sail:9603.59-9603.60"
  let result : (BitVec datasize) := (Sail.BitVec.extractLsb concat ((lsb +i datasize) -i 1) lsb)
  (X_set d datasize result)

def decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate (Rd : (BitVec 5)) (Rn : (BitVec 5)) (imms : (BitVec 6)) (Rm : (BitVec 5)) (N : (BitVec 1)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let m := (BitVec.toNat Rm)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let _ ← (( do
    if ((N != sf) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (((sf == 0#1) && ((BitVec.join1 [(BitVec.access imms 5)]) == 1#1)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let lsb := (BitVec.toNat imms)
  (execute_aarch64_instrs_integer_ins_ext_extract_immediate d datasize lsb m n)

/-- Type quantifiers: datasize : Nat, n : Nat, k_nontemporal : Bool, k_postindex : Bool, k_rt_unknown : Bool, t : Nat, t2 : Nat, k_tagchecked : Bool, k_wback : Bool, 0 ≤ t2 ∧
  t2 ≤ 31 ∧ 0 ≤ t ∧ t ≤ 31 ∧ 0 ≤ n ∧ n ≤ 31 ∧ List.elem datasize [32, 64, 128, 256] -/
def execute_aarch64_instrs_memory_pair_simdfp_post_idx (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : (BitVec 64)) (postindex : Bool) (rt_unknown : Bool) (t : Nat) (t2 : Nat) (tagchecked : Bool) (wback : Bool) : SailM Unit := do
  (CheckFPEnabled64 ())
  let address ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let data1 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let data2 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let dbytes := (Int.ediv datasize 8)
  let accdesc ← (( do (CreateAccDescASIMD memop nontemporal tagchecked) ) : SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        (CheckSPAlignment ())
        (SP_read ()))
    else (do (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  let _ ← (( do
    match memop with
    | .MemOp_STORE =>
      (do
        sail_assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)) "gen/instrs64_bridge.sail:27208.62-27208.63"
        let data1 ← (( do (V_read t datasize) ) : SailM (BitVec datasize) )
        let data2 ← (( do (V_read t2 datasize) ) : SailM (BitVec datasize) )
        (Mem_set (BitVec.addInt address 0) dbytes accdesc data1)
        (Mem_set (BitVec.addInt address dbytes) dbytes accdesc data2))
    | .MemOp_LOAD =>
      (do
        let data1 ← (( do (Mem_read (BitVec.addInt address 0) dbytes accdesc) ) : SailM (BitVec datasize) )
        let data2 ← (( do (Mem_read (BitVec.addInt address dbytes) dbytes accdesc) ) : SailM (BitVec datasize) )
        let (data1, data2) ← (( do
          if (rt_unknown : Bool)
          then
            (do
              let data1 ← do (__UNKNOWN_bits datasize)
              let data2 ← do (__UNKNOWN_bits datasize)
              (pure (data1, data2)))
          else (pure (data1, data2)) ) : SailM ((BitVec datasize) × (BitVec datasize)) )
        sail_assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)) "gen/instrs64_bridge.sail:27221.62-27221.63"
        (V_set t datasize data1)
        (V_set t2 datasize data2))
    | _ => (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (wback : Bool)
    then
      (do
        let address : (BitVec 64) :=
          if (postindex : Bool)
          then (address + offset)
          else address
        if ((n == 31) : Bool)
        then (SP_set address)
        else (X_set n 64 address))
    else (pure ()) ) : SailM Unit )
  if ((← readReg SPESampleInFlight) : Bool)
  then (SPESampleSIMDFPLoadStore ())
  else (pure ())

def decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset (Rt : (BitVec 5)) (Rn : (BitVec 5)) (Rt2 : (BitVec 5)) (imm7 : (BitVec 7)) (L : (BitVec 1)) (opc : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let t2 := (BitVec.toNat Rt2)
  let nontemporal : Bool := false
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp_LOAD
    else MemOp_STORE
  let _ ← (( do
    if ((opc == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let scale := (2 +i (BitVec.toNat opc))
  let datasize := (Int.shiftl 8 scale)
  let offset : (BitVec 64) := ((sign_extend imm7 64) <<< scale)
  let tagchecked : Bool := (wback || (n != 31))
  let rt_unknown : Bool := false
  let rt_unknown ← (( do
    if (((BEq.beq memop MemOp_LOAD) && (t == t2)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_LDPOVERLAP) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP))) "gen/instrs64_bridge.sail:27347.84-27347.85"
        match c with
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  sail_assert ((((datasize == 32) || (datasize == 64)) || (datasize == 128)) || (datasize == 256)) "gen/instrs64_bridge.sail:27361.54-27361.55"
  (execute_aarch64_instrs_memory_pair_simdfp_post_idx datasize memop n nontemporal offset postindex rt_unknown t t2 tagchecked wback)

def decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset (Rt : (BitVec 5)) (Rn : (BitVec 5)) (Rt2 : (BitVec 5)) (imm7 : (BitVec 7)) (L : (BitVec 1)) (opc : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let t2 := (BitVec.toNat Rt2)
  let nontemporal : Bool := false
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp_LOAD
    else MemOp_STORE
  let _ ← (( do
    if ((opc == 0b11#2) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let scale := (2 +i (BitVec.toNat opc))
  let datasize := (Int.shiftl 8 scale)
  let offset : (BitVec 64) := ((sign_extend imm7 64) <<< scale)
  let tagchecked : Bool := (wback || (n != 31))
  let rt_unknown : Bool := false
  let rt_unknown ← (( do
    if (((BEq.beq memop MemOp_LOAD) && (t == t2)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_LDPOVERLAP) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP))) "gen/instrs64_bridge.sail:27480.84-27480.85"
        match c with
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  sail_assert ((((datasize == 32) || (datasize == 64)) || (datasize == 128)) || (datasize == 256)) "gen/instrs64_bridge.sail:27494.54-27494.55"
  (execute_aarch64_instrs_memory_pair_simdfp_post_idx datasize memop n nontemporal offset postindex rt_unknown t t2 tagchecked wback)

/-- Type quantifiers: datasize : Nat, k_is_signed : Bool, n : Nat, k_nontemporal : Bool, k_postindex : Bool, k_rt_unknown : Bool, t : Nat, t2 : Nat, k_tagchecked : Bool, k_wb_unknown : Bool, k_wback :
  Bool, 0 ≤ t2 ∧ t2 ≤ 31 ∧ 0 ≤ t ∧ t ≤ 31 ∧ 0 ≤ n ∧ n ≤ 31 ∧ List.elem datasize [32, 64] -/
def execute_aarch64_instrs_memory_pair_general_post_idx (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : (BitVec 64)) (postindex : Bool) (rt_unknown : Bool) (is_signed : Bool) (t : Nat) (t2 : Nat) (tagchecked : Bool) (wb_unknown : Bool) (wback : Bool) : SailM Unit := do
  let address ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let data1 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let data2 ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let dbytes := (Int.ediv datasize 8)
  let privileged ← (( do (pure ((← readReg PSTATE).EL != EL0)) ) : SailM Bool )
  let accdesc ← (( do (CreateAccDescGPR memop nontemporal privileged tagchecked) ) : SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        (CheckSPAlignment ())
        (SP_read ()))
    else (do (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  let _ ← (( do
    match memop with
    | .MemOp_STORE =>
      (do
        let data1 ← (( do
          if ((rt_unknown && (t == n)) : Bool)
          then (do (__UNKNOWN_bits datasize))
          else (do (X_read t datasize)) ) : SailM (BitVec datasize) )
        let data2 ← (( do
          if ((rt_unknown && (t2 == n)) : Bool)
          then (do (__UNKNOWN_bits datasize))
          else (do (X_read t2 datasize)) ) : SailM (BitVec datasize) )
        if ((← (HaveLSE2Ext ())) : Bool)
        then
          (do
            let full_data ← (( do (undefined_bitvector (2 *i datasize)) ) : SailM (BitVec (2 * datasize)) )
            let full_data ← (( do
              if ((← (BigEndian accdesc.acctype)) : Bool)
              then (pure (data1 +++ data2))
              else (pure (data2 +++ data1)) ) : SailM (BitVec (2 * datasize)) )
            let ispair : Bool := true
            (Mem_set__1 address (2 *i dbytes) accdesc ispair full_data))
        else
          (do
            (Mem_set (BitVec.addInt address 0) dbytes accdesc data1)
            (Mem_set (BitVec.addInt address dbytes) dbytes accdesc data2)))
    | .MemOp_LOAD =>
      (do
        let (data1, data2) ← (( do
          if (((← (HaveLSE2Ext ())) && (! is_signed)) : Bool)
          then
            (do
              let ispair : Bool := true
              let full_data ← (( do (Mem_read__1 address (2 *i dbytes) accdesc ispair) ) : SailM (BitVec (2 * datasize)) )
              let (data1, data2) ← (( do
                if ((← (BigEndian accdesc.acctype)) : Bool)
                then
                  (let data2 : (BitVec datasize) := (Sail.BitVec.extractLsb full_data (datasize -i 1) 0)
                  let data1 : (BitVec datasize) := (Sail.BitVec.extractLsb full_data ((2 *i datasize) -i 1) datasize)
                  (pure (data1, data2)))
                else
                  (let data1 : (BitVec datasize) := (Sail.BitVec.extractLsb full_data (datasize -i 1) 0)
                  let data2 : (BitVec datasize) := (Sail.BitVec.extractLsb full_data ((2 *i datasize) -i 1) datasize)
                  (pure (data1, data2))) ) : SailM ((BitVec datasize) × (BitVec datasize)) )
              (pure (data1, data2)))
          else
            (do
              let data1 ← do (Mem_read (BitVec.addInt address 0) dbytes accdesc)
              let data2 ← do (Mem_read (BitVec.addInt address dbytes) dbytes accdesc)
              (pure (data1, data2))) ) : SailM ((BitVec datasize) × (BitVec datasize)) )
        let (data1, data2) ← (( do
          if (rt_unknown : Bool)
          then
            (do
              let data1 ← do (__UNKNOWN_bits datasize)
              let data2 ← do (__UNKNOWN_bits datasize)
              (pure (data1, data2)))
          else (pure (data1, data2)) ) : SailM ((BitVec datasize) × (BitVec datasize)) )
        if (is_signed : Bool)
        then
          (do
            (X_set t 64 (sign_extend data1 64))
            (X_set t2 64 (sign_extend data2 64)))
        else
          (do
            (X_set t datasize data1)
            (X_set t2 datasize data2)))
    | _ => (pure ()) ) : SailM Unit )
  let _ ← (( do
    if (wback : Bool)
    then
      (do
        let address ← (( do
          if (wb_unknown : Bool)
          then (do (__UNKNOWN_bits 64))
          else
          (if (postindex : Bool)
          then (pure (address + offset))
          else (pure address)) ) : SailM (BitVec 64) )
        if ((n == 31) : Bool)
        then (SP_set address)
        else (X_set n 64 address))
    else (pure ()) ) : SailM Unit )
  if ((← readReg SPESampleInFlight) : Bool)
  then (SPESampleGeneralPurposeLoadStore ())
  else (pure ())

def decode_ldp_gen_aarch64_instrs_memory_pair_general_offset (Rt : (BitVec 5)) (Rn : (BitVec 5)) (Rt2 : (BitVec 5)) (imm7 : (BitVec 7)) (L : (BitVec 1)) (opc : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let t2 := (BitVec.toNat Rt2)
  let nontemporal : Bool := false
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp_LOAD
    else MemOp_STORE
  let _ ← (( do
    if ((((L +++ (BitVec.join1 [(BitVec.access opc 0)])) == 0b01#2) || (opc == 0b11#2)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let is_signed : Bool := ((BitVec.join1 [(BitVec.access opc 0)]) != 0#1)
  let scale := (2 +i (BitVec.toNat (BitVec.join1 [(BitVec.access opc 1)])))
  let datasize := (Int.shiftl 8 scale)
  let offset : (BitVec 64) := ((sign_extend imm7 64) <<< scale)
  let tagchecked : Bool := (wback || (n != 31))
  let rt_unknown : Bool := false
  let wb_unknown : Bool := false
  let (wb_unknown, wback) ← (( do
    if (((((BEq.beq memop MemOp_LOAD) && wback) && ((t == n) || (t2 == n))) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPLD) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_WBSUPPRESS) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:27788.113-27788.114"
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure (wb_unknown, wback)))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure (wb_unknown, wback)))
          | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
          | .Constraint_NOP =>
            (do
              (EndOfInstruction ())
              (pure (wb_unknown, wback)))
          | _ => (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
        (pure (wb_unknown, wback)))
    else (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
  let rt_unknown ← (( do
    if (((((BEq.beq memop MemOp_STORE) && wback) && ((t == n) || (t2 == n))) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPST) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_NONE) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:27807.107-27807.108"
        match c with
        | .Constraint_NONE => (pure false)
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  let rt_unknown ← (( do
    if (((BEq.beq memop MemOp_LOAD) && (t == t2)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_LDPOVERLAP) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP))) "gen/instrs64_bridge.sail:27826.84-27826.85"
        match c with
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  sail_assert ((datasize == 32) || (datasize == 64)) "gen/instrs64_bridge.sail:27840.44-27840.45"
  (execute_aarch64_instrs_memory_pair_general_post_idx datasize memop n nontemporal offset postindex rt_unknown is_signed t t2 tagchecked wb_unknown wback)

def decode_stp_gen_aarch64_instrs_memory_pair_general_offset (Rt : (BitVec 5)) (Rn : (BitVec 5)) (Rt2 : (BitVec 5)) (imm7 : (BitVec 7)) (L : (BitVec 1)) (opc : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let t2 := (BitVec.toNat Rt2)
  let nontemporal : Bool := false
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp_LOAD
    else MemOp_STORE
  let _ ← (( do
    if ((((L +++ (BitVec.join1 [(BitVec.access opc 0)])) == 0b01#2) || (opc == 0b11#2)) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let is_signed : Bool := ((BitVec.join1 [(BitVec.access opc 0)]) != 0#1)
  let scale := (2 +i (BitVec.toNat (BitVec.join1 [(BitVec.access opc 1)])))
  let datasize := (Int.shiftl 8 scale)
  let offset : (BitVec 64) := ((sign_extend imm7 64) <<< scale)
  let tagchecked : Bool := (wback || (n != 31))
  let rt_unknown : Bool := false
  let wb_unknown : Bool := false
  let (wb_unknown, wback) ← (( do
    if (((((BEq.beq memop MemOp_LOAD) && wback) && ((t == n) || (t2 == n))) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPLD) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_WBSUPPRESS) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:28287.113-28287.114"
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure (wb_unknown, wback)))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure (wb_unknown, wback)))
          | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
          | .Constraint_NOP =>
            (do
              (EndOfInstruction ())
              (pure (wb_unknown, wback)))
          | _ => (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
        (pure (wb_unknown, wback)))
    else (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
  let rt_unknown ← (( do
    if (((((BEq.beq memop MemOp_STORE) && wback) && ((t == n) || (t2 == n))) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPST) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_NONE) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:28306.107-28306.108"
        match c with
        | .Constraint_NONE => (pure false)
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  let rt_unknown ← (( do
    if (((BEq.beq memop MemOp_LOAD) && (t == t2)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_LDPOVERLAP) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP))) "gen/instrs64_bridge.sail:28325.84-28325.85"
        match c with
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  sail_assert ((datasize == 32) || (datasize == 64)) "gen/instrs64_bridge.sail:28339.44-28339.45"
  (execute_aarch64_instrs_memory_pair_general_post_idx datasize memop n nontemporal offset postindex rt_unknown is_signed t t2 tagchecked wb_unknown wback)

/-- Type quantifiers: datasize : Nat, k_is_signed : Bool, n : Nat, k_nontemporal : Bool, k_postindex : Bool, regsize : Nat, k_rt_unknown : Bool, t : Nat, k_tagchecked : Bool, k_wb_unknown : Bool, k_wback
  : Bool, 0 ≤ t ∧ t ≤ 31 ∧ List.elem regsize [32, 64] ∧ 0 ≤ n ∧ n ≤ 31 ∧ List.elem datasize [8, 16, 32, 64] -/
def execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : (BitVec 64)) (postindex : Bool) (regsize : Nat) (rt_unknown : Bool) (is_signed : Bool) (t : Nat) (tagchecked : Bool) (wb_unknown : Bool) (wback : Bool) : SailM Unit := do
  let address ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let data ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let privileged ← (( do (pure ((← readReg PSTATE).EL != EL0)) ) : SailM Bool )
  let accdesc ← (( do (CreateAccDescGPR memop nontemporal privileged tagchecked) ) : SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        let _ ← (( do
          if ((bne memop MemOp_PREFETCH) : Bool)
          then (CheckSPAlignment ())
          else (pure ()) ) : SailM Unit )
        (SP_read ()))
    else (do (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  let _ ← (( do
    match memop with
    | .MemOp_STORE =>
      (do
        let data ← (( do
          if (rt_unknown : Bool)
          then (do (__UNKNOWN_bits datasize))
          else (do (X_read t datasize)) ) : SailM (BitVec datasize) )
        let _ : Unit :=
          if ((! wback) : Bool)
          then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) false t (regsize == 64) false)
          else ()
        (Mem_set address (Int.ediv datasize 8) accdesc data))
    | .MemOp_LOAD =>
      (do
        let _ : Unit :=
          if ((! wback) : Bool)
          then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) is_signed t (regsize == 64) false)
          else ()
        let data ← (( do (Mem_read address (Int.ediv datasize 8) accdesc) ) : SailM (BitVec datasize) )
        if (is_signed : Bool)
        then
          (do
            sail_assert ((datasize >b 0) && (regsize ≥b datasize)) "gen/instrs64_bridge.sail:28758.72-28758.73"
            (X_set t regsize (sign_extend data regsize)))
        else
          (do
            sail_assert ((datasize ≥b 0) && (regsize ≥b datasize)) "gen/instrs64_bridge.sail:28761.73-28761.74"
            (X_set t regsize (Sail.BitVec.zeroExtend data regsize))))
    | .MemOp_PREFETCH => (Prefetch address (integer_subrange t 4 0)) ) : SailM Unit )
  let _ ← (( do
    if (wback : Bool)
    then
      (do
        let address ← (( do
          if (wb_unknown : Bool)
          then (do (__UNKNOWN_bits 64))
          else
          (if (postindex : Bool)
          then (pure (address + offset))
          else (pure address)) ) : SailM (BitVec 64) )
        if ((n == 31) : Bool)
        then (SP_set address)
        else (X_set n 64 address))
    else (pure ()) ) : SailM Unit )
  if ((← readReg SPESampleInFlight) : Bool)
  then (SPESampleGeneralPurposeLoadStore ())
  else (pure ())

def decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned (Rt : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (opc : (BitVec 2)) (size : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let scale := (BitVec.toNat size)
  let offset : (BitVec 64) := ((Sail.BitVec.zeroExtend imm12 64) <<< scale)
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let nontemporal : Bool := false
  let memop ← (( do (undefined_MemOp ()) ) : SailM MemOp )
  let is_signed ← (( do (undefined_bool ()) ) : SailM Bool )
  let regsize : Nat := 32
  let (is_signed, memop, regsize) ← (( do
    if (((BitVec.join1 [(BitVec.access opc 1)]) == 0#1) : Bool)
    then
      (let memop : MemOp :=
        if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
        then MemOp_LOAD
        else MemOp_STORE
      let regsize : Int :=
        if ((size == 0b11#2) : Bool)
        then 64
        else 32
      let is_signed : Bool := false
      (pure (is_signed, memop, regsize)))
    else
      (do
        let (is_signed, memop, regsize) ← (( do
          if ((size == 0b11#2) : Bool)
          then sailThrow ((Error_Undefined ()))
          else
            (do
              let memop : MemOp := MemOp_LOAD
              let _ ← (( do
                if (((size == 0b10#2) && ((BitVec.join1 [(BitVec.access opc 0)]) == 1#1)) : Bool)
                then sailThrow ((Error_Undefined ()))
                else (pure ()) ) : SailM Unit )
              let regsize : Int :=
                if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
                then 32
                else 64
              let is_signed : Bool := true
              (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
        (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
  let regsize := regsize
  let datasize := (Int.shiftl 8 scale)
  let tagchecked : Bool := ((bne memop MemOp_PREFETCH) && (wback || (n != 31)))
  let wb_unknown : Bool := false
  let rt_unknown : Bool := false
  let c ← (( do (undefined_Constraint ()) ) : SailM Constraint )
  let (c, wb_unknown, wback) ← (( do
    if (((((BEq.beq memop MemOp_LOAD) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← do (ConstrainUnpredictable Unpredictable_WBOVERLAPLD)
        sail_assert ((BEq.beq c Constraint_WBSUPPRESS) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:28984.113-28984.114"
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure (wb_unknown, wback)))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure (wb_unknown, wback)))
          | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
          | .Constraint_NOP =>
            (do
              (EndOfInstruction ())
              (pure (wb_unknown, wback)))
          | _ => (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
        (pure (c, wb_unknown, wback)))
    else (pure (c, wb_unknown, wback)) ) : SailM (Constraint × Bool × Bool) )
  let rt_unknown ← (( do
    if (((((BEq.beq memop MemOp_STORE) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPST) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_NONE) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:29003.107-29003.108"
        match c with
        | .Constraint_NONE => (pure false)
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx datasize memop n nontemporal offset postindex regsize rt_unknown is_signed t tagchecked wb_unknown wback)

def decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned (Rt : (BitVec 5)) (Rn : (BitVec 5)) (imm12 : (BitVec 12)) (opc : (BitVec 2)) (size : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let scale := (BitVec.toNat size)
  let offset : (BitVec 64) := ((Sail.BitVec.zeroExtend imm12 64) <<< scale)
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let nontemporal : Bool := false
  let memop ← (( do (undefined_MemOp ()) ) : SailM MemOp )
  let is_signed ← (( do (undefined_bool ()) ) : SailM Bool )
  let regsize : Nat := 32
  let (is_signed, memop, regsize) ← (( do
    if (((BitVec.join1 [(BitVec.access opc 1)]) == 0#1) : Bool)
    then
      (let memop : MemOp :=
        if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
        then MemOp_LOAD
        else MemOp_STORE
      let regsize : Int :=
        if ((size == 0b11#2) : Bool)
        then 64
        else 32
      let is_signed : Bool := false
      (pure (is_signed, memop, regsize)))
    else
      (do
        let (is_signed, memop, regsize) ← (( do
          if ((size == 0b11#2) : Bool)
          then sailThrow ((Error_Undefined ()))
          else
            (do
              let memop : MemOp := MemOp_LOAD
              let _ ← (( do
                if (((size == 0b10#2) && ((BitVec.join1 [(BitVec.access opc 0)]) == 1#1)) : Bool)
                then sailThrow ((Error_Undefined ()))
                else (pure ()) ) : SailM Unit )
              let regsize : Int :=
                if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
                then 32
                else 64
              let is_signed : Bool := true
              (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
        (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
  let regsize := regsize
  let datasize := (Int.shiftl 8 scale)
  let tagchecked : Bool := ((bne memop MemOp_PREFETCH) && (wback || (n != 31)))
  let wb_unknown : Bool := false
  let rt_unknown : Bool := false
  let c ← (( do (undefined_Constraint ()) ) : SailM Constraint )
  let (c, wb_unknown, wback) ← (( do
    if (((((BEq.beq memop MemOp_LOAD) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← do (ConstrainUnpredictable Unpredictable_WBOVERLAPLD)
        sail_assert ((BEq.beq c Constraint_WBSUPPRESS) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:30430.113-30430.114"
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure (wb_unknown, wback)))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure (wb_unknown, wback)))
          | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
          | .Constraint_NOP =>
            (do
              (EndOfInstruction ())
              (pure (wb_unknown, wback)))
          | _ => (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
        (pure (c, wb_unknown, wback)))
    else (pure (c, wb_unknown, wback)) ) : SailM (Constraint × Bool × Bool) )
  let rt_unknown ← (( do
    if (((((BEq.beq memop MemOp_STORE) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPST) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_NONE) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:30449.107-30449.108"
        match c with
        | .Constraint_NONE => (pure false)
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx datasize memop n nontemporal offset postindex regsize rt_unknown is_signed t tagchecked wb_unknown wback)

/-- Type quantifiers: datasize : Nat, k_is_signed : Bool, m : Nat, n : Nat, k_nontemporal : Bool, k_postindex : Bool, regsize : Nat, k_rt_unknown : Bool, shift : Nat, t : Nat, k_tagchecked : Bool, k_wb_unknown
  : Bool, k_wback : Bool, 0 ≤ t ∧ t ≤ 31 ∧ List.elem shift [0, 1, 2, 3] ∧ List.elem regsize [32, 64] ∧ 0 ≤ n ∧ n ≤ 31 ∧ 0 ≤ m ∧ m ≤ 31 ∧ List.elem datasize [8, 16, 32, 64] -/
def execute_aarch64_instrs_memory_single_general_register (datasize : Nat) (extend_type : ExtendType) (m : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (postindex : Bool) (regsize : Nat) (rt_unknown : Bool) (shift : Nat) (is_signed : Bool) (t : Nat) (tagchecked : Bool) (wb_unknown : Bool) (wback : Bool) : SailM Unit := do
  let offset ← (( do (ExtendReg m extend_type shift 64) ) : SailM (BitVec 64) )
  let address ← (( do (undefined_bitvector 64) ) : SailM (BitVec 64) )
  let data ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let privileged ← (( do (pure ((← readReg PSTATE).EL != EL0)) ) : SailM Bool )
  let accdesc ← (( do (CreateAccDescGPR memop nontemporal privileged tagchecked) ) : SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        let _ ← (( do
          if ((bne memop MemOp_PREFETCH) : Bool)
          then (CheckSPAlignment ())
          else (pure ()) ) : SailM Unit )
        (SP_read ()))
    else (do (X_read n 64)) ) : SailM (BitVec 64) )
  let address : (BitVec 64) :=
    if ((! postindex) : Bool)
    then (address + offset)
    else address
  let _ ← (( do
    match memop with
    | .MemOp_STORE =>
      (do
        let data ← (( do
          if (rt_unknown : Bool)
          then (do (__UNKNOWN_bits datasize))
          else (do (X_read t datasize)) ) : SailM (BitVec datasize) )
        let _ : Unit :=
          if ((! wback) : Bool)
          then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) false t (regsize == 64) false)
          else ()
        (Mem_set address (Int.ediv datasize 8) accdesc data))
    | .MemOp_LOAD =>
      (do
        let _ : Unit :=
          if ((! wback) : Bool)
          then (AArch64_SetLSInstructionSyndrome (Int.ediv datasize 8) is_signed t (regsize == 64) false)
          else ()
        let data ← (( do (Mem_read address (Int.ediv datasize 8) accdesc) ) : SailM (BitVec datasize) )
        if (is_signed : Bool)
        then
          (do
            sail_assert ((datasize >b 0) && (regsize ≥b datasize)) "gen/instrs64_bridge.sail:30998.72-30998.73"
            (X_set t regsize (sign_extend data regsize)))
        else
          (do
            sail_assert ((datasize ≥b 0) && (regsize ≥b datasize)) "gen/instrs64_bridge.sail:31001.73-31001.74"
            (X_set t regsize (Sail.BitVec.zeroExtend data regsize))))
    | .MemOp_PREFETCH => (Prefetch address (integer_subrange t 4 0)) ) : SailM Unit )
  let _ ← (( do
    if (wback : Bool)
    then
      (do
        let address ← (( do
          if (wb_unknown : Bool)
          then (do (__UNKNOWN_bits 64))
          else
          (if (postindex : Bool)
          then (pure (address + offset))
          else (pure address)) ) : SailM (BitVec 64) )
        if ((n == 31) : Bool)
        then (SP_set address)
        else (X_set n 64 address))
    else (pure ()) ) : SailM Unit )
  if ((← readReg SPESampleInFlight) : Bool)
  then (SPESampleGeneralPurposeLoadStore ())
  else (pure ())

def decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register (Rt : (BitVec 5)) (Rn : (BitVec 5)) (S : (BitVec 1)) (option_name : (BitVec 3)) (Rm : (BitVec 5)) (opc : (BitVec 2)) (size : (BitVec 2)) : SailM Unit := do
  let wback : Bool := false
  let postindex : Bool := false
  let scale := (BitVec.toNat size)
  let _ ← (( do
    if (((BitVec.join1 [(BitVec.access option_name 1)]) == 0#1) : Bool)
    then sailThrow ((Error_Undefined ()))
    else (pure ()) ) : SailM Unit )
  let extend_type ← (( do (DecodeRegExtend option_name) ) : SailM ExtendType )
  let shift :=
    if ((S == 1#1) : Bool)
    then scale
    else 0
  let n := (BitVec.toNat Rn)
  let t := (BitVec.toNat Rt)
  let m := (BitVec.toNat Rm)
  let nontemporal : Bool := false
  let memop ← (( do (undefined_MemOp ()) ) : SailM MemOp )
  let is_signed ← (( do (undefined_bool ()) ) : SailM Bool )
  let regsize : Nat := 32
  let (is_signed, memop, regsize) ← (( do
    if (((BitVec.join1 [(BitVec.access opc 1)]) == 0#1) : Bool)
    then
      (let memop : MemOp :=
        if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
        then MemOp_LOAD
        else MemOp_STORE
      let regsize : Int :=
        if ((size == 0b11#2) : Bool)
        then 64
        else 32
      let is_signed : Bool := false
      (pure (is_signed, memop, regsize)))
    else
      (do
        let (is_signed, memop, regsize) ← (( do
          if ((size == 0b11#2) : Bool)
          then
            (do
              let memop : MemOp := MemOp_PREFETCH
              let _ ← (( do
                if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
                then sailThrow ((Error_Undefined ()))
                else (pure ()) ) : SailM Unit )
              (pure (is_signed, memop, regsize)))
          else
            (do
              let memop : MemOp := MemOp_LOAD
              let _ ← (( do
                if (((size == 0b10#2) && ((BitVec.join1 [(BitVec.access opc 0)]) == 1#1)) : Bool)
                then sailThrow ((Error_Undefined ()))
                else (pure ()) ) : SailM Unit )
              let regsize : Int :=
                if (((BitVec.join1 [(BitVec.access opc 0)]) == 1#1) : Bool)
                then 32
                else 64
              let is_signed : Bool := true
              (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
        (pure (is_signed, memop, regsize))) ) : SailM (Bool × MemOp × Int) )
  let regsize := regsize
  let datasize := (Int.shiftl 8 scale)
  let tagchecked : Bool := (bne memop MemOp_PREFETCH)
  let wb_unknown : Bool := false
  let rt_unknown : Bool := false
  let c ← (( do (undefined_Constraint ()) ) : SailM Constraint )
  let (c, wb_unknown, wback) ← (( do
    if (((((BEq.beq memop MemOp_LOAD) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← do (ConstrainUnpredictable Unpredictable_WBOVERLAPLD)
        sail_assert ((BEq.beq c Constraint_WBSUPPRESS) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:31073.113-31073.114"
        let (wb_unknown, wback) ← (( do
          match c with
          | .Constraint_WBSUPPRESS =>
            (let wback : Bool := false
            (pure (wb_unknown, wback)))
          | .Constraint_UNKNOWN =>
            (let wb_unknown : Bool := true
            (pure (wb_unknown, wback)))
          | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
          | .Constraint_NOP =>
            (do
              (EndOfInstruction ())
              (pure (wb_unknown, wback)))
          | _ => (pure (wb_unknown, wback)) ) : SailM (Bool × Bool) )
        (pure (c, wb_unknown, wback)))
    else (pure (c, wb_unknown, wback)) ) : SailM (Constraint × Bool × Bool) )
  let rt_unknown ← (( do
    if (((((BEq.beq memop MemOp_STORE) && wback) && (n == t)) && (n != 31)) : Bool)
    then
      (do
        let c ← (( do (ConstrainUnpredictable Unpredictable_WBOVERLAPST) ) : SailM Constraint )
        sail_assert ((BEq.beq c Constraint_NONE) || ((BEq.beq c Constraint_UNKNOWN) || ((BEq.beq c Constraint_UNDEF) || (BEq.beq c Constraint_NOP)))) "gen/instrs64_bridge.sail:31092.107-31092.108"
        match c with
        | .Constraint_NONE => (pure false)
        | .Constraint_UNKNOWN => (pure true)
        | .Constraint_UNDEF => sailThrow ((Error_Undefined ()))
        | .Constraint_NOP =>
          (do
            (EndOfInstruction ())
            (pure rt_unknown))
        | _ => (pure rt_unknown))
    else (pure rt_unknown) ) : SailM Bool )
  (execute_aarch64_instrs_memory_single_general_register datasize extend_type m memop n nontemporal postindex regsize rt_unknown shift is_signed t tagchecked wb_unknown wback)

/-- Type quantifiers: container_size : Nat, d : Nat, datasize : Nat, n : Nat, 0 ≤ n ∧ n ≤ 31 ∧ List.elem datasize [32, 64] ∧ 0 ≤ d ∧ d ≤ 31 ∧ List.elem container_size [16, 32, 64] -/
def execute_aarch64_instrs_integer_arithmetic_rev (container_size : Nat) (d : Nat) (datasize : Nat) (n : Nat) : SailM Unit := do
  let operand ← (( do (X_read n datasize) ) : SailM (BitVec datasize) )
  let result ← (( do (undefined_bitvector datasize) ) : SailM (BitVec datasize) )
  let containers := (Int.ediv datasize container_size)
  let elements_per_container := (Int.ediv container_size 8)
  let index : Int := 0
  let rev_index ← (( do (undefined_int ()) ) : SailM Int )
  let (index, result, rev_index) ← (( do
    let loop_c_lower := 0
    let loop_c_upper := (containers -i 1)
    let mut loop_vars := (index, result, rev_index)
    for c in [loop_c_lower:loop_c_upper:1]i do
      let (index, result, rev_index) := loop_vars
      loop_vars ← do
        let rev_index : Int := (index +i ((elements_per_container -i 1) *i 8))
        let (index, result, rev_index) ← (( do
          let loop_e_lower := 0
          let loop_e_upper := (elements_per_container -i 1)
          let mut loop_vars_1 := (index, result, rev_index)
          for e in [loop_e_lower:loop_e_upper:1]i do
            let (index, result, rev_index) := loop_vars_1
            loop_vars_1 ← do
              let result ← (( do
                let rev_index := rev_index
                let index := index
                sail_assert ((0 ≤b rev_index) && ((rev_index +i 7) <b datasize)) "gen/instrs64_bridge.sail:36272.83-36272.84"
                sail_assert ((0 ≤b index) && ((index +i 7) <b datasize)) "gen/instrs64_bridge.sail:36273.75-36273.76"
                (pure (Sail.BitVec.updateSubrange result (rev_index +i 7) rev_index (Sail.BitVec.extractLsb operand (index +i 7) index))) ) : SailM (BitVec datasize) )
              let index : Int := (index +i 8)
              let rev_index : Int := (rev_index -i 8)
              (pure (index, result, rev_index))
          (pure loop_vars_1) ) : SailM (Int × (BitVec datasize) × Int) )
        (pure (index, result, rev_index))
    (pure loop_vars) ) : SailM (Int × (BitVec datasize) × Int) )
  (X_set d datasize result)

def decode_rev_aarch64_instrs_integer_arithmetic_rev (Rd : (BitVec 5)) (Rn : (BitVec 5)) (opc : (BitVec 2)) (sf : (BitVec 1)) : SailM Unit := do
  let d := (BitVec.toNat Rd)
  let n := (BitVec.toNat Rn)
  let datasize :=
    if ((sf == 1#1) : Bool)
    then 64
    else 32
  let container_size : Nat := 16
  let container_size ← (( do
    match (opc : BitVec 2) with
    | 0b00 =>
      (do
        (Unreachable ())
        (pure container_size))
    | 0b01 => (pure 16)
    | 0b10 => (pure 32)
    | _ =>
      (do
        let _ ← (( do
          if ((sf == 0#1) : Bool)
          then sailThrow ((Error_Undefined ()))
          else (pure ()) ) : SailM Unit )
        (pure 64)) ) : SailM Int )
  let container_size := container_size
  (execute_aarch64_instrs_integer_arithmetic_rev container_size d datasize n)

/-- Type quantifiers: pc : Int -/
def __DecodeA64_Reserved (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 16) == (0x0000#16 : (BitVec 16)))) <&&> (do
       (pure ((← readReg SEE) <b 1017))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_SME (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_Unallocated1 (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_SVE (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_Unallocated2 (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcImm (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x22#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 18))))) : Bool)
  then
    (do
      writeReg SEE 18
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let sh := (BitVec.slice __opcode 22 1)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x62#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 19))))) : Bool)
  then
    (do
      writeReg SEE 19
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let sh := (BitVec.slice __opcode 22 1)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xA2#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 20))))) : Bool)
  then
    (do
      writeReg SEE 20
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let sh := (BitVec.slice __opcode 22 1)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xE2#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 21))))) : Bool)
  then
    (do
      writeReg SEE 21
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let sh := (BitVec.slice __opcode 22 1)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b1001000110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 14) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 26))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 28 24) == (0b10000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 34))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 28 24) == (0b10000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 35))))) : Bool)
  then
    (do
      writeReg SEE 35
      let Rd := (BitVec.slice __opcode 0 5)
      let immhi := (BitVec.slice __opcode 5 19)
      let immlo := (BitVec.slice __opcode 29 2)
      let op := (BitVec.slice __opcode 31 1)
      (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel Rd immhi immlo op))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x24#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 40))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xE4#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 41))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xA4#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 42))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x64#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 43))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x66#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 76))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x26#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 77))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xA6#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 78))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 23) == (0x27#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 206))))) : Bool)
  then
    (do
      writeReg SEE 206
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imms := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 22 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm N sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xE5#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 696))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0x25#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 697))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 23) == (0xA5#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 698))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 18) == (0b0010001110000#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 832))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 18) == (0b0010001110010#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 847))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b1101000110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 14) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 990))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 18) == (0b0010001110001#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 1018))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 18) == (0b0010001110011#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 1021))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_BranchExcSys (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.extractLsb __opcode 8 6) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 63))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.extractLsb __opcode 8 6) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 65))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD500405F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 66))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 26) == (0b000101#6 : (BitVec 6)))) <&&> (do
       (pure ((← readReg SEE) <b 67))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 26) == (0b100101#6 : (BitVec 6)))) <&&> (do
       (pure ((← readReg SEE) <b 68))))) : Bool)
  then
    (do
      writeReg SEE 68
      let imm26 := (BitVec.slice __opcode 0 26)
      let op := (BitVec.slice __opcode 31 1)
      (decode_bl_aarch64_instrs_branch_unconditional_immediate imm26 op))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x54#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 4 4) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 69))))) : Bool)
  then
    (do
      writeReg SEE 69
      let cond := (BitVec.slice __opcode 0 4)
      let imm19 := (BitVec.slice __opcode 5 19)
      (decode_b_cond_aarch64_instrs_branch_conditional_cond cond imm19))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x54#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 4 4) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 70))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011000111111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 90))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 25) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 23 11) == (0b0011111100001#13 : (BitVec 13))))) <&&> (do
       (pure ((← readReg SEE) <b 91))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011000011111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 92))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 25) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 23 11) == (0b0001111100001#13 : (BitVec 13))))) <&&> (do
       (pure ((← readReg SEE) <b 93))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011001011111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 94))))) : Bool)
  then
    (do
      writeReg SEE 94
      let Rm := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let M := (BitVec.slice __opcode 10 1)
      let A := (BitVec.slice __opcode 11 1)
      let op := (BitVec.slice __opcode 21 2)
      let Z := (BitVec.slice __opcode 24 1)
      (decode_ret_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 11) == (0b110101100101111100001#21 : (BitVec 21))) && ((Sail.BitVec.extractLsb __opcode 9 0) == (0b1111111111#10 : (BitVec 10))))) <&&> (do
       (pure ((← readReg SEE) <b 95))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 96))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 8) == (0xD50324#24 : (BitVec 24))) && ((Sail.BitVec.extractLsb __opcode 5 0) == (0b011111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 97))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503251F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 98))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD50322DF#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 99))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503229F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 100))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD50320DF#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 101))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503221F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 102))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503227F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 103))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5032#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b11111#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 104))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503201F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 105))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503223F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 106))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503209F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 107))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD50320BF#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 108))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503225F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 109))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503205F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 110))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503207F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 111))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503203F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 112))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110101#7 : (BitVec 7)))) <&&> (do
       (pure ((← readReg SEE) <b 117))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110100#7 : (BitVec 7)))) <&&> (do
       (pure ((← readReg SEE) <b 118))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD500401F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 123))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 7 0) == (0x5F#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 124))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00001#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 192))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00010#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 193))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00011#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 194))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 7 0) == (0xBF#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 195))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD6BF03E0#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 196))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 7 0) == (0x9F#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 197))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 9 0) == (0b1000111111#10 : (BitVec 10))))) <&&> (do
       (pure ((← readReg SEE) <b 198))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD69F03E0#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 203))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 11) == (0b110101101001111100001#21 : (BitVec 21))) && ((Sail.BitVec.extractLsb __opcode 9 0) == (0b1111111111#10 : (BitVec 10))))) <&&> (do
       (pure ((← readReg SEE) <b 204))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 478))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00010#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 479))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5033#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 7 0) == (0xDF#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 483))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 20) == (0xD57#12 : (BitVec 12)))) <&&> (do
       (pure ((← readReg SEE) <b 699))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 20) == (0xD55#12 : (BitVec 12)))) <&&> (do
       (pure ((← readReg SEE) <b 700))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 20) == (0xD53#12 : (BitVec 12)))) <&&> (do
       (pure ((← readReg SEE) <b 701))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 20) == (0xD51#12 : (BitVec 12)))) <&&> (do
       (pure ((← readReg SEE) <b 702))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 19) == (0b1101010100000#13 : (BitVec 13))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 703))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.extractLsb __opcode 8 6) == (0b100#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 712))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101010100000011001000#22 : (BitVec 22))) && (((Sail.BitVec.extractLsb __opcode 8 6) == (0b101#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 714))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD50330FF#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 768))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00011#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 846))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00001#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 999))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 19) == (0b1101010100001#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 1004))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 19) == (0b1101010100101#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 1005))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 19) == (0b1101010101001#13 : (BitVec 13)))) <&&> (do
       (pure ((← readReg SEE) <b 1006))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110111#7 : (BitVec 7)))) <&&> (do
       (pure ((← readReg SEE) <b 1009))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110110#7 : (BitVec 7)))) <&&> (do
       (pure ((← readReg SEE) <b 1010))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11010100011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 1011))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD503307F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 1012))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 5) == (0b110101010010001100110000011#27 : (BitVec 27)))) <&&> (do
       (pure ((← readReg SEE) <b 1015))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 5) == (0b110101010010001100110001011#27 : (BitVec 27)))) <&&> (do
       (pure ((← readReg SEE) <b 1016))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 5) == (0b110101010000001100010000000#27 : (BitVec 27)))) <&&> (do
       (pure ((← readReg SEE) <b 1028))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 5) == (0b110101010000001100010000001#27 : (BitVec 27)))) <&&> (do
       (pure ((← readReg SEE) <b 1029))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD500403F#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 1030))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (__opcode == (0xD50320FF#32 : (BitVec 32)))) <&&> (do
       (pure ((← readReg SEE) <b 1033))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_LoadStore (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0010001#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 14 10) == (0b11111#5 : (BitVec 5))))))) <&&> (do
       (pure ((← readReg SEE) <b 113))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000010001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 14
               10) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 114))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010010001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 14
               10) == (0b11111#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 115))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0010000#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 14 10) == (0b11111#5 : (BitVec 5))))))) <&&> (do
       (pure ((← readReg SEE) <b 116))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 153))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 154))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 155))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 156))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 157))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 158))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 159))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 160))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 161))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 162))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 163))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 164))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 165))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 166))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 167))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 168))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 169))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 170))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 171))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 172))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 173))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 174))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 175))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 176))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 177))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 178))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 179))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 180))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 181))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 182))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 183))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011001#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 184))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101100100011111000011#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 475))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101100100011111000111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 476))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 484))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 485))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001101010000001100#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 486))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0xC#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 487))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101100000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 488))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 489))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001101011000001100#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 490))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0xC#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 491))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 492))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 493))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001101010000001110#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 494))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0xE#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 495))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101100000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 496))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 497))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001101011000001110#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 498))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0xE#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 499))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110100000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 500))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 501))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110100100000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 502))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 503))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110100000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 504))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 505))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110100100000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 506))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 507))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110001000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 508))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 509))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100010000001000#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 510))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x8#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 511))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100010000000100#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 512))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x4#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 513))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100010000000000#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 514))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x0#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 515))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110000000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb
               __opcode 13 13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 516))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13
               13) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 517))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100000000001000#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 518))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x8#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 519))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100000000000100#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 520))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x4#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 521))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 12) == (0b001100000000000000#18 : (BitVec 18))))) <&&> (do
       (pure ((← readReg SEE) <b 522))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               12) == (0x0#4 : (BitVec 4)))))) <&&> (do
       (pure ((← readReg SEE) <b 523))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1111100000111111110100#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 524))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 525))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 526))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 527))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 528))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 529))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 530))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 531))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 532))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 533))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 534))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 535))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 536))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 537))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 538))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 539))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 540))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 541))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 542))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 543))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 544))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 545))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 546))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 547))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 548))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x35061#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 549))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x34061#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 550))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xE2FF0#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 551))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x67002#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 552))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0011100010111111110000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 553))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111100010111111110000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 554))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 555))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00011001010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 556))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011001010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 557))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000110011#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 558))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010110011#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 559))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011001100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 560))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 561))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00011001000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 562))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011001000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 563))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 564))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b011101#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 565))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x237FF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 566))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100011011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 567))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100011011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 568))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x237DF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 569))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100011011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 570))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100011011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 571))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x227DF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 572))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100010011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 573))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100010011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 574))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x227FF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 575))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x66002#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 576))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100010011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 577))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100010011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 578))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 15) == (0b001000011111111#15 : (BitVec 15))))) <&&> (do
       (pure ((← readReg SEE) <b 579))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 15) == (0b001000011111110#15 : (BitVec 15))))) <&&> (do
       (pure ((← readReg SEE) <b 580))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001000001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               15) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 581))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001000001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               15) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 582))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x217FF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 583))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100001011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 584))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100001011111111111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 585))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x217DF#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 586))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0000100001011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 587))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100100001011111011111#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 588))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 589))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00001000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 590))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 591))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b011111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 592))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00001000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 593))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 594))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 595))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 596))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101100111100000000000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 597))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001010#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15
                 13) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))))) <&&> (do
       (pure ((← readReg SEE) <b 598))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100001#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 599))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100000#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 600))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB1#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 601))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB0#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 602))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB3#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 603))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB7#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 604))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB5#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 605))))) : Bool)
  then
    (do
      writeReg SEE 605
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rt2 := (BitVec.slice __opcode 10 5)
      let imm7 := (BitVec.slice __opcode 15 7)
      let L := (BitVec.slice __opcode 22 1)
      let opc := (BitVec.slice __opcode 30 2)
      (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB2#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 606))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB6#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 607))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 22) == (0xB4#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 608))))) : Bool)
  then
    (do
      writeReg SEE 608
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rt2 := (BitVec.slice __opcode 10 5)
      let imm7 := (BitVec.slice __opcode 15 7)
      let L := (BitVec.slice __opcode 22 1)
      let opc := (BitVec.slice __opcode 30 2)
      (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100011#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 609))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100111#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 610))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100101#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 611))))) : Bool)
  then
    (do
      writeReg SEE 611
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rt2 := (BitVec.slice __opcode 10 5)
      let imm7 := (BitVec.slice __opcode 15 7)
      let L := (BitVec.slice __opcode 22 1)
      let opc := (BitVec.slice __opcode 30 2)
      (decode_ldp_gen_aarch64_instrs_memory_pair_general_offset Rt Rn Rt2 imm7 L opc))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100011#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 612))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100111#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 613))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100101#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 614))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100010#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 615))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100110#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 616))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100100#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 617))))) : Bool)
  then
    (do
      writeReg SEE 617
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rt2 := (BitVec.slice __opcode 10 5)
      let imm7 := (BitVec.slice __opcode 15 7)
      let L := (BitVec.slice __opcode 22 1)
      let opc := (BitVec.slice __opcode 30 2)
      (decode_stp_gen_aarch64_instrs_memory_pair_general_offset Rt Rn Rt2 imm7 L opc))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 618))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 619))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 22 22) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 620))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 621))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 622))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 22 22) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 623))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 24) == (0b011000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 624))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 24) == (0x98#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 625))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 24) == (0xD8#8 : (BitVec 8)))) <&&> (do
       (pure ((← readReg SEE) <b 626))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 29 24) == (0b011100#6 : (BitVec 6)))) <&&> (do
       (pure ((← readReg SEE) <b 627))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 628))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 629))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 22) == (0xE5#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 630))))) : Bool)
  then
    (do
      writeReg SEE 630
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let opc := (BitVec.slice __opcode 22 2)
      let size := (BitVec.slice __opcode 30 2)
      (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 631))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 632))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0011100101#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 633))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 634))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 635))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0111100101#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 636))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 637))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 638))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110011#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 639))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 640))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 641))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110011#9 : (BitVec 9)))) <&&> (do
       (pure ((← readReg SEE) <b 642))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 643))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 644))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b1011100110#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 645))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 646))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 647))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 22) == (0xE4#8 : (BitVec 8))))) <&&> (do
       (pure ((← readReg SEE) <b 648))))) : Bool)
  then
    (do
      writeReg SEE 648
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let opc := (BitVec.slice __opcode 22 2)
      let size := (BitVec.slice __opcode 30 2)
      (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 649))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 650))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0011100100#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 651))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 652))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 653))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0111100100#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 654))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 655))))) : Bool)
  then
    (do
      writeReg SEE 655
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let S := (BitVec.slice __opcode 12 1)
      let option_name := (BitVec.slice __opcode 13 3)
      let Rm := (BitVec.slice __opcode 16 5)
      let opc := (BitVec.slice __opcode 22 2)
      let size := (BitVec.slice __opcode 30 2)
      (decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register Rt Rn S option_name Rm opc size))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 656))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 657))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 658))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 659))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111000101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 660))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11111000101#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 14 14) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode
               11 10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       ((pure (! (let b__0 := (BitVec.slice __opcode 0 5)
           if (((Sail.BitVec.extractLsb b__0 4 3) == (0b11#2 : (BitVec 2))) : Bool)
           then true
           else false : Bool))) <&&> (do
         (pure ((← readReg SEE) <b 661))))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 662))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 663))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 664))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 665))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 666))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0xF8#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 667))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 668))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 669))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 670))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 671))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 672))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 673))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 674))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 675))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 676))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 677))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 678))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 679))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 680))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 681))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 682))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b001110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 683))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011110001#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 684))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111000100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 685))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11111000100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 686))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11
               10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 687))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 688))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 689))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b1111100110#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 716))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 720))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 721))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 722))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 723))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 724))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 725))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 726))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 727))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 728))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 729))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 730))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 731))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 732))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x59#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 733))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 734))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 735))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11111000101#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 14 14) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb
                 __opcode 11 10) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 4 3) == (0b11#2 : (BitVec 2))))))) <&&> (do
       (pure ((← readReg SEE) <b 743))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x1#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 787))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x9#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 788))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x5#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 789))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0xD#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 790))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x1#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 792))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x9#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 793))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0x5#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 794))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011101110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 10) == (0xD#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 795))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 969))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 970))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 971))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1111100000111111100100#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 972))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11111000001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 973))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11111000001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 974))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 975))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 976))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 977))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101100110100000000000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 978))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100010#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 979))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100110#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 980))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 22) == (0b0110100100#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 981))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b011001000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15
                 13) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))))) <&&> (do
       (pure ((← readReg SEE) <b 982))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 983))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 984))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001111#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 985))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 986))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 987))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 988))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101100100100000000000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 989))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b111000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1000))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x38#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 1001))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x78#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 1002))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 1003))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcReg (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000001000#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 1))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 6))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0111010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 7))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 8))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 9))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 14))))) : Bool)
  then
    (do
      writeReg SEE 14
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let shift := (BitVec.slice __opcode 22 2)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 15))))) : Bool)
  then
    (do
      writeReg SEE 15
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let shift := (BitVec.slice __opcode 22 2)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1001011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 16))))) : Bool)
  then
    (do
      writeReg SEE 16
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let shift := (BitVec.slice __opcode 22 2)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 17))))) : Bool)
  then
    (do
      writeReg SEE 17
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let shift := (BitVec.slice __opcode 22 2)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 21) == (0b0001011001#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 22))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 21) == (0b0101011001#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 23))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 21) == (0b1001011001#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 24))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 21) == (0b1101011001#10 : (BitVec 10)))) <&&> (do
       (pure ((← readReg SEE) <b 25))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 48))))) : Bool)
  then
    (do
      writeReg SEE 48
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 21 1)
      let shift := (BitVec.slice __opcode 22 2)
      let opc := (BitVec.slice __opcode 29 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 49))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 50))))) : Bool)
  then
    (do
      writeReg SEE 50
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 21 1)
      let shift := (BitVec.slice __opcode 22 2)
      let opc := (BitVec.slice __opcode 29 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 51))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 52))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b1001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 53))))) : Bool)
  then
    (do
      writeReg SEE 53
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 21 1)
      let shift := (BitVec.slice __opcode 22 2)
      let opc := (BitVec.slice __opcode 29 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 54))))) : Bool)
  then
    (do
      writeReg SEE 54
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 21 1)
      let shift := (BitVec.slice __opcode 22 2)
      let opc := (BitVec.slice __opcode 29 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 55))))) : Bool)
  then
    (do
      writeReg SEE 55
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm6 := (BitVec.slice __opcode 10 6)
      let Rm := (BitVec.slice __opcode 16 5)
      let N := (BitVec.slice __opcode 21 1)
      let shift := (BitVec.slice __opcode 22 2)
      let opc := (BitVec.slice __opcode 29 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 56))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 57))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 58))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 59))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b110#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 60))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b111#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 61))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b100#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 62))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b101#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 64))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 4 4) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 119))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 4 4) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 120))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 4 4) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 121))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 4 4) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 122))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000101#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 127))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000100#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 128))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000111#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 151))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 12) == (0x4#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 185))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 12) == (0x5#4 : (BitVec 4))))) <&&> (do
       (pure ((← readReg SEE) <b 186))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 187))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 188))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 189))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) <&&> (do
       (pure ((← readReg SEE) <b 190))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000110#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 191))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 477))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 482))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011011000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 690))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011011000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 691))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b010#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 708))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b011#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 709))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 710))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b000#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 711))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 14) == (0b110110101100000100#18 : (BitVec 18))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b001#3 : (BitVec 3))))) <&&> (do
       (pure ((← readReg SEE) <b 713))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000000#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 719))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 11) == (0xB5801#20 : (BitVec 20)))) <&&> (do
       (pure ((← readReg SEE) <b 736))))) : Bool)
  then
    (do
      writeReg SEE 736
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let opc := (BitVec.slice __opcode 10 2)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_rev_aarch64_instrs_integer_arithmetic_rev Rd Rn opc sf))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000001#21 : (BitVec 21)))) <&&> (do
       (pure ((← readReg SEE) <b 737))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101101011000000000010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 738))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111010000#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 14 10) == (0b00001#5 : (BitVec 5))) && ((Sail.BitVec.extractLsb
               __opcode 4 4) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 742))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 781))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 782))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 15) == (0b00111010000000000#17 : (BitVec 17))) && (((Sail.BitVec.extractLsb __opcode 13 10) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 4 0) == (0b01101#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 791))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 828))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 829))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 830))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (1#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 831))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 833))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 848))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 861))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 862))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011010110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 991))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b10111010110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 992))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 1019))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 1020))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 11) == (0b110110101100000101000#21 : (BitVec 21))) && ((Sail.BitVec.extractLsb __opcode 9 5) == (0b11111#5 : (BitVec 5))))) <&&> (do
       (pure ((← readReg SEE) <b 1032))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcFPSIMD (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 2))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 3))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 4))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 5))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 10))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 11))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 12))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 13))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 27))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 28))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 29))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 30))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 31))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC6E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 32))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC6E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 33))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000010110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 36))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000010010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 37))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000011110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 38))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000011010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 39))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 44))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 45))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 46))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 47))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 71))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0001111001100011010000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 72))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3A85A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 73))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3D#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 74))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 75))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 79))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 80))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01101110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 81))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 19) == (0b10111100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode
               12 10) == (0b101#3 : (BitVec 3)))))) <&&> (do
       (pure ((← readReg SEE) <b 82))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 28 19) == (0b0111100000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode
               11 10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 83))))) : Bool)
  then
    (do
      writeReg SEE 83
      let Rd := (BitVec.slice __opcode 0 5)
      let h := (BitVec.slice __opcode 5 1)
      let g := (BitVec.slice __opcode 6 1)
      let f := (BitVec.slice __opcode 7 1)
      let e := (BitVec.slice __opcode 8 1)
      let d := (BitVec.slice __opcode 9 1)
      let cmode := (BitVec.slice __opcode 12 4)
      let c := (BitVec.slice __opcode 16 1)
      let b := (BitVec.slice __opcode 17 1)
      let a := (BitVec.slice __opcode 18 1)
      let op := (BitVec.slice __opcode 29 1)
      let Q := (BitVec.slice __opcode 30 1)
      (decode_movi_advsimd_aarch64_instrs_vector_logical Rd h g f e d cmode c b a op Q))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 19) == (0b10111100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode
               11 10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 84))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 19) == (0b00111100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode
               12 10) == (0b101#3 : (BitVec 3)))))) <&&> (do
       (pure ((← readReg SEE) <b 85))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 86))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 87))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 88))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 89))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x812#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 125))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x812#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 126))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x826#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 129))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x826#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 130))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x822#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 131))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x822#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 132))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x822#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 133))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x822#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 134))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x826#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 135))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x826#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 136))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 137))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 138))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 139))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 140))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 141))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 142))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 143))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 144))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 145))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 146))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 147))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 148))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 149))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x82A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 150))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x816#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 152))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 199))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 200))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 201))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 202))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15
                 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 205))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 207))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b110101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 208))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 209))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 210))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x830#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 211))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x810#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 212))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x850#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 213))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x870#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 214))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE3E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 215))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x83E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 216))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE3E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 217))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x83E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 218))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 219))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 220))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 221))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 222))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 223))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 224))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 225))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 226))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 227))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 228))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 229))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 230))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 231))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 232))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 233))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 234))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01111110110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 235))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 236))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 237))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 238))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 239))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 240))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 241))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 242))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 243))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001110#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 244))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC36#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 245))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC36#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 246))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb
                   __opcode 15 13) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2)))))))) <&&> (do
       (pure ((← readReg SEE) <b 247))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
                 __opcode 4 4) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 248))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
                 __opcode 4 4) == (1#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 249))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111000110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 250))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x836#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 251))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE36#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 252))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x836#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 253))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111011111000110010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 254))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x832#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 255))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE32#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 256))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x832#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 257))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111000110010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 258))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x832#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 259))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE32#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 260))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x832#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 261))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111011111000110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 262))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x836#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 263))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE36#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 264))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x836#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 265))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb
                   __opcode 15 13) == (0b110#3 : (BitVec 3))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (1#1 : (BitVec 1)))))))) <&&> (do
       (pure ((← readReg SEE) <b 266))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb
                   __opcode 12 12) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))))) <&&> (do
       (pure ((← readReg SEE) <b 267))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111000111010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 268))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x83A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 269))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE3A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 270))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x83A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 271))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb
                   __opcode 4 4) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 2 0) == (0b000#3 : (BitVec 3)))))))) <&&> (do
       (pure ((← readReg SEE) <b 272))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb
                   __opcode 4 4) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 2 0) == (0b000#3 : (BitVec 3)))))))) <&&> (do
       (pure ((← readReg SEE) <b 273))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 274))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 17) == (0b10001#5 : (BitVec 5))) && ((Sail.BitVec.extractLsb __opcode 14
               10) == (0b10000#5 : (BitVec 5)))))) <&&> (do
       (pure ((← readReg SEE) <b 275))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111001111001110010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 276))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 277))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E72#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 278))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 279))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111001111001110010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 280))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 281))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E72#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 282))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 283))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x900#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 284))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x940#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 285))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC00#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 286))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC40#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 287))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x800#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 288))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x840#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 289))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA00#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 290))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA40#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 291))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xE00#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 292))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xE40#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 293))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0001111001111110000000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 294))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21 20) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.extractLsb __opcode
                 18 17) == (0b11#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 295))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x880#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 296))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x8C0#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 297))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x85E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 298))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111001111001101110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 299))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 300))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E6E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 301))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 302))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111001111001101110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 303))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 304))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E6E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 305))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 306))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111001111001101010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 307))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 308))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E6A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 309))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 310))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111001111001101010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 311))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 312))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E6A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 313))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 314))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111001101010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 315))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 316))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE6A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 317))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 318))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111011111001101010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 319))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 320))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE6A#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 321))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 322))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111001101110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 323))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 324))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE6E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 325))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 326))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111011111001101110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 327))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 328))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE6E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 329))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x86E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 330))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x85A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 331))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x85A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 332))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x85A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 333))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 16) == (0b011000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 334))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 16) == (0b011001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 335))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 16) == (0b000010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 336))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 30 24) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 16) == (0b000011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 337))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 338))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 339))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 340))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 341))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 342))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 343))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000110#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 344))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 345))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 346))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 347))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 348))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 349))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 350))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010110#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 351))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011110#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 352))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 353))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 354))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 355))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 356))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 357))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 358))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 359))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 360))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 361))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 362))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 363))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 364))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 365))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 366))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 367))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 368))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 369))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 370))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 371))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 372))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x38C32#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 373))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 374))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3AC32#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 375))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC32#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 376))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 377))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 378))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 379))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 380))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x38C3E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 381))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 382))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3AC3E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 383))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC3E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 384))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b0101111100#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 385))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111111#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode
               10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 386))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 387))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011111#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 15
                 12) == (0x1#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 388))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b0101111100#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 389))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111111#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode
               10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 390))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 391))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011111#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 15
                 12) == (0x5#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 392))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 393))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 394))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 395))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 396))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x0#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 397))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0xBE#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 398))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 399))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0xBE#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 400))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 401))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b110011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 402))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 403))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b110011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 404))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 19) == (0b00111100000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode
               15 10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 405))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 28 19) == (0b0111100000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode
               15 10) == (0b111101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 406))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 12 5) == (0x80#8 : (BitVec 8)))))) <&&> (do
       (pure ((← readReg SEE) <b 407))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 408))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 409))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 410))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100010#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 411))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b0101111100#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 412))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111111#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode
               10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 413))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 414))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011111#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 15
                 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 415))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 22) == (0b0111111100#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
               __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 416))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111111#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode
               10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 417))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0xBC#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 418))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011111#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 15
                 12) == (0x9#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 419))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 420))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b110111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 421))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 422))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 423))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111001110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 424))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 425))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE76#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 426))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 427))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 428))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 429))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 430))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 431))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111011111001111110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 432))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 433))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 434))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 435))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 436))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 437))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA30#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 438))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA10#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 439))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA70#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 440))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b000111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xA50#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 441))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E62#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 442))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x862#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 443))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE66#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 444))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x866#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 445))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E66#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 446))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x866#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 447))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E62#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 448))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x862#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 449))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE62#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 450))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x862#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 451))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E66#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 452))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x866#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 453))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x3BE66#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 454))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x866#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 455))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x990#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 456))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x9F0#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 457))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x950#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 458))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x910#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 459))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x930#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 460))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x9D0#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 461))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x1E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x970#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 462))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111011111001110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 463))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 464))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE76#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 465))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 466))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 467))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111101#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b111111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 468))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 469))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 470))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xBBE7E#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 471))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x87E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 472))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 473))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && (((Sail.BitVec.extractLsb __opcode 21
                 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 474))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01101110000#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode
               10 10) == (1#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 480))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 481))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 692))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 693))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x0#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 694))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 695))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 704))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 705))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 706))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB8816#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 707))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b111000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 715))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 717))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9816#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 718))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x806#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 739))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x802#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 740))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x802#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 741))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 744))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 745))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 746))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 747))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 748))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 749))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 750))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 751))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 752))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 753))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 754))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 755))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 756))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 757))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 758))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 759))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 760))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 761))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC0E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 762))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC0E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 763))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 764))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 765))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 766))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 767))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 769))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 770))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 771))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 772))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111001111001110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 773))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 774))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0x39E76#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 775))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 776))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0111111001111001110110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 777))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 778))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB9E76#20 : (BitVec 20))))) <&&> (do
       (pure ((← readReg SEE) <b 779))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011100#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x876#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 780))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 783))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 784))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 785))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xE#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 786))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 796))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000000010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 797))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 798))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 799))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 800))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000000110#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 801))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 802))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010100#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 803))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000001010#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 804))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 805))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 806))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 807))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1100111011000000100000#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 808))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 809))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 810))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 811))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 812))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 813))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x84E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 814))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 815))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 816))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 817))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 818))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110000#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 819))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 820))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))))) <&&> (do
       (pure ((← readReg SEE) <b 821))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 14) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 11 10) == (0b00#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 822))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 14) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 11 10) == (0b01#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 823))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 14) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 11 10) == (0b10#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 824))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110010#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 14) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb
               __opcode 11 10) == (0b11#2 : (BitVec 2)))))) <&&> (do
       (pure ((← readReg SEE) <b 825))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 10) == (0b1100111011000000100001#22 : (BitVec 22)))) <&&> (do
       (pure ((← readReg SEE) <b 826))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110010#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 827))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 834))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 835))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 836))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 837))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 838))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 839))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 840))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 841))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC2A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 842))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC6A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 843))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC2A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 844))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC6A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 845))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 849))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 850))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 851))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 852))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 853))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 854))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x2#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 855))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x6#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 856))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001110100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 857))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01101110100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 858))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001110100#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 859))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 860))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b110000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 863))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b110000#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 864))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 865))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xA#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 866))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 867))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 868))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 869))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x81E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 870))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 871))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 872))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 873))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 874))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 875))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x3#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 876))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x7#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 877))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x7#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 878))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 879))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 880))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 881))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 882))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 883))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 884))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 885))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b101101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 886))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 887))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 888))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 889))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 890))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110100#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 891))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b110100#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 892))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 893))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xB#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 894))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 895))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 896))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 897))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b100011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 898))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 899))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 900))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7F#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) <&&> (do
       (pure ((← readReg SEE) <b 901))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 902))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 903))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 904))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 905))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 906))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 907))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 908))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 909))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 910))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 911))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010111#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 912))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 913))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 914))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 915))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 916))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 917))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010001#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 918))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 919))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 920))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 921))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 922))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100111#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 923))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 924))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 925))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 926))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 927))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 928))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 929))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 930))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 931))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 932))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 933))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 934))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 935))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 936))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 937))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 938))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001011#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 939))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001011#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 940))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x852#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 941))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x852#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 942))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x852#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 943))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x852#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 944))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x84A#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 945))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x84A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 946))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 947))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000101#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 948))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 949))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 950))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 951))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 952))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 953))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 954))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 955))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 956))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b010111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 957))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 958))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 959))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 960))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 961))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 962))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 963))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 964))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 23) == (0b011111110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6))))) <&&> (do
       (pure ((← readReg SEE) <b 965))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000101#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 966))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 967))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101001#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 968))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3C#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 993))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 22) == (0x3E#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xF#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb
                 __opcode 10 10) == (0#1 : (BitVec 1))))))) <&&> (do
       (pure ((← readReg SEE) <b 994))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x5E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 995))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 996))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 24) == (0x7E#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80E#12 : (BitVec 12))))) <&&> (do
       (pure ((← readReg SEE) <b 997))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x80E#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 998))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15
                 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b000#3 : (BitVec 3))))))) <&&> (do
       (pure ((← readReg SEE) <b 1007))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15
                 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b100#3 : (BitVec 3))))))) <&&> (do
       (pure ((← readReg SEE) <b 1008))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001010#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1013))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011010#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1014))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b001111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 1022))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 1023))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011101#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x872#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 1024))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15
               10) == (0b100111#6 : (BitVec 6)))))) <&&> (do
       (pure ((← readReg SEE) <b 1025))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b000110#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1026))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b010110#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1027))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure ((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110100#11 : (BitVec 11)))) <&&> (do
       (pure ((← readReg SEE) <b 1031))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x84A#12 : (BitVec 12)))))) <&&> (do
       (pure ((← readReg SEE) <b 1034))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b001110#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1035))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else
  (do
  if ((←((pure (((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb
                 __opcode 15 10) == (0b011110#6 : (BitVec 6))))))) <&&> (do
       (pure ((← readReg SEE) <b 1036))))) : Bool)
  then sailThrow ((Error_Undefined ()))
  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64 (pc : Int) (opcode : (BitVec 32)) : SailM Unit := do
  let v__0 := opcode
  if ((((Sail.BitVec.extractLsb v__0 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 28 25) == (0x0#4 : (BitVec 4)))) : Bool)
  then (__DecodeA64_Reserved pc opcode)
  else
  (do
  if ((((Sail.BitVec.extractLsb v__0 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 28 25) == (0x0#4 : (BitVec 4)))) : Bool)
  then (__DecodeA64_SME pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 28 25) == (0x1#4 : (BitVec 4))) : Bool)
  then (__DecodeA64_Unallocated1 pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 28 25) == (0x2#4 : (BitVec 4))) : Bool)
  then (__DecodeA64_SVE pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 28 25) == (0x3#4 : (BitVec 4))) : Bool)
  then (__DecodeA64_Unallocated2 pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 28 26) == (0b100#3 : (BitVec 3))) : Bool)
  then (__DecodeA64_DataProcImm pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 28 26) == (0b101#3 : (BitVec 3))) : Bool)
  then (__DecodeA64_BranchExcSys pc opcode)
  else
  (do
  if ((((Sail.BitVec.extractLsb v__0 27 27) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 25 25) == (0#1 : (BitVec 1)))) : Bool)
  then (__DecodeA64_LoadStore pc opcode)
  else
  (do
  if (((Sail.BitVec.extractLsb v__0 27 25) == (0b101#3 : (BitVec 3))) : Bool)
  then (__DecodeA64_DataProcReg pc opcode)
  else (__DecodeA64_DataProcFPSIMD pc opcode)))))))))

def bridge_step (opcode : (BitVec 32)) : SailM Unit := do
  writeReg SEE (Neg.neg 1)
  writeReg __BranchTaken false
  (__DecodeA64 (BitVec.toNat (← readReg _PC)) opcode)
  if ((! (← readReg __BranchTaken)) : Bool)
  then writeReg _PC (Sail.BitVec.extractLsb (BitVec.addInt (← readReg _PC) 4) 63 0)
  else (pure ())

def initialize_registers (_ : Unit) : SailM Unit := do
  writeReg SEE (← (undefined_int ()))
  writeReg FeatureImpl (← (undefined_vector 259 (← (undefined_bool ()))))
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
  writeReg InGuardedPage (← (undefined_bool ()))
  writeReg BTypeNext (← (undefined_bitvector 2))
  writeReg _Z (← (undefined_vector 32 (← (undefined_bitvector 2048))))
  writeReg TSTATE (← (undefined_TMState ()))
  writeReg SPESampleInFlight (← (undefined_bool ()))
  writeReg SPESampleClass (← (undefined_bitvector 2))
  writeReg SPESampleSubclass (← (undefined_bitvector 8))
  writeReg SPESampleSubclassValid (← (undefined_bool ()))
  writeReg Branchtypetaken (← (undefined_BranchType ()))
  writeReg __BranchTaken (← (undefined_bool ()))
  writeReg __highest_el_aarch32 (← (undefined_bool ()))
  writeReg HCR_EL2 (← (undefined_HCR_EL2_Type ()))
  writeReg SCR_EL3 (← (undefined_SCR_EL3_Type ()))
  writeReg SCR (← (undefined_SCR_Type ()))
  writeReg MDCCSR_EL0 (← (undefined_MDCCSR_EL0_Type ()))
  writeReg _EDSCR (← (undefined_EDSCR_Type ()))
  writeReg TCR_EL1 (← (undefined_TCR_EL1_Type ()))
  writeReg TCR_EL2 (← (undefined_TCR_EL2_Type ()))
  writeReg TCR_EL3 (← (undefined_TCR_EL3_Type ()))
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
  writeReg SP_EL0 (← (undefined_bitvector 64))
  writeReg SP_EL1 (← (undefined_bitvector 64))
  writeReg SP_EL2 (← (undefined_bitvector 64))
  writeReg SP_EL3 (← (undefined_bitvector 64))
  writeReg GCSCR_EL1 (← (undefined_GCSCR_EL1_Type ()))
  writeReg GCSCR_EL2 (← (undefined_GCSCR_EL2_Type ()))
  writeReg GCSCR_EL3 (← (undefined_GCSCR_EL3_Type ()))
  writeReg SCTLR_EL2 (← (undefined_SCTLR_EL2_Type ()))
  writeReg _HSCTLR (← (undefined_HSCTLR_Type ()))
  writeReg SCTLR_EL1 (← (undefined_SCTLR_EL1_Type ()))
  writeReg SCTLR_EL3 (← (undefined_SCTLR_EL3_Type ()))
  writeReg _SCTLR_NS (← (undefined_SCTLR_Type ()))
  writeReg SCTLR_S (← (undefined_SCTLR_Type ()))
  writeReg GCSCRE0_EL1 (← (undefined_GCSCRE0_EL1_Type ()))
  writeReg HCRX_EL2 (← (undefined_HCRX_EL2_Type ()))
  writeReg MPAM2_EL2 (← (undefined_MPAM2_EL2_Type ()))
  writeReg _MPAM3_EL3 (← (undefined_MPAM3_EL3_Type ()))
  writeReg _MPAM1_EL1 (← (undefined_MPAM1_EL1_Type ()))
  writeReg MPAMIDR_EL1 (← (undefined_MPAMIDR_EL1_Type ()))
  writeReg MPAMHCR_EL2 (← (undefined_MPAMHCR_EL2_Type ()))
  writeReg MPAMVPM0_EL2 (← (undefined_MPAMVPM0_EL2_Type ()))
  writeReg MPAMVPMV_EL2 (← (undefined_MPAMVPMV_EL2_Type ()))
  writeReg MPAMVPM1_EL2 (← (undefined_MPAMVPM1_EL2_Type ()))
  writeReg MPAMVPM2_EL2 (← (undefined_MPAMVPM2_EL2_Type ()))
  writeReg MPAMVPM3_EL2 (← (undefined_MPAMVPM3_EL2_Type ()))
  writeReg MPAMVPM4_EL2 (← (undefined_MPAMVPM4_EL2_Type ()))
  writeReg MPAMVPM5_EL2 (← (undefined_MPAMVPM5_EL2_Type ()))
  writeReg MPAMVPM6_EL2 (← (undefined_MPAMVPM6_EL2_Type ()))
  writeReg MPAMVPM7_EL2 (← (undefined_MPAMVPM7_EL2_Type ()))
  writeReg MPAM0_EL1 (← (undefined_MPAM0_EL1_Type ()))
  writeReg MPAMSM_EL1 (← (undefined_MPAMSM_EL1_Type ()))
  writeReg GICC_CTLR (← (undefined_GICC_CTLR_Type ()))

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
  writeReg __max_implemented_smeveclen 512
  writeReg __GIC_Active none
  writeReg __GIC_Pending none
  (initialize_registers ())

end Armv9Bridge.Functions
