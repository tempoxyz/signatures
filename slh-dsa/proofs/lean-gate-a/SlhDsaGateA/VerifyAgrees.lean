import SlhDsaGateA.BatchEqSingle

/-!
# SLH-DSA Gate A — Runtime Hash-Backend Dispatch & `verify_agrees` (No `#UD`)

Models the runtime CPU-feature dispatch of every hash backend SLH-DSA verification can reach,
separately for each crate and primitive, matching the pinned sources:

- `keccak` 0.2.4 (patched `tempoxyz/sponges` @ 1804aac, `keccak/src/lib.rs`):
  - `x86::Avx512Backend` (8 lanes): `cpufeatures::new!(x86_avx512, "avx2", "avx512f", "avx512vl")`
  - `x86::Avx2Backend` (4 lanes): `cpufeatures::new!(x86_avx2, "avx2", "bmi1", "bmi2")`
  - `aarch64_sha3::Backend` (2 lanes): `cpufeatures::new!(armv8_sha3_intrinsics, "sha3")`
  - `soft::Backend` (1 lane): portable fallback
  - the runtime `KECCAK_CPU_FEATURES` override (feature `cpu-features-env`), which only
    selects a SIMD backend when its detection token is set and otherwise falls through to
    automatic detection (`KeccakEnvOverride`).
- `sha2` 0.11.0 (`sha2/src/sha256.rs`, `sha2/src/sha512.rs`), reached through
  `sha2::block_api::compress256` / `compress512` in `slh-dsa/src/hashes/sha2.rs`:
  - SHA-256 x86: `cpufeatures::new!(shani_cpuid, "sha", "sse2", "ssse3", "sse4.1")`
  - SHA-256 aarch64: `cpufeatures::new!(sha2_hwcap, "sha2")`
  - SHA-512 x86: `cpufeatures::new!(avx2_cpuid, "avx2")`
  - SHA-512 aarch64: `cpufeatures::new!(sha3_hwcap, "sha3")`
- `cpufeatures` 0.3 x86 detection: `"ymm"`-class features (`avx2`) require CPUID.1:ECX
  XSAVE + OSXSAVE and `XCR0 & 0b110 = 0b110`; `"zmm"`-class features (`avx512f`,
  `avx512vl`) require XSAVE + OSXSAVE and `XCR0 & 0b1110_0110 = 0b1110_0110`; `avx2` also
  checks CPUID.1:ECX[28] (AVX).

Two independent layers:
1. `insnAllowed cpu : InsnClass → Prop` — when executing an instruction class does NOT raise
   `#UD` / `SIGILL` (Intel SDM Vol. 1 §13–15 and Vol. 2 exception tables for VEX/EVEX:
   OSXSAVE plus the XCR0 YMM / opmask / ZMM state bits; Arm ARM feature registers for
   AdvSIMD / SHA2 / SHA3). It does not mention any detection token or backend.
2. Detection tokens and the selection ladders (`selectKeccak`, `selectSha256`, `selectSha512`),
   plus `backendUsedInsns`: the instruction classes each selected backend may execute
   (its `#[target_feature]` set plus the architecture baseline).

Proves:
1. `dispatch_no_ud` / `dispatch_no_ud_with_override`: for every valid `CpuProfile` (and every
   `KECCAK_CPU_FEATURES` value), every instruction class in
   `backendUsedInsns cpu.arch (selectConfig cpu)` satisfies `insnAllowed cpu`. The proof uses
   the detection tokens and `cpu.Valid` (architecture baselines: SSE2 on x86_64, NEON on
   aarch64) — it is not true by construction.
2. `verify_agrees_all_backends`, `verify_agrees`, `verify_batch_agrees`: under `impls.Sound`,
   dispatched single and lane-sliced batch verification never fault and agree with the
   all-soft configuration on all byte inputs, for all 12 parameter sets.
3. `dispatch_covers_all_backends`: every keccak / SHA-256 / SHA-512 backend is reachable
   on a valid profile, plus a `#UD` witness for an unchecked AVX-512 call on a scalar CPU.
4. `os_disabled_xcr0_would_ud`: on valid profiles whose silicon reports AVX2 / AVX-512 but
   whose OS left the XCR0 YMM or opmask/ZMM bits clear, the corresponding instructions are
   not allowed, executing those backends unchecked faults with `#UD`, and dispatch falls back.

Not modeled: compile-time `keccak_backend` cfg overrides (guarded by `compile_error!` on
missing `target_feature`s, so they shift the #UD obligation to the deployment CPU), other
`sha2` targets (riscv, loongarch64, wasm32) and compile-time `target_feature` builds, and
features implied by `avx512f` that integer hash code does not use (FMA, F16C). This is a
model of runtime detection, not a proof about a compiled binary.
-/

namespace SlhDsaGateA

/-! ## CPU Profile -/

inductive TargetArch where
  | x86_64
  | aarch64
  | generic
deriving DecidableEq, Repr, BEq

/-- Hardware (CPUID / AT_HWCAP) plus OS (CR4.OSXSAVE / XCR0) feature state. -/
structure CpuProfile where
  arch : TargetArch
  -- x86_64 CPUID.01H:EDX / ECX
  sse2 : Bool := false          -- EDX[26]
  ssse3 : Bool := false         -- ECX[9]
  sse4_1 : Bool := false        -- ECX[19]
  xsave : Bool := false         -- ECX[26]
  osxsave : Bool := false       -- ECX[27]: OS set CR4.OSXSAVE
  avx : Bool := false           -- ECX[28]
  -- x86_64 CPUID.07H.0H:EBX
  bmi1 : Bool := false          -- EBX[3]
  avx2 : Bool := false          -- EBX[5]
  bmi2 : Bool := false          -- EBX[8]
  avx512f : Bool := false       -- EBX[16]
  sha_ni : Bool := false        -- EBX[29]
  avx512vl : Bool := false      -- EBX[31]
  -- x86_64 XCR0 (XGETBV ECX = 0): OS-enabled state components
  xcr0Xmm : Bool := false       -- XCR0[1]
  xcr0Ymm : Bool := false       -- XCR0[2]
  xcr0Opmask : Bool := false    -- XCR0[5]
  xcr0ZmmHi256 : Bool := false  -- XCR0[6]
  xcr0Hi16Zmm : Bool := false   -- XCR0[7]
  -- aarch64 AT_HWCAP
  neon : Bool := false          -- AdvSIMD (baseline on aarch64)
  arm_sha2 : Bool := false      -- HWCAP_SHA2
  arm_sha3 : Bool := false      -- HWCAP_SHA3 and HWCAP_SHA512 (cpufeatures "sha3")
deriving DecidableEq, Repr

/-- Architectural consistency of a CPU profile. -/
structure CpuProfile.Valid (cpu : CpuProfile) : Prop where
  x86_flags_require_x86 :
    (cpu.sse2 || cpu.ssse3 || cpu.sse4_1 || cpu.xsave || cpu.osxsave || cpu.avx ||
     cpu.bmi1 || cpu.avx2 || cpu.bmi2 || cpu.avx512f || cpu.sha_ni || cpu.avx512vl ||
     cpu.xcr0Xmm || cpu.xcr0Ymm || cpu.xcr0Opmask || cpu.xcr0ZmmHi256 || cpu.xcr0Hi16Zmm) = true →
    cpu.arch = .x86_64
  arm_flags_require_aarch64 :
    (cpu.neon || cpu.arm_sha2 || cpu.arm_sha3) = true → cpu.arch = .aarch64
  /-- SSE2 is part of the x86_64 baseline ABI. -/
  x86_64_baseline_sse2 : cpu.arch = .x86_64 → cpu.sse2 = true
  /-- AdvSIMD (NEON) is part of the aarch64 baseline ABI. -/
  aarch64_baseline_neon : cpu.arch = .aarch64 → cpu.neon = true
  osxsave_requires_xsave : cpu.osxsave = true → cpu.xsave = true
  avx2_implies_avx : cpu.avx2 = true → cpu.avx = true
  avx512vl_implies_avx512f : cpu.avx512vl = true → cpu.avx512f = true

/-! ## Layer 1: Instruction Permission (independent of detection and dispatch) -/

/-- Instruction classes that SLH-DSA hash backends may execute. -/
inductive InsnClass where
  | sse2
  | ssse3
  | sse4_1
  | shaNi
  | bmi1
  | bmi2
  | avx
  | avx2
  | avx512f
  | avx512vl
  | neon
  | armSha2
  | armSha3
deriving DecidableEq, Repr

/-- Executing an instruction of class `c` on `cpu` does NOT raise `#UD` / `SIGILL`.
    - Legacy-SSE encodings (SSE2, SSSE3, SSE4.1, SHA-NI) need only their CPUID bit
      (x86_64 OSes always set CR4.OSFXSR); they do not consult XCR0.
    - BMI1 / BMI2 are VEX-encoded general-purpose-register instructions: CPUID bit only.
    - VEX-encoded AVX / AVX2 need CPUID, CR4.OSXSAVE and XCR0[2:1] = 0b11 (XMM + YMM).
    - EVEX-encoded AVX-512F / VL need CPUID, CR4.OSXSAVE and XCR0[7:5] = 0b111 plus
      XCR0[2:1] = 0b11 (XMM, YMM, opmask, ZMM_Hi256, Hi16_ZMM).
    - aarch64 AdvSIMD / SHA2 / SHA3 need the corresponding feature (as reported by AT_HWCAP). -/
def insnAllowed (cpu : CpuProfile) : InsnClass → Prop
  | .sse2 => cpu.arch = .x86_64 ∧ cpu.sse2 = true
  | .ssse3 => cpu.arch = .x86_64 ∧ cpu.ssse3 = true
  | .sse4_1 => cpu.arch = .x86_64 ∧ cpu.sse4_1 = true
  | .shaNi => cpu.arch = .x86_64 ∧ cpu.sha_ni = true
  | .bmi1 => cpu.arch = .x86_64 ∧ cpu.bmi1 = true
  | .bmi2 => cpu.arch = .x86_64 ∧ cpu.bmi2 = true
  | .avx =>
    cpu.arch = .x86_64 ∧ cpu.avx = true ∧
    cpu.osxsave = true ∧ cpu.xcr0Xmm = true ∧ cpu.xcr0Ymm = true
  | .avx2 =>
    cpu.arch = .x86_64 ∧ cpu.avx2 = true ∧ cpu.avx = true ∧
    cpu.osxsave = true ∧ cpu.xcr0Xmm = true ∧ cpu.xcr0Ymm = true
  | .avx512f =>
    cpu.arch = .x86_64 ∧ cpu.avx512f = true ∧
    cpu.osxsave = true ∧ cpu.xcr0Xmm = true ∧ cpu.xcr0Ymm = true ∧
    cpu.xcr0Opmask = true ∧ cpu.xcr0ZmmHi256 = true ∧ cpu.xcr0Hi16Zmm = true
  | .avx512vl =>
    cpu.arch = .x86_64 ∧ cpu.avx512vl = true ∧ cpu.avx512f = true ∧
    cpu.osxsave = true ∧ cpu.xcr0Xmm = true ∧ cpu.xcr0Ymm = true ∧
    cpu.xcr0Opmask = true ∧ cpu.xcr0ZmmHi256 = true ∧ cpu.xcr0Hi16Zmm = true
  | .neon => cpu.arch = .aarch64 ∧ cpu.neon = true
  | .armSha2 => cpu.arch = .aarch64 ∧ cpu.arm_sha2 = true
  | .armSha3 => cpu.arch = .aarch64 ∧ cpu.arm_sha3 = true

instance (cpu : CpuProfile) (c : InsnClass) : Decidable (insnAllowed cpu c) := by
  cases c <;> unfold insnAllowed <;> infer_instance

/-! ## Layer 2: Runtime Detection (cpufeatures 0.3) -/

/-- `cpufeatures` `__xgetbv!(cr, 0b110)` ("ymm" class): XSAVE + OSXSAVE, XCR0 XMM + YMM. -/
def osYmm (cpu : CpuProfile) : Bool :=
  cpu.xsave && cpu.osxsave && cpu.xcr0Xmm && cpu.xcr0Ymm

/-- `cpufeatures` `__xgetbv!(cr, 0b1110_0110)` ("zmm" class): XSAVE + OSXSAVE,
    XCR0 XMM + YMM + opmask + ZMM_Hi256 + Hi16_ZMM. -/
def osZmm (cpu : CpuProfile) : Bool :=
  osYmm cpu && cpu.xcr0Opmask && cpu.xcr0ZmmHi256 && cpu.xcr0Hi16Zmm

def isX86 (cpu : CpuProfile) : Bool := decide (cpu.arch = .x86_64)
def isA64 (cpu : CpuProfile) : Bool := decide (cpu.arch = .aarch64)

/-- `cpufeatures` "avx2": `("avx2", "ymm", 1, ebx, 5, 0, ecx, 28)`. -/
def detAvx2 (cpu : CpuProfile) : Bool := osYmm cpu && cpu.avx2 && cpu.avx
/-- `cpufeatures` "avx512f": `("avx512f", "zmm", 1, ebx, 16)`. -/
def detAvx512f (cpu : CpuProfile) : Bool := osZmm cpu && cpu.avx512f
/-- `cpufeatures` "avx512vl": `("avx512vl", "zmm", 1, ebx, 31)`. -/
def detAvx512vl (cpu : CpuProfile) : Bool := osZmm cpu && cpu.avx512vl

/-- keccak `x86_avx2` token: "avx2", "bmi1", "bmi2". -/
def keccakAvx2Token (cpu : CpuProfile) : Bool := isX86 cpu && detAvx2 cpu && cpu.bmi1 && cpu.bmi2
/-- keccak `x86_avx512` token: "avx2", "avx512f", "avx512vl". -/
def keccakAvx512Token (cpu : CpuProfile) : Bool :=
  isX86 cpu && detAvx2 cpu && detAvx512f cpu && detAvx512vl cpu
/-- keccak `armv8_sha3_intrinsics` token: "sha3". -/
def keccakSha3Token (cpu : CpuProfile) : Bool := isA64 cpu && cpu.arm_sha3
/-- sha2 `shani_cpuid` token (SHA-256, x86): "sha", "sse2", "ssse3", "sse4.1". -/
def sha256ShaNiToken (cpu : CpuProfile) : Bool :=
  isX86 cpu && cpu.sha_ni && cpu.sse2 && cpu.ssse3 && cpu.sse4_1
/-- sha2 `sha2_hwcap` token (SHA-256, aarch64): "sha2". -/
def sha256ArmToken (cpu : CpuProfile) : Bool := isA64 cpu && cpu.arm_sha2
/-- sha2 `avx2_cpuid` token (SHA-512, x86): "avx2". -/
def sha512Avx2Token (cpu : CpuProfile) : Bool := isX86 cpu && detAvx2 cpu
/-- sha2 `sha3_hwcap` token (SHA-512, aarch64): "sha3". -/
def sha512ArmToken (cpu : CpuProfile) : Bool := isA64 cpu && cpu.arm_sha3

/-! ## Backends, Selection Ladders, and Used Instruction Classes -/

inductive KeccakBackend where
  | soft
  | x86Avx2
  | x86Avx512
  | armSha3
deriving DecidableEq, Repr

inductive Sha256Backend where
  | soft
  | x86ShaNi
  | armSha2
deriving DecidableEq, Repr

inductive Sha512Backend where
  | soft
  | x86Avx2
  | armSha3
deriving DecidableEq, Repr

/-- The backend selected for each hash primitive. -/
structure HashConfig where
  keccak : KeccakBackend
  sha256 : Sha256Backend
  sha512 : Sha512Backend
deriving DecidableEq, Repr

/-- All-portable configuration (the reference for agreement). -/
def HashConfig.scalar : HashConfig := ⟨.soft, .soft, .soft⟩

/-- Keccak `ParLanesSize1600`: soft U1, aarch64_sha3 U2, AVX2 U4, AVX-512 U8. -/
def KeccakBackend.lanesW : KeccakBackend → Nat
  | .soft => 1
  | .armSha3 => 2
  | .x86Avx2 => 4
  | .x86Avx512 => 8

/-- Batch lane width: SHAKE parameter sets use the keccak lanes; SHA-2 sets run one lane
    (sha2 0.11 has no multi-buffer compression). -/
def HashConfig.lanesW (fam : HashFamily) (cfg : HashConfig) : Nat :=
  match fam with
  | .shake => cfg.keccak.lanesW
  | .sha2 => 1

theorem HashConfig.lanesW_pos (fam : HashFamily) (cfg : HashConfig) : 0 < cfg.lanesW fam := by
  rcases cfg with ⟨k, s2, s5⟩
  cases fam <;> cases k <;> simp [HashConfig.lanesW, KeccakBackend.lanesW]

/-- `KECCAK_CPU_FEATURES` runtime override (keccak feature `cpu-features-env`). -/
inductive KeccakEnvOverride where
  | unset
  | soft
  | avx2
  | avx512
  | sha3
  | other
deriving DecidableEq, Repr

/-- Automatic keccak ladder in `Keccak::with_backend`: aarch64 sha3, then x86 AVX-512, AVX2, soft. -/
def selectKeccakAuto (cpu : CpuProfile) : KeccakBackend :=
  if keccakSha3Token cpu then .armSha3
  else if keccakAvx512Token cpu then .x86Avx512
  else if keccakAvx2Token cpu then .x86Avx2
  else .soft

/-- Override handling: a SIMD override is honored only if its token is set; otherwise the
    `match` falls through (`_ => {}`) to automatic detection. -/
def selectKeccak (ovr : KeccakEnvOverride) (cpu : CpuProfile) : KeccakBackend :=
  match ovr with
  | .soft => .soft
  | .avx2 => if keccakAvx2Token cpu then .x86Avx2 else selectKeccakAuto cpu
  | .avx512 => if keccakAvx512Token cpu then .x86Avx512 else selectKeccakAuto cpu
  | .sha3 => if keccakSha3Token cpu then .armSha3 else selectKeccakAuto cpu
  | .unset => selectKeccakAuto cpu
  | .other => selectKeccakAuto cpu

/-- sha2 0.11.0 `compress256` runtime ladder. -/
def selectSha256 (cpu : CpuProfile) : Sha256Backend :=
  if sha256ShaNiToken cpu then .x86ShaNi
  else if sha256ArmToken cpu then .armSha2
  else .soft

/-- sha2 0.11.0 `compress512` runtime ladder. -/
def selectSha512 (cpu : CpuProfile) : Sha512Backend :=
  if sha512Avx2Token cpu then .x86Avx2
  else if sha512ArmToken cpu then .armSha3
  else .soft

def selectConfigWith (ovr : KeccakEnvOverride) (cpu : CpuProfile) : HashConfig :=
  ⟨selectKeccak ovr cpu, selectSha256 cpu, selectSha512 cpu⟩

/-- Default dispatch (`KECCAK_CPU_FEATURES` unset). -/
def selectConfig (cpu : CpuProfile) : HashConfig := selectConfigWith .unset cpu

/-- Architecture baseline instructions the portable code may use. -/
def baselineInsns : TargetArch → List InsnClass
  | .x86_64 => [.sse2]
  | .aarch64 => [.neon]
  | .generic => []

/-- `#[target_feature]` sets of the keccak backends. -/
def KeccakBackend.usedInsns : KeccakBackend → List InsnClass
  | .soft => []
  | .x86Avx2 => [.sse2, .avx, .avx2, .bmi1, .bmi2]
  | .x86Avx512 => [.sse2, .avx, .avx2, .avx512f, .avx512vl]
  | .armSha3 => [.neon, .armSha3]

/-- `#[target_feature]` sets of the SHA-256 backends (`sha,sse2,ssse3,sse4.1` / `sha2`). -/
def Sha256Backend.usedInsns : Sha256Backend → List InsnClass
  | .soft => []
  | .x86ShaNi => [.sse2, .ssse3, .sse4_1, .shaNi]
  | .armSha2 => [.neon, .armSha2]

/-- `#[target_feature]` sets of the SHA-512 backends (`avx2` / `sha3`). -/
def Sha512Backend.usedInsns : Sha512Backend → List InsnClass
  | .soft => []
  | .x86Avx2 => [.sse2, .avx, .avx2]
  | .armSha3 => [.neon, .armSha3]

/-- Every instruction class a configuration may execute: the architecture baseline plus all
    three selected backends (an over-approximation for any single parameter set). -/
def backendUsedInsns (arch : TargetArch) (cfg : HashConfig) : List InsnClass :=
  baselineInsns arch ++ cfg.keccak.usedInsns ++ cfg.sha256.usedInsns ++ cfg.sha512.usedInsns

/-! ## Per-Backend Safety Lemmas (detection token + `cpu.Valid` ⟹ allowed) -/

section Safety

variable {cpu : CpuProfile}

private theorem isX86_true (h : isX86 cpu = true) : cpu.arch = .x86_64 :=
  of_decide_eq_true h

private theorem isA64_true (h : isA64 cpu = true) : cpu.arch = .aarch64 :=
  of_decide_eq_true h

private theorem detAvx2_allowed (hx : cpu.arch = .x86_64) (h : detAvx2 cpu = true) :
    insnAllowed cpu .avx ∧ insnAllowed cpu .avx2 := by
  simp only [detAvx2, osYmm, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, hos⟩, hx1⟩, hy⟩, h2⟩, h1⟩ := h
  exact ⟨⟨hx, h1, hos, hx1, hy⟩, ⟨hx, h2, h1, hos, hx1, hy⟩⟩

theorem baseline_allowed (hcpu : cpu.Valid) :
    ∀ insn ∈ baselineInsns cpu.arch, insnAllowed cpu insn := by
  intro insn hmem
  cases ha : cpu.arch with
  | x86_64 =>
    rw [ha] at hmem
    simp only [baselineInsns, List.mem_singleton] at hmem
    subst hmem; exact ⟨ha, hcpu.x86_64_baseline_sse2 ha⟩
  | aarch64 =>
    rw [ha] at hmem
    simp only [baselineInsns, List.mem_singleton] at hmem
    subst hmem; exact ⟨ha, hcpu.aarch64_baseline_neon ha⟩
  | generic =>
    rw [ha] at hmem
    simp [baselineInsns] at hmem

theorem keccakAvx2_allowed (hcpu : cpu.Valid) (h : keccakAvx2Token cpu = true) :
    ∀ insn ∈ KeccakBackend.x86Avx2.usedInsns, insnAllowed cpu insn := by
  simp only [keccakAvx2Token, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hd⟩, hb1⟩, hb2⟩ := h
  have hx := isX86_true hx
  have hav := detAvx2_allowed hx hd
  intro insn hmem
  simp only [KeccakBackend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hx, hcpu.x86_64_baseline_sse2 hx⟩
  · exact hav.1
  · exact hav.2
  · exact ⟨hx, hb1⟩
  · exact ⟨hx, hb2⟩

theorem keccakAvx512_allowed (hcpu : cpu.Valid) (h : keccakAvx512Token cpu = true) :
    ∀ insn ∈ KeccakBackend.x86Avx512.usedInsns, insnAllowed cpu insn := by
  simp only [keccakAvx512Token, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, hd⟩, hf⟩, hvl⟩ := h
  have hx := isX86_true hx
  have hav := detAvx2_allowed hx hd
  simp only [detAvx512f, detAvx512vl, osZmm, osYmm, Bool.and_eq_true] at hf hvl
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hos⟩, hxm⟩, hym⟩, hop⟩, hz⟩, hhi⟩, hf⟩ := hf
  obtain ⟨_, hvl⟩ := hvl
  intro insn hmem
  simp only [KeccakBackend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hx, hcpu.x86_64_baseline_sse2 hx⟩
  · exact hav.1
  · exact hav.2
  · exact ⟨hx, hf, hos, hxm, hym, hop, hz, hhi⟩
  · exact ⟨hx, hvl, hf, hos, hxm, hym, hop, hz, hhi⟩

theorem keccakSha3_allowed (hcpu : cpu.Valid) (h : keccakSha3Token cpu = true) :
    ∀ insn ∈ KeccakBackend.armSha3.usedInsns, insnAllowed cpu insn := by
  simp only [keccakSha3Token, Bool.and_eq_true] at h
  obtain ⟨ha, h3⟩ := h
  have ha := isA64_true ha
  intro insn hmem
  simp only [KeccakBackend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨ha, hcpu.aarch64_baseline_neon ha⟩
  · exact ⟨ha, h3⟩

theorem selectKeccakAuto_allowed (hcpu : cpu.Valid) :
    ∀ insn ∈ (selectKeccakAuto cpu).usedInsns, insnAllowed cpu insn := by
  unfold selectKeccakAuto
  split
  · exact keccakSha3_allowed hcpu (by assumption)
  · split
    · exact keccakAvx512_allowed hcpu (by assumption)
    · split
      · exact keccakAvx2_allowed hcpu (by assumption)
      · simp [KeccakBackend.usedInsns]

theorem selectKeccak_allowed (ovr : KeccakEnvOverride) (hcpu : cpu.Valid) :
    ∀ insn ∈ (selectKeccak ovr cpu).usedInsns, insnAllowed cpu insn := by
  cases ovr with
  | soft => simp [selectKeccak, KeccakBackend.usedInsns]
  | avx2 =>
    by_cases h : keccakAvx2Token cpu = true
    · rw [show selectKeccak .avx2 cpu = .x86Avx2 by simp [selectKeccak, h]]
      exact keccakAvx2_allowed hcpu h
    · rw [show selectKeccak .avx2 cpu = selectKeccakAuto cpu by simp [selectKeccak, h]]
      exact selectKeccakAuto_allowed hcpu
  | avx512 =>
    by_cases h : keccakAvx512Token cpu = true
    · rw [show selectKeccak .avx512 cpu = .x86Avx512 by simp [selectKeccak, h]]
      exact keccakAvx512_allowed hcpu h
    · rw [show selectKeccak .avx512 cpu = selectKeccakAuto cpu by simp [selectKeccak, h]]
      exact selectKeccakAuto_allowed hcpu
  | sha3 =>
    by_cases h : keccakSha3Token cpu = true
    · rw [show selectKeccak .sha3 cpu = .armSha3 by simp [selectKeccak, h]]
      exact keccakSha3_allowed hcpu h
    · rw [show selectKeccak .sha3 cpu = selectKeccakAuto cpu by simp [selectKeccak, h]]
      exact selectKeccakAuto_allowed hcpu
  | unset => exact selectKeccakAuto_allowed hcpu
  | other => exact selectKeccakAuto_allowed hcpu

theorem selectSha256_allowed (hcpu : cpu.Valid) :
    ∀ insn ∈ (selectSha256 cpu).usedInsns, insnAllowed cpu insn := by
  unfold selectSha256
  split
  · rename_i h
    simp only [sha256ShaNiToken, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hx, hsha⟩, hs2⟩, hs3⟩, hs41⟩ := h
    have hx := isX86_true hx
    intro insn hmem
    simp only [Sha256Backend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨hx, hs2⟩
    · exact ⟨hx, hs3⟩
    · exact ⟨hx, hs41⟩
    · exact ⟨hx, hsha⟩
  · split
    · rename_i h
      simp only [sha256ArmToken, Bool.and_eq_true] at h
      obtain ⟨ha, h2⟩ := h
      have ha := isA64_true ha
      intro insn hmem
      simp only [Sha256Backend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨ha, hcpu.aarch64_baseline_neon ha⟩
      · exact ⟨ha, h2⟩
    · simp [Sha256Backend.usedInsns]

theorem selectSha512_allowed (hcpu : cpu.Valid) :
    ∀ insn ∈ (selectSha512 cpu).usedInsns, insnAllowed cpu insn := by
  unfold selectSha512
  split
  · rename_i h
    simp only [sha512Avx2Token, Bool.and_eq_true] at h
    obtain ⟨hx, hd⟩ := h
    have hx := isX86_true hx
    have hav := detAvx2_allowed hx hd
    intro insn hmem
    simp only [Sha512Backend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨hx, hcpu.x86_64_baseline_sse2 hx⟩
    · exact hav.1
    · exact hav.2
  · split
    · rename_i h
      simp only [sha512ArmToken, Bool.and_eq_true] at h
      obtain ⟨ha, h3⟩ := h
      have ha := isA64_true ha
      intro insn hmem
      simp only [Sha512Backend.usedInsns, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨ha, hcpu.aarch64_baseline_neon ha⟩
      · exact ⟨ha, h3⟩
    · simp [Sha512Backend.usedInsns]

end Safety

/-! ## Headline: Dispatch is `#UD`-free -/

/-- For every valid profile and every `KECCAK_CPU_FEATURES` value, every instruction class the
    selected keccak, SHA-256 and SHA-512 backends (and the architecture baseline) may execute
    is permitted by `insnAllowed`. -/
theorem dispatch_no_ud_with_override (ovr : KeccakEnvOverride) (cpu : CpuProfile) (hcpu : cpu.Valid) :
    ∀ insn ∈ backendUsedInsns cpu.arch (selectConfigWith ovr cpu), insnAllowed cpu insn := by
  intro insn hmem
  simp only [backendUsedInsns, selectConfigWith, List.mem_append] at hmem
  rcases hmem with ((hb | hk) | h2) | h5
  · exact baseline_allowed hcpu insn hb
  · exact selectKeccak_allowed ovr hcpu insn hk
  · exact selectSha256_allowed hcpu insn h2
  · exact selectSha512_allowed hcpu insn h5

/-- Main Gate A theorem (`dispatch_no_ud`), default dispatch. -/
theorem dispatch_no_ud (cpu : CpuProfile) (hcpu : cpu.Valid) :
    ∀ insn ∈ backendUsedInsns cpu.arch (selectConfig cpu), insnAllowed cpu insn :=
  dispatch_no_ud_with_override .unset cpu hcpu

/-! ## Execution Model & Backend Agreement -/

inductive ExecResult (α : Type) where
  | ok (val : α)
  | illegalInstruction
deriving DecidableEq, Repr

structure BackendSuite (p : Params) where
  oracleOf : HashConfig → SlhOracle p

/-- Every backend configuration computes the same hash functions as the all-soft one. -/
structure BackendSuite.Sound {p : Params} (impls : BackendSuite p) : Prop where
  f1600_eq : ∀ b st, (impls.oracleOf b).f1600 st = (impls.oracleOf .scalar).f1600 st
  hMsg_eq : ∀ b r pkSeed pkRoot msg ctx,
    (impls.oracleOf b).hMsg r pkSeed pkRoot msg ctx = (impls.oracleOf .scalar).hMsg r pkSeed pkRoot msg ctx
  sha2F_eq : ∀ b pkSeed adrs m1,
    (impls.oracleOf b).sha2F pkSeed adrs m1 = (impls.oracleOf .scalar).sha2F pkSeed adrs m1
  sha2H_eq : ∀ b pkSeed adrs m1 m2,
    (impls.oracleOf b).sha2H pkSeed adrs m1 m2 = (impls.oracleOf .scalar).sha2H pkSeed adrs m1 m2
  sha2T_eq : ∀ b pkSeed adrs msgs,
    (impls.oracleOf b).sha2T pkSeed adrs msgs = (impls.oracleOf .scalar).sha2T pkSeed adrs msgs

theorem BackendSuite.Sound.oracle_eq {p : Params} {impls : BackendSuite p} (hs : impls.Sound)
    (b : HashConfig) : impls.oracleOf b = impls.oracleOf .scalar := by
  cases h1 : impls.oracleOf b with
  | mk f1 hm1 sf1 sh1 st1 =>
    cases h2 : impls.oracleOf .scalar with
    | mk f2 hm2 sf2 sh2 st2 =>
      congr 1
      · funext st; have := hs.f1600_eq b st; rw [h1, h2] at this; exact this
      · funext r s rt m c; have := hs.hMsg_eq b r s rt m c; rw [h1, h2] at this; exact this
      · funext s a m; have := hs.sha2F_eq b s a m; rw [h1, h2] at this; exact this
      · funext s a m1 m2; have := hs.sha2H_eq b s a m1 m2; rw [h1, h2] at this; exact this
      · funext s a ms; have := hs.sha2T_eq b s a ms; rw [h1, h2] at this; exact this

def canonicalBackendSuite (p : Params) (base : SlhOracle p) : BackendSuite p :=
  { oracleOf := fun _ => base }

theorem canonicalBackendSuite_sound (p : Params) (base : SlhOracle p) :
    (canonicalBackendSuite p base).Sound :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

def verifyWithBackend (id : ParamId) (impls : BackendSuite id.params) (cfg : HashConfig)
    (item : RawVerifyItem) : Bool :=
  verifySingleBytes id.params (impls.oracleOf cfg) item

def verifyBatchWithBackend (id : ParamId) (impls : BackendSuite id.params) (cfg : HashConfig)
    (items : List RawVerifyItem) : List Bool :=
  verifyBatchBytes id.params (cfg.lanesW id.params.family) (impls.oracleOf cfg) items

/-- Executing configuration `cfg` on `cpu` faults unless every instruction class it may
    execute is allowed by the independent `insnAllowed` predicate. -/
def execVerifyWithBackend (id : ParamId) (impls : BackendSuite id.params)
    (cpu : CpuProfile) (cfg : HashConfig) (item : RawVerifyItem) : ExecResult Bool :=
  if ∀ insn ∈ backendUsedInsns cpu.arch cfg, insnAllowed cpu insn then
    .ok (verifyWithBackend id impls cfg item)
  else .illegalInstruction

def execVerifyBatchWithBackend (id : ParamId) (impls : BackendSuite id.params)
    (cpu : CpuProfile) (cfg : HashConfig) (items : List RawVerifyItem) : ExecResult (List Bool) :=
  if ∀ insn ∈ backendUsedInsns cpu.arch cfg, insnAllowed cpu insn then
    .ok (verifyBatchWithBackend id impls cfg items)
  else .illegalInstruction

def execVerifyDispatched (id : ParamId) (impls : BackendSuite id.params)
    (cpu : CpuProfile) (item : RawVerifyItem) : ExecResult Bool :=
  execVerifyWithBackend id impls cpu (selectConfig cpu) item

def execVerifyBatchDispatched (id : ParamId) (impls : BackendSuite id.params)
    (cpu : CpuProfile) (items : List RawVerifyItem) : ExecResult (List Bool) :=
  execVerifyBatchWithBackend id impls cpu (selectConfig cpu) items

theorem verify_agrees_all_backends (id : ParamId) (impls : BackendSuite id.params)
    (hsound : impls.Sound) (b1 b2 : HashConfig) (item : RawVerifyItem) :
    verifyWithBackend id impls b1 item = verifyWithBackend id impls b2 item := by
  unfold verifyWithBackend
  rw [hsound.oracle_eq b1, hsound.oracle_eq b2]

theorem verify_agrees (id : ParamId) (impls : BackendSuite id.params)
    (hsound : impls.Sound) (cpu : CpuProfile) (hcpu : cpu.Valid) (item : RawVerifyItem) :
    execVerifyDispatched id impls cpu item = .ok (verifyWithBackend id impls .scalar item) := by
  unfold execVerifyDispatched execVerifyWithBackend
  rw [ite_eq_left (dispatch_no_ud cpu hcpu)]
  rw [verify_agrees_all_backends id impls hsound (selectConfig cpu) .scalar item]

theorem verify_batch_agrees (id : ParamId) (impls : BackendSuite id.params)
    (hsound : impls.Sound) (cpu : CpuProfile) (hcpu : cpu.Valid) (items : List RawVerifyItem) :
    execVerifyBatchDispatched id impls cpu items =
      .ok (items.map (verifyWithBackend id impls .scalar)) := by
  unfold execVerifyBatchDispatched execVerifyBatchWithBackend
  rw [ite_eq_left (dispatch_no_ud cpu hcpu)]
  unfold verifyBatchWithBackend verifyWithBackend
  rw [verifyBatchBytes_eq_map id ((selectConfig cpu).lanesW id.params.family) (impls.oracleOf _) items,
      hsound.oracle_eq (selectConfig cpu)]

/-! ## Non-Vacuity: Every Backend Reachable on a Valid Profile -/

def cpuGenericScalar : CpuProfile := { arch := .generic }

/-- Haswell-class x86_64: AVX2 + BMI1/2 with OS YMM state, no SHA-NI, no AVX-512. -/
def cpuX86Avx2 : CpuProfile :=
  { arch := .x86_64, sse2 := true, ssse3 := true, sse4_1 := true, xsave := true, osxsave := true,
    avx := true, bmi1 := true, avx2 := true, bmi2 := true, xcr0Xmm := true, xcr0Ymm := true }

/-- Ice Lake / Zen 4-class x86_64: AVX-512F/VL + SHA-NI with full OS ZMM state. -/
def cpuX86Avx512 : CpuProfile :=
  { arch := .x86_64, sse2 := true, ssse3 := true, sse4_1 := true, xsave := true, osxsave := true,
    avx := true, bmi1 := true, avx2 := true, bmi2 := true, avx512f := true, sha_ni := true,
    avx512vl := true, xcr0Xmm := true, xcr0Ymm := true, xcr0Opmask := true,
    xcr0ZmmHi256 := true, xcr0Hi16Zmm := true }

/-- Armv8.2+ aarch64 with SHA2 and SHA3/SHA512 extensions. -/
def cpuArmNeon : CpuProfile := { arch := .aarch64, neon := true, arm_sha2 := true, arm_sha3 := true }

/-- AVX-512 silicon whose OS left XCR0 opmask / ZMM state disabled (valid profile). -/
def cpuX86Avx512OsDisabled : CpuProfile :=
  { cpuX86Avx512 with xcr0Opmask := false, xcr0ZmmHi256 := false, xcr0Hi16Zmm := false }

/-- AVX2 silicon whose OS left XCR0 YMM state disabled (valid profile). -/
def cpuX86Avx2OsDisabled : CpuProfile := { cpuX86Avx2 with xcr0Ymm := false }

theorem dispatch_covers_all_backends (id : ParamId) :
    cpuGenericScalar.Valid ∧ cpuX86Avx2.Valid ∧ cpuX86Avx512.Valid ∧ cpuArmNeon.Valid ∧
    selectConfig cpuGenericScalar = ⟨.soft, .soft, .soft⟩ ∧
    selectConfig cpuX86Avx2 = ⟨.x86Avx2, .soft, .x86Avx2⟩ ∧
    selectConfig cpuX86Avx512 = ⟨.x86Avx512, .x86ShaNi, .x86Avx2⟩ ∧
    selectConfig cpuArmNeon = ⟨.armSha3, .armSha2, .armSha3⟩ ∧
    (selectConfig cpuX86Avx2).lanesW id.params.family =
      (match id.params.family with | .shake => 4 | .sha2 => 1) ∧
    (selectConfig cpuX86Avx512).lanesW id.params.family =
      (match id.params.family with | .shake => 8 | .sha2 => 1) ∧
    (∀ item, execVerifyWithBackend id (canonicalBackendSuite id.params (witnessOracle id.params))
      cpuGenericScalar ⟨.x86Avx512, .soft, .soft⟩ item = .illegalInstruction) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · cases h : id.params.family <;> simp [HashConfig.lanesW] <;> decide
  · cases h : id.params.family <;> simp [HashConfig.lanesW] <;> decide
  · intro item
    unfold execVerifyWithBackend
    rw [ite_eq_right]
    decide

/-- Negative witnesses: on valid profiles whose OS disabled the XCR0 state components,
    the AVX-512 (resp. AVX2) instructions are NOT allowed, executing the corresponding
    backend unchecked faults with `#UD`, and dispatch falls back to a safe backend. -/
theorem os_disabled_xcr0_would_ud (id : ParamId) :
    cpuX86Avx512OsDisabled.Valid ∧
    ¬ insnAllowed cpuX86Avx512OsDisabled .avx512f ∧
    ¬ insnAllowed cpuX86Avx512OsDisabled .avx512vl ∧
    (selectConfig cpuX86Avx512OsDisabled).keccak = .x86Avx2 ∧
    (∀ item, execVerifyWithBackend id (canonicalBackendSuite id.params (witnessOracle id.params))
      cpuX86Avx512OsDisabled ⟨.x86Avx512, .soft, .soft⟩ item = .illegalInstruction) ∧
    cpuX86Avx2OsDisabled.Valid ∧
    ¬ insnAllowed cpuX86Avx2OsDisabled .avx2 ∧
    selectConfig cpuX86Avx2OsDisabled = ⟨.soft, .soft, .soft⟩ ∧
    (∀ item, execVerifyWithBackend id (canonicalBackendSuite id.params (witnessOracle id.params))
      cpuX86Avx2OsDisabled ⟨.x86Avx2, .soft, .soft⟩ item = .illegalInstruction) ∧
    (∀ item, execVerifyWithBackend id (canonicalBackendSuite id.params (witnessOracle id.params))
      cpuX86Avx2OsDisabled ⟨.soft, .soft, .x86Avx2⟩ item = .illegalInstruction) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, ?_,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          by decide, by decide, ?_, ?_⟩ <;>
  · intro item
    unfold execVerifyWithBackend
    rw [ite_eq_right]
    decide

end SlhDsaGateA
