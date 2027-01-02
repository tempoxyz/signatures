import MlDsaGateA.BatchEqSingle

/-!
# Gate A — CpuProfile Runtime Dispatch & Cross-Backend Consensus (verify_agrees)

Models x86_64 CPUID + OSXSAVE/XCR0 feature state and runtime dispatch matching:
- Intel SDM Vol. 1 Section 13.1, 13.3, 15.2 (OSXSAVE / XCR0 state-enable requirements)
- Rust std_detect / cpufeatures & ml-dsa/src/ntt/kernel.rs (has_avx2, has_avx512)
- ml-dsa/src/verifying.rs, encode.rs, hint.rs, algebra.rs, sampling/rejection.rs

Proves:
1. dispatch_no_ud: Every valid CpuProfile dispatches only to a backend whose instructions
   are enabled by both CPUID and OS XCR0 state (zero #UD Invalid Opcode exceptions).
2. verify_agrees: For any two valid profiles p1, p2, if each covered backend refines the
   same FIPS 204 verifier, then dispatchVerify p1 = dispatchVerify p2 = fipsVerify.
3. dispatch_batch_agrees: Combines batch_eq_single with verify_agrees so multi-lane batch
   verification under any valid profile p1 agrees with single verification under any valid
   profile p2 and with fipsVerify.
-/

namespace MlDsaGateA.DispatchAgrees

/-! ## Section 1: x86_64 CpuProfile & Intel SDM Architectural Validity -/

/-- Hardware CPUID + OS XSAVE/XCR0 feature profile for an x86_64 execution environment. -/
structure CpuProfile where
  -- CPUID.01H feature bits
  sse2 : Bool           -- EDX[26] (x86_64 baseline ABI)
  popcnt : Bool         -- ECX[23]
  osxsave : Bool        -- ECX[27]: CR4.OSXSAVE enabled by OS (XGETBV permitted)
  avx : Bool            -- ECX[28]
  -- CPUID.07H.00H feature bits
  avx2 : Bool           -- EBX[5]
  avx512f : Bool        -- EBX[16]
  avx512dq : Bool       -- EBX[17]
  avx512bw : Bool       -- EBX[30]
  avx512vl : Bool       -- EBX[31]
  -- XCR0 (XGETBV ecx = 0) OS-enabled extended state components
  xcr0Xmm : Bool        -- XCR0[1]: SSE/XMM state
  xcr0Ymm : Bool        -- XCR0[2]: AVX/YMM state
  xcr0Opmask : Bool     -- XCR0[5]: AVX-512 opmask k0-k7
  xcr0ZmmHi256 : Bool   -- XCR0[6]: AVX-512 upper 256 bits of ZMM0-15
  xcr0Hi16Zmm : Bool    -- XCR0[7]: AVX-512 ZMM16-31
  deriving DecidableEq, Repr

/-- Intel SDM & x86_64 ABI architectural validity invariants for CpuProfile:
    - x86_64 baseline requires SSE2.
    - Hardware feature hierarchy: avx512{dq,bw,vl} -> avx512f -> avx2 -> avx -> sse2.
    - OS XCR0 consistency (Intel SDM Vol. 1 Section 13.3 & 15.2):
      YMM state requires OSXSAVE + XMM state; AVX-512 state bits require OSXSAVE + XMM + YMM.
    Note: A valid profile MAY have avx512f = true on silicon while the OS has disabled XCR0
    bits (e.g. legacy kernel or hypervisor); runtime detection MUST check OSXSAVE + XCR0! -/
structure CpuProfile.Valid (prof : CpuProfile) : Prop where
  sse2Baseline : prof.sse2 = true
  avxImpliesSse2 : prof.avx = true → prof.sse2 = true
  avx2ImpliesAvx : prof.avx2 = true → prof.avx = true
  avx512fImpliesAvx2 : prof.avx512f = true → prof.avx2 = true
  avx512dqImpliesF : prof.avx512dq = true → prof.avx512f = true
  avx512bwImpliesF : prof.avx512bw = true → prof.avx512f = true
  avx512vlImpliesF : prof.avx512vl = true → prof.avx512f = true
  xcr0YmmRequiresOsxsaveXmm : prof.xcr0Ymm = true → prof.osxsave = true ∧ prof.xcr0Xmm = true
  xcr0OpmaskRequiresAvx : prof.xcr0Opmask = true → prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true
  xcr0ZmmHi256RequiresAvx : prof.xcr0ZmmHi256 = true → prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true
  xcr0Hi16ZmmRequiresAvx : prof.xcr0Hi16Zmm = true → prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true

/-! ## Section 2: Instruction Classes & Intel SDM #UD Execution Conditions -/

/-- Instruction classes emitted by ml-dsa x86_64 backends (verifying.rs, encode.rs, hint.rs, ntt/). -/
inductive InsnClass where
  | sse2
  | popcnt
  | avx
  | avx2
  | avx512f
  | avx512dq
  | avx512bw
  | avx512vl
  deriving DecidableEq, Repr

/-- Exact Intel SDM condition under which executing an instruction of class c does NOT raise #UD. -/
def insnAllowed (prof : CpuProfile) : InsnClass → Prop
  | .sse2 => prof.sse2 = true
  | .popcnt => prof.popcnt = true
  | .avx =>
      prof.avx = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true
  | .avx2 =>
      prof.avx2 = true ∧ prof.avx = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true
  | .avx512f =>
      prof.avx512f = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧ prof.xcr0Ymm = true ∧
      prof.xcr0Opmask = true ∧ prof.xcr0ZmmHi256 = true ∧ prof.xcr0Hi16Zmm = true
  | .avx512dq =>
      prof.avx512dq = true ∧ prof.avx512f = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧
      prof.xcr0Ymm = true ∧ prof.xcr0Opmask = true ∧ prof.xcr0ZmmHi256 = true ∧ prof.xcr0Hi16Zmm = true
  | .avx512bw =>
      prof.avx512bw = true ∧ prof.avx512f = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧
      prof.xcr0Ymm = true ∧ prof.xcr0Opmask = true ∧ prof.xcr0ZmmHi256 = true ∧ prof.xcr0Hi16Zmm = true
  | .avx512vl =>
      prof.avx512vl = true ∧ prof.avx512f = true ∧ prof.osxsave = true ∧ prof.xcr0Xmm = true ∧
      prof.xcr0Ymm = true ∧ prof.xcr0Opmask = true ∧ prof.xcr0ZmmHi256 = true ∧ prof.xcr0Hi16Zmm = true

/-! ## Section 3: Runtime Feature Detection & Backend Dispatch (ml-dsa/src/ntt/kernel.rs) -/

/-- OS XCR0 check for AVX/YMM state (XCR0[2:1] = 0b11 with OSXSAVE = 1). -/
def osSupportsAvx (prof : CpuProfile) : Bool :=
  prof.osxsave && prof.xcr0Xmm && prof.xcr0Ymm

/-- OS XCR0 check for AVX-512 state (XCR0[7:5] = 0b111 and XCR0[2:1] = 0b11 with OSXSAVE = 1). -/
def osSupportsAvx512 (prof : CpuProfile) : Bool :=
  osSupportsAvx prof && prof.xcr0Opmask && prof.xcr0ZmmHi256 && prof.xcr0Hi16Zmm

/-- Exact model of cpufeatures / is_x86_feature_detected!("avx2") in ml-dsa/src/ntt/kernel.rs:36. -/
def hasAvx2 (prof : CpuProfile) : Bool :=
  prof.avx2 && prof.avx && osSupportsAvx prof

/-- Exact model of cpufeatures("avx512f", "avx512bw", "avx512dq", "avx512vl") in kernel.rs:39. -/
def hasAvx512 (prof : CpuProfile) : Bool :=
  prof.avx512f && prof.avx512bw && prof.avx512dq && prof.avx512vl && osSupportsAvx512 prof

/-- Exact model of cpufeatures("avx2", "popcnt") in ml-dsa/src/sampling/rejection.rs:24. -/
def hasAvx2Popcnt (prof : CpuProfile) : Bool :=
  hasAvx2 prof && prof.popcnt

/-- Compile-time backend override (--cfg ml_dsa_backend="scalar|avx2", kernel.rs:49,63). -/
inductive BackendOverride where
  | auto
  | forceAvx2
  | forceScalar
  deriving DecidableEq, Repr

/-- Runtime-dispatched x86_64 verification backends in ml-dsa. -/
inductive VerifyBackend where
  | scalar
  | avx2
  | avx512
  deriving DecidableEq, Repr

/-- Exact dispatch ladder from verifying.rs / encode.rs / hint.rs / algebra.rs / ntt/kernel.rs. -/
def dispatchBackendWithOverride (ovr : BackendOverride) (prof : CpuProfile) : VerifyBackend :=
  match ovr with
  | .forceScalar => .scalar
  | .forceAvx2 => if hasAvx2 prof then .avx2 else .scalar
  | .auto =>
    if hasAvx512 prof then .avx512
    else if hasAvx2 prof then .avx2
    else .scalar

/-- Default (auto) runtime backend dispatcher. -/
def dispatchBackend (prof : CpuProfile) : VerifyBackend :=
  dispatchBackendWithOverride .auto prof

/-- Instruction classes that LLVM may emit inside each target_feature backend. -/
def backendUsedInsns : VerifyBackend → List InsnClass
  | .scalar => [.sse2]
  | .avx2   => [.sse2, .avx, .avx2]
  | .avx512 => [.sse2, .avx, .avx2, .avx512f, .avx512dq, .avx512bw, .avx512vl]

/-- Dispatch #UD-freedom property: every instruction class used by the dispatched backend
    is architecturally permitted in prof. -/
def dispatchNoUD (prof : CpuProfile) : Prop :=
  ∀ insn ∈ backendUsedInsns (dispatchBackend prof), insnAllowed prof insn

/-- Dispatch #UD-freedom parameterized by compile-time backend override. -/
def dispatchNoUDWithOverride (ovr : BackendOverride) (prof : CpuProfile) : Prop :=
  ∀ insn ∈ backendUsedInsns (dispatchBackendWithOverride ovr prof), insnAllowed prof insn

theorem dispatch_no_ud_with_override (ovr : BackendOverride) (prof : CpuProfile)
    (hvalid : prof.Valid) :
    dispatchNoUDWithOverride ovr prof := by
  unfold dispatchNoUDWithOverride dispatchBackendWithOverride
  cases ovr with
  | forceScalar =>
    intro insn hins
    simp only [backendUsedInsns, List.mem_singleton] at hins
    subst hins
    exact hvalid.sse2Baseline
  | forceAvx2 =>
    cases h2 : hasAvx2 prof with
    | false =>
      intro insn hins
      simp only [Bool.false_eq_true, ↓reduceIte, backendUsedInsns, List.mem_singleton] at hins
      subst hins
      exact hvalid.sse2Baseline
    | true =>
      unfold hasAvx2 osSupportsAvx at h2
      simp only [Bool.and_eq_true] at h2
      rcases h2 with ⟨⟨havx2, havx⟩, ⟨hos, hxmm⟩, hymm⟩
      intro insn hins
      simp only [↓reduceIte, backendUsedInsns, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl
      · exact hvalid.sse2Baseline
      · exact ⟨havx, hos, hxmm, hymm⟩
      · exact ⟨havx2, havx, hos, hxmm, hymm⟩
  | auto =>
    cases h512 : hasAvx512 prof with
    | true =>
      unfold hasAvx512 osSupportsAvx512 osSupportsAvx at h512
      simp only [Bool.and_eq_true] at h512
      rcases h512 with ⟨⟨⟨⟨hf, hbw⟩, hdq⟩, hvl⟩, ⟨⟨⟨⟨hos, hxmm⟩, hymm⟩, hop⟩, hzmm⟩, hhi⟩
      have havx2 : prof.avx2 = true := hvalid.avx512fImpliesAvx2 hf
      have havx : prof.avx = true := hvalid.avx2ImpliesAvx havx2
      intro insn hins
      simp only [↓reduceIte, backendUsedInsns, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvalid.sse2Baseline
      · exact ⟨havx, hos, hxmm, hymm⟩
      · exact ⟨havx2, havx, hos, hxmm, hymm⟩
      · exact ⟨hf, hos, hxmm, hymm, hop, hzmm, hhi⟩
      · exact ⟨hdq, hf, hos, hxmm, hymm, hop, hzmm, hhi⟩
      · exact ⟨hbw, hf, hos, hxmm, hymm, hop, hzmm, hhi⟩
      · exact ⟨hvl, hf, hos, hxmm, hymm, hop, hzmm, hhi⟩
    | false =>
      cases h2 : hasAvx2 prof with
      | true =>
        unfold hasAvx2 osSupportsAvx at h2
        simp only [Bool.and_eq_true] at h2
        rcases h2 with ⟨⟨havx2, havx⟩, ⟨hos, hxmm⟩, hymm⟩
        intro insn hins
        simp only [Bool.false_eq_true, ↓reduceIte, backendUsedInsns, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl
        · exact hvalid.sse2Baseline
        · exact ⟨havx, hos, hxmm, hymm⟩
        · exact ⟨havx2, havx, hos, hxmm, hymm⟩
      | false =>
        intro insn hins
        simp only [Bool.false_eq_true, ↓reduceIte, backendUsedInsns, List.mem_singleton] at hins
        subst hins
        exact hvalid.sse2Baseline

/-- Main Gate A theorem (dispatch_no_ud):
    For every valid CpuProfile, the dispatched backend uses only instructions permitted
    by both CPUID and OS XCR0 state (zero #UD faults). -/
theorem dispatch_no_ud (prof : CpuProfile) (hvalid : prof.Valid) :
    dispatchNoUD prof :=
  dispatch_no_ud_with_override .auto prof hvalid

/-- Rejection-sampling dispatch (sampling/rejection.rs:24: avx2 + popcnt) is also #UD-free. -/
theorem dispatch_rejection_no_ud (prof : CpuProfile) (hvalid : prof.Valid) :
    ∀ insn ∈ (if hasAvx2Popcnt prof then [.sse2, .avx, .avx2, .popcnt] else [.sse2]),
      insnAllowed prof insn := by
  cases hp : hasAvx2Popcnt prof with
  | false =>
    intro insn hins
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hins
    subst hins
    exact hvalid.sse2Baseline
  | true =>
    unfold hasAvx2Popcnt hasAvx2 osSupportsAvx at hp
    simp only [Bool.and_eq_true] at hp
    rcases hp with ⟨⟨⟨havx2, havx⟩, ⟨hos, hxmm⟩, hymm⟩, hpop⟩
    intro insn hins
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl
    · exact hvalid.sse2Baseline
    · exact ⟨havx, hos, hxmm, hymm⟩
    · exact ⟨havx2, havx, hos, hxmm, hymm⟩
    · exact hpop

/-! ## Section 4: Cross-Backend Consensus Agreement (verify_agrees) -/

/-- A suite of concrete ML-DSA verifier backends (scalar, AVX2, AVX-512). -/
structure BackendSuite (Pk Msg Ctx Sig : Type) where
  verifyScalar : Pk → Msg → Ctx → Sig → Bool
  verifyAvx2   : Pk → Msg → Ctx → Sig → Bool
  verifyAvx512 : Pk → Msg → Ctx → Sig → Bool

/-- Runtime-dispatched verifier selecting a backend according to CpuProfile. -/
def dispatchVerify {Pk Msg Ctx Sig : Type}
    (suite : BackendSuite Pk Msg Ctx Sig) (prof : CpuProfile) :
    Pk → Msg → Ctx → Sig → Bool :=
  match dispatchBackend prof with
  | .scalar => suite.verifyScalar
  | .avx2   => suite.verifyAvx2
  | .avx512 => suite.verifyAvx512

/-- Runtime-dispatched verifier with explicit compile-time backend override. -/
def dispatchVerifyWithOverride {Pk Msg Ctx Sig : Type}
    (suite : BackendSuite Pk Msg Ctx Sig) (ovr : BackendOverride) (prof : CpuProfile) :
    Pk → Msg → Ctx → Sig → Bool :=
  match dispatchBackendWithOverride ovr prof with
  | .scalar => suite.verifyScalar
  | .avx2   => suite.verifyAvx2
  | .avx512 => suite.verifyAvx512

/-- Every covered backend in the suite refines the FIPS 204 specification verifier. -/
def BackendSuite.Refines {Pk Msg Ctx Sig : Type}
    (suite : BackendSuite Pk Msg Ctx Sig) (fipsVerify : Pk → Msg → Ctx → Sig → Bool) : Prop :=
  (∀ pk msg ctx sig, suite.verifyScalar pk msg ctx sig = fipsVerify pk msg ctx sig) ∧
  (∀ pk msg ctx sig, suite.verifyAvx2 pk msg ctx sig = fipsVerify pk msg ctx sig) ∧
  (∀ pk msg ctx sig, suite.verifyAvx512 pk msg ctx sig = fipsVerify pk msg ctx sig)

theorem dispatchVerify_eq_fips {Pk Msg Ctx Sig : Type}
    (suite : BackendSuite Pk Msg Ctx Sig)
    (fipsVerify : Pk → Msg → Ctx → Sig → Bool)
    (hRef : suite.Refines fipsVerify)
    (prof : CpuProfile) :
    dispatchVerify suite prof = fipsVerify := by
  funext pk msg ctx sig
  unfold dispatchVerify
  cases dispatchBackend prof with
  | scalar => exact hRef.1 pk msg ctx sig
  | avx2   => exact hRef.2.1 pk msg ctx sig
  | avx512 => exact hRef.2.2 pk msg ctx sig

/-- Main Gate A theorem (verify_agrees):
    For any two valid CPU profiles p1, p2, if each covered backend refines the same
    FIPS 204 verifier, then dispatchVerify suite p1 = dispatchVerify suite p2 = fipsVerify
    AND neither profile can raise #UD. -/
theorem verify_agrees {Pk Msg Ctx Sig : Type}
    (suite : BackendSuite Pk Msg Ctx Sig)
    (fipsVerify : Pk → Msg → Ctx → Sig → Bool)
    (hRef : suite.Refines fipsVerify)
    (p1 p2 : CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid) :
    dispatchVerify suite p1 = dispatchVerify suite p2 ∧
    dispatchVerify suite p1 = fipsVerify ∧
    dispatchNoUD p1 ∧
    dispatchNoUD p2 := by
  have h1 : dispatchVerify suite p1 = fipsVerify := dispatchVerify_eq_fips suite fipsVerify hRef p1
  have h2 : dispatchVerify suite p2 = fipsVerify := dispatchVerify_eq_fips suite fipsVerify hRef p2
  exact ⟨h1.trans h2.symm, h1, dispatch_no_ud p1 hp1, dispatch_no_ud p2 hp2⟩

/-- Combined Gate A consensus theorem: batch verification under profile p1 (with arbitrary
    lane width W > 0) agrees elementwise with single verification under profile p2 and with
    fipsVerify, with #UD-freedom on both profiles. -/
theorem dispatch_batch_agrees
    {T1 Z H C ZHat CHat ARow St : Type}
    (prims : BatchEqSingle.BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (suite : BackendSuite (List UInt8) (List UInt8) (List UInt8) (List UInt8))
    (hRef : suite.Refines (fun pk msg ctx sig =>
      BatchEqSingle.BatchPrimitives.verifyEncodedSingle prims ⟨pk, msg, sig⟩ ctx))
    (p1 p2 : CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid)
    (W : Nat) (hW : 0 < W)
    (items : List BatchEqSingle.BatchItem) (ctx : List UInt8)
    (i : Nat) (hi : i < items.length) :
    (BatchEqSingle.BatchPrimitives.verifyEncodedBatch prims W hW items ctx)[i]'(by
      rw [BatchEqSingle.BatchPrimitives.verifyEncodedBatch_length]; exact hi) =
    dispatchVerify suite p1 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    dispatchVerify suite p1 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes =
    dispatchVerify suite p2 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    dispatchNoUD p1 ∧ dispatchNoUD p2 := by
  have hbatch := BatchEqSingle.BatchPrimitives.batch_eq_single prims W hW items ctx i hi
  have hag := verify_agrees suite
    (fun pk msg ctx sig => BatchEqSingle.BatchPrimitives.verifyEncodedSingle prims ⟨pk, msg, sig⟩ ctx)
    hRef p1 p2 hp1 hp2
  rcases hag with ⟨h12, h1f, hud1, hud2⟩
  refine ⟨?_, ?_, hud1, hud2⟩
  · rw [hbatch, h1f]
  · rw [h12]

/-! ## Section 5: Non-Vacuity Witnesses (All 3 Backends Reachable + OS XCR0 Masking) -/

/-- Valid baseline x86_64-v1 profile (SSE2 only) -> dispatches to scalar. -/
def profileScalar : CpuProfile :=
  { sse2 := true, popcnt := false, osxsave := false, avx := false,
    avx2 := false, avx512f := false, avx512dq := false, avx512bw := false, avx512vl := false,
    xcr0Xmm := false, xcr0Ymm := false, xcr0Opmask := false,
    xcr0ZmmHi256 := false, xcr0Hi16Zmm := false }

/-- Valid AVX2 profile (e.g. Haswell/Zen3) -> dispatches to avx2. -/
def profileAvx2 : CpuProfile :=
  { sse2 := true, popcnt := true, osxsave := true, avx := true,
    avx2 := true, avx512f := false, avx512dq := false, avx512bw := false, avx512vl := false,
    xcr0Xmm := true, xcr0Ymm := true, xcr0Opmask := false,
    xcr0ZmmHi256 := false, xcr0Hi16Zmm := false }

/-- Valid AVX-512 silicon where OS disabled ZMM state in XCR0 -> safely falls back to avx2. -/
def profileAvx512OsDisabled : CpuProfile :=
  { sse2 := true, popcnt := true, osxsave := true, avx := true,
    avx2 := true, avx512f := true, avx512dq := true, avx512bw := true, avx512vl := true,
    xcr0Xmm := true, xcr0Ymm := true, xcr0Opmask := false,
    xcr0ZmmHi256 := false, xcr0Hi16Zmm := false }

/-- Valid full AVX-512 profile (Skylake-X / Zen4 / Sapphire Rapids) -> dispatches to avx512. -/
def profileAvx512 : CpuProfile :=
  { sse2 := true, popcnt := true, osxsave := true, avx := true,
    avx2 := true, avx512f := true, avx512dq := true, avx512bw := true, avx512vl := true,
    xcr0Xmm := true, xcr0Ymm := true, xcr0Opmask := true,
    xcr0ZmmHi256 := true, xcr0Hi16Zmm := true }

theorem profiles_valid_and_reachable :
    profileScalar.Valid ∧ dispatchBackend profileScalar = .scalar ∧
    profileAvx2.Valid ∧ dispatchBackend profileAvx2 = .avx2 ∧
    profileAvx512OsDisabled.Valid ∧ dispatchBackend profileAvx512OsDisabled = .avx2 ∧
    profileAvx512.Valid ∧ dispatchBackend profileAvx512 = .avx512 := by
  refine ⟨?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
  · exact ⟨rfl, fun _ => rfl,
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h)⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl,
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun _ => ⟨rfl, rfl⟩,
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h)⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h)⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Negative witness: executing AVX-512F on profileAvx512OsDisabled is NOT allowed (would #UD),
    confirming that XCR0 checking in hasAvx512 is load-bearing and non-vacuous. -/
theorem os_disabled_avx512_would_ud :
    ¬ insnAllowed profileAvx512OsDisabled .avx512f := by
  intro h
  exact Bool.false_ne_true h.2.2.2.2.1

end MlDsaGateA.DispatchAgrees
