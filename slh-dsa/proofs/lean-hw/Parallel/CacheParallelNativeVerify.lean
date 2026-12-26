import Parallel.CacheParallelSession
import Cachepath.NativeVerify.Hosted
import Armwide.LinuxSignature
import X86platform.Public
import Kxdispatch.Availability

open Aeneas Aeneas.Std Result slhdsa slhdsa.ShakeBatch
namespace CacheopsRust.NativeSession
open CacheopsRust.Public CacheopsRust.cache.parallelSign
set_option linter.concreteInstances false

noncomputable def appleCachedVerifier [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    (sha3 : Bool) (N : Usize) : CachedVerifier N
  | .Sha2,p => ArmSdk.AppleContext.slhdsa.SegmentedApi.Program.slh.slh_verify N (toSlhParams p)
  | .Shake,p => AppleVerifier.VerifierWithRecovery.SegmentedPublic.slhdsa.shake.api.verify
      (AppleNativeRecovery.slhdsa.NativeVerify.appleRecovery sha3) (N := N) ⟨{}⟩ (toSlhParams p)

noncomputable def linuxArmCachedVerifier [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    (N : Usize) : CachedVerifier N
  | .Sha2,p => LinuxArmSdk.ArmSdk.AppleContext.slhdsa.SegmentedApi.Program.slh.slh_verify N (toSlhParams p)
  | .Shake,p => LinuxVerifier.VerifierWithRecovery.SegmentedPublic.slhdsa.shake.api.verify
      LinuxNativeRecovery.slhdsa.NativeVerify.linuxRecovery (N := N) ⟨{}⟩ (toSlhParams p)

noncomputable def x86CachedVerifier (N : Usize) : CachedVerifier N
  | .Sha2,p => X86Message.slhdsa.SegmentedApi.Program.slh.slh_verify N (toSlhParams p)
  | .Shake,p => X86Verifier.VerifierWithRecovery.SegmentedPublic.slhdsa.shake.api.verify
      X86NativeRecovery.slhdsa.NativeVerify.x86Recovery (N := N) ⟨{}⟩ (toSlhParams p)

noncomputable abbrev linuxX86CachedVerifier := x86CachedVerifier

theorem appleCachedVerifier_correct [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    (sha3 : Bool) (N : Usize) : CachedVerifierCorrect (appleCachedVerifier sha3 N) := by
  intro family p pn
  cases family
  · exact ArmSdk.AppleContext.slhdsa.SegmentedApi.verify_spec (toSlhParams p) pn
  · exact NativeVerifier.appleVerify sha3 (vsp := ⟨{}⟩) (toSlhParams p) pn

theorem linuxArmCachedVerifier_correct [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    (N : Usize) : CachedVerifierCorrect (linuxArmCachedVerifier N) := by
  intro family p pn
  cases family
  · exact LinuxArmSdk.ArmSdk.AppleContext.slhdsa.SegmentedApi.verify_spec (toSlhParams p) pn
  · exact NativeVerifier.linuxArmVerify (vsp := ⟨{}⟩) (toSlhParams p) pn

theorem x86CachedVerifier_correct (N : Usize) : CachedVerifierCorrect (x86CachedVerifier N) := by
  intro family p pn
  cases family
  · exact X86Message.slhdsa.SegmentedApi.verify_spec (toSlhParams p) pn
  · exact NativeVerifier.linuxX86Verify (vsp := ⟨{}⟩) (toSlhParams p) pn

theorem linuxX86CachedVerifier_correct (N : Usize) : CachedVerifierCorrect (linuxX86CachedVerifier N) :=
  x86CachedVerifier_correct N

/-- Generated keys and cached signatures are accepted by the corresponding
Apple CPU verifier, with or without eager cache warming. -/
theorem apple_parallelSigningNativeRoundTrip [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    (sha3 : Bool) {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningRoundTrip (AppleHybrid.machine sha3) (ok true) true N runtime p (appleCachedVerifier sha3 N) :=
  (@parallelSigningSessionsWith (AppleHybrid.machine sha3) ShakeForestApple.slhdsa.ShakeBatch.scalarStream
    ShakeForestApple.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ true rfl
    (by change 0<8;decide) (by change 8≤8;decide) (fun _ => AppleHybrid.permutation_correct sha3)
    (appleCachedVerifier sha3 N) (appleCachedVerifier_correct sha3 N)).2.2

theorem linuxArm_parallelSigningNativeRoundTrip [Armwide.Public.Dispatcher.Cpu] [Armwide.Keygen.Features]
    {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningRoundTrip Kldisp.machine KldispRust.shake256.parallel.available true N runtime p
      (linuxArmCachedVerifier N) :=
  (@parallelSigningSessionsWith Kldisp.machine ShakeForestLinux.slhdsa.ShakeBatch.scalarStream
    ShakeForestLinux.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ true rfl
    (by decide) (by decide) (fun _ => Kldisp.permutation_correct)
    (linuxArmCachedVerifier N) (linuxArmCachedVerifier_correct N)).2.2

/-- The same x86-64 program contract applies to hosted verifier bodies matched
by the target replay. The hardware probe and pool remain runtime parameters. -/
theorem x86_parallelSigningNativeRoundTrip {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningRoundTrip Kxdispatch.machine KxdispatchRust.shake256.parallel.available
      Kxdispatch.detected N runtime p (x86CachedVerifier N) :=
  (@parallelSigningSessionsWith Kxdispatch.machine ShakeForestX86.slhdsa.ShakeBatch.scalarStream
    ShakeForestX86.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ Kxdispatch.detected Kxdispatch.available_eq
    (by decide) (by decide) Kxdispatch.permutation_correct_detected
    (x86CachedVerifier N) (x86CachedVerifier_correct N)).2.2

theorem linuxX86_parallelSigningNativeRoundTrip {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningRoundTrip Kxdispatch.machine KxdispatchRust.shake256.parallel.available
      Kxdispatch.detected N runtime p (linuxX86CachedVerifier N) :=
  x86_parallelSigningNativeRoundTrip runtime p pn

/-- The cached worker can use explicit AVX-512 and AVX2 detector samples as its
shared decision, including the scalar branch when both detectors return false. -/
theorem x86_detected_digest_correct {N : Usize} (runtime : CacheRuntime N)
    (sample : Kxdispatch.FeatureSample) (avx2 : Kxdispatch.Avx2Sample) :
    DigestSignerCorrect (@parallelDigestSigner (Kxdispatch.machineWith (Kxdispatch.fullDetector sample avx2))
      N runtime (Kxdispatch.fullDetector sample avx2)) := by
  apply @parallel_digest_correct (Kxdispatch.machineWith (Kxdispatch.fullDetector sample avx2)) N runtime
    (Kxdispatch.fullDetector sample avx2)
  · generalize Kxdispatch.fullDetector sample avx2 = supported
    cases supported <;> decide
  · exact Kxdispatch.machineWith_correct _

/-- The native verifier dictionary and signer use the same detector
decision, as supplied by the runtime observation. -/
theorem x86_detected_parallelSigningNativeRoundTrip {N : Usize} (runtime : CacheRuntime N)
    (sample : Kxdispatch.FeatureSample) (avx2 : Kxdispatch.Avx2Sample)
    (observed : Kxdispatch.detected = Kxdispatch.fullDetector sample avx2)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningRoundTrip Kxdispatch.machine (ok (Kxdispatch.fullDetector sample avx2))
      (Kxdispatch.fullDetector sample avx2) N runtime p (x86CachedVerifier N) := by
  rw [← observed, ← Kxdispatch.available_eq]
  exact x86_parallelSigningNativeRoundTrip runtime p pn

end CacheopsRust.NativeSession
