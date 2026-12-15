import Parallel.CacheShakeSchedule
import Cachepath.AppleHybrid
import Shakebatch.LinuxRound
import Kxdispatch.Proof

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign.shakePlan
open slhdsa
set_option linter.defProp false

/-- Apple uses the eight-lane permutation with either SHA-3 feature result. -/
def apple_digest_signature {N : Usize} (sha3 simd : Bool) :=
  @digest_signature (AppleHybrid.machine sha3) N simd
    (by
      cases simd
      · change 0<(1 : Nat)
        decide
      · change 0<(8 : Nat)
        decide)
    (fun _ => AppleHybrid.permutation_correct sha3)

/-- Linux AArch64 uses the three-lane mixed NEON and scalar permutation. -/
def linux_arm_digest_signature {N : Usize} (simd : Bool) :=
  @digest_signature Kldisp.machine N simd
    (by cases simd <;> decide) (fun _ => Kldisp.permutation_correct)

/-- The x86 model takes the runtime AVX-512 or AVX2 result as its dispatch decision.
When the result is false the proof needs no native permutation law. -/
def linux_x86_digest_signature {N : Usize} (simd : Bool)
    (feature : Kxdispatch.detected=simd) :=
  @digest_signature Kxdispatch.machine N simd
    (by cases simd <;> decide) (fun yes => Kxdispatch.permutation_correct_detected (feature.trans yes))

end CacheopsRust.cache.parallelSign.shakePlan
