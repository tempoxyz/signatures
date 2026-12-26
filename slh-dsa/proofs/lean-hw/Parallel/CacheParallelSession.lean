import Parallel.CachePublicRuntime
import Cachepath.ParallelFillHosted
import Cachepath.KeygenVerify
import Shakebatch.ScalarStream

open Aeneas Aeneas.Std Result slhdsa slhdsa.ShakeBatch
open slhdsa.cache.builder slhdsa.cache.endtoend
namespace CacheopsRust.NativeSession
open CacheopsRust.Public CacheopsRust.cache.parallelSign nativeShake workers
set_option linter.concreteInstances false

/-- Use the hosted worker tree builders for construction and cache misses,
and the parallel digest worker for every public request. The builder sees
the same cached hardware-thread query as the signer. -/
noncomputable def ParallelSigningSession [machine : Machine] (probe : Result Bool) (flag : Bool)
    {N : Usize} (runtime : CacheRuntime N) (p : CacheopsRust.params.Params) : Prop :=
  let b := @Vector.backend machine (@Vector.Fused.leaves machine) (ShakeBatch.shake.batch.available probe)
  ∀ (family : CacheopsRust.family.HashFamily) (capacity : Usize) (sk : Slice U8) (qs : List (Request N)),
    sk.length=4*N.val → Spec.KeyOk (familyParams p family) (bytes sk.val) →
    (∀ q∈qs, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) →
    let pool := @fill.pool b runtime.available
    let builders : Builders N := ⟨@sha2Tree pool N,@shakeTree pool b N⟩
    (do let cache ← @configuredCache N builders p family capacity sk
        match cache with
        | some next => do
          let out ← @runRequestsWith N builders (parallelDigestSigner runtime flag) p sk next qs
          ok (some out)
        | none => ok none) ⦃ r => ∃ out, r = some out ∧
      out.1.map (fun v => v.map fun sig => bytes sig.val) = qs.map (requestSpec (familyParams p family) sk) ∧
      out.2.family=family ∧ out.2.layer_d2_capacity=capacity ∧
      CacheValid out.2 (familyParams p family) (Spec.block (familyParams p family) (bytes sk.val) 0)
        (Spec.block (familyParams p family) (bytes sk.val) 2) ⦄

/-- Generate the key and initialize the cache with the hosted builder, then
run every request with the same builder and parallel digest signer. -/
noncomputable def GeneratedParallelSigningSession [machine : Machine] (probe : Result Bool) (flag : Bool)
    {N : Usize} (runtime : CacheRuntime N) (p : CacheopsRust.params.Params) : Prop :=
  let b := @Vector.backend machine (@Vector.Fused.leaves machine) (ShakeBatch.shake.batch.available probe)
  let pool := @fill.pool b runtime.available
  let builders : Builders N := ⟨@sha2Tree pool N,@shakeTree pool b N⟩
  ∀ (family : CacheopsRust.family.HashFamily) (seeds sk pk : Slice U8) (capacity : Usize) (qs : List (Request N)),
    seeds.length=3*N.val → sk.length=4*N.val → pk.length=2*N.val →
    (∀ q∈qs, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) →
    @generatedSessionWith N builders (parallelDigestSigner runtime flag) family p seeds sk pk capacity qs ⦃ out =>
      generatedSessionPost (familyParams p family) family seeds capacity qs out ⦄

/-- Verify a signature under the freshly generated public key. Eager warming
uses the same builder as key generation and is optional. -/
noncomputable def ParallelSigningRoundTrip [machine : Machine] (probe : Result Bool) (flag : Bool)
    {N : Usize} (runtime : CacheRuntime N) (p : CacheopsRust.params.Params) (verify : CachedVerifier N) : Prop :=
  let b := @Vector.backend machine (@Vector.Fused.leaves machine) (ShakeBatch.shake.batch.available probe)
  let pool := @fill.pool b runtime.available
  let builders : Builders N := ⟨@sha2Tree pool N,@shakeTree pool b N⟩
  ∀ (eager : Bool) (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N),
    seeds.length=3*N.val → sk.length=4*N.val → pk.length=2*N.val →
    ctx.length≤255 → Room m.length (msgSlack N.val+257) →
    (do let (c,secret,pub) ← CacheopsRust.cache.generatedKeys.keygen N builders.sha2 builders.shake family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let warm ← if eager then @cache.TopTreeCache.precompute_layer_d2 N builders c p secret else ok c
            let sig ← signParallelCached runtime flag p warm m ctx secret rnd
            match sig with
            | none => ok false
            | some signature => verify family p m signature.deref ctx pub) = ok true

theorem parallelSigningSessionsWith [machine : Machine] [stream : Stream] [StreamCorrect] {N : Usize}
    (runtime : CacheRuntime N) (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (probe : Result Bool) (flag : Bool) (actual : probe=ok flag) (pos : 0<machine.width.val)
    (width : machine.width.val≤8) (permutes : flag=true → PermutationCorrect)
    (verify : CachedVerifier N) (verifyCorrect : CachedVerifierCorrect verify) :
    ParallelSigningSession probe flag runtime p ∧ GeneratedParallelSigningSession probe flag runtime p ∧
      ParallelSigningRoundTrip probe flag runtime p verify := by
  let b := @Vector.backend machine (@Vector.Fused.leaves machine) (ShakeBatch.shake.batch.available probe)
  let pool := @fill.pool b runtime.available
  letI : Builders N := ⟨@sha2Tree pool N,@shakeTree pool b N⟩
  have det : b.available N=ok flag := (available_for_fips probe _ pn).trans actual
  have active (h : b.available N=ok true) := Result.ok_injective (det.symm.trans h)
  have ops (h : b.available N=ok true) (q : slhdsa.params.Params) (hq : PN q N) :
      Subtree.Ops b Vector.single (N:=N) q :=
    @Vector.ops machine (@Vector.Fused.leaves machine) stream _ N q hq pos width (permutes (active h))
      (Vector.Fused.correct q hq (permutes (active h))) _
  have fills := @fill.pool_correct b Vector.single runtime.available N ⟨flag,det⟩ ops
  have shakeCalls := @builder b Vector.single N ⟨flag,det⟩ ops
  have live : 0<(shakePlan.widthFor flag).val := by
    cases flag
    · change 0 < (1 : Nat)
      decide
    · exact pos
  have sha2 (family) : family = .Sha2 →
      CacheopsRust.cache.constructor.TreeKernel (Builders.sha2 (N:=N)) (familyParams p family) := by
    rintro rfl
    exact workers.sha2_kernel fills _ pn
  have shake (family) : family = .Shake →
      CacheopsRust.cache.constructor.TreeKernel (Builders.shake (N:=N)) (familyParams p family) := by
    rintro rfl
    exact workers.shake_kernel fills shakeCalls _ pn
  refine ⟨?_,?_,?_⟩
  · intro family capacity sk qs size key room
    exact parallel_cache_session runtime flag live permutes p pn family (sha2 family) (shake family)
      capacity sk size key qs room
  · intro family seeds sk pk capacity qs seedSize skSize pkSize room
    exact keygen_then_sign_many_with (parallelDigestSigner runtime flag)
      (parallel_digest_correct runtime flag live permutes) p pn family (sha2 family) (shake family)
      seeds sk pk seedSize skSize pkSize capacity qs room
  · intro eager family seeds sk pk m ctx rnd seedSize skSize pkSize short room
    exact keygen_sign_verify_with eager (signParallelCached runtime flag)
      (parallel_sign_cached runtime flag live permutes) verify verifyCorrect p pn family seeds sk pk m ctx rnd
      (sha2 family) (shake family) seedSize skSize pkSize short room

theorem linuxArm_parallelSigningSessions {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningSession Kldisp.machine KldispRust.shake256.parallel.available true N runtime p ∧
    @GeneratedParallelSigningSession Kldisp.machine KldispRust.shake256.parallel.available true N runtime p ∧
    @ParallelSigningRoundTrip Kldisp.machine KldispRust.shake256.parallel.available true N runtime p (portableCachedVerifier N) :=
  @parallelSigningSessionsWith Kldisp.machine ShakeForestLinux.slhdsa.ShakeBatch.scalarStream
    ShakeForestLinux.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ true rfl
    (by decide) (by decide) (fun _ => Kldisp.permutation_correct)
    (portableCachedVerifier N) (portableCachedVerifier_correct N)

theorem linuxX86_parallelSigningSessions {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningSession Kxdispatch.machine KxdispatchRust.shake256.parallel.available
      Kxdispatch.detected N runtime p ∧
    @GeneratedParallelSigningSession Kxdispatch.machine KxdispatchRust.shake256.parallel.available
      Kxdispatch.detected N runtime p ∧
    @ParallelSigningRoundTrip Kxdispatch.machine KxdispatchRust.shake256.parallel.available
      Kxdispatch.detected N runtime p (portableCachedVerifier N) :=
  @parallelSigningSessionsWith Kxdispatch.machine ShakeForestX86.slhdsa.ShakeBatch.scalarStream
    ShakeForestX86.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ Kxdispatch.detected Kxdispatch.available_eq
    (by decide) (by decide) Kxdispatch.permutation_correct_detected
    (portableCachedVerifier N) (portableCachedVerifier_correct N)

theorem apple_parallelSigningSessions (sha3 : Bool) {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningSession (AppleHybrid.machine sha3) (ok true) true N runtime p ∧
    @GeneratedParallelSigningSession (AppleHybrid.machine sha3) (ok true) true N runtime p ∧
    @ParallelSigningRoundTrip (AppleHybrid.machine sha3) (ok true) true N runtime p (portableCachedVerifier N) :=
  @parallelSigningSessionsWith (AppleHybrid.machine sha3) ShakeForestApple.slhdsa.ShakeBatch.scalarStream
    ShakeForestApple.slhdsa.ShakeBatch.scalarStreamCorrect N runtime p pn _ true rfl
    (by change 0<8;decide) (by change 8≤8;decide) (fun _ => AppleHybrid.permutation_correct sha3)
    (portableCachedVerifier N) (portableCachedVerifier_correct N)

@[instance_reducible] private def scalarOnly : Machine :=
  ⟨1#usize,fun _ => fail .panic⟩

/-- Hosted scalar builds use one lane in each SHAKE FORS group. The
verifier can be the program supplied by a target's source replay. -/
theorem portable_parallelSigningSessionsWith {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (verify : CachedVerifier N) (verifyCorrect : CachedVerifierCorrect verify) :
    @ParallelSigningSession scalarOnly (ok false) false N runtime p ∧
    @GeneratedParallelSigningSession scalarOnly (ok false) false N runtime p ∧
    @ParallelSigningRoundTrip scalarOnly (ok false) false N runtime p verify :=
  @parallelSigningSessionsWith scalarOnly ShakeBatch.scalarStream ShakeBatch.scalarStreamCorrect
    N runtime p pn (ok false) false rfl (by decide) (by decide) (by intro impossible;cases impossible)
    verify verifyCorrect

theorem portable_parallelSigningSessions {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) :
    @ParallelSigningSession scalarOnly (ok false) false N runtime p ∧
    @GeneratedParallelSigningSession scalarOnly (ok false) false N runtime p ∧
    @ParallelSigningRoundTrip scalarOnly (ok false) false N runtime p (portableCachedVerifier N) :=
  portable_parallelSigningSessionsWith runtime p pn (portableCachedVerifier N) (portableCachedVerifier_correct N)

end CacheopsRust.NativeSession
