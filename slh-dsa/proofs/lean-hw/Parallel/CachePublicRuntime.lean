import Parallel.CachePhysicalRuntime
import Cachepath.PublicReuse
import Cachepath.RawProgram

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.Public
open CacheopsRust.cache.parallelSign
open slhdsa.ShakeBatch
set_option linter.concreteInstances false
variable [machine : Machine]

def parallelDigestSigner {N : Usize} (rt : CacheRuntime N) (simd : Bool) : DigestSigner N
  | .Sha2 => sha2Caller (sha2RuntimeWorker rt)
  | .Shake => shakeCaller (shakeRuntimeWorker rt simd)

/-- The public cache accepts the parallel digest worker under the same
cache, seed, and digest invariants as the scalar worker. -/
theorem parallel_digest_correct {N : Usize} (rt : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect) :
    DigestSignerCorrect (parallelDigestSigner rt simd) := by
  intro p pn c sk pk r digest hit valid layer size
  have htop := valid.top_built
  have hlen := valid.top_len
  unfold optionalLayer at layer
  cases hf : c.family
  all_goals simp only [hf,familyParams,parallelDigestSigner] at htop hlen layer ⊢
  · exact sha2_runtime_caller rt p pn sk pk r digest _ hit size ⟨by rwa [vec_deref_length],htop⟩ layer
  · exact shake_runtime_caller rt simd enabled permutes p pn sk pk r digest _ hit size
      ⟨by rwa [vec_deref_length],htop⟩ layer

/-- The public digest contract follows from the same observed dispatches
that supply the physical cells, for either hash family. -/
theorem parallel_observed_digest_correct {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J)))
    (sort_perm : ∀ {J : Type} (jobs : List (U64 × J)), sort jobs ⦃ out => out.Perm jobs ⦄)
    (execute : Nat → TypedPlan N → Result (ParallelKeygenHost.PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄)
    (simd : Bool) (enabled : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) :
    DigestSignerCorrect (parallelDigestSigner (CacheRuntime.ofObserved available sort sort_perm execute observed) simd) :=
  parallel_digest_correct _ simd enabled permutes

theorem parallel_observed_sort_digest_correct {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J))) (sorted : ObservedSort sort)
    (execute : Nat → TypedPlan N → Result (ParallelKeygenHost.PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄)
    (simd : Bool) (enabled : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) :
    DigestSignerCorrect (parallelDigestSigner (CacheRuntime.ofObservedSort available sort sorted execute observed) simd) :=
  parallel_digest_correct _ simd enabled permutes

theorem parallel_modeled_sort_digest_correct {N : Usize} (available : Usize)
    (execute : Nat → TypedPlan N → Result (ParallelKeygenHost.PoolOutcome × CachePoolHeap N))
    (observed : ∀ (limit : Nat) (jobs : TypedPlan N), 0<limit → jobs.length+limit<Usize.max →
      (jobs.flatten.map Prod.fst).Nodup →
      execute limit jobs ⦃ out => CachePoolHeap.ObservedExecution jobs out.1 limit out.2 ⦄)
    (simd : Bool) (enabled : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) :
    DigestSignerCorrect (parallelDigestSigner (CacheRuntime.ofModeledSort available execute observed) simd) :=
  parallel_digest_correct _ simd enabled permutes

/-- The cached public digest signer consumes the physical table values
at the joined reads for both SHA-2 and SHAKE. -/
theorem parallel_physical_digest_correct {N : Usize} (available : Usize)
    (sort : {J : Type} → List (U64 × J) → Result (List (U64 × J))) (sorted : ObservedSort sort)
    (execute : PhysicalExecute N) (observed : execute.Observed)
    (simd : Bool) (enabled : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) :
    DigestSignerCorrect (parallelDigestSigner (CacheRuntime.ofPhysicalObserved available sort sorted execute observed) simd) :=
  parallel_digest_correct _ simd enabled permutes

theorem parallel_sign_internal {N : Usize} (rt : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal (parallelDigestSigner rt simd) c p m sk rnd ⦃ out =>
      bytes out.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ⦄ :=
  source_sign_internal _ (parallel_digest_correct rt simd enabled permutes) p pn c m sk rnd size room key valid

theorem parallel_sign_internal_mut {N : Usize} [Builders N] (rt : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (builder : BuildersCorrect (N:=N) p c.family)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal_mut (parallelDigestSigner rt simd) c p m sk rnd ⦃ out =>
      bytes out.1.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ∧
      out.2.family=c.family ∧ out.2.layer_d2_capacity=c.layer_d2_capacity ∧
      CacheValid out.2 (familyParams p c.family) (Spec.block (familyParams p c.family) (bytes sk.val) 0)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) ⦄ :=
  source_sign_internal_mut _ (parallel_digest_correct rt simd enabled permutes) p pn c m sk rnd
    builder size room key valid

/-- From a well-formed signing key, construct and configure one cache, then
process any finite sequence of public requests in the parallel runtime model.
Each returned signature and the final reusable cache satisfy the FIPS contract. -/
theorem parallel_cache_session {N : Usize} [b : Builders N]
    (rt : CacheRuntime N) (simd : Bool) (enabled : 0<(shakePlan.widthFor simd).val)
    (permutes : simd=true → PermutationCorrect)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) (family : CacheopsRust.family.HashFamily)
    (sha2 : family = .Sha2 → CacheopsRust.cache.constructor.TreeKernel b.sha2 (familyParams p family))
    (shake : family = .Shake → CacheopsRust.cache.constructor.TreeKernel b.shake (familyParams p family))
    (capacity : Usize) (sk : Slice U8) (size : sk.length=4*N.val)
    (key : Spec.KeyOk (familyParams p family) (bytes sk.val))
    (requests : List (Request N))
    (room : ∀ q ∈ requests, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) :
    (do let c ← configuredCache (N:=N) p family capacity sk
        match c with
        | some next => do let out ← runRequestsWith (parallelDigestSigner rt simd) p sk next requests; ok (some out)
        | none => ok none) ⦃ r => ∃ out, r = some out ∧
      out.1.map (fun sig => sig.map fun v => bytes v.val) = requests.map (requestSpec (familyParams p family) sk) ∧
      out.2.family=family ∧ out.2.layer_d2_capacity=capacity ∧
      CacheValid out.2 (familyParams p family) (Spec.block (familyParams p family) (bytes sk.val) 0)
        (Spec.block (familyParams p family) (bytes sk.val) 2) ⦄ :=
  new_then_sign_many_with (parallelDigestSigner rt simd) (parallel_digest_correct rt simd enabled permutes)
    p pn family sha2 shake capacity sk size key requests room

/-- The read-only cache path uses the same worker and keeps its original
lookup policy. In particular, a miss leaves the input cache untouched. -/
def signParallelCached {N : Usize} (rt : CacheRuntime N) (simd : Bool) (p : CacheopsRust.params.Params)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N) :=
  if ctx.len > 255#usize then ok none else do
    cache.TopTreeCache.assert_compatible c p sk
    let k ← slhdsa.util.block N sk 0#usize
    let prf ← slhdsa.util.block N sk 1#usize
    let seed ← slhdsa.util.block N sk 2#usize
    let root ← slhdsa.util.block N sk 3#usize
    let (r,digest) ← digestFor c.family p prf seed root rnd ctx m
    let hit ← cache.TopTreeCache.lookup_digest_layer c p digest.deref
    let sig ← parallelDigestSigner rt simd c.family p k seed r digest.deref c.top_tree.deref hit
    ok (some sig)

theorem parallel_sign_cached {N : Usize} (rt : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (size : sk.length=4*N.val) (room : c.family = .Sha2 → Room m.length (msgSlack N.val+257))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0)
      (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    signParallelCached rt simd p c m ctx sk rnd ⦃ sig => sig.map (fun out => bytes out.val)=
      Spec.slhSign (familyParams p c.family) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val) ⦄ := by
  unfold signParallelCached
  by_cases long : ctx.len > 255#usize
  · simp [long,Spec.slhSign]
    scalar_tac
  have good : ctx.length≤255 := by scalar_tac
  have good' : ¬(bytes ctx.val).length>255 := by simp [bytes];scalar_tac
  simp only [long,ite_false,compatible p pn c sk size key valid,bind_ok]
  let* ⟨k,hk⟩ ← block_spec
  let* ⟨prf,hprf⟩ ← block_spec
  let* ⟨seed,hseed⟩ ← block_spec
  let* ⟨root,hroot⟩ ← block_spec
  have blk (v : Array U8 N) (i : Nat) (hv : v.val=(sk.val.drop (i*N.val)).take N.val) :
      bytes v.val=Spec.block (familyParams p c.family) (bytes sk.val) i := by
    cases c.family <;> exact bytes_block_N _ pn _ _ _ hv
  have b0 := blk k 0 hk
  have b1 := blk prf 1 hprf
  have b2 := blk seed 2 hseed
  have b3 := blk root 3 hroot
  have cached : CacheValid c (familyParams p c.family) (bytes k.val) (bytes seed.val) := by rwa [b0,b2]
  have checked : digestFor c.family p prf seed root rnd ctx m ⦃ rd =>
      DigestOk (familyParams p c.family) prf seed root rnd ctx m rd ⦄ := by
    cases hf : c.family
    · exact sha2_digest_spec p pn _ _ _ _ _ _ good (room hf)
    · exact shake_digest_spec p pn _ _ _ _ _ _ good
  obtain ⟨⟨r,digest⟩,prepared,hr,hv,hl⟩ := spec_imp_exists checked
  rw [prepared,bind_ok]
  have len : digest.deref.length=p.m.val := by
    rw [vec_deref_length];cases hf : c.family <;> simp only [hf,familyParams] at hl <;> exact hl
  let* ⟨hit,layer⟩ ← layer_lookup p pn c k seed digest.deref len cached
  let* ⟨out,correct⟩ ← parallel_digest_correct rt simd enabled permutes p pn c k seed r digest.deref hit cached layer len
  simp only [Option.map_some,Spec.slhSign,good',ite_false,Option.some.injEq,Spec.slhSignInternal]
  simpa only [digestBody,b0,b1,b2,b3,hr,vec_deref_val,hv] using correct

def signParallelDeterministicCached {N : Usize} (rt : CacheRuntime N) (simd : Bool)
    (p : CacheopsRust.params.Params) (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) :=
  if ctx.len > 255#usize then ok none else do
    let seed ← slhdsa.util.block N sk 2#usize
    signParallelCached rt simd p c m ctx sk seed

theorem parallel_sign_deterministic_cached {N : Usize} (rt : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8)
    (size : sk.length=4*N.val) (room : c.family = .Sha2 → Room m.length (msgSlack N.val+257))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0)
      (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    signParallelDeterministicCached rt simd p c m ctx sk ⦃ sig => sig.map (fun out => bytes out.val)=
      Spec.slhSign (familyParams p c.family) (bytes m.val) (bytes ctx.val) (bytes sk.val)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) ⦄ := by
  unfold signParallelDeterministicCached
  by_cases long : ctx.len > 255#usize
  · simp [long,Spec.slhSign]
    scalar_tac
  simp only [long,ite_false]
  let* ⟨seed,read⟩ ← block_spec
  have chosen : bytes seed.val = Spec.block (familyParams p c.family) (bytes sk.val) 2 := by
    cases c.family <;> exact bytes_block_N _ pn _ _ _ read
  exact chosen ▸ parallel_sign_cached rt simd enabled permutes p pn c m ctx sk seed size room key valid

end CacheopsRust.Public
