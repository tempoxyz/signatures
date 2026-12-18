import Parallel.CacheShakeHosted
import Parallel.CachePrepared

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign
open slhdsa ParallelCachedRead ParallelCached.Tickets

abbrev TypedPlan (N : Usize) := List (List (Nat × Array U8 N))
abbrev TypedHeap (N : Usize) := ParallelCached.Tickets.State Nat (Array U8 N)

/-- Contracts of the two runtime operations at the cached signing boundary.
The worker count includes the caller; a busy pool or a spawn failure can
reduce the number of actual participants to one. -/
structure CacheRuntime (N : Usize) where
  available : Usize
  sort {J : Type} : List (U64 × J) → Result (List (U64 × J))
  sort_perm {J : Type} (jobs : List (U64 × J)) : sort jobs ⦃ sorted => sorted.Perm jobs ⦄
  join : Nat → Nat → Nat → TypedPlan N → Result (TypedHeap N)
  joined (limit xmss fors : Nat) (jobs : TypedPlan N) (positive : 0<limit)
    (fits : jobs.length+limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    join limit xmss fors jobs ⦃ heap =>
      ∃ workers, 0<workers ∧ workers≤limit ∧ Reach jobs workers heap ∧ ¬∃ next, Step jobs heap next ⦄

/-- The extracted planner clamps its request to the number of jobs, while
keeping one caller participant even for an empty queue. -/
def requestedWorkers (reported : Usize) (jobs : Nat) := min reported.val (max jobs 1)

theorem bounded_counter {N : Usize} (jobs : TypedPlan N) (checked : BoundedQueue jobs)
    (reported : Usize) : jobs.length+requestedWorkers reported jobs.length<Usize.max := by
  obtain ⟨nonempty,slots⟩ := checked
  have perTicket : jobs.length≤jobs.flatten.length := by
    clear slots
    induction jobs with
    | nil => simp
    | cons ticket rest ih =>
      have head : 0<ticket.length := List.length_pos_iff.mpr (nonempty ticket (by simp))
      have tail := ih (fun item mem => nonempty item (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have bound : requestedWorkers reported jobs.length≤723 :=
    (Nat.min_le_right _ _).trans (Nat.max_le.mpr ⟨perTicket.trans slots,by decide⟩)
  have max := slhdsa.cache.endtoend.usize_max_ge
  omega

def runSorted {N : Usize} {J A : Type} (runtime : CacheRuntime N) (workerCount : Usize) (xmss fors : Nat)
    (jobs : List (U64 × J)) (ticket : J → Result (List (Nat × Array U8 N)))
    (finish : TypedHeap N → Result A) : Result A := do
  let sorted ← runtime.sort jobs
  let physical ← sha2Plan.traces ticket sorted
  let heap ← runtime.join (requestedWorkers workerCount sorted.length) xmss fors physical
  finish heap

/-- The physical ticket theorem applies to any sorting and normal-join
implementation satisfying the stated receipts. -/
theorem run_sorted_spec {N : Usize} {J A : Type} (runtime : CacheRuntime N) (workerCount : Usize) (xmss fors : Nat)
    (positive : 0<workerCount.val) (jobs : List (U64 × J))
    (ticket : J → Result (List (Nat × Array U8 N))) (finish : TypedHeap N → Result A) (post : A → Prop)
    (checked : ∀ sorted, sorted.Perm jobs →
      sha2Plan.traces ticket sorted ⦃ physical =>
        (physical.flatten.map Prod.fst).Perm (List.range (xmss+fors)) ∧ BoundedQueue physical ∧
        ∀ {workers st}, Reach physical workers st → 0<workers → (¬∃ next, Step physical st next) →
          finish st ⦃ out => post out ⦄ ⦄) :
    runSorted runtime workerCount xmss fors jobs ticket finish ⦃ out => post out ⦄ := by
  unfold runSorted
  step with runtime.sort_perm jobs as ⟨sorted,perm⟩
  obtain ⟨physical,ready,cover,bounded,check⟩ := spec_imp_exists (checked sorted perm)
  rw [ready]
  simp only [bind_ok]
  have length := sha2Plan.traces_length ticket sorted physical ready
  have limit : 0<requestedWorkers workerCount sorted.length := by
    unfold requestedWorkers
    exact Nat.lt_min.mpr ⟨positive,by omega⟩
  apply WP.spec_bind (runtime.joined _ xmss fors physical limit (length ▸ bounded_counter physical bounded workerCount) cover)
  intro heap joined
  obtain ⟨workers,live,_,reach,stopped⟩ := joined
  exact check reach live stopped

private def readback {N : Usize} (p : params.Params) (seed : ForestSeed N) (md : Slice U8)
    (sk r : Array U8 N) (addr : address.Adrs) (top : Nodes N) (hit : Option (Nodes N))
    (layers : Layers) (xmssCount base forsCount : Nat) (heap : TypedHeap N) :
    Result (Option (alloc.vec.Vec U8)) :=
  if xmssRoom : xmssCount≤Usize.max then
    if forsRoom : forsCount≤Usize.max then do
      let pair ← forestRoot seed p md addr r (tableView heap.cells base forsCount forsRoom)
      let out ← (let (sig,root) := pair;
        hypertree ⟨⟨layers.deref,0⟩,0#usize⟩ p sk seed top hit layers
          (tableView heap.cells 0 xmssCount xmssRoom) sig root)
      ok (some out)
    else fail .panic
  else fail .panic

private theorem readback_spec {N : Usize} (p : params.Params) (seed : ForestSeed N) (md : Slice U8)
    (sk r : Array U8 N) (addr : address.Adrs) (top : Nodes N) (hit : Option (Nodes N))
    (layers : Layers) (xmssCount base forsCount : Nat) (heap : TypedHeap N)
    (xRoom : xmssCount≤Usize.max) (fRoom : forsCount≤Usize.max) (post : alloc.vec.Vec U8 → Prop)
    (joined :
      (do let (sig,root) ← forestRoot seed p md addr r (tableView heap.cells base forsCount fRoom)
          hypertree ⟨⟨layers.deref,0⟩,0#usize⟩ p sk seed top hit layers
            (tableView heap.cells 0 xmssCount xRoom) sig root) ⦃ out => post out ⦄) :
    readback p seed md sk r addr top hit layers xmssCount base forsCount heap
      ⦃ out => ∀ sig, out=some sig → post sig ⦄ := by
  unfold readback
  rw [dite_eq_left xRoom,dite_eq_left fRoom]
  have composed := WP.spec_bind (k := fun out => ok (some out))
    (Pₖ := fun opt => ∀ sig, opt=some sig → post sig) joined
    (fun out good => (WP.spec_ok _).mpr (by rintro _ ⟨⟩; exact good))
  simp only [Std.bind_assoc] at composed ⊢
  convert composed using 2
  funext pair
  cases pair
  rfl

private theorem cached_xmss_room {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (seed : ForestSeed N) (hit : Option (Nodes N)) (active : Usize)
    (levels : ParallelCached.activeLayers (seed.param p) (hit.map rows)=active.val) :
    active.val*p.hp.val≤Usize.max := by
  have depth : active.val≤p.d.val := by
    rw [←levels]
    unfold ParallelCached.activeLayers
    cases seed <;> exact Nat.sub_le _ _
  have bound := Nat.mul_le_mul (depth.trans pn.valid.d_le)
    (show p.hp.val≤9 from pn.valid.hp_le)
  have max := slhdsa.cache.endtoend.usize_max_ge
  omega

private def sha2Suffix {N : Usize} (runtime : CacheRuntime N) (active workers : Usize)
    (p : params.Params) (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (addr : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32) (top : Nodes N) (hit : Option (Nodes N)) :=
  let prepare := do
    let layers ← build_layers p tree leaf
    let (digits,stride,xmss,total,cap) ← sha2Plan.inputs p md active
    let jobs ← sha2Plan.build p active cap stride (core.cmp.impls.OrdU32.min p.a 8#u32) digits.deref
    ok (layers,stride,xmss,total,jobs)
  do
    let (layers,stride,xmss,total,jobs) ← prepare
    runSorted runtime workers xmss.val total.val jobs.val (sha2Plan.ticket p layers sk seed addr stride xmss.val)
      (readback p (.sha2 seed) md sk r addr top hit layers (active.val*p.hp.val) xmss.val total.val)

def sha2RuntimeWorker {N : Usize} (runtime : CacheRuntime N) : sha2Worker N :=
  fun p md sk seed addr r tree leaf top hit =>
    cachedGuard p hit (ok runtime.available) fun q active workers =>
      sha2Suffix runtime active workers q md sk seed addr r tree leaf top hit

/-- Native pool refinement can now target the sorting and terminal-join
contracts directly. The worker's declined branch leaves the caller's serial
fallback available. -/
theorem sha2_runtime_worker {N : Usize} (runtime : CacheRuntime N) (p : params.Params)
    (pn : PN (toSlhParams p) N) (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk : Array U8 N) (seed : hash.Seed N) (validSeed : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (top : Nodes N) (hit : Option (Nodes N))
    (topOk : cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes seed.pk_seed.val)
      (p.d.val-1) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-1)).1 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes seed.pk_seed.val)
        (p.d.val-2) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-2)).1 t) :
    let P := paramsS (toSlhParams p)
    let pk := bytes seed.pk_seed.val
    let domain := adrsS (toSlhAdrs addr)
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pk domain
    let root := Spec.forsPkFromSig P fors (bytes md.val) pk domain
    sha2RuntimeWorker runtime p md sk seed addr r tree leaf top hit ⦃ out => ∀ sig, out=some sig →
      bytes sig.val=bytes r.val++fors++Spec.htSign P root (bytes sk.val) pk tree.val leaf.val ⦄ := by
  intro P pk domain fors root
  unfold sha2RuntimeWorker
  by_cases small : runtime.available<2#usize
  · rw [cachedGuard_declines p hit _ _ runtime.available rfl (.inl small)]
    simp
  obtain ⟨active,guard,levels⟩ := sha2Plan.cachedGuard_continues p pn hit runtime.available small
    (fun q active workers => sha2Suffix runtime active workers q md sk seed addr r tree leaf top hit)
  rw [guard]
  have positive : 0<runtime.available.val := by scalar_tac
  have xRoom := cached_xmss_room p pn (.sha2 seed) hit active levels.symm
  unfold sha2Suffix
  apply WP.spec_bind (sha2Plan.digest_signature p pn md digestSize sk seed validSeed addr tree leaf leafBound r
    top hit active levels.symm topOk hitOk)
  rintro ⟨layers,stride,xmss,total,jobs⟩ checked
  apply run_sorted_spec runtime _ _ _ positive
  intro sorted perm
  apply WP.spec_mono (checked sorted perm)
  rintro physical ⟨owns,bounded,finished⟩
  refine ⟨owns,bounded,?_⟩
  intro workers st reach live stopped
  exact readback_spec _ _ _ _ _ _ _ _ _ _ _ _ _ xRoom (by scalar_tac) _ (finished reach live stopped)

/-- The extracted digest dispatch now has a concrete model for both its
normal worker return and its original serial fallback. -/
theorem sha2_runtime_caller {N : Usize} (runtime : CacheRuntime N) (p : params.Params)
    (pn : PN (toSlhParams p) N) (sk pk r : Array U8 N) (digest : Slice U8)
    (top : Nodes N) (hit : Option (Nodes N)) (size : digest.length=p.m.val)
    (topOk : cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes pk.val) (p.d.val-1) 0 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes pk.val) (p.d.val-2)
        (Spec.digestTree (paramsS (toSlhParams p)) (bytes digest.val) >>> ((p.d.val-2)*p.hp.val)) t) :
    sha2Caller (sha2RuntimeWorker runtime) p sk pk r digest top hit
      ⦃ out => bytes out.val=signatureBody (paramsS (toSlhParams p)) sk pk r digest ⦄ := by
  apply sha2_dispatch (sha2RuntimeWorker runtime) p sk pk r digest top hit
  · exact slhdsa.cache.endtoend.sign_from_digest_spec p pn sk pk r digest top hit size topOk.1 topOk.2 hitOk
  intro i prepared
  have check := sha2_prepare_fips p pn pk digest size
  rw [prepared] at check
  obtain ⟨geom,seedEq,valid⟩ := (WP.spec_ok _).mp check
  obtain ⟨topTree,hitTree⟩ := prepared_cache_indices p pn digest i geom
  have leaf := geom.2.2.2.1
  have md := geom.2.2.2.2.1.1
  apply WP.spec_mono (sha2_runtime_worker runtime p pn i.md md sk i.seed valid i.address r i.tree i.leaf leaf
    top hit (by rw [topTree,seedEq]; exact topOk)
    (fun t found => by rw [hitTree,seedEq]; exact hitOk t found))
  intro opt verified out returned
  exact (verified out returned).trans (prepared_signature_body p (.sha2 i.seed) pk sk r seedEq digest i geom)

section Shake
open ShakeBatch
set_option linter.concreteInstances false
variable [machine : Machine]

private def shakeSuffix {N : Usize} (runtime : CacheRuntime N) (simd : Bool) (active workers : Usize)
    (p : params.Params) (md : Slice U8) (sk seed : Array U8 N) (addr : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32) (top : Nodes N) (hit : Option (Nodes N)) :=
  let prepare := do
    let layers ← build_layers p tree leaf
    let (digits,_,_,_,cap) ← sha2Plan.inputs p md active
    let jobs ← shakePlan.build p active cap (shakePlan.widthFor simd) (core.cmp.impls.OrdU32.min p.a 7#u32)
    ok (layers,digits,jobs)
  let base := active.val*p.hp.val
  do
    let (layers,digits,jobs) ← prepare
    runSorted runtime workers base (p.k.val*(1+p.a.val)) jobs.val (shakePlan.ticket simd p digits.deref base layers sk seed addr)
      (readback p (.shake seed) md sk r addr top hit layers base base (p.k.val*(1+p.a.val)))

def shakeRuntimeWorker {N : Usize} (runtime : CacheRuntime N) (simd : Bool) : shakeWorker N :=
  fun p md sk seed addr r tree leaf top hit =>
    cachedGuard p hit (ok runtime.available) fun q active workers =>
      shakeSuffix runtime simd active workers q md sk seed addr r tree leaf top hit

theorem shake_runtime_worker {N : Usize} (runtime : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : params.Params) (pn : PN (toSlhParams p) N) (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk seed : Array U8 N) (addr : address.Adrs) (r : Array U8 N) (tree : U64)
    (leaf : U32) (leafBound : leaf.val<2^p.hp.val) (top : Nodes N) (hit : Option (Nodes N))
    (topOk : cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes seed.val)
      (p.d.val-1) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-1)).1 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes seed.val)
        (p.d.val-2) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-2)).1 t) :
    let P := Shake.params (toSlhParams p)
    let pk := bytes seed.val
    let domain := adrsS (toSlhAdrs addr)
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pk domain
    let root := Spec.forsPkFromSig P fors (bytes md.val) pk domain
    shakeRuntimeWorker runtime simd p md sk seed addr r tree leaf top hit ⦃ out => ∀ sig, out=some sig →
      bytes sig.val=bytes r.val++fors++Spec.htSign P root (bytes sk.val) pk tree.val leaf.val ⦄ := by
  intro P pk domain fors root
  unfold shakeRuntimeWorker
  by_cases small : runtime.available<2#usize
  · rw [cachedGuard_declines p hit _ _ runtime.available rfl (.inl small)]
    simp
  obtain ⟨active,guard,levels⟩ := sha2Plan.cachedGuard_continues p pn hit runtime.available small
    (fun q active workers => shakeSuffix runtime simd active workers q md sk seed addr r tree leaf top hit)
  rw [guard]
  have positive : 0<runtime.available.val := by scalar_tac
  have sameDepth : ParallelCached.activeLayers P (hit.map rows)=active.val := levels.symm
  have xRoom := cached_xmss_room p pn (.shake seed) hit active sameDepth
  have k : p.k.val≤35 := pn.valid.k_le
  have a : p.a.val≤14 := pn.valid.a_le
  have bounded := Nat.mul_le_mul k (show 1+p.a.val≤15 by omega)
  have max := slhdsa.cache.endtoend.usize_max_ge
  have fRoom : p.k.val*(1+p.a.val)≤Usize.max := by omega
  unfold shakeSuffix
  apply WP.spec_bind (shakePlan.digest_signature simd enabled permutes p pn md digestSize sk seed addr tree leaf
    leafBound r top hit active sameDepth topOk hitOk)
  rintro ⟨layers,digits,jobs⟩ checked
  apply run_sorted_spec runtime _ _ _ positive
  intro sorted perm
  apply WP.spec_mono (checked sorted perm)
  rintro physical ⟨owns,bounded,finished⟩
  refine ⟨owns,bounded,?_⟩
  intro workers st reach live stopped
  exact readback_spec _ _ _ _ _ _ _ _ _ _ _ _ _ xRoom fRoom _ (finished reach live stopped)

theorem shake_runtime_caller {N : Usize} (runtime : CacheRuntime N) (simd : Bool)
    (enabled : 0<(shakePlan.widthFor simd).val) (permutes : simd=true → PermutationCorrect)
    (p : params.Params) (pn : PN (toSlhParams p) N) (sk pk r : Array U8 N) (digest : Slice U8)
    (top : Nodes N) (hit : Option (Nodes N)) (size : digest.length=p.m.val)
    (topOk : cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes pk.val) (p.d.val-1) 0 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes pk.val) (p.d.val-2)
        (Spec.digestTree (Shake.params (toSlhParams p)) (bytes digest.val) >>> ((p.d.val-2)*p.hp.val)) t) :
    shakeCaller (shakeRuntimeWorker runtime simd) p sk pk r digest top hit
      ⦃ out => bytes out.val=signatureBody (Shake.params (toSlhParams p)) sk pk r digest ⦄ := by
  apply shake_dispatch (shakeRuntimeWorker runtime simd) p sk pk r digest top hit
  · exact slhdsa.cache.endtoend.shake.sign_from_digest_spec p pn sk pk r digest top hit size topOk.1 topOk.2 hitOk
  intro i prepared
  have check := shake_prepare_fips p pn pk digest size
  rw [prepared] at check
  obtain ⟨geom,seedEq⟩ := (WP.spec_ok _).mp check
  obtain ⟨topTree,hitTree⟩ := prepared_cache_indices p pn digest i geom
  have leaf := geom.2.2.2.1
  have md := geom.2.2.2.2.1.1
  apply WP.spec_mono (shake_runtime_worker runtime simd enabled permutes p pn i.md md sk i.seed i.address r i.tree i.leaf
    leaf top hit (by rw [topTree,seedEq]; exact topOk)
    (fun t found => by rw [hitTree,seedEq]; exact hitOk t found))
  intro opt verified out returned
  exact (verified out returned).trans (prepared_signature_body p (.shake i.seed) pk sk r seedEq digest i geom)

end Shake
end CacheopsRust.cache.parallelSign
