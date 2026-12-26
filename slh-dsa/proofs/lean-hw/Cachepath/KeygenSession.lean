import Cachepath.Keygen

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.Public
open CacheopsRust.cache.generatedKeys
set_option linter.concreteInstances false

theorem familyParams_valid {N : Usize} (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) : (familyParams p family).Valid := by
  have hv := hp.valid
  cases family
  · exact hv
  · cases hv; constructor <;> assumption

private def generatedSessionCore {N : Usize} [b : Builders N]
    (run : Slice U8 → CacheopsRust.cache.TopTreeCache N → List (Request N) →
      Result (List (Option (alloc.vec.Vec U8)) × CacheopsRust.cache.TopTreeCache N))
    (family : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params)
    (seeds sk pk : Slice U8) (capacity : Usize) (qs : List (Request N)) :
    Result (Option (Slice U8 × Slice U8 × List (Option (alloc.vec.Vec U8)) × CacheopsRust.cache.TopTreeCache N)) := do
  let (c,secret,pub) ← keygen N b.sha2 b.shake family p seeds sk pk
  match c with
  | none => ok none
  | some c => do
    let next ← CacheopsRust.cache.TopTreeCache.with_layer_d2_capacity c capacity
    let (sigs,last) ← run secret next qs
    ok (some (secret,pub,sigs,last))

/-- Outputs include both generated key buffers and every signature returned to the caller. -/
def generatedSession {N : Usize} [Closed.Backend] [Builders N]
    (family : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params)
    (seeds sk pk : Slice U8) (capacity : Usize) (qs : List (Request N)) :=
  generatedSessionCore (runRequests p) family p seeds sk pk capacity qs

def generatedSessionWith {N : Usize} [Builders N] (sign : DigestSigner N)
    (family : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params)
    (seeds sk pk : Slice U8) (capacity : Usize) (qs : List (Request N)) :=
  generatedSessionCore (runRequestsWith sign p) family p seeds sk pk capacity qs

def generatedSessionPost {N : Usize} (P : Spec.Params) (family : CacheopsRust.family.HashFamily)
    (seeds : Slice U8) (capacity : Usize) (qs : List (Request N))
    (out : Option (Slice U8 × Slice U8 × List (Option (alloc.vec.Vec U8)) × CacheopsRust.cache.TopTreeCache N)) :=
  match out with
  | none => False
  | some (sk,pk,sigs,last) =>
  (bytes sk.val,bytes pk.val) = specKeys P seeds ∧
  sigs.map (fun (v : Option (alloc.vec.Vec U8)) => v.map fun (sig : alloc.vec.Vec U8) => bytes sig.val) = qs.map (fun (q : Request N) =>
    let secret := (specKeys P seeds).1
    Spec.slhSign P (bytes q.message.val) (bytes q.context.val) secret
      (q.randomness.elim (Spec.block P secret 2) fun r => bytes r.val)) ∧
  last.family = family ∧ last.layer_d2_capacity = capacity ∧
  CacheValid last P (Spec.block P (specKeys P seeds).1 0) (Spec.block P (specKeys P seeds).1 2)

set_option maxHeartbeats 2000000 in
private theorem generatedSessionCore_spec {N : Usize} [b : Builders N]
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N) (family : CacheopsRust.family.HashFamily)
    (sha2 : family = .Sha2 → CacheopsRust.cache.constructor.TreeKernel b.sha2 (familyParams p family))
    (shake : family = .Shake → CacheopsRust.cache.constructor.TreeKernel b.shake (familyParams p family))
    (seeds sk pk : Slice U8) (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val)
    (ps : pk.length = 2*N.val) (capacity : Usize) (qs : List (Request N))
    (run : Slice U8 → CacheopsRust.cache.TopTreeCache N → List (Request N) →
      Result (List (Option (alloc.vec.Vec U8)) × CacheopsRust.cache.TopTreeCache N))
    (run_spec : BuildersCorrect (N:=N) p family →
      ∀ secret : Slice U8, secret.length=4*N.val →
      Spec.KeyOk (familyParams p family) (bytes secret.val) →
      ∀ next : CacheopsRust.cache.TopTreeCache N, next.family=family →
      CacheValid next (familyParams p family) (Spec.block (familyParams p family) (bytes secret.val) 0)
        (Spec.block (familyParams p family) (bytes secret.val) 2) →
      run secret next qs ⦃ out =>
        out.1.map (fun v => v.map fun sig => bytes sig.val) = qs.map (requestSpec (familyParams p family) secret) ∧
        out.2.family=family ∧ out.2.layer_d2_capacity=next.layer_d2_capacity ∧
        CacheValid out.2 (familyParams p family) (Spec.block (familyParams p family) (bytes secret.val) 0)
          (Spec.block (familyParams p family) (bytes secret.val) 2) ⦄) :
    generatedSessionCore run family p seeds sk pk capacity qs ⦃ out =>
      generatedSessionPost (familyParams p family) family seeds capacity qs out ⦄ := by
  have hn : (familyParams p family).n = N.val := by cases family <;> exact hp.n
  have hd : p.d.val = (familyParams p family).d := by cases family <;> rfl
  have ht : p.hp.val = (familyParams p family).hp := by cases family <;> rfl
  have pv := familyParams_valid p hp family
  have build : BuildersCorrect (N:=N) p family := by
    intro s k idx layer eq
    cases h : family with
    | Sha2 => simpa only [h,eq] using sha2 h p.hp layer idx s k ht
    | Shake => simpa only [h,eq] using shake h p.hp layer idx s k ht
  obtain ⟨⟨_,secret,pub⟩,gen,c,rfl,g⟩ := spec_imp_exists (keygen_spec b.sha2 b.shake family p _
    hp.n_eq.symm hn hd ht pv sha2 shake seeds sk pk ss ks ps)
  obtain ⟨next,configure,va,cap,_⟩ := spec_imp_exists (with_capacity_preserves_valid g.valid capacity)
  have hf : next.family = family := by
    unfold CacheopsRust.cache.TopTreeCache.with_layer_d2_capacity CacheopsRust.cache.TopTreeCache.set_layer_d2_capacity at configure
    dsimp only at configure
    split at configure <;> simp [alloc.vec.Vec.truncate,bind_ok] at configure <;> subst next <;> exact g.familyEq
  obtain ⟨⟨sigs,last⟩,signed,sg,lastFamily,lastCap,lastValid⟩ :=
    spec_imp_exists (run_spec build secret g.secretLength g.wellFormed next hf va)
  simp only [generatedSessionCore,gen,configure,signed,bind_ok,uncurry,WP.spec_ok,generatedSessionPost]
  have keyEq : bytes secret.val = (specKeys (familyParams p family) seeds).1 := congrArg Prod.fst g.keys
  refine ⟨g.keys,?_,lastFamily,lastCap.trans cap,?_⟩ <;> rw [← keyEq]
  · exact sg
  · exact lastValid

theorem keygen_then_sign_many {N : Usize} [backend : Closed.Backend] [Closed.DispatchCorrect backend N] [b : Builders N]
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N) (family : CacheopsRust.family.HashFamily)
    (sha2 : family = .Sha2 → CacheopsRust.cache.constructor.TreeKernel b.sha2 (familyParams p family))
    (shake : family = .Shake → CacheopsRust.cache.constructor.TreeKernel b.shake (familyParams p family))
    (seeds sk pk : Slice U8) (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val)
    (ps : pk.length = 2*N.val) (capacity : Usize) (qs : List (Request N))
    (room : ∀ q ∈ qs, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) :
    generatedSession family p seeds sk pk capacity qs ⦃ out => generatedSessionPost (familyParams p family) family seeds capacity qs out ⦄ :=
  generatedSessionCore_spec p hp family sha2 shake seeds sk pk ss ks ps capacity qs (runRequests p)
    (fun build secret size key next hf valid => runRequests_spec p hp family build secret size key next hf valid qs room)

theorem keygen_then_sign_many_with {N : Usize} [b : Builders N]
    (sign : DigestSigner N) (correct : DigestSignerCorrect sign)
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N) (family : CacheopsRust.family.HashFamily)
    (sha2 : family = .Sha2 → CacheopsRust.cache.constructor.TreeKernel b.sha2 (familyParams p family))
    (shake : family = .Shake → CacheopsRust.cache.constructor.TreeKernel b.shake (familyParams p family))
    (seeds sk pk : Slice U8) (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val)
    (ps : pk.length = 2*N.val) (capacity : Usize) (qs : List (Request N))
    (room : ∀ q ∈ qs, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) :
    generatedSessionWith sign family p seeds sk pk capacity qs ⦃ out => generatedSessionPost (familyParams p family) family seeds capacity qs out ⦄ :=
  generatedSessionCore_spec p hp family sha2 shake seeds sk pk ss ks ps capacity qs (runRequestsWith sign p)
    (fun build secret size key next hf valid =>
      runRequestsWith_spec sign correct p hp family build secret size key next hf valid qs room)

/-- On the portable scalar backend no tree, feature-dispatch, cache-validity, or well-formed-key hypothesis is needed. -/
theorem scalar_keygen_then_sign_many {N : Usize} (p : CacheopsRust.params.Params)
    (hp : PN (toSlhParams p) N) (family : CacheopsRust.family.HashFamily)
    (seeds sk pk : Slice U8) (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val)
    (ps : pk.length = 2*N.val) (capacity : Usize) (qs : List (Request N))
    (room : ∀ q ∈ qs, family = .Sha2 → Room q.message.length (msgSlack N.val+257)) :
    @generatedSession N Closed.scalar (@extractedBuilders N slhdsa.cache.builder.nativeShake.scalar)
      family p seeds sk pk capacity qs ⦃ out => generatedSessionPost (familyParams p family) family seeds capacity qs out ⦄ := by
  apply @keygen_then_sign_many N Closed.scalar _ (@extractedBuilders N slhdsa.cache.builder.nativeShake.scalar) p hp
  · rintro rfl; exact slhdsa.cache.builder.sha2_kernel _ hp
  · rintro rfl; exact @slhdsa.cache.builder.nativeShake.kernel N slhdsa.cache.builder.nativeShake.scalar (slhdsa.cache.builder.nativeShake.scalar_correct N) _ hp
  all_goals assumption

end CacheopsRust.Public
