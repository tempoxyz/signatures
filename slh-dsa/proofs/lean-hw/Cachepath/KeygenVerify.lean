import Cachepath.KeygenSession
import Cachepath.Precompute
import Portableplatform.Public
import Shakebatch.PortableSegmented

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.Public
open CacheopsRust.cache.generatedKeys

/-- Run the segmented portable verifier for the same hash family as key generation. -/
noncomputable def verifyGenerated {N : Usize} (family : CacheopsRust.family.HashFamily)
    (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) : Result Bool :=
  match family with
  | .Sha2 => PortableMessage.slhdsa.SegmentedApi.Program.slh.slh_verify N p m sig ctx pk
  | .Shake => PortableSegmented.SegmentedPublic.slhdsa.shake.api.verify (N := N) ⟨{}⟩ p m sig ctx pk

theorem verifyGenerated_spec {N : Usize} (family : CacheopsRust.family.HashFamily)
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N) (m sig ctx pk : Slice U8)
    (hpk : pk.length = 2*N.val) (room : Room m.length (msgSlack N.val+257)) :
    @verifyGenerated N family (toSlhParams p) m sig ctx pk ⦃ result => result =
      Spec.slhVerify (familyParams p family) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄ := by
  cases family
  · exact PortableMessage.slhdsa.SegmentedApi.verify_spec _ hp m sig ctx pk hpk room
  · exact PortableSegmented.SegmentedPublic.slhdsa.Shake.api_verify_spec (vsp := ⟨{}⟩) _ hp m sig ctx pk hpk room

abbrev CachedReadSigner (N : Usize) := CacheopsRust.params.Params → CacheopsRust.cache.TopTreeCache N →
  Slice U8 → Slice U8 → Slice U8 → Array U8 N → Result (Option (alloc.vec.Vec U8))

def CachedReadSignerCorrect {N : Usize} (sign : CachedReadSigner N) : Prop :=
  ∀ (p : CacheopsRust.params.Params), PN (toSlhParams p) N →
    ∀ (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N),
      sk.length=4*N.val → (c.family=.Sha2 → Room m.length (msgSlack N.val+257)) →
      Spec.KeyOk (familyParams p c.family) (bytes sk.val) →
      CacheValid c (familyParams p c.family) (Spec.block (familyParams p c.family) (bytes sk.val) 0)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) →
      sign p c m ctx sk rnd ⦃ out => out.map (fun sig => bytes sig.val) =
        Spec.slhSign (familyParams p c.family) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val) ⦄

abbrev CachedVerifier (N : Usize) := CacheopsRust.family.HashFamily → CacheopsRust.params.Params →
  Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Bool

def CachedVerifierCorrect {N : Usize} (verify : CachedVerifier N) : Prop :=
  ∀ (family : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params), PN (toSlhParams p) N →
    ∀ (m sig ctx pk : Slice U8), pk.length=2*N.val → Room m.length (msgSlack N.val+257) →
      verify family p m sig ctx pk ⦃ out => out =
        Spec.slhVerify (familyParams p family) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄

noncomputable def portableCachedVerifier (N : Usize) : CachedVerifier N :=
  fun family p => @verifyGenerated N family (toSlhParams p)

theorem portableCachedVerifier_correct (N : Usize) : CachedVerifierCorrect (portableCachedVerifier N) :=
  verifyGenerated_spec

set_option maxHeartbeats 2000000 in
theorem keygen_sign_verify_with (eager : Bool) {N : Usize} [b : Builders N]
    (signer : CachedReadSigner N) (signerCorrect : CachedReadSignerCorrect signer)
    (verify : CachedVerifier N) (verifyCorrect : CachedVerifierCorrect verify)
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N)
    (sha2 : family=.Sha2 → CacheopsRust.cache.constructor.TreeKernel b.sha2 (familyParams p family))
    (shake : family=.Shake → CacheopsRust.cache.constructor.TreeKernel b.shake (familyParams p family))
    (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val) (ps : pk.length = 2*N.val)
    (short : ctx.length ≤ 255) (room : Room m.length (msgSlack N.val+257)) :
    (do let (c,secret,pub) ← keygen N b.sha2 b.shake family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let c ← if eager then cache.TopTreeCache.precompute_layer_d2 c p secret else ok c
            let sig ← signer p c m ctx secret rnd
            match sig with
            | none => ok false
            | some signature => verify family p m signature.deref ctx pub) = ok true := by
  have hn : (familyParams p family).n = N.val := by cases family <;> exact hp.n
  have hd : p.d.val = (familyParams p family).d := by cases family <;> rfl
  have ht : p.hp.val = (familyParams p family).hp := by cases family <;> rfl
  have pv := familyParams_valid p hp family
  obtain ⟨⟨_,secret,pub⟩,gen,c,rfl,g⟩ := spec_imp_exists (keygen_spec b.sha2 b.shake family p _ hp.n_eq.symm hn hd ht pv
    sha2 shake seeds sk pk ss ks ps)
  have hf := g.familyEq
  have prepare : (if eager then @cache.TopTreeCache.precompute_layer_d2 N b c p secret else ok c) ⦃ c' =>
      c'.family = family ∧ CacheValid c' (familyParams p family)
        (Spec.block (familyParams p family) (bytes secret.val) 0)
        (Spec.block (familyParams p family) (bytes secret.val) 2) ⦄ := by
    cases eager
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; exact ⟨hf,g.valid⟩
    · apply WP.spec_mono (@precompute_spec N b p hp c secret g.secretLength (hf ▸ g.wellFormed)
          (hf ▸ g.valid) (by intro eq; rw [hf]; exact sha2 (hf.symm.trans eq))
          (by intro eq; rw [hf]; exact shake (hf.symm.trans eq)))
      rintro next ⟨valid,tag,_⟩
      exact ⟨tag.trans hf,hf ▸ valid⟩
  obtain ⟨warm,prepared,tag,valid⟩ := spec_imp_exists prepare
  obtain ⟨sig,sign,signBytes⟩ := spec_imp_exists (signerCorrect p hp warm m ctx secret rnd
    g.secretLength (fun _ => room) (tag ▸ g.wellFormed) (tag ▸ valid))
  rw [tag] at signBytes
  have size : (bytes ctx.val).length ≤ 255 := by simpa [bytes] using short
  obtain ⟨expected,produced,accept⟩ := Spec.slh_complete _ pv (bytes m.val) (bytes ctx.val) (bytes secret.val)
    (bytes rnd.val) size g.wellFormed
  rw [produced] at signBytes
  cases sig with
  | none => contradiction
  | some sig =>
    have eq : bytes sig.val = expected := Option.some.inj signBytes
    obtain ⟨result,verified,hr⟩ := spec_imp_exists (verifyCorrect family p hp m sig.deref ctx pub g.publicLength room)
    rw [vec_deref_val,eq,g.publicKey,accept] at hr
    simp only [gen,bind_ok,uncurry,prepared,sign,verified,hr]

theorem keygen_sign_verify_with_precompute (eager : Bool) {N : Usize}
    [dispatch : Closed.Backend] [Closed.DispatchCorrect dispatch N] [builder : slhdsa.cache.builder.nativeShake.Backend]
    (correct : slhdsa.cache.builder.nativeShake.Correct builder N) (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N)
    (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val) (ps : pk.length = 2*N.val)
    (short : ctx.length ≤ 255) (room : Room m.length (msgSlack N.val+257)) :
    (do let (c,secret,pub) ← keygen N slhdsa.cache.sha2_ops.build_xmss_tree
          (@slhdsa.cache.builder.nativeShake.build_xmss_tree builder N) family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let c ← if eager then (@cache.TopTreeCache.precompute_layer_d2 N
              (@extractedBuilders N builder) c p secret) else ok c
            let sig ← @cache.sign_cached dispatch N p m ctx secret rnd c
            match sig with
            | none => ok false
            | some signature => @verifyGenerated N family (toSlhParams p) m signature.deref ctx pub) = ok true :=
  @keygen_sign_verify_with eager N (@extractedBuilders N builder)
    (fun p c m ctx sk rnd => @cache.sign_cached dispatch N p m ctx sk rnd c) (fun p h c => sign_cached_spec p h c)
    (portableCachedVerifier N) (portableCachedVerifier_correct N)
    p hp family seeds sk pk m ctx rnd (by rintro rfl; exact slhdsa.cache.builder.sha2_kernel _ hp)
    (by rintro rfl; exact @slhdsa.cache.builder.nativeShake.kernel N builder correct _ hp)
    ss ks ps short room

/-- The scalar cache path can use the verifier supplied by the target's
source replay for both hash families. -/
theorem scalar_keygen_sign_verify_using (eager : Bool) {N : Usize}
    (verify : CachedVerifier N) (correct : CachedVerifierCorrect verify)
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N)
    (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val) (ps : pk.length = 2*N.val)
    (short : ctx.length ≤ 255) (room : Room m.length (msgSlack N.val+257)) :
    (do let (c,secret,pub) ← keygen N slhdsa.cache.sha2_ops.build_xmss_tree
          (@slhdsa.cache.builder.nativeShake.build_xmss_tree slhdsa.cache.builder.nativeShake.scalar N) family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let c ← if eager then (@cache.TopTreeCache.precompute_layer_d2 N
              (@extractedBuilders N slhdsa.cache.builder.nativeShake.scalar) c p secret) else ok c
            let sig ← @cache.sign_cached Closed.scalar N p m ctx secret rnd c
            match sig with
            | none => ok false
            | some signature => verify family p m signature.deref ctx pub) = ok true :=
  @keygen_sign_verify_with eager N (@extractedBuilders N slhdsa.cache.builder.nativeShake.scalar)
    (fun p c m ctx sk rnd => @cache.sign_cached Closed.scalar N p m ctx sk rnd c)
    (fun p h c => sign_cached_spec p h c) verify correct p hp family seeds sk pk m ctx rnd
    (by rintro rfl; exact slhdsa.cache.builder.sha2_kernel _ hp)
    (by
      rintro rfl
      exact @slhdsa.cache.builder.nativeShake.kernel N slhdsa.cache.builder.nativeShake.scalar
        (slhdsa.cache.builder.nativeShake.scalar_correct N) _ hp) ss ks ps short room

theorem scalar_keygen_sign_verify_with_precompute (eager : Bool) {N : Usize}
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N)
    (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val) (ps : pk.length = 2*N.val)
    (short : ctx.length ≤ 255) (room : Room m.length (msgSlack N.val+257)) :
    (do let (c,secret,pub) ← keygen N slhdsa.cache.sha2_ops.build_xmss_tree
          (@slhdsa.cache.builder.nativeShake.build_xmss_tree slhdsa.cache.builder.nativeShake.scalar N) family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let c ← if eager then (@cache.TopTreeCache.precompute_layer_d2 N
              (@extractedBuilders N slhdsa.cache.builder.nativeShake.scalar) c p secret) else ok c
            let sig ← @cache.sign_cached Closed.scalar N p m ctx secret rnd c
            match sig with
            | none => ok false
            | some signature => @verifyGenerated N family (toSlhParams p) m signature.deref ctx pub) = ok true :=
  scalar_keygen_sign_verify_using eager (portableCachedVerifier N) (portableCachedVerifier_correct N)
    p hp family seeds sk pk m ctx rnd ss ks ps short room

theorem scalar_keygen_sign_verify {N : Usize} (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (seeds sk pk m ctx : Slice U8) (rnd : Array U8 N)
    (ss : seeds.length = 3*N.val) (ks : sk.length = 4*N.val) (ps : pk.length = 2*N.val)
    (short : ctx.length ≤ 255) (room : Room m.length (msgSlack N.val+257)) :
    (do let (c,secret,pub) ← keygen N slhdsa.cache.sha2_ops.build_xmss_tree
          (@slhdsa.cache.builder.nativeShake.build_xmss_tree slhdsa.cache.builder.nativeShake.scalar N) family p seeds sk pk
        match c with
        | none => ok false
        | some c => do
            let sig ← @cache.sign_cached Closed.scalar N p m ctx secret rnd c
            match sig with
            | none => ok false
            | some signature => @verifyGenerated N family (toSlhParams p) m signature.deref ctx pub) = ok true :=
  by simpa only [Bool.false_eq_true, ite_false, bind_ok] using scalar_keygen_sign_verify_with_precompute false p hp family seeds sk pk m ctx rnd ss ks ps short room

end CacheopsRust.Public
