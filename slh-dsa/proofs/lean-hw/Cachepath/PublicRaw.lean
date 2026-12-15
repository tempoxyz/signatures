import Cachepath.PublicMut
import Slhdsa.Proofs.ShakeHash

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.Public
set_option linter.concreteInstances false

def rawDigest {N : Usize} (family : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params)
    (prf seed root rnd : Array U8 N) (message : Slice U8) : Result (Array U8 N × alloc.vec.Vec U8) :=
  match family with
  | .Sha2 => do
    let r ← slhdsa.hash.prf_msg prf rnd message
    let digest ← slhdsa.hash.h_msg (toSlhParams p) r seed root message
    ok (r,digest)
  | .Shake => do
    let r ← slhdsa.shake.hash.prf_msg prf rnd message
    let digest ← slhdsa.shake.hash.h_msg (toSlhParams p) r seed root message
    ok (r,digest)

theorem raw_digest_spec {N : Usize} (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (family : CacheopsRust.family.HashFamily) (prf seed root rnd : Array U8 N) (m : Slice U8)
    (room : family=.Sha2 → Room m.length (msgSlack N.val)) :
    rawDigest family p prf seed root rnd m ⦃ out =>
      bytes out.1.val = Spec.PRFmsg (familyParams p family) (bytes prf.val) (bytes rnd.val) (bytes m.val) ∧
      bytes out.2.val = Spec.Hmsg (familyParams p family) (bytes out.1.val) (bytes seed.val) (bytes root.val) (bytes m.val) ∧
      out.2.length=p.m.val ⦄ := by
  cases family
  · unfold rawDigest
    step with prf_msg_spec _ pn.n pn.nok prf rnd m (room rfl)
    step with h_msg_spec _ pn.valid pn.n_eq _ seed root m (room rfl)
    exact ⟨by assumption,by assumption,by assumption⟩
  · unfold rawDigest familyParams
    step with Shake.prf_msg_spec prf rnd m as ⟨r,hr⟩
    step with Shake.h_msg_spec (toSlhParams p) r seed root m as ⟨digest,hd⟩
    have size := congrArg List.length hd
    refine ⟨?_,?_,by simpa only [bytes_length,Spec.shake256_length] using size⟩
    · simpa [Spec.PRFmsg,Shake.params,← pn.n_eq] using hr
    · simpa [Spec.Hmsg,Shake.params] using hd

abbrev RawLayerLookup (N : Usize) := CacheopsRust.cache.TopTreeCache N → CacheopsRust.params.Params →
  Array U8 N → Array U8 N → Slice U8 →
  Result (Option (Slice (Array U8 N)) × CacheopsRust.cache.TopTreeCache N)

def readRawLayer {N : Usize} : RawLayerLookup N := fun c p _ _ digest => do
  let hit ← cache.TopTreeCache.lookup_digest_layer c p digest
  ok (hit,c)

def updateRawLayer {N : Usize} [Builders N] : RawLayerLookup N := fun c p k seed digest => do
  let idx ← CacheopsRust.cache.TopTreeCache.layer_d2_tree_index N p digest
  let (found,next) ← cache.TopTreeCache.lookup_or_populate_d2 c p k seed idx
  let hit ← if core.option.Option.is_some found then CacheopsRust.cache.TopTreeCache.lookup_d2 next idx else ok none
  ok (hit,next)

def RawLayerCorrect {N : Usize} (lookup : RawLayerLookup N) (p : CacheopsRust.params.Params)
    (c : CacheopsRust.cache.TopTreeCache N) : Prop :=
  ∀ (k seed : Array U8 N) (digest : Slice U8), digest.length=p.m.val →
    CacheValid c (familyParams p c.family) (bytes k.val) (bytes seed.val) →
    lookup c p k seed digest ⦃ (hit,next) =>
      next.family=c.family ∧ next.layer_d2_capacity=c.layer_d2_capacity ∧
      CacheValid next (familyParams p c.family) (bytes k.val) (bytes seed.val) ∧
      optionalLayer p next k seed digest hit ⦄

theorem read_raw_layer_spec {N : Usize} (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) : RawLayerCorrect readRawLayer p c := by
  intro k seed digest size cached
  unfold readRawLayer
  apply WP.spec_bind (layer_lookup p pn c k seed digest size cached)
  intro hit rows
  exact (WP.spec_ok _).mpr ⟨rfl,rfl,cached,rows⟩

theorem update_raw_layer_spec {N : Usize} [b : Builders N] (p : CacheopsRust.params.Params)
    (pn : PN (toSlhParams p) N) (c : CacheopsRust.cache.TopTreeCache N)
    (builds : BuildersCorrect (N:=N) p c.family) : RawLayerCorrect updateRawLayer p c := by
  intro k seed digest size cached
  unfold updateRawLayer
  let* ⟨idx,index⟩ ← layer_d2_tree_index_spec N p digest pn.valid size
  have depth : p.d.val=(familyParams p c.family).d := by cases c.family <;> rfl
  have shift : p.hp.val<Usize.numBits := by
    have height : p.hp.val≤9 := pn.valid.hp_le
    rcases System.Platform.numBits_eq with w | w <;> simp [Usize.numBits,w] <;> omega
  obtain ⟨⟨found,next⟩,updated,valid,family,cap,_,_⟩ := spec_imp_exists
    (CacheopsRust.cache.mutation.lookup_or_populate_safe b.sha2 b.shake c p _ k seed idx cached depth shift
      (fun h => by simpa only [h] using builds k seed idx) (fun h => by simpa only [h] using builds k seed idx))
  change cache.TopTreeCache.lookup_or_populate_d2 c p k seed idx=ok (found,next) at updated
  rw [updated,bind_ok]
  simp only [uncurry]
  have selected : (if core.option.Option.is_some found then CacheopsRust.cache.TopTreeCache.lookup_d2 next idx else ok none)
      ⦃ hit => optionalLayer p next k seed digest hit ⦄ := by
    split
    · let* ⟨hit,rows⟩ ← lookup_d2_spec (family ▸ valid) idx
      intro tree eq
      rw [eq] at rows
      cases hf : next.family <;> simp only [hf,familyParams,index] at rows ⊢ <;> exact rows
    · simp [optionalLayer]
  exact WP.spec_bind selected (fun hit rows => (WP.spec_ok _).mpr ⟨family,cap,valid,rows⟩)

def signRawWith {N : Usize} (sign : DigestSigner N) (lookup : RawLayerLookup N)
    (p : CacheopsRust.params.Params) (c : CacheopsRust.cache.TopTreeCache N)
    (m sk : Slice U8) (rnd : Array U8 N) := do
  cache.TopTreeCache.assert_compatible c p sk
  let k ← slhdsa.util.block N sk 0#usize
  let prf ← slhdsa.util.block N sk 1#usize
  let seed ← slhdsa.util.block N sk 2#usize
  let root ← slhdsa.util.block N sk 3#usize
  let (r,digest) ← rawDigest c.family p prf seed root rnd m
  let (hit,next) ← lookup c p k seed digest.deref
  let sig ← sign next.family p k seed r digest.deref next.top_tree.deref hit
  ok (sig,next)

/-- Cached Algorithm 19 signs the caller's raw bytes and preserves the cache
invariant for either the read-only or updating layer lookup. -/
theorem sign_raw_with_spec {N : Usize} (sign : DigestSigner N) (correct : DigestSignerCorrect sign)
    (lookup : RawLayerLookup N) (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (lookupCorrect : RawLayerCorrect lookup p c)
    (m sk : Slice U8) (rnd : Array U8 N) (size : sk.length=4*N.val)
    (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (cache : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    signRawWith sign lookup p c m sk rnd ⦃ out =>
      bytes out.1.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ∧
      out.2.family=c.family ∧ out.2.layer_d2_capacity=c.layer_d2_capacity ∧
      CacheValid out.2 (familyParams p c.family) (Spec.block (familyParams p c.family) (bytes sk.val) 0)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) ⦄ := by
  simp only [signRawWith,compatible p pn c sk size key cache,bind_ok]
  let* ⟨k,hk⟩ ← block_spec
  let* ⟨prf,hprf⟩ ← block_spec
  let* ⟨seed,hseed⟩ ← block_spec
  let* ⟨root,hroot⟩ ← block_spec
  have block (v : Array U8 N) (i : Nat) (read : v.val=(sk.val.drop (i*N.val)).take N.val) :
      bytes v.val=Spec.block (familyParams p c.family) (bytes sk.val) i := by
    cases c.family <;> exact bytes_block_N _ pn _ _ _ read
  have b0 := block k 0 hk
  have b1 := block prf 1 hprf
  have b2 := block seed 2 hseed
  have b3 := block root 3 hroot
  have valid : CacheValid c (familyParams p c.family) (bytes k.val) (bytes seed.val) := by rwa [b0,b2]
  obtain ⟨⟨r,digest⟩,raw,hr,hd,len⟩ := spec_imp_exists (raw_digest_spec p pn c.family prf seed root rnd m room)
  rw [raw]
  simp only [bind_tc_eq,bind_ok,uncurry]
  have length : digest.deref.length=p.m.val := by rwa [vec_deref_length]
  obtain ⟨⟨hit,next⟩,selected,family,cap,cached,layer⟩ := spec_imp_exists (lookupCorrect k seed digest.deref length valid)
  rw [selected]
  simp only [bind_tc_eq,bind_ok,uncurry] at family cap cached layer ⊢
  step with correct p pn next k seed r digest.deref hit (family ▸ cached) layer length as ⟨sig,value⟩
  rw [family] at value
  refine ⟨?_,family,cap,by rwa [b0,b2] at cached⟩
  simpa only [digestBody,Spec.slhSignInternal,b0,b1,b2,b3,hr,vec_deref_val,hd] using value

end CacheopsRust.Public
