import Cachepath.PublicRaw

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.Public

def cache.sha2_ops.internal_digest
  {N : Std.Usize} (p : params.Params) (sk_prf : Array Std.U8 N)
  (pk_seed : Array Std.U8 N) (pk_root : Array Std.U8 N)
  (addrnd : Array Std.U8 N) (m : Slice Std.U8) :
  Result ((Array Std.U8 N) × (alloc.vec.Vec Std.U8))
  := do
  let r ← hash.prf_msg sk_prf addrnd m
  let digest ← hash.h_msg p r pk_seed pk_root m
  ok (r, digest)

def cache.shake_ops.internal_digest
  {N : Std.Usize} (p : params.Params) (sk_prf : Array Std.U8 N)
  (pk_seed : Array Std.U8 N) (pk_root : Array Std.U8 N)
  (addrnd : Array Std.U8 N) (m : Slice Std.U8) :
  Result ((Array Std.U8 N) × (alloc.vec.Vec Std.U8))
  := do
  let prf ← shake256.Sponge.new
  let s ← lift (Array.to_slice sk_prf)
  let prf1 ← shake256.Sponge.absorb prf s
  let s1 ← lift (Array.to_slice addrnd)
  let prf2 ← shake256.Sponge.absorb prf1 s1
  let prf3 ← shake256.Sponge.absorb prf2 m
  let r ← cache.shake_ops.digest N prf3
  let s2 ← lift (Array.to_slice r)
  let h ← shake256.Sponge.absorb prf s2
  let s3 ← lift (Array.to_slice pk_seed)
  let h1 ← shake256.Sponge.absorb h s3
  let s4 ← lift (Array.to_slice pk_root)
  let h2 ← shake256.Sponge.absorb h1 s4
  let h3 ← shake256.Sponge.absorb h2 m
  let d ← alloc.vec.from_elem core.clone.CloneU8 0#u8 p.m
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut d)
  let s6 ← shake256.Sponge.finish h3 s5
  let d1 := deref_mut_back s6
  ok (r, d1)

def cache.TopTreeCache.sign_internal
  {N : Std.Usize} (sign : DigestSigner N) (self : cache.TopTreeCache N) (p : params.Params)
  (m : Slice Std.U8) (sk : Slice Std.U8) (addrnd : Array Std.U8 N) :
  Result (alloc.vec.Vec Std.U8)
  := do
  cache.TopTreeCache.assert_compatible self p sk
  let sk_seed ← util.block N sk 0#usize
  let sk_prf ← util.block N sk 1#usize
  let pk_seed ← util.block N sk 2#usize
  let pk_root ← util.block N sk 3#usize
  let (hf, (r, digest)) ←
    match self.family with
    | family.HashFamily.Sha2 =>
      do
      let p1 ←
        cache.sha2_ops.internal_digest p sk_prf pk_seed pk_root addrnd m
      ok (family.HashFamily.Sha2, p1)
    | family.HashFamily.Shake =>
      do
      let p1 ←
        cache.shake_ops.internal_digest p sk_prf pk_seed pk_root addrnd m
      ok (family.HashFamily.Shake, p1)
  let s := alloc.vec.Vec.deref digest
  let d2_hit ←
    cache.TopTreeCache.lookup_digest_layer { self with family := hf } p s
  match hf with
  | family.HashFamily.Sha2 =>
    let s1 := alloc.vec.Vec.deref digest
    let s2 := alloc.vec.Vec.deref self.top_tree
    sign .Sha2 p sk_seed pk_seed r s1 s2 d2_hit
  | family.HashFamily.Shake =>
    let s1 := alloc.vec.Vec.deref digest
    let s2 := alloc.vec.Vec.deref self.top_tree
    sign .Shake p sk_seed pk_seed r s1 s2 d2_hit

def cache.TopTreeCache.sign_internal_mut
  {N : Std.Usize} [Builders N] (sign : DigestSigner N) (self : cache.TopTreeCache N) (p : params.Params)
  (m : Slice Std.U8) (sk : Slice Std.U8) (addrnd : Array Std.U8 N) :
  Result ((alloc.vec.Vec Std.U8) × (cache.TopTreeCache N))
  := do
  cache.TopTreeCache.assert_compatible self p sk
  let sk_seed ← util.block N sk 0#usize
  let sk_prf ← util.block N sk 1#usize
  let pk_seed ← util.block N sk 2#usize
  let pk_root ← util.block N sk 3#usize
  let (hf, (r, digest)) ←
    match self.family with
    | family.HashFamily.Sha2 =>
      do
      let p1 ←
        cache.sha2_ops.internal_digest p sk_prf pk_seed pk_root addrnd m
      ok (family.HashFamily.Sha2, p1)
    | family.HashFamily.Shake =>
      do
      let p1 ←
        cache.shake_ops.internal_digest p sk_prf pk_seed pk_root addrnd m
      ok (family.HashFamily.Shake, p1)
  let s := alloc.vec.Vec.deref digest
  let tree_d2 ← cache.TopTreeCache.layer_d2_tree_index N p s
  let (o, self1) ←
    CacheopsRust.Public.cache.TopTreeCache.lookup_or_populate_d2 { self with family := hf } p
      sk_seed pk_seed tree_d2
  let has_d2 := core.option.Option.is_some o
  let d2_hit ←
    if has_d2
    then cache.TopTreeCache.lookup_d2 self1 tree_d2
    else ok none
  match self1.family with
  | family.HashFamily.Sha2 =>
    let s1 := alloc.vec.Vec.deref digest
    let s2 := alloc.vec.Vec.deref self1.top_tree
    let v ← sign .Sha2 p sk_seed pk_seed r s1 s2 d2_hit
    ok (v, self1)
  | family.HashFamily.Shake =>
    let s1 := alloc.vec.Vec.deref digest
    let s2 := alloc.vec.Vec.deref self1.top_tree
    let v ← sign .Shake p sk_seed pk_seed r s1 s2 d2_hit
    ok (v, self1)

private theorem rawDigest_eq {N : Usize} (f : CacheopsRust.family.HashFamily) (p : CacheopsRust.params.Params)
    (prf seed root rnd : Array U8 N) (m : Slice U8) :
    rawDigest f p prf seed root rnd m =
    match f with
    | .Sha2 => cache.sha2_ops.internal_digest p prf seed root rnd m
    | .Shake => cache.shake_ops.internal_digest p prf seed root rnd m := by
  cases f
  · rfl
  · simp only [rawDigest,cache.shake_ops.internal_digest,slhdsa.shake.hash.prf_msg,
      slhdsa.shake.hash.h_msg,slhdsa.shake.hash.digest,CacheopsRust.cache.shake_ops.digest,
      shake256.Sponge.new,slhdsa.shake256.Sponge.new,lift,Std.bind_assoc,bind_ok,
      alloc.vec.Vec.deref_mut,Array.to_slice_mut,uncurry]

private theorem raw_read_flow {N : Usize} (sign : DigestSigner N) (p : CacheopsRust.params.Params)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N) :
    cache.TopTreeCache.sign_internal sign c p m sk rnd =
      (do let out ← signRawWith sign readRawLayer p c m sk rnd; ok out.1) := by
  cases c with
  | mk family h d s t l cap =>
    cases family <;> simp only [cache.TopTreeCache.sign_internal,signRawWith,readRawLayer,rawDigest_eq,
      bind_tc_eq,Std.bind_assoc,bind_ok,Std.bind_pure,uncurry]
    all_goals rfl

private theorem raw_mut_dispatch {N : Usize} (sign : DigestSigner N) (p : CacheopsRust.params.Params)
    (next : CacheopsRust.cache.TopTreeCache N) (k seed r : Array U8 N) (digest : Slice U8)
    (hit : Option (Slice (Array U8 N))) :
    (match next.family with
    | .Sha2 => Std.bind (sign .Sha2 p k seed r digest next.top_tree.deref hit) (fun sig => ok (sig,next))
    | .Shake => Std.bind (sign .Shake p k seed r digest next.top_tree.deref hit) (fun sig => ok (sig,next))) =
    Std.bind (sign next.family p k seed r digest next.top_tree.deref hit) (fun sig => ok (sig,next)) := by
  cases next.family <;> rfl

private theorem raw_mutating_flow {N : Usize} [Builders N] (sign : DigestSigner N)
    (p : CacheopsRust.params.Params) (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N) :
    cache.TopTreeCache.sign_internal_mut sign c p m sk rnd =
      signRawWith sign updateRawLayer p c m sk rnd := by
  cases c with
  | mk family h d s t l cap =>
    cases family <;> simp only [cache.TopTreeCache.sign_internal_mut,signRawWith,updateRawLayer,rawDigest_eq,
      bind_tc_eq,Std.bind_assoc,bind_ok,uncurry,raw_mut_dispatch]
    all_goals rfl

theorem source_sign_internal {N : Usize} (sign : DigestSigner N) (correct : DigestSignerCorrect sign)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal sign c p m sk rnd ⦃ out =>
      bytes out.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ⦄ := by
  rw [raw_read_flow]
  exact WP.spec_bind (sign_raw_with_spec sign correct readRawLayer p pn c (read_raw_layer_spec p pn c) m sk rnd
    size room key valid) (fun _ post => (WP.spec_ok _).mpr post.1)

theorem source_sign_internal_mut {N : Usize} [Builders N] (sign : DigestSigner N) (correct : DigestSignerCorrect sign)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (builder : BuildersCorrect (N:=N) p c.family)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal_mut sign c p m sk rnd ⦃ out =>
      bytes out.1.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ∧
      out.2.family=c.family ∧ out.2.layer_d2_capacity=c.layer_d2_capacity ∧
      CacheValid out.2 (familyParams p c.family) (Spec.block (familyParams p c.family) (bytes sk.val) 0)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) ⦄ := by
  rw [raw_mutating_flow]
  exact sign_raw_with_spec sign correct updateRawLayer p pn c (update_raw_layer_spec p pn c builder) m sk rnd
    size room key valid

theorem scalar_sign_internal_spec {N : Usize} (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal (@signFor Closed.scalar N) c p m sk rnd ⦃ out =>
      bytes out.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ⦄ :=
  source_sign_internal _ (@serial_digest_correct Closed.scalar N _) p pn c m sk rnd size room key valid

theorem scalar_sign_internal_mut_spec {N : Usize} [Builders N]
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m sk : Slice U8) (rnd : Array U8 N)
    (builder : BuildersCorrect (N:=N) p c.family)
    (size : sk.length=4*N.val) (room : c.family=.Sha2 → Room m.length (msgSlack N.val))
    (key : Spec.KeyOk (familyParams p c.family) (bytes sk.val))
    (valid : CacheValid c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0) (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.TopTreeCache.sign_internal_mut (@signFor Closed.scalar N) c p m sk rnd ⦃ out =>
      bytes out.1.val=Spec.slhSignInternal (familyParams p c.family) (bytes m.val) (bytes sk.val) (bytes rnd.val) ∧
      out.2.family=c.family ∧ out.2.layer_d2_capacity=c.layer_d2_capacity ∧
      CacheValid out.2 (familyParams p c.family) (Spec.block (familyParams p c.family) (bytes sk.val) 0)
        (Spec.block (familyParams p c.family) (bytes sk.val) 2) ⦄ :=
  source_sign_internal_mut _ (@serial_digest_correct Closed.scalar N _) p pn c m sk rnd builder size room key valid

end CacheopsRust.Public
