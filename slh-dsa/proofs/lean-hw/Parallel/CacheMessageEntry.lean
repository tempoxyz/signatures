import Parallel.CacheMessagePrefix

open Aeneas Aeneas.Std Result slhdsa slhdsa.ParallelCachedRead slhdsa.cache.endtoend
namespace CacheopsRust.cache.parallelSign

/-- Properties supplied to the worker by the public cache lookup and digest
    preparation, including the optional penultimate tree. -/
structure ReadyFields (p : params.Params) (f : MessageFields N) (top : Nodes N) (hit : Option (Nodes N)) : Prop where
  seed : f.seed.valid
  digestSize : f.md.length=(p.k.val*p.a.val+7)/8
  leafBound : f.leaf.val<2^p.hp.val
  topTree : cachedTree (f.seed.param p) (bytes f.sk.val) (bytes f.seed.public.val) (p.d.val-1)
    (ParallelSigning.loc p.hp.val f.tree.val f.leaf.val (p.d.val-1)).1 top
  hitTree : ∀ t, hit=some t → cachedTree (f.seed.param p) (bytes f.sk.val) (bytes f.seed.public.val)
    (p.d.val-2) (ParallelSigning.loc p.hp.val f.tree.val f.leaf.val (p.d.val-2)).1 t

private theorem prepared_fields {S : Type} (p : params.Params) (pn : PN (toSlhParams p) N)
    (cache : cache.TopTreeCache N) (sk pk r : Array U8 N) (d : Slice U8) (i : Prepared S)
    (seed : ForestSeed N) (validSeed : seed.valid) (pub : seed.public=pk)
    (family : seed.param p=Public.familyParams p cache.family)
    (geom : PreparedGeometry p d i) (valid : CacheValid cache (seed.param p) (bytes sk.val) (bytes pk.val))
    (hit : Option (Nodes N)) (lookup : Public.optionalLayer p cache sk pk d hit) :
    ReadyFields p ⟨sk,r,seed,i.address,i.tree,i.leaf,i.md⟩ cache.top_tree.deref hit := by
  obtain ⟨topIndex,hitIndex⟩ := prepared_cache_indices p pn d i geom
  refine ⟨validSeed,geom.2.2.2.2.1.1,geom.2.2.2.1,?_,?_⟩
  · change cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val) _ _ _
    rw [topIndex,pub]
    exact ⟨by rw [vec_deref_length]; cases seed <;> exact valid.top_len,by cases seed <;> exact valid.top_built⟩
  · intro t found
    change cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val) _ _ _
    rw [hitIndex,pub,family]
    obtain ⟨len,built⟩ := lookup t found
    cases hf : cache.family
    all_goals refine ⟨len,?_⟩
    all_goals simpa [hf,Public.familyParams,Spec.digestTree,Spec.Params.treeBytes,Spec.Params.mdBytes,slhdsa.Shake.params,paramsS] using built

/-- Read the canonical cache hit before preparing the worker operands,
    matching the public caller’s order. -/
def lookupFields (p : params.Params) (cache : cache.TopTreeCache N) (sk pk r : Array U8 N) (d : Slice U8) :
    Result (MessageFields N × Option (Nodes N)) := do
  let hit ← Public.cache.TopTreeCache.lookup_digest_layer cache p d
  match cache.family with
  | .Sha2 =>
    let i ← sha2Prepare p pk d
    ok (⟨sk,r,.sha2 i.seed,i.address,i.tree,i.leaf,i.md⟩,hit)
  | .Shake =>
    let i ← shakePrepare p pk d
    ok (⟨sk,r,.shake i.seed,i.address,i.tree,i.leaf,i.md⟩,hit)

theorem lookup_fields (p : params.Params) (pn : PN (toSlhParams p) N)
    (cache : cache.TopTreeCache N) (sk pk r : Array U8 N) (d : Slice U8) (len : d.length=p.m.val)
    (valid : CacheValid cache (Public.familyParams p cache.family) (bytes sk.val) (bytes pk.val)) :
    lookupFields p cache sk pk r d ⦃ (f,hit) => ReadyFields p f cache.top_tree.deref hit ∧
      f.signature p=signatureBody (Public.familyParams p cache.family) sk pk r d ∧
      digestFields cache.family p sk pk r d=ok f ⦄ := by
  unfold lookupFields
  step with Public.layer_lookup p pn cache sk pk d len valid as ⟨hit,found⟩
  cases hf : cache.family with
  | Sha2 =>
    obtain ⟨i,ready,geom,pub,seed⟩ := spec_imp_exists (sha2_prepare_fips p pn pk d len)
    rw [ready,bind_ok,WP.spec_ok]
    exact ⟨prepared_fields p pn cache sk pk r d i (.sha2 i.seed) seed pub (by rw [hf];rfl) geom
      (by simpa only [hf,Public.familyParams,ForestSeed.param] using valid) hit found,prepared_signature_body p (.sha2 i.seed) pk sk r pub d i geom,by simp [digestFields,ready]⟩
  | Shake =>
    obtain ⟨i,ready,geom,pub⟩ := spec_imp_exists (shake_prepare_fips p pn pk d len)
    rw [ready,bind_ok,WP.spec_ok]
    exact ⟨prepared_fields p pn cache sk pk r d i (.shake i.seed) trivial pub (by rw [hf];rfl) geom
      (by simpa only [hf,Public.familyParams,ForestSeed.param] using valid) hit found,prepared_signature_body p (.shake i.seed) pk sk r pub d i geom,by simp [digestFields,ready]⟩

/-- Context validation and cache lookup at the read-only public entry point. -/
def messageEntry (p : params.Params) (c : cache.TopTreeCache N) (msg ctx key : Slice U8) (rnd : Array U8 N) :
    Result (Option (MessageFields N × Option (Nodes N))) :=
  if ctx.len > 255#usize then ok none else do
    Public.cache.TopTreeCache.assert_compatible c p key
    let sk ← slhdsa.util.block N key 0#usize
    let prf ← slhdsa.util.block N key 1#usize
    let pk ← slhdsa.util.block N key 2#usize
    let root ← slhdsa.util.block N key 3#usize
    let (r,d) ← Public.digestFor c.family p prf pk root rnd ctx msg
    let selected ← lookupFields p c sk pk r d.deref
    ok (some selected)

theorem message_entry (p : params.Params) (pn : PN (toSlhParams p) N)
    (c : cache.TopTreeCache N) (msg ctx key : Slice U8) (rnd : Array U8 N)
    (size : key.length=4*N.val) (room : c.family=.Sha2 → Room msg.length (msgSlack N.val+257))
    (goodKey : Spec.KeyOk (Public.familyParams p c.family) (bytes key.val))
    (valid : CacheValid c (Public.familyParams p c.family)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 0)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 2)) :
    messageEntry p c msg ctx key rnd ⦃ selected =>
      messagePrefix c.family p msg ctx key rnd=ok (selected.map Prod.fst) ∧
      ∀ f hit, selected=some (f,hit) → ReadyFields p f c.top_tree.deref hit ⦄ := by
  unfold messageEntry messagePrefix
  by_cases long : ctx.len>255#usize
  · simp [long]
  have good : ctx.length≤255 := by scalar_tac
  simp only [long,ite_false,Public.compatible p pn c key size goodKey valid,bind_ok]
  obtain ⟨sk,b0,skPart⟩ := spec_imp_exists (@block_spec N key 0#usize (by scalar_tac))
  obtain ⟨prf,b1,_⟩ := spec_imp_exists (@block_spec N key 1#usize (by scalar_tac))
  obtain ⟨pk,b2,pkPart⟩ := spec_imp_exists (@block_spec N key 2#usize (by scalar_tac))
  obtain ⟨root,b3,_⟩ := spec_imp_exists (@block_spec N key 3#usize (by scalar_tac))
  simp only [b0,b1,b2,b3,bind_ok]
  have block (v : Array U8 N) (i : Nat) (eq : v.val=(key.val.drop (i*N.val)).take N.val) :
      bytes v.val=Spec.block (Public.familyParams p c.family) (bytes key.val) i := by
    cases c.family <;> exact bytes_block_N _ pn _ _ _ eq
  have cached : CacheValid c (Public.familyParams p c.family) (bytes sk.val) (bytes pk.val) := by
    rw [block sk 0 skPart,block pk 2 pkPart]
    exact valid
  have digest : Public.digestFor c.family p prf pk root rnd ctx msg ⦃ rd =>
      Public.DigestOk (Public.familyParams p c.family) prf pk root rnd ctx msg rd ⦄ := by
    cases hf : c.family
    · exact Public.sha2_digest_spec p pn _ _ _ _ _ _ good (room hf)
    · exact Public.shake_digest_spec p pn _ _ _ _ _ _ good
  obtain ⟨⟨r,d⟩,ran,_,_,sizeD⟩ := spec_imp_exists digest
  rw [ran]
  simp only [bind_ok]
  have len : d.deref.length=p.m.val := by
    rw [vec_deref_length]
    cases hf : c.family <;> simp only [hf,Public.familyParams] at sizeD <;> exact sizeD
  obtain ⟨⟨f,hit⟩,selected,ready,_,fields⟩ := spec_imp_exists (lookup_fields p pn c sk pk r d.deref len cached)
  change (do let selected ← lookupFields p c sk pk r d.deref
             ok (some selected)) ⦃ _ ⦄
  rw [selected,bind_ok,WP.spec_ok]
  constructor
  · simp [fields,bind_ok]
  · rintro _ _ ⟨⟩
    exact ready

/-- Complete public-entry postcondition. A short-context call reaches
    validated worker inputs. Any worker result satisfying the extracted
    signature theorem answers this very call. -/
theorem public_call (p : params.Params) (pn : PN (toSlhParams p) N)
    (c : cache.TopTreeCache N) (msg ctx key : Slice U8) (rnd : Array U8 N)
    (size : key.length=4*N.val) (room : c.family=.Sha2 → Room msg.length (msgSlack N.val+257))
    (goodKey : Spec.KeyOk (Public.familyParams p c.family) (bytes key.val))
    (valid : CacheValid c (Public.familyParams p c.family)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 0)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 2)) :
    let expected := Spec.slhSign (Public.familyParams p c.family) (bytes msg.val) (bytes ctx.val) (bytes key.val) (bytes rnd.val)
    messageEntry p c msg ctx key rnd ⦃ selected =>
      selected.map (fun pair => pair.1.signature p)=expected ∧
      (selected.isSome = decide (ctx.length≤255)) ∧
      ∀ f hit, selected=some (f,hit) → ReadyFields p f c.top_tree.deref hit ∧
        ∀ out, f.PublicResult c.family p out → some out=expected ⦄ := by
  intro expected
  apply WP.spec_mono (message_entry p pn c msg ctx key rnd size room goodKey valid)
  rintro selected ⟨selectedFields,ready⟩
  have correct := message_prefix c.family p pn msg ctx key rnd size room
  rw [selectedFields,WP.spec_ok] at correct
  have value : selected.map (fun pair => pair.1.signature p)=expected := by
    simpa only [Option.map_map,Function.comp_def] using correct
  refine ⟨value,?_,?_⟩
  · have seen := congrArg Option.isSome value
    by_cases short : ctx.length≤255
    · have raw : ¬255<ctx.val.length := Nat.not_lt.mpr short
      simpa [expected,Spec.slhSign,raw,short] using seen
    · have raw : 255<ctx.val.length := Nat.lt_of_not_ge short
      simpa [expected,Spec.slhSign,raw,short] using seen
  · intro f hit got
    refine ⟨ready f hit got,?_⟩
    intro out proof
    apply proof msg ctx key rnd size room
    simpa only [got,Option.map_some] using selectedFields

theorem MessageFields.for_cache_entry (f : MessageFields N) (p : params.Params) (pn : PN (toSlhParams p) N)
    (c : cache.TopTreeCache N) (msg ctx key : Slice U8) (rnd : Array U8 N)
    (size : key.length=4*N.val) (room : c.family=.Sha2 → Room msg.length (msgSlack N.val+257))
    (goodKey : Spec.KeyOk (Public.familyParams p c.family) (bytes key.val))
    (valid : CacheValid c (Public.familyParams p c.family)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 0)
      (Spec.block (Public.familyParams p c.family) (bytes key.val) 2))
    (hit : Option (Nodes N)) (entered : messageEntry p c msg ctx key rnd=ok (some (f,hit))) :
    ReadyFields p f c.top_tree.deref hit ∧ ∀ out, f.PublicResult c.family p out →
      some out=Spec.slhSign (Public.familyParams p c.family) (bytes msg.val) (bytes ctx.val) (bytes key.val) (bytes rnd.val) := by
  have checked := public_call p pn c msg ctx key rnd size room goodKey valid
  rw [entered,WP.spec_ok] at checked
  exact checked.2.2 f hit rfl

end CacheopsRust.cache.parallelSign
