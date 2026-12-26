import Parallel.CacheJoinedCaller
import Parallel.CacheHypertree

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache.endtoend
namespace CacheopsRust.cache.parallelSign

def PreparedGeometry {S : Type} (p : params.Params) (digest : Slice U8) (i : Prepared S) : Prop :=
  let P := paramsS (toSlhParams p)
  let d := bytes digest.val
  i.tree.val=Spec.digestTree P d ∧ i.tree.val<2^(p.h.val-p.hp.val) ∧
    i.leaf.val=Spec.digestLeaf P d ∧ i.leaf.val<2^p.hp.val ∧
    (i.md.length=(p.k.val*p.a.val+7)/8 ∧ bytes i.md.val=d.take P.mdBytes) ∧
    adrsS (toSlhAdrs i.address) =
      { { Spec.Adrs.zero with tree := i.tree.val }.setTypeAndClear Spec.FORS_TREE with keypair := i.leaf.val }

private def prepareWith {S : Type} (p : params.Params) (digest : Slice U8) (seed : Result S) :
    Result (Prepared S) := do
  let idx_tree ← cache.digest_tree p digest
  let idx_leaf ← cache.digest_leaf p digest
  let a ← address.Adrs.new
  let a1 ← address.Adrs.with_tree a idx_tree
  let a2 ← address.Adrs.with_type a1 address.FORS_TREE
  let fors_adrs ← address.Adrs.with_keypair a2 idx_leaf
  let s ← seed
  let i ← params.Params.md_bytes p
  let md ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) digest
    { start := 0#usize, «end» := i }
  ok ⟨a,idx_tree,idx_leaf,fors_adrs,s,md⟩

private theorem prepareWith_fips {S : Type} (p : params.Params) (digest : Slice U8)
    (valid : (paramsS (toSlhParams p)).Valid) (size : digest.length=p.m.val)
    (seed : Result S) (SeedOk : S → Prop) (seedSpec : seed ⦃ s => SeedOk s ⦄) :
    prepareWith p digest seed ⦃ i => PreparedGeometry p digest i ∧ SeedOk i.seed ⦄ := by
  unfold prepareWith
  step with cache_digest_tree_spec p digest valid size as ⟨tree,treeEq,treeSize⟩
  step with cache_digest_leaf_spec p digest valid size as ⟨leaf,leafEq,leafSize⟩
  simp only [CacheopsRust.address.Adrs.new,CacheopsRust.address.Adrs.with_tree,
    CacheopsRust.address.Adrs.with_type,CacheopsRust.address.Adrs.with_keypair,bind_ok]
  step with seedSpec as ⟨s,seedOk⟩
  rw [show CacheopsRust.params.Params.md_bytes p = slhdsa.params.Params.md_bytes (toSlhParams p) from rfl]
  step with slhdsa.md_bytes_spec (toSlhParams p) valid as ⟨i,count,mdCount⟩
  have fits : i.val≤digest.length := by
    rw [count,size]
    have eq := valid.m_eq
    change (paramsS (toSlhParams p)).mdBytes≤(paramsS (toSlhParams p)).m
    omega
  step as ⟨md,read,len⟩
  refine ⟨⟨treeEq,treeSize,leafEq,leafSize,⟨?_,?_⟩,?_⟩,seedOk⟩
  · simpa only [count,Nat.sub_zero] using len
  · simp [read,bytes_take,mdCount]
  · simp [adrsS,toSlhAdrs,CacheopsRust.address.FORS_TREE,Spec.FORS_TREE,Spec.Adrs.setTypeAndClear,Spec.Adrs.zero]

/-- Binding the SHA-2 digest prefix records the exact seed schedule, FORS
domain, and parsed indices passed to the worker. -/
theorem sha2_prepare_fips {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (pk : Array U8 N) (digest : Slice U8) (size : digest.length=p.m.val) :
    sha2Prepare p pk digest ⦃ i => PreparedGeometry p digest i ∧
      i.seed.pk_seed=pk ∧ SeedOk (toSlhSeed i.seed) ⦄ := by
  change prepareWith p digest (hash.seed_ctx pk) ⦃ _ ⦄
  apply prepareWith_fips p digest pn.valid size _ (fun ctx : hash.Seed N =>
    ctx.pk_seed=pk ∧ SeedOk (toSlhSeed ctx))
  change (do let seed ← slhdsa.hash.seed_ctx pk; ok (fromSlhSeed seed)) ⦃ _ ⦄
  step with seed_ctx_spec pn.nok pk as ⟨seed,pub,valid⟩
  exact ⟨pub,valid⟩

/-- The SHAKE caller passes the same parsed digest fields and retains the
public seed verbatim. -/
theorem shake_prepare_fips {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (pk : Array U8 N) (digest : Slice U8) (size : digest.length=p.m.val) :
    shakePrepare p pk digest ⦃ i => PreparedGeometry p digest i ∧ i.seed=pk ⦄ := by
  simpa only [prepareWith,shakePrepare,bind_ok] using
    prepareWith_fips p digest pn.valid size (ok pk) (·=pk) (by simp)

/-- The terminal layer uses tree zero. The penultimate layer uses the same
tree index as the cache lookup, with the factors written in either order. -/
theorem prepared_cache_indices {N : Usize} {S : Type} (p : params.Params) (pn : PN (toSlhParams p) N)
    (digest : Slice U8) (i : Prepared S) (prepared : PreparedGeometry p digest i) :
    (ParallelSigning.loc p.hp.val i.tree.val i.leaf.val (p.d.val-1)).1=0 ∧
      (ParallelSigning.loc p.hp.val i.tree.val i.leaf.val (p.d.val-2)).1 =
        Spec.digestTree (paramsS (toSlhParams p)) (bytes digest.val) >>> ((p.d.val-2)*p.hp.val) := by
  obtain ⟨parsed,bound,_,_,_,_⟩ := prepared
  have height : p.h.val=p.d.val*p.hp.val := pn.valid.h_eq
  have span : p.h.val-p.hp.val=p.hp.val*(p.d.val-1) := by
    rw [height,Nat.mul_comm p.hp.val (p.d.val-1),Nat.sub_mul,Nat.one_mul]
  rw [span] at bound
  constructor
  · rw [loc_tree]
    exact Nat.shiftRight_eq_zero _ _ bound
  · rw [loc_tree,parsed,Nat.mul_comm]

/-- Bind the typed worker's three parsed fields back to the original public
digest. Both hash families use the same digest field geometry. -/
theorem prepared_signature_body {N : Usize} {S : Type} (p : params.Params)
    (seed : ParallelCachedRead.ForestSeed N) (pk sk r : Array U8 N)
    (pub : seed.public=pk) (digest : Slice U8) (i : Prepared S)
    (prepared : PreparedGeometry p digest i) :
    let P := seed.param p
    let address := adrsS (toSlhAdrs i.address)
    let md := bytes i.md.val
    let fors := Spec.forsSign P md (bytes sk.val) (bytes seed.public.val) address
    let root := Spec.forsPkFromSig P fors md (bytes seed.public.val) address
    bytes r.val ++ fors ++ Spec.htSign P root (bytes sk.val) (bytes seed.public.val) i.tree.val i.leaf.val =
      signatureBody P sk pk r digest := by
  obtain ⟨tree,_,leaf,_,⟨_,md⟩,domain⟩ := prepared
  intro P address mdBytes fors root
  have mdPick : bytes i.md.val=(bytes digest.val).take P.mdBytes := by
    cases seed <;> exact md
  have treePick : i.tree.val=Spec.digestTree P (bytes digest.val) := by
    cases seed <;> exact tree
  have leafPick : i.leaf.val=Spec.digestLeaf P (bytes digest.val) := by
    cases seed <;> exact leaf
  dsimp only [fors,root,address,mdBytes]
  rw [domain,mdPick,treePick,leafPick,pub]
  rfl

end CacheopsRust.cache.parallelSign
