import Parallel.CacheForestPrefix
import Cachepath.ShakeEndToEnd
import Spec.Correctness

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open ParallelCached CacheopsRust

inductive ForestSeed (N : Usize) where
  | sha2 (seed : CacheopsRust.hash.Seed N)
  | shake (seed : Array U8 N)

def ForestSeed.param (s : ForestSeed N) (p : CacheopsRust.params.Params) :=
  match s with
  | .sha2 _ => paramsS (toSlhParams p)
  | .shake _ => Shake.params (toSlhParams p)

def ForestSeed.public (s : ForestSeed N) :=
  match s with | .sha2 seed => seed.pk_seed | .shake seed => seed

def ForestSeed.valid (s : ForestSeed N) : Prop :=
  match s with | .sha2 seed => SeedOk (toSlhSeed seed) | .shake _ => True

def ForestSeed.recover (s : ForestSeed N) (p : CacheopsRust.params.Params) (sig md : Slice U8)
    (a : CacheopsRust.address.Adrs) : Result (Array U8 N) :=
  match s with
  | .sha2 seed => CacheopsRust.fors.fors_pk_from_sig p sig md seed a
  | .shake seed => CacheopsRust.cache.shake_ops.fors_pk_from_sig p sig md seed a

def forestRoot (s : ForestSeed N) (p : CacheopsRust.params.Params) (md : Slice U8)
    (a : CacheopsRust.address.Adrs) (r : Array U8 N)
    (table : alloc.vec.Vec (Option (Array U8 N))) : Result (alloc.vec.Vec U8 × Array U8 N) := do
  let cap ← CacheopsRust.params.Params.sig_bytes p
  let (sig,fors) ← forestPrefix r cap table
  let root ← s.recover p fors md a
  ok (sig,root)

theorem forest_root_fips {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) (md : Slice U8)
    (digestSize : md.length=(p.k.val*p.a.val+7)/8) (sk : Spec.Bytes)
    (a : CacheopsRust.address.Adrs) (tree leaf : Nat) (hit : Option (List Spec.Bytes))
    (jobs : List (List Nat)) (table : alloc.vec.Vec (Option (Array U8 N))) (r : Array U8 N) :
    let P := s.param p
    let pub := bytes s.public.val
    let address := adrsS (toSlhAdrs a)
    let fors := Spec.forsSign P (bytes md.val) sk pub address
    ∀ (count : table.length=p.k.val*(1+p.a.val)),
      jobs.flatten.Perm (List.range (activeLayers P hit*P.hp+P.k*(1+P.a))) →
      ∀ {heap}, Run jobs.length (planWrites jobs (fun _ => desired P (bytes md.val) sk pub address tree leaf hit))
        jobs.length [] heap → TableAt table (activeLayers P hit*P.hp) heap →
        forestRoot s p md a r table ⦃ out => bytes out.1.val=bytes r.val ++ fors ∧
          bytes out.2.val=Spec.forsPkFromSig P fors (bytes md.val) pub address ⦄ := by
  intro P pub address fors count geometry heap joined observed
  have valid : P.Valid := by
    cases s <;> exact ⟨pn.valid.n_cases,pn.valid.lgw_eq,pn.valid.d_ge,pn.valid.d_le,pn.valid.hp_pos,
      pn.valid.hp_le,pn.valid.h_eq,pn.valid.tree_le,pn.valid.a_pos,pn.valid.a_le,pn.valid.k_pos,pn.valid.k_le,pn.valid.m_eq⟩
  have same : P.k=p.k.val ∧ P.a=p.a.val ∧ P.n=N.val := by cases s <;> exact ⟨rfl,rfl,pn.n⟩
  have fits : N.val+table.length*N.val≤Usize.max := by
    rw [count]
    have lim := fors_len_le (toSlhParams p) pn
    have small := pn.le32
    change p.k.val * (1+p.a.val)*N.val≤16800 at lim
    scalar_tac
  unfold forestRoot
  rw [slhdsa.cache.endtoend.sig_bytes_eq]
  step with sig_bytes_spec _ pn.valid as ⟨cap,_⟩
  step with forest_prefix_fips P (bytes md.val) sk pub address tree leaf hit jobs table r cap
    (by simpa [same.1,same.2.1] using count) fits geometry joined observed as ⟨buf,segment,packed,part⟩
  have length : segment.length=p.k.val*(1+p.a.val)*N.val := calc
    segment.length = (bytes segment.val).length := (bytes_length _).symm
    _ = fors.length := congrArg List.length part
    _ = P.forsSigBytes := Spec.forsSign_length P valid _ _ _ _
    _ = _ := by simp only [Spec.Params.forsSigBytes,same.1,same.2.1,same.2.2]
  have recover : s.recover p segment md a ⦃ root => bytes root.val=
      Spec.forsPkFromSig P (bytes segment.val) (bytes md.val) pub address ⦄ := by
    cases s with
    | sha2 seed => exact fors_pk_from_sig_spec _ pn segment md _ validSeed _ length digestSize
    | shake seed => exact Shake.fors_pk_from_sig_spec _ pn segment md seed _ length digestSize
  step with recover as ⟨root,rootEq⟩
  exact ⟨packed,by simpa only [part] using rootEq⟩

end slhdsa.ParallelCachedRead
