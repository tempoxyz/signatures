import Parallel.CacheForestRoot

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open CacheopsRust

def ForestSeed.xmssRecover (s : ForestSeed N) (p : CacheopsRust.params.Params) (index : U32)
    (segment : Slice U8) (root : Array U8 N) (addr : CacheopsRust.address.Adrs) :=
  match s with
  | .sha2 seed => slhdsa.xmss.xmss_pk_from_sig (toSlhParams p) index segment root (toSlhSeed seed) (toSlhAdrs addr)
  | .shake seed => CacheopsRust.cache.shake_ops.xmss_pk_from_sig p index segment root seed addr

def recoverLayer {N : Usize} (s : ForestSeed N) (p : CacheopsRust.params.Params) (index : U32)
    (sig : alloc.vec.Vec U8) (start : Usize) (root : Array U8 N) (addr : CacheopsRust.address.Adrs) := do
  let part ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sig { start }
  s.xmssRecover p index part root addr

/-- A layer recovers its next root using only the newly appended XMSS
signature, at the offset saved before writing the WOTS signature. -/
theorem recover_layer_fips {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) (index : U32) (live : index.val<2^p.hp.val)
    (sig : alloc.vec.Vec U8) (start : Usize) (root : Array U8 N) (addr : CacheopsRust.address.Adrs)
    (prefixBytes layer : Spec.Bytes) (saved : start.val=prefixBytes.length) (packed : bytes sig.val=prefixBytes++layer)
    (size : layer.length=(2*N.val+3+p.hp.val)*N.val) :
    recoverLayer s p index sig start root addr ⦃ out => bytes out.val=
      Spec.xmssPkFromSig (s.param p) index.val layer (bytes root.val) (bytes s.public.val) (adrsS (toSlhAdrs addr)) ⦄ := by
  have length := congrArg List.length packed
  simp only [bytes_length,List.length_append] at length
  have within : start.val≤sig.length := by change start.val≤sig.val.length;omega
  unfold recoverLayer
  step as ⟨part,read,rest⟩
  have tailEq : bytes part.val=layer := by simp [read,bytes_drop,packed,saved]
  have count : part.length=(2*N.val+3+p.hp.val)*N.val := by
    have h := congrArg List.length tailEq
    simpa [bytes_length,size] using h
  cases s with
  | sha2 seed =>
    simp only [ForestSeed.xmssRecover]
    step with slhdsa.xmss_pk_from_sig_spec _ pn index part root _ validSeed _ count live as ⟨out,val⟩
    simpa [ForestSeed.param,ForestSeed.public,tailEq] using val
  | shake seed =>
    simp only [ForestSeed.xmssRecover,slhdsa.cache.endtoend.shake.xmss_pk_from_sig_eq]
    step with Shake.xmss_pk_from_sig_spec _ pn index part root seed _ count live as ⟨out,val⟩
    simpa [ForestSeed.param,ForestSeed.public,tailEq] using val

end slhdsa.ParallelCachedRead
