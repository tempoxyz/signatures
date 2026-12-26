import Parallel.CacheDispatch

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign

/-- Common prefix of both source workers. The suffix receives exactly the
parameter record, active layer count and worker count in scope at its entry. -/
def cachedGuard {N : Usize} (p : params.Params) (layer_d2_hit : Option (Slice (Array U8 N)))
    (query : Result Usize) (resume : params.Params → Usize → Usize → Result (Option (alloc.vec.Vec U8))) :
    Result (Option (alloc.vec.Vec U8))
  := do
  let b := core.option.Option.is_some layer_d2_hit
  let (p1, cached_layers) ←
    if b
    then do
         let i ← if p.d >= 2#u32
                   then ok 2#usize
                   else ok 1#usize
         ok (p, i)
    else ok (p, 1#usize)
  let i ← lift (UScalar.cast .Usize p1.d)
  let active_layers ← lift (core.num.Usize.saturating_sub i cached_layers)
  let workers ← query
  if workers < 2#usize
  then ok none
  else
    if p1.hp = 0#u32
    then ok none
    else
      resume p1 active_layers workers

theorem cachedGuard_declines {N : Usize} (p : params.Params) (hit : Option (Slice (Array U8 N)))
    (query : Result Usize) (resume) (w : Usize) (found : query=ok w)
    (guard : w<2#usize ∨ p.hp=0#u32) : cachedGuard p hit query resume=ok none := by
  subst query
  cases hit <;> by_cases d : p.d≥2#u32 <;> rcases guard with h|h <;>
    simp [cachedGuard,core.option.Option.is_some,d,h,lift] <;>
    (intro large; have small : w.val<2 := h; omega)

/-- Following the worker's early return in the extracted caller reaches
exactly the original serial function, including preparation failures. -/
theorem shake_fallback {N : Usize} (p : params.Params) (sk pk r : Array U8 N)
    (digest : Slice U8) (top : Slice (Array U8 N)) (hit : Option (Slice (Array U8 N)))
    (query : Result Usize) (w : Usize) (found : query=ok w) (guard : w<2#usize ∨ p.hp=0#u32)
    (continuation : Usize → Usize → shakeWorker N) :
    shakeCaller (fun p' md sk' seed a r' tree leaf top' hit' =>
      cachedGuard p' hit' query (fun q layers count => continuation layers count q md sk' seed a r' tree leaf top' hit'))
      p sk pk r digest top hit = cache.shake_ops.sign_from_digest p sk pk r digest top hit := by
  simp only [shakeCaller,cachedGuard_declines p hit query _ w found guard,bind_ok,
    cache.shake_ops.sign_from_digest]

/-- Following the worker's early return in the extracted caller reaches
exactly the original serial function, including preparation failures. -/
theorem sha2_fallback {N : Usize} (p : params.Params) (sk pk r : Array U8 N)
    (digest : Slice U8) (top : Slice (Array U8 N)) (hit : Option (Slice (Array U8 N)))
    (query : Result Usize) (w : Usize) (found : query=ok w) (guard : w<2#usize ∨ p.hp=0#u32)
    (continuation : Usize → Usize → sha2Worker N) :
    sha2Caller (fun p' md sk' seed a r' tree leaf top' hit' =>
      cachedGuard p' hit' query (fun q layers count => continuation layers count q md sk' seed a r' tree leaf top' hit'))
      p sk pk r digest top hit = cache.sha2_ops.sign_from_digest p sk pk r digest top hit := by
  simp only [sha2Caller,cachedGuard_declines p hit query _ w found guard,bind_ok,
    cache.sha2_ops.sign_from_digest]

end CacheopsRust.cache.parallelSign
