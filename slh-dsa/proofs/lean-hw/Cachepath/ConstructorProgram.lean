import Cachepath.Mutation

open Aeneas Aeneas.Std Result ControlFlow Error
namespace CacheopsRust.cache.constructor

/-- Translation of the public Rust constructor with parameters for the two tree builders. -/
def newCache
  (N : Std.Usize) (sha2 shake : cache.mutation.Builder N) (family1 : family.HashFamily) (p : params.Params)
  (sk : Slice Std.U8) :
  Result (Option (cache.TopTreeCache N))
  := do
  if N != p.n
  then ok none
  else
    let i := Slice.len sk
    let i1 ← 4#usize * N
    if i != i1
    then ok none
    else
      if p.d < 1#u32
      then ok none
      else
        let sk_seed ← util.block N sk 0#usize
        let pk_seed ← util.block N sk 2#usize
        let pk_root ← util.block N sk 3#usize
        let top_tree ←
          match family1 with
          | family.HashFamily.Sha2 =>
            do
            let i2 ← p.d - 1#u32
            sha2 p.hp i2 0#u64 sk_seed pk_seed
          | family.HashFamily.Shake =>
            do
            let i2 ← p.d - 1#u32
            shake p.hp i2 0#u64 sk_seed pk_seed
        let s := alloc.vec.Vec.deref top_tree
        let computed_root ← cache.tree_root s
        let s1 ← lift (Array.to_slice computed_root)
        let s2 ← lift (Array.to_slice pk_root)
        let b ← util.bytes_eq s1 s2
        if b
        then
          ok (some
            {
              family := family1,
              hp := p.hp,
              d := p.d,
              pk_seed,
              top_tree,
              layer_d2 := (alloc.vec.Vec.new (cache.LayerD2Entry N)),
              layer_d2_capacity := 0#usize
            })
        else ok none

end CacheopsRust.cache.constructor
