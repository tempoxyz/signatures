import Parallel.CacheHypertreeRead

open Aeneas Aeneas.Std Result
namespace slhdsa.ParallelCachedRead
open CacheopsRust

/-- Byte-level effects of copying a disjoint source into the reserved tail.
The unused capacity may contain arbitrary bytes. -/
def copyBytes (dst : List U8) (offset : Nat) : List U8 → List U8
  | [] => dst
  | byte::rest => copyBytes (dst.set offset byte) (offset+1) rest

theorem copy_reserved (before spare src : List U8) (room : src.length≤spare.length) :
    copyBytes (before++spare) before.length src=before++src++spare.drop src.length := by
  induction src generalizing before spare with
  | nil => simp [copyBytes]
  | cons byte rest ih =>
    cases spare with
    | nil => simp at room
    | cons old tail =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at room
      have put : (before++old::tail).set before.length byte=(before++[byte])++tail := by
        simp [List.set_append]
      rw [copyBytes,put,←show (before++[byte]).length=before.length+1 by simp,ih _ _ room]
      simp [List.append_assoc]

def extendOwned (dst src : alloc.vec.Vec U8) : Result (alloc.vec.Vec U8) := do
  let count ← alloc.vec.Vec.len dst + alloc.vec.Vec.len src
  let reserved := List.replicate src.length 0#u8
  let storage := copyBytes (dst.val++reserved) dst.length src.val
  ok (alloc.vec.Vec.from (storage.take count.val) (by
    apply (List.length_take_le _ _).trans;scalar_tac))

theorem extend_owned_spec (dst src : alloc.vec.Vec U8) (room : dst.length+src.length≤Usize.max) :
    extendOwned dst src ⦃ out => out.val=dst.val++src.val ∧ out.length=dst.length+src.length ⦄ := by
  unfold extendOwned
  step as ⟨total,len⟩
  have eq := copy_reserved dst.val (List.replicate src.length 0#u8) src.val (by simp)
  simp [eq,alloc.vec.Vec.length,alloc.vec.Vec.len] at len eq ⊢
  all_goals first | exact room | simp [len,eq,List.take_of_length_le]

def layerWots {N : Usize} (s : ForestSeed N) (sig : alloc.vec.Vec U8) (root sk : Array U8 N)
    (addr : CacheopsRust.address.Adrs) (index : U32) := do
  let a ← CacheopsRust.address.Adrs.with_type addr CacheopsRust.address.WOTS_HASH
  let a1 ← CacheopsRust.address.Adrs.with_keypair a index
  let v ← match s with
    | .sha2 seed => CacheopsRust.wots.wots_sign root sk seed a1
    | .shake seed => CacheopsRust.cache.shake_ops.wots_sign root sk seed a1
  extendOwned sig v

theorem layer_wots_fips {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : CacheopsRust.params.Params) (pn : PN (toSlhParams p) N) (sig : alloc.vec.Vec U8)
    (root sk : Array U8 N) (addr : CacheopsRust.address.Adrs) (index : U32)
    (room : sig.length+N.val*(2*N.val+3)≤Usize.max) :
    layerWots s sig root sk addr index ⦃ out => bytes out.val=bytes sig.val ++
      Spec.wotsSign (s.param p) (bytes root.val) (bytes sk.val) (bytes s.public.val)
        { (adrsS (toSlhAdrs addr)).setTypeAndClear Spec.WOTS_HASH with keypair := index.val } ∧
      out.length=sig.length+N.val*(2*N.val+3) ⦄ := by
  unfold layerWots
  simp only [CacheopsRust.address.Adrs.with_type,CacheopsRust.address.Adrs.with_keypair,bind_ok]
  cases s with
  | sha2 seed =>
    simp only [CacheopsRust.wots.wots_sign]
    step with slhdsa.wots_sign_spec _ pn root sk _ validSeed _ as ⟨v,data,size⟩
    step with extend_owned_spec sig v (by rwa [size]) as ⟨out,packed,len⟩
    exact ⟨by rw [packed,bytes_append,data]; simp only [ForestSeed.param,ForestSeed.public,adrsS,toSlhAdrs,CacheopsRust.address.WOTS_HASH,Spec.WOTS_HASH,Spec.Adrs.setTypeAndClear,toSlhSeed];rfl,by rw [len,size]⟩
  | shake seed =>
    simp only [CacheopsRust.cache.shake_ops.wots_sign]
    step with Shake.wots_sign_spec _ pn root sk seed _ as ⟨v,data,size⟩
    step with extend_owned_spec sig v (by rwa [size]) as ⟨out,packed,len⟩
    exact ⟨by rw [packed,bytes_append,data]; simp only [ForestSeed.param,ForestSeed.public,adrsS,toSlhAdrs,CacheopsRust.address.WOTS_HASH,Spec.WOTS_HASH,Spec.Adrs.setTypeAndClear,toSlhSeed];rfl,by rw [len,size]⟩

end slhdsa.ParallelCachedRead
