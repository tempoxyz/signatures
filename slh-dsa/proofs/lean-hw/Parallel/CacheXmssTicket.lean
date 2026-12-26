import Parallel.CacheForestRoot
import Parallel.CacheLayerTable
import Parallel.ScalarForsGeometry

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign
open slhdsa slhdsa.ParallelCachedRead ParallelSigning

def xmssTicket {N : Usize} (s : ForestSeed N) (layers : Layers) (layer : Usize) (height : U32)
    (slot : Usize) (sk : Array U8 N) : Result (Usize × Array U8 N) := do
  let (addr,index) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (address.Adrs × U32)) layers layer
  let hi ← index >>> height
  let sibling ← lift (hi ^^^ 1#u32)
  let value ← match s with
    | .sha2 seed => slhdsa.xmss.xmss_node sk sibling height (toSlhSeed seed) (toSlhAdrs addr)
    | .shake seed => CacheopsRust.cache.shake_ops.xmss_node sk sibling height seed addr
  ok (slot,value)

theorem xmss_table_ticket_fips {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : params.Params) (pn : PN (toSlhParams p) N) (sk : Array U8 N)
    (tree : U64) (leaf : U32) (leafBound : leaf.val < 2^p.hp.val)
    (layer : Usize) (inside : layer.val<p.d.val) (height : U32) (below : height.val<p.hp.val)
    (slot : Usize) (place : slot.val=layer.val*p.hp.val+height.val)
    (rows : Layers) (table : LayerTable p.hp.val tree.val leaf.val p.d.val rows) :
    xmssTicket s rows layer height slot sk ⦃ (dest,row) => dest=slot ∧ bytes row.val=
          ParallelCached.xmssValue (s.param p) (bytes sk.val) (bytes s.public.val) tree.val leaf.val dest.val ⦄ := by
  have small : p.hp.val≤9 := pn.valid.hp_le
  obtain ⟨size,cells⟩ := table
  unfold xmssTicket
  have indexOk : layer.val<rows.length := size ▸ inside
  step as ⟨addr,index,read⟩
  have locEq := cells _ inside
  rw [←getElem!_pos] at read
  have adr := congrArg Prod.fst read
  have ix := congrArg Prod.snd read
  dsimp only at adr ix
  have addrEq := congrArg Prod.fst locEq
  have leafEq := congrArg Prod.snd locEq
  simp only at addrEq leafEq
  rw [←adr] at addrEq
  rw [←ix] at leafEq
  have leafSmall : (loc p.hp.val tree.val leaf.val layer.val).2<2^p.hp.val := by
    cases layer.val with
    | zero => exact leafBound
    | succ j => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  step as ⟨high,shift⟩
  simp only [lift,bind_ok]
  have room := ParallelScalarFors.sibling_room 0 p.hp.val height.val _ (by decide) (by omega) below leafSmall
  have idx : (high ^^^ 1#u32).val = ((loc p.hp.val tree.val leaf.val layer.val).2/2^height.val) ^^^ 1 := by
    simp [UScalar.val_xor,shift,Nat.shiftRight_eq_div_pow,leafEq]
  have bound : ((high ^^^ 1#u32).val+1)*2^height.val≤2^32 := by
    rw [idx]; simp only [ParallelScalarFors.sibling,Nat.zero_mul,Nat.zero_add] at room;omega
  have dec : slot.val/p.hp.val=layer.val ∧ slot.val%p.hp.val=height.val := by
    rw [place,Nat.mul_comm layer.val]; simp [Nat.mul_add_div (by omega : 0<p.hp.val),Nat.div_eq_of_lt below,Nat.mod_eq_of_lt below]
  have widths : (s.param p).hp=p.hp.val := by cases s <;> rfl
  have want : ParallelCached.xmssValue (s.param p) (bytes sk.val) (bytes s.public.val) tree.val leaf.val slot.val =
      Spec.xmssNode (s.param p) (bytes sk.val) (high ^^^ 1#u32).val height.val (bytes s.public.val) (adrsS (toSlhAdrs addr)) := by
    simp only [ParallelCached.xmssValue,widths,dec.1,dec.2,idx,addrEq]
    rfl
  cases s with
  | sha2 seed =>
    step with slhdsa.xmss_node_spec _ pn sk _ height _ validSeed _ bound as ⟨row,value⟩
    exact value.trans want.symm
  | shake seed =>
    step with Shake.xmss_node_spec _ pn sk _ height seed _ bound as ⟨row,value⟩
    exact value.trans want.symm

theorem xmss_ticket_fips {N : Usize} (s : ForestSeed N) (validSeed : s.valid)
    (p : params.Params) (pn : PN (toSlhParams p) N) (sk : Array U8 N)
    (tree : U64) (leaf : U32) (leafBound : leaf.val < 2^p.hp.val)
    (layer : Usize) (inside : layer.val<p.d.val) (height : U32) (below : height.val<p.hp.val)
    (slot : Usize) (place : slot.val=layer.val*p.hp.val+height.val) :
    (do let rows ← build_layers p tree leaf
        xmssTicket s rows layer height slot sk) ⦃ (dest,row) => dest=slot ∧ bytes row.val=
          ParallelCached.xmssValue (s.param p) (bytes sk.val) (bytes s.public.val) tree.val leaf.val dest.val ⦄ := by
  have small : p.hp.val≤9 := pn.valid.hp_le
  step with layer_table p small tree leaf as ⟨rows,table⟩
  exact xmss_table_ticket_fips s validSeed p pn sk tree leaf leafBound layer inside height below slot place rows table

/-- Scalar XMSS constructs a fresh WOTS hash address for the selected leaf. -/
theorem native_xmss_leaf (p : Spec.Params) (sk seed : Spec.Bytes) (a : Spec.Adrs) (i : Nat) :
    Spec.xmssNode p sk i 0 seed a =
      Spec.wotsPkGen p sk seed ({ a with typ := 0, keypair := i, word2 := 0, word3 := 0 } : Spec.Adrs) :=
  rfl

/-- Scalar SHAKE XMSS hashes the children at the cleared tree address. -/
theorem native_xmss_parent (p : Spec.Params) (family : p.family = .shake)
    (sk seed : Spec.Bytes) (a : Spec.Adrs) (i z : Nat) :
    Spec.xmssNode p sk i (z+1) seed a =
      Spec.shake256 (seed ++
        ({ a with typ := 2, keypair := 0, word2 := z+1, word3 := i } : Spec.Adrs).bytes ++
        (Spec.xmssNode p sk (2*i) z seed a ++ Spec.xmssNode p sk (2*i+1) z seed a)) p.n := by
  simp [Spec.xmssNode, Spec.H, Spec.Adrs.setTypeAndClear, Spec.TREE, family]

/-- Each scalar SHAKE WOTS step overwrites only the hash address word. -/
theorem native_wots_chain (p : Spec.Params) (family : p.family = .shake)
    (input seed : Spec.Bytes) (a : Spec.Adrs) (first steps : Nat) :
    Spec.chain p input first steps seed a =
      (List.range steps).foldl (fun current j =>
        Spec.shake256 (seed ++ ({ a with word3 := first+j } : Spec.Adrs).bytes ++ current) p.n) input := by
  simp [Spec.chain, Spec.F, family]

/-- Scalar WOTS compresses the ordered SHAKE chain endpoints at the public-key address. -/
theorem native_wots_public_key (p : Spec.Params) (family : p.family = .shake)
    (sk seed : Spec.Bytes) (a : Spec.Adrs) :
    Spec.wotsPkGen p sk seed a =
      Spec.shake256 (seed ++ ({ a with typ := 1, word2 := 0, word3 := 0 } : Spec.Adrs).bytes ++
        (List.range p.len).flatMap (fun i =>
          let secret := Spec.shake256
            (seed ++ ({ a with typ := 5, word2 := i, word3 := 0 } : Spec.Adrs).bytes ++ sk) p.n
          (List.range (p.w-1)).foldl (fun current j =>
            Spec.shake256 (seed ++ ({ a with word2 := i, word3 := j } : Spec.Adrs).bytes ++ current) p.n)
            secret)) p.n := by
  simp [Spec.wotsPkGen, Spec.chain, Spec.F, Spec.T, Spec.PRF, Spec.wotsPkAdrs, Spec.wotsSkAdrs,
    Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, Spec.WOTS_PRF, family]

end CacheopsRust.cache.parallelSign
