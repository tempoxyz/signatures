import Parallel.CacheShakePlan
import Parallel.ForsCover
import ForsDriver.ForsIndices
import Shakebatch.Selection
import Shakebatch.Sibling

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.shakePlan
open slhdsa ShakeBatch
set_option linter.concreteInstances false

private theorem clipped_live (first active lane count : Nat) (positive : 0<active)
    (size : first+active≤count) : treeAt first active lane<count := by
  have clipped := Nat.min_le_right lane (active-1)
  unfold treeAt
  omega

private theorem clipped_active (first active lane : Nat) (live : lane<active) :
    treeAt first active lane=first+lane := by
  unfold treeAt
  rw [Nat.min_eq_left (by omega)]

section Packed
variable [machine : Machine]
open ShakeBatch.shake.fors_batch.sign

/-- Packed wrapper for selected secrets. -/
def groupSecrets {N : Usize} (p : params.Params) (digits : Slice U32) (first active : Usize)
    (sk seed : Array U8 N) (a : address.Adrs) := do
  let ids ← core.array.from_fn machine.width (closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 N)
    (first,active,toSlhParams p,digits)
  shake.fors_batch.secrets sk seed (toSlhAdrs a) ids

/-- Packed wrapper for one authentication height. -/
def groupLevel {N : Usize} (p : params.Params) (digits : Slice U32) (first active : Usize)
    (height : U32) (sk seed : Array U8 N) (a : address.Adrs) := do
  let ids ← core.array.from_fn machine.width (closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 N)
    (first,active,toSlhParams p,digits)
  let siblings ← core.array.Array.map (closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 N) ids height
  shake.fors_batch.nodes sk seed (toSlhAdrs a) siblings height

/-- The extracted packed secret wrapper returns the FORS secret at each
live lane, including when the group is smaller than the kernel width. -/
theorem group_secrets_values {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (first active : Usize) (positive : 0<active.val) (width : active.val≤machine.width.val)
    (size : first.val+active.val≤p.k.val) (permutes : PermutationCorrect) :
    groupSecrets p digits first active sk seed a ⦃ out => ∀ lane<active.val,
      bytes out.val[lane]!.val=
        (ParallelCached.forsRows (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
          (bytes seed.val) (adrsS (toSlhAdrs a)))[(first.val+lane)*(p.a.val+1)]! ⦄ := by
  have bounded (t : Nat) (live : t<digits.length) : digits.val[t]!.val<2^p.a.val := by
    rw [count] at live
    rw [decode _ live]
    exact Spec.base2b_getElem!_lt _ _ _ _ live
  unfold groupSecrets
  step with selected _ pn digits first active positive (by rwa [count]) (count.symm ▸ pn.valid.k_le)
    bounded as ⟨ids,indices⟩
  step with fors_secrets _ pn sk seed _ ids permutes as ⟨out,values⟩
  rename_i lane live
  have tree : first.val+lane<p.k.val := by omega
  have index := indices lane (live.trans_le width)
  rw [clipped_active first.val active.val lane live] at index
  have field := RawFors.cached_field (Shake.params (toSlhParams p)) (bytes md.val)
    (bytes sk.val) (bytes seed.val) (adrsS (toSlhAdrs a)) (first.val+lane) 0 tree (Nat.zero_le _)
  change _[(first.val+lane)*(p.a.val+1)+0]! = _ at field
  rw [Nat.add_zero] at field
  rw [values _ (live.trans_le width),index,field]
  rw [decode _ tree]
  rfl

/-- The extracted authentication wrapper computes the sibling named by the
same FORS field as the scalar branch. -/
theorem group_level_values {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (first active : Usize) (positive : 0<active.val) (width : active.val≤machine.width.val)
    (size : first.val+active.val≤p.k.val) (height : U32) (below : height.val<p.a.val)
    (permutes : PermutationCorrect) :
    groupLevel p digits first active height sk seed a ⦃ out => ∀ lane<active.val,
      bytes out.val[lane]!.val=
        (ParallelCached.forsRows (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
          (bytes seed.val) (adrsS (toSlhAdrs a)))[(first.val+lane)*(p.a.val+1)+(height.val+1)]! ⦄ := by
  have hk : p.k.val≤35 := pn.valid.k_le
  have ha : p.a.val≤14 := pn.valid.a_le
  have bounded (t : Nat) (live : t<p.k.val) : digits.val[t]!.val<2^p.a.val := by
    rw [decode _ live]
    exact Spec.base2b_getElem!_lt _ _ _ _ live
  unfold groupLevel
  step with selected _ pn digits first active positive (by rwa [count]) (count.symm ▸ hk)
    (fun t live => bounded _ (count ▸ live)) as ⟨ids,indices⟩
  step with sibling_indices N ids height (by omega) as ⟨siblings,flipped⟩
  have indices_eq (lane : Nat) (live : lane<machine.width.val) :
      siblings.val[lane]!.val = ParallelScalarFors.sibling (treeAt first.val active.val lane)
        p.a.val height.val digits.val[treeAt first.val active.val lane]!.val := by
    rw [flipped _ live,indices _ live,ShakeBatch.sibling_eq _ _ _ _ below]
    rfl
  have fits (lane : Nat) (live : lane<machine.width.val) :
      (siblings.val[lane]!.val+1)*2^height.val < 2^32 := by
    have tree := clipped_live first.val active.val lane p.k.val positive size
    rw [indices_eq _ live]
    exact (ParallelScalarFors.sibling_room _ _ _ _ (by omega) ha below (bounded _ tree)).trans_lt (by decide)
  step with fors_nodes _ pn sk seed _ permutes siblings height fits as ⟨out,values⟩
  rename_i lane live
  have tree : first.val+lane<p.k.val := by omega
  have field := RawFors.cached_field (Shake.params (toSlhParams p)) (bytes md.val)
    (bytes sk.val) (bytes seed.val) (adrsS (toSlhAdrs a)) (first.val+lane) (height.val+1)
    tree (by omega : height.val+1≤p.a.val)
  change _[(first.val+lane)*(p.a.val+1)+(height.val+1)]! = _ at field
  rw [values _ (live.trans_le width),indices_eq _ (live.trans_le width),clipped_active _ _ _ live,field]
  simp only [forsAuth,ParallelScalarFors.sibling,decode _ tree,
    show (Shake.params (toSlhParams p)).a=p.a.val from rfl,
    show (Shake.params (toSlhParams p)).k=p.k.val from rfl]

end Packed

def scalarSecret {N : Usize} (p : params.Params) (digits : Slice U32) (tree : Usize)
    (sk seed : Array U8 N) (a : address.Adrs) := do
  let index ← ForsDriver.readAbsolute digits p.a tree
  shake.fors.fors_sk_gen sk seed (toSlhAdrs a) index

def scalarLevel {N : Usize} (p : params.Params) (digits : Slice U32) (tree : Usize)
    (height : U32) (sk seed : Array U8 N) (a : address.Adrs) := do
  let t ← lift (UScalar.cast .U32 tree)
  let digit ← Slice.index_usize digits tree
  let index ← ParallelScalarFors.recordRoot t p.a height digit
  shake.fors.fors_node sk index height seed (toSlhAdrs a)

theorem scalar_secret_value {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val) (tree : Usize) (live : tree.val<p.k.val)
    (decode : digits.val[tree.val]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[tree.val]!) :
    scalarSecret p digits tree sk seed a ⦃ out => bytes out.val=
      (ParallelCached.forsRows (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
        (bytes seed.val) (adrsS (toSlhAdrs a)))[tree.val*(p.a.val+1)]! ⦄ := by
  have bounded : digits.val[tree.val]!.val<2^p.a.val := by
    rw [decode]
    exact Spec.base2b_getElem!_lt _ _ _ _ live
  obtain ⟨index,computed,idx,_⟩ := ForsDriver.read_absolute digits p.a tree pn.valid.a_le
    (by rwa [count]) (by rw [count]; exact pn.valid.k_le) bounded
  unfold scalarSecret
  rw [computed]
  step with Shake.fors_sk_gen_spec _ pn sk seed (toSlhAdrs a) index as ⟨out,value⟩
  have field := RawFors.cached_field (Shake.params (toSlhParams p)) (bytes md.val)
    (bytes sk.val) (bytes seed.val) (adrsS (toSlhAdrs a)) tree.val 0 live (Nat.zero_le _)
  change _[tree.val*(p.a.val+1)+0]! = _ at field
  rw [Nat.add_zero] at field
  rw [value,idx,decode,field]
  rfl

theorem scalar_level_value {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val) (tree : Usize) (live : tree.val<p.k.val)
    (decode : digits.val[tree.val]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[tree.val]!)
    (height : U32) (below : height.val<p.a.val) :
    scalarLevel p digits tree height sk seed a ⦃ out => bytes out.val=
      (ParallelCached.forsRows (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
        (bytes seed.val) (adrsS (toSlhAdrs a)))[tree.val*(p.a.val+1)+(height.val+1)]! ⦄ := by
  have hk : p.k.val≤35 := pn.valid.k_le
  have ha : p.a.val≤14 := pn.valid.a_le
  have cast : (UScalar.cast .U32 tree).val=tree.val := cast_u32_usize_val _ (by omega)
  have bounded : digits.val[tree.val]!.val<2^p.a.val := by
    rw [decode]
    exact Spec.base2b_getElem!_lt _ _ _ _ live
  unfold scalarLevel
  simp only [lift]
  have inside : tree.val<digits.length := by rwa [count]
  step as ⟨digit,read⟩
  have selected : digit.val=digits.val[tree.val]!.val := by rw [read,←getElem!_pos]
  step with ParallelScalarFors.record_spec (UScalar.cast .U32 tree) p.a height digit
    (by rw [cast];omega) ha below (selected ▸ bounded) as ⟨index,idx⟩
  have room := ParallelScalarFors.sibling_room tree.val p.a.val height.val digits.val[tree.val]!.val
    (by omega) ha below bounded
  have fit : (index.val+1)*2^height.val < 2^32 := by
    rw [idx,cast,selected]
    exact room.trans_lt (by decide)
  step with Shake.fors_node_spec _ pn sk index height seed (toSlhAdrs a) fit as ⟨out,value⟩
  have field := RawFors.cached_field (Shake.params (toSlhParams p)) (bytes md.val)
    (bytes sk.val) (bytes seed.val) (adrsS (toSlhAdrs a)) tree.val (height.val+1) live
    (by change height.val+1≤p.a.val; omega)
  change _[tree.val*(p.a.val+1)+(height.val+1)]! = _ at field
  rw [value,idx,cast,selected,decode,field]
  rfl

end CacheopsRust.cache.parallelSign.shakePlan
