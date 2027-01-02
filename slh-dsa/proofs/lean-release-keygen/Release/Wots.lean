import Release.Xmss
import Release.Chains
import Release.Rows

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
open slh_dsa_gate_b.slh_dsa.wots.WotsParams
namespace SlhKeygenRelease.Wots
open Direct Batch Sponge
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

abbrev ChainsRow := Array Node 35#usize
abbrev Matrix := Array ChainsRow 8#usize
def blankMatrix : Matrix := Array.repeat 8#usize (Array.repeat 35#usize (Array.repeat 16#usize 0#u8))
def digits (n : U32) := Array.repeat 8#usize (Array.repeat 35#usize n)

def prfAddr : PrfAddr :=
  ⟨⟨6#u32⟩,⟨0#u32⟩,⟨0#u64⟩,⟨5#u32⟩,⟨0#u32⟩,⟨0#u32⟩,⟨0#u32⟩⟩

def pkAddr : slh_dsa.address.WotsPk :=
  ⟨⟨6#u32⟩,⟨0#u32⟩,⟨0#u64⟩,⟨1#u32⟩,⟨0#u32⟩,⟨0#u64⟩⟩

theorem prf_addr : slh_dsa.address.WotsHash.prf_adrs topAddress = ok prfAddr := by
  unfold slh_dsa.address.WotsHash.prf_adrs slh_dsa.address.WotsPrf.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
  rfl

theorem pk_addr : slh_dsa.address.WotsHash.pk_adrs topAddress = ok pkAddr := by
  unfold slh_dsa.address.WotsHash.pk_adrs slh_dsa.address.WotsPk.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
  rfl

theorem all_mut {α : Type} (s : Slice α) (h : s.val.length = 280) :
    ∃ f, Mono.slice_index_mut_range_to s ⟨280#usize⟩ = ok (s,f) ∧
      ∀ t : Slice α, t.val.length = 280 → f t = t := by
  rw [Mono.slice_index_mut_range_to,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp [Slice.length,h])]
  refine ⟨fun t => s.setSlice! 0 t.val,?_,?_⟩
  · apply congrArg Result.ok
    apply Prod.ext
    · apply Slice.ext; simp [List.slice,List.take_of_length_le h.le]
    · rfl
  · intro t ht
    apply Slice.ext
    simp [Slice.setSlice!,List.setSlice!,ht,h,List.take_of_length_le ht.le]

theorem all_read {α : Type} {n : Usize} (s : Slice α) (h : s.val.length = n.val) :
    Mono.slice_index_range_to s ⟨n⟩ = ok s := by
  rw [Mono.slice_index_range_to,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    ite_eq_left (by simp [Slice.length,h])]
  apply congrArg Result.ok
  apply Slice.ext
  simp [List.slice,List.take_of_length_le h.le]

theorem all_digits (v : U32) :
    (flatten (digits v)).val = List.replicate 280 v := by
  have aux (n : Nat) :
      (List.replicate n (Array.repeat 35#usize v)).flatMap Array.val = List.replicate (n*35) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Array.repeat_val,← List.replicate_add]
      simp [Nat.add_mul,Nat.add_comm]
  rw [flatten,Slice.from_val,digits,Array.repeat_val]
  exact aux 8

theorem full_valid : Valid (flatten (digits 0#u32)) (flatten (digits 15#u32)) 280 := by
  refine ⟨flatten_rows _,flatten_rows _,?_⟩
  intro i hi hj
  simp only [all_digits,List.getElem_replicate]
  rfl

def Compression (s : Suite) (pk : Bytes) : Prop :=
  ∀ (first : U32), first.val ≤ 504 → ∀ (m : Matrix) (dst : Slice Node), dst.val.length = 8 →
    ∃ out, t_many s pkAddr first m.to_slice dst = ok out ∧ out.val.length = 8 ∧
      ∀ j (hj : j < out.val.length) (hm : j < m.val.length),
        bytes out.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs Tree.top (first.val+j)))
          (m.val[j].val.flatMap bytes)

theorem chain_outputs (idx : Job) (pk : Bytes) (xs ys : Slice Node)
    (hx : Mapped pk prfAddr idx (flatten blankMatrix) xs)
    (hy : Results idx pk topAddress xs (flatten (digits 0#u32)) ys)
    (j : Nat) (hj : j < 280) :
    bytes (ys.val[j]'(by rw [hy.1];exact hj)) = Tree.chainAt (bytes idx.sk) pk idx.first.val j := by
  have len := flatten_rows blankMatrix
  have lx := hx.1.trans len
  have h := hy.2 j (by omega) (by rw [flatten_rows]; exact hj) (by rw [hy.1]; exact hj)
  have e : bytes (xs.val[j]'(by omega)) = prfValue pk prfAddr idx j := hx.2 j (by omega) (by omega)
  rw [h,e]
  simp only [all_digits,List.getElem_replicate]
  rfl

theorem group_outputs (idx : Job) (pk : Bytes) (xs ys : Slice Node)
    (hx : Mapped pk prfAddr idx (flatten blankMatrix) xs)
    (hy : Results idx pk topAddress xs (flatten (digits 0#u32)) ys)
    (a : Matrix) (j : Nat) (hj : j < 8) :
    ((restore a ys).val[j]'(by simp [hj])).val.flatMap bytes =
      (List.range 35).flatMap fun k => Tree.chainAt (bytes idx.sk) pk idx.first.val (35*j+k) := by
  let r := ((restore a ys).val[j]'(by simp [hj]))
  have e : r.val = (List.range 35).map fun k => r.val[k]?.getD (Array.repeat 16#usize 0#u8) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi, Option.getD_some]
  change r.val.flatMap _ = _
  rw [e, List.flatMap_map]
  apply List.flatMap_congr
  intro k hk
  have h := List.mem_range.mp hk
  simp only [List.getElem?_eq_getElem (show k < r.val.length by simp [h]),Option.getD_some]
  simp only [r,restore_row a ys hy.1 j hj,List.getElem_take,List.getElem_drop]
  exact chain_outputs idx pk xs ys hx hy _ (by omega)

theorem wots_of_compression (s : Suite) (pk : Bytes) (hs : Prepared s pk)
    (hc : Compression s pk) (sk : Node) : Xmss.Leaves s sk pk := by
  intro first hf dst hd
  let idx : Job := ⟨first,sk,hf⟩
  obtain ⟨xs,hx,ex⟩ := prf_sk_many_refines s pk hs prfAddr idx (flatten blankMatrix) (flatten_rows _).le
  have lx := ex.1.trans (flatten_rows _)
  obtain ⟨ys,hy,ey⟩ := chains_refines idx s pk hs topAddress xs _ _ lx full_valid (all_digits _)
  let a := restore blankMatrix xs
  let m := restore a ys
  obtain ⟨out,ho,lo,eo⟩ := hc first hf m dst hd
  refine ⟨out,?_,lo,?_⟩
  · have len : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
    have hmul : Usize.wrapping_mul 8#usize 35#usize = 280#usize := by
      apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
      rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
    have init : (Mono.ha_default : Result Matrix) = ok blankMatrix := by
      simp [Mono.ha_default,Mono.MonoDefault.default,blankMatrix]
    have zero : (Mono.ha_default : Result (Array (Array U32 35#usize) 8#usize)) = ok (digits 0#u32) := by
      simp [Mono.ha_default,Mono.MonoDefault.default,digits]
    obtain ⟨f,df,ef⟩ := all_mut _ (flatten_rows blankMatrix)
    obtain ⟨g,dg,eg⟩ := all_mut xs lx
    have endread : Mono.array_index_range_to m ⟨8#usize⟩ = ok m.to_slice :=
      all_read (n := 8#usize) _ (by simp)
    unfold wots_pk_gen_many.default
    simp only [len,typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE,hmul,lift,bind_ok,
      init,prf_addr,hybrid_array.Array_1ArrayArrayU81635UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened_mut]
    change Std.bind (Mono.slice_index_mut_range_to (flatten blankMatrix) ⟨280#usize⟩) _ = _
    erw [df,bind_pair,hx,bind_ok,zero,bind_ok,
      hybrid_array.from_fn.Array_3ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn,bind_ok,
      ef xs lx,flatten_restore _ xs lx]
    change Std.bind (Mono.slice_index_mut_range_to xs ⟨280#usize⟩) _ = _
    rw [dg,bind_pair]
    have ra := all_read (n := 280#usize) _ (flatten_rows (digits 0#u32))
    have rb := all_read (n := 280#usize) _ (flatten_rows (digits 15#u32))
    erw [hybrid_array.Array_3ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened,bind_ok,
      ra,bind_ok,hybrid_array.Array_3ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened,
      bind_ok,rb,bind_ok,hy,bind_ok,pk_addr,bind_ok,eg ys ey.1,endread,bind_ok,ho]
  · intro j hj
    have h : j < 8 := by omega
    rw [eo j hj (by simp [h]), ← Tree.leaf_eq]
    unfold Tree.leafAt
    exact congrArg (T shake_128s pk _) (group_outputs idx pk xs ys ex ey a j h)

end SlhKeygenRelease.Wots

namespace SlhKeygenRelease
open Direct

theorem keygen_of_compression (sk prf pk : Node)
    (hc : ∀ s, Prepared s (bytes pk) → Wots.Compression s (bytes pk)) :
    (do let k ← keygen sk prf pk; ok (keyBytes k)) =
      ok (keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk)) := by
  obtain ⟨s,hs,hp⟩ := new_from_pk_seed_refines pk
  obtain ⟨root,hr,er⟩ := Xmss.bottom_up_of_leaves s sk _ hp
    (Wots.wots_of_compression s _ hp (hc s hp) sk)
  exact keygen_of_tree sk prf pk root s hs hr er

end SlhKeygenRelease
