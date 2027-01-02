import Release.Path.ConsecutiveChains
import Release.Path.ConsecutivePrf
import Release.Path.ConsecutiveCompress
import Release.Path.Matrix

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
open slh_dsa_gate_b.slh_dsa.wots.WotsParams
namespace SlhSignRelease.Path.Consecutive
open Direct SlhSignRelease.Path.Consecutive.Batch Sponge SlhSignRelease.Path.Consecutive.Wots
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem full_valid :
    Valid (counters 0#u32 280#usize) (counters 15#u32 280#usize) 280 := by
  unfold Valid
  simp only [counters_eq _ 280#usize (by decide),List.length_replicate,List.getElem_replicate]
  exact ⟨rfl,rfl,fun _ _ _ => rfl⟩

variable (p : Site)

def Leaves (s : Suite) (sk : Node) (pk : Bytes) : Prop :=
  ∀ (first : U32), first.val ≤ 504 → ∀ (dst : Slice Node), dst.val.length = 8 →
    ∃ out, wots_pk_gen_many.default s sk p.base first dst = ok out ∧
      out.val.length = 8 ∧ ∀ j (hj : j < out.val.length),
        Split.bytes out.val[j] = xmssNode shake_128s (Split.bytes sk) (first.val + j) 0 pk p.top

theorem leaves (s : Suite) (pk : Bytes) (hs : Prepared s pk) (sk : Node) : Leaves p s sk pk := by
  intro first hf dst hd
  let idx : Job := ⟨first,sk,hf⟩
  have len0 := input_len 280#usize (by decide)
  obtain ⟨xs,hx,ex⟩ := prf_sk_many_refines s pk hs (prfAddr p) idx (inputs 280#usize) len0.le
  have lx := ex.1.trans len0
  obtain ⟨ys,hy,ey⟩ := chains_refines idx s pk hs p.base xs _ _ lx full_valid
    (counters_eq _ _ (by decide))
  obtain ⟨f,df,ef⟩ := prefix_mut (flatten blankMatrix) 280#usize (by rw [flatten_rows];decide)
  obtain ⟨lf,pf⟩ := ef xs lx
  rw [flatten_rows] at lf
  obtain ⟨g,dg,eg⟩ := prefix_mut (f xs) 280#usize (by rw [lf];decide)
  obtain ⟨lg,pg⟩ := eg ys ey.1
  rw [lf] at lg
  let a := restore blankMatrix (f xs)
  let m := restore a (g ys)
  let rows := prefixOf m.to_slice 8#usize
  have lm : rows.val.length = 8 := by simp [rows,prefixOf]
  obtain ⟨out,ho,lo,eo⟩ := t_many_refines p s pk hs first hf rows lm dst hd
  refine ⟨out,?_,lo,?_⟩
  · have len : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
    have hmul : Usize.wrapping_mul 8#usize 35#usize = 280#usize := by
      apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
      rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
    have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Matrix) = ok blankMatrix := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,blankMatrix]
    have zero : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array (Array U32 35#usize) 8#usize)) = ok (digits 0#u32) := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,digits]
    have endread : Mono.array_index_range_to m ⟨8#usize⟩ = ok rows :=
      prefix_read _ 8#usize (by simp)
    unfold wots_pk_gen_many.default
    simp only [len,typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE,hmul,lift,bind_ok,
      init,prf_addr,hybrid_array.Array_14ArrayArrayU81635UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened_mut]
    change Std.bind (Mono.slice_index_mut_range_to (flatten blankMatrix) ⟨280#usize⟩) _ = _
    erw [df,bind_pair,hx,bind_ok,zero,bind_ok,
      hybrid_array.from_fn.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.from_fn_1,bind_ok,
      flatten_restore _ _ lf]
    change Std.bind (Mono.slice_index_mut_range_to (f xs) ⟨280#usize⟩) _ = _
    rw [dg,bind_pair,pf]
    have ra := prefix_read (flatten (digits 0#u32)) 280#usize (by rw [flatten_rows];decide)
    have rb := prefix_read (flatten (digits 15#u32)) 280#usize (by rw [flatten_rows];decide)
    erw [hybrid_array.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened,bind_ok,
      ra,bind_ok,hybrid_array.Array_15ArrayU3235UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0.as_flattened,
      bind_ok,rb,bind_ok,hy,bind_ok,pk_addr,bind_ok,endread,bind_ok,ho]
  · intro j hj
    have h : j < 8 := by omega
    have ec (k : Nat) (hk : k < ys.val.length) :
        Split.bytes ys.val[k] = chainAt p.top (Split.bytes sk) pk (fun i => first.val + i) k := by
      have lt : k < 280 := by rw [ey.1] at hk;exact hk
      have r := ey.2 k (by rw [lx];exact lt) (by rw [counters_eq _ 280#usize (by decide),List.length_replicate];exact lt) hk
      have e := ex.2 k (by rw [len0];exact lt) (by rw [lx];exact lt)
      rw [r,Split.bytes,e]
      simp only [counters_eq _ 280#usize (by decide),List.getElem_replicate]
      simp [Split.bytes,chainAt,prfValue,stamp,idx,Site.base,Site.top,Ht.locKey,Ht.addr,Ht.location,Ht.zero,
        SlhSignRelease.Wots.view,Address.prfView,prfAddr,wotsPrfAdrs,wotsLeafAdrs,Adrs.setTypeAndClear,
        WOTS_HASH,WOTS_PRF]
    have gr := group_rows 280#usize 8#usize rfl a _ ys lg pg j h (by decide) _ ec
    rw [eo j hj (by omega)]
    exact (congrArg (T shake_128s pk _) gr).trans (leaf_eq p.top (Split.bytes sk) pk (fun i => first.val + i) j)

end SlhSignRelease.Path.Consecutive
