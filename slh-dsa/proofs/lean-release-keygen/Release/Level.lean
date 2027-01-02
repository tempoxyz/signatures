import Release.Levels
import Release.Lower
import Release.Upper

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

namespace SlhKeygenRelease.Xmss
open Direct Batch Sponge
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem front {α : Type} {N : Usize} (a : Array α N) (count : Usize) (hc : count.val ≤ N.val) :
    ∃ (dst : Slice α) (back : Slice α → Array α N),
      Mono.array_index_mut_range_to a ⟨count⟩ = ok (dst,back) ∧ dst.val.length = count.val ∧
      ∀ s : Slice α, s.val.length = count.val →
        (back s).val.take count.val = s.val ∧
        Mono.array_index_range_to (back s) ⟨count⟩ = ok s := by
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range_to a.to_slice ⟨count⟩) _ =
      ok (dst,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range_to, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp [hc]), bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice,hc],?_⟩
  intro s hs
  have h : (Array.from_slice a
      (Slice.from (a.to_slice.val.setSlice! 0 s.val) (by simp; scalar_tac))).val.take count.val =
      s.val := by
    simp [Array.from_slice, Slice.from_val, List.setSlice!, hs, Nat.min_eq_left hc,
      show count.val + (N.val - count.val) = N.val by omega]
  refine ⟨h,?_⟩
  rw [Mono.array_index_range_to,Mono.slice_index_range_to,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,ite_eq_left (by simp [hc])]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val, List.slice, Array.val_to_slice, Nat.sub_zero, List.drop_zero] using h

theorem transfer {N M : Usize} (a : Array Node N) (b : Array Node M)
    (n : Usize) (ha : n.val ≤ N.val) (hb : n.val ≤ M.val) :
    ∃ (dst : Slice Node) (f : Slice Node → Array Node M),
      Mono.array_index_mut_range_to b ⟨n⟩ = ok (dst,f) ∧ dst.val.length = n.val ∧
      ∀ s : Slice Node, s.val.length = n.val →
      ∃ (t : Slice Node) (g : Slice Node → Array Node N),
        Mono.array_index_mut_range_to a ⟨n⟩ = ok (t,g) ∧
        Mono.array_index_range_to (f s) ⟨n⟩ = ok s ∧
        Mono.slice_copy_from_slice t s = ok s ∧ (g s).val.take n.val = s.val := by
  obtain ⟨dst,f,hd,hl,hf⟩ := front b n hb
  obtain ⟨t,g,ht,hlt,hg⟩ := front a n ha
  refine ⟨dst,f,hd,hl,fun s hs => ⟨t,g,ht,(hf s hs).2,?_,(hg s hs).1⟩⟩
  rw [Mono.slice_copy_from_slice,core.slice.Slice.copy_from_slice,ite_eq_left]
  apply UScalar.eq_of_val_eq
  simp [Slice.len,hlt,hs]

def row {N : Usize} (sk pk : Bytes) (first z n : Nat) (a : Array Node N) : Prop :=
  ∀ j (_ : j < n) (hj : j < a.val.length),
    bytes a.val[j] = xmssNode shake_128s sk (first + j) z pk Tree.top

def treeAddr (h : U32) : TreeAddr :=
  ⟨⟨6#u32⟩,⟨0#u32⟩,⟨0#u64⟩,⟨2#u32⟩,⟨0#u32⟩,⟨h⟩,⟨0#u32⟩⟩

theorem tree_addr : slh_dsa.address.WotsHash.tree_adrs topAddress = ok (treeAddr 0#u32) := by
  unfold slh_dsa.address.WotsHash.tree_adrs slh_dsa.address.HashTree.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
  rfl

theorem row_step {N : Usize} (sk pk : Bytes) (idx : Parents N) (z n : Nat) (l : U32)
    (hl : l.val = z+1) (h : row sk pk (2*idx.first.val) z (2*n) idx.nodes)
    (j : Nat) (hj : j < n) (hi : j < N.val / 2) :
    H shake_128s pk {Address.tree (treeAddr l) with word3 := idx.first.val + j}
      (joined (pair idx j hi)) = xmssNode shake_128s sk (idx.first.val+j) (z+1) pk Tree.top := by
  have x := h (2*j) (by omega) (by simp;omega)
  have y := h (2*j+1) (by omega) (by simp;omega)
  rw [xmssNode, Nat.mul_add]
  change H _ _ _ (bytes _ ++ bytes _) = _
  erw [x,y,← Nat.add_assoc (2*idx.first.val) (2*j) 1]
  simp only [Address.tree,treeAddr,hl]
  rfl


open slh_dsa.xmss.XmssParams

theorem lower_step (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (node : U32)
    (nodes : Array Node 8#usize) (next : Array Node 4#usize)
    (last l : U32) (it it' : Levels) (hn : advance it = ok (some l, it'))
    (z : Nat) (hl : l.val = z+1) (n : Usize) (hc : Usize.wrapping_shr 8#usize l = n) (bound : n.val ≤ 4)
    (first : U32) (ef : U32.wrapping_shl node (U32.wrapping_sub 3#u32 l) = first)
    (hf : first.val < 512) (hr : row sk pk (2*first.val) z (2*n.val) nodes) :
    ∃ (nodes' : Array Node 8#usize) (next' : Array Node 4#usize),
      xmss_subtree.default_loop.body s node 3#u32 8#usize it nodes next (treeAddr last) =
        ok (.cont (it', nodes', next', treeAddr l)) ∧
      row sk pk first.val (z+1) n.val nodes' := by
  obtain ⟨dst,f,hd,ld,paste⟩ := transfer nodes next n (by simp; omega) (by simp; omega)
  let idx : Parents 8#usize := ⟨first,nodes,hf,by decide⟩
  obtain ⟨out,ho,lo,eo⟩ := h_many_refines s pk hs (treeAddr l) idx dst (by simp [ld]; omega)
  have len := lo.trans ld
  obtain ⟨t,g,ht,hf',hcopy,hg⟩ := paste out len
  refine ⟨g out,f out,?_,?_⟩
  · unfold advance at hn
    rw [xmss_subtree.default_loop.body,hn,bind_pair]
    dsimp only
    erw [lift,bind_ok,hc,lift,bind_ok,lift,ef,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      hd,bind_pair,ho,bind_ok,ht,bind_pair,hf',bind_ok,hcopy,bind_ok]
    rfl
  · intro j hj hj'
    have e := eo j (by omega) (by omega)
    have eq : (g out).val[j] = out.val[j]'(by omega) := by
      have x := congrArg (fun xs => xs[j]?) hg
      rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hj',
        List.getElem?_eq_getElem (by omega)] at x
      exact Option.some.inj x
    have hjn : j < (8#usize).val / 2 := by simp;omega
    rw [eq,bytes,e,Lower.hValue,dite_eq_left hjn]
    exact row_step sk pk idx z n.val l hl hr j hj hjn

theorem upper_step (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (prev : Usize)
    (nodes : Array Node 64#usize) (next : Array Node 32#usize)
    (last l : U32) (it it' : Levels) (hn : advance it = ok (some l, it'))
    (z : Nat) (hl : l.val = z+1) (n : Usize) (hc : (prev / 2#usize : Result Usize) = ok n) (bound : n.val ≤ 32)
    (first : U32) (ef : U32.wrapping_shl 0#u32 (U32.wrapping_sub 9#u32 l) = first)
    (hf : first.val < 512) (hr : row sk pk (2*first.val) z (2*n.val) nodes) :
    ∃ (nodes' : Array Node 64#usize) (next' : Array Node 32#usize),
      xmss_node_bottom_up.default_loop1.body s 0#u32 9#u32 it nodes next (treeAddr last) prev =
        ok (.cont (it', nodes', next', treeAddr l,n)) ∧
      row sk pk first.val (z+1) n.val nodes' := by
  obtain ⟨dst,f,hd,ld,paste⟩ := transfer nodes next n (by simp; omega) (by simp; omega)
  let idx : Parents 64#usize := ⟨first,nodes,hf,by decide⟩
  obtain ⟨out,ho,lo,eo⟩ := h_many_top_refines s pk hs (treeAddr l) idx dst (by simp [ld]; omega)
  have len := lo.trans ld
  obtain ⟨t,g,ht,hf',hcopy,hg⟩ := paste out len
  refine ⟨g out,f out,?_,?_⟩
  · unfold advance at hn
    rw [xmss_node_bottom_up.default_loop1.body,hn,bind_pair]
    dsimp only
    erw [hc,bind_ok,lift,bind_ok,lift,ef,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      hd,bind_pair,ho,bind_ok,ht,bind_pair,hf',bind_ok,hcopy,bind_ok]
    rfl
  · intro j hj hj'
    have e := eo j (by omega) (by omega)
    have eq : (g out).val[j] = out.val[j]'(by omega) := by
      have x := congrArg (fun xs => xs[j]?) hg
      rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hj',
        List.getElem?_eq_getElem (by omega)] at x
      exact Option.some.inj x
    have hjn : j < (64#usize).val / 2 := by simp;omega
    rw [eq,bytes,e,Upper.hValue,dite_eq_left hjn]
    exact row_step sk pk idx z n.val l hl hr j hj hjn

end SlhKeygenRelease.Xmss
