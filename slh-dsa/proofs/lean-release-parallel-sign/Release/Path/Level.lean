import Release.Path.Levels
import Release.Path.Front
import Release.Path.Site
import Release.Path.Lower
import Release.Path.Upper

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

namespace SlhSignRelease.Path.Xmss
open Direct SlhSignRelease.Path.Batch Sponge
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable (p : Site)

def row {N : Usize} (sk pk : Bytes) (first z n : Nat) (a : Array Node N) : Prop :=
  ∀ j (_ : j < n) (hj : j < a.val.length),
    Split.bytes a.val[j] = xmssNode shake_128s sk (first + j) z pk p.top

def treeAddr (h : U32) : TreeAddr :=
  ⟨⟨p.layer⟩,⟨0#u32⟩,⟨p.tree⟩,⟨2#u32⟩,⟨0#u32⟩,⟨h⟩,⟨0#u32⟩⟩

theorem tree_addr : slh_dsa.address.WotsHash.tree_adrs p.base = ok (treeAddr p 0#u32) := by
  unfold slh_dsa.address.WotsHash.tree_adrs slh_dsa.address.HashTree.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
  rfl

theorem row_step {N : Usize} (sk pk : Bytes) (idx : Parents N) (z n : Nat) (l : U32)
    (hl : l.val = z+1) (h : row p sk pk (2*idx.first.val) z (2*n) idx.nodes)
    (j : Nat) (hj : j < n) (hi : j < N.val / 2) :
    H shake_128s pk {Address.hashTree (treeAddr p l) with word3 := idx.first.val + j}
      (joined (pair idx j hi)) = xmssNode shake_128s sk (idx.first.val+j) (z+1) pk p.top := by
  have x := h (2*j) (by omega) (by simp;omega)
  have y := h (2*j+1) (by omega) (by simp;omega)
  rw [xmssNode, Nat.mul_add]
  change H _ _ _ (Split.bytes _ ++ Split.bytes _) = _
  erw [x,y,← Nat.add_assoc (2*idx.first.val) (2*j) 1]
  simp [Address.hashTree,treeAddr,hl,Site.top,Ht.location,Adrs.setTypeAndClear,TREE]


open slh_dsa.xmss.XmssParams

theorem lower_step (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (node : U32)
    (nodes : Array Node 8#usize) (next : Array Node 4#usize)
    (last l : U32) (it it' : Levels) (hn : advance it = ok (some l, it'))
    (z : Nat) (hl : l.val = z+1) (n : Usize) (hc : Usize.wrapping_shr 8#usize l = n) (bound : n.val ≤ 4)
    (first : U32) (ef : U32.wrapping_shl node (U32.wrapping_sub 3#u32 l) = first)
    (hf : first.val < 512) (hr : row p sk pk (2*first.val) z (2*n.val) nodes) :
    ∃ (nodes' : Array Node 8#usize) (next' : Array Node 4#usize),
      xmss_subtree.default_loop.body s node 3#u32 8#usize it nodes next (treeAddr p last) =
        ok (.cont (it', nodes', next', treeAddr p l)) ∧
      row p sk pk first.val (z+1) n.val nodes' := by
  obtain ⟨dst,f,hd,ld,paste⟩ := transfer nodes next n (by simp; omega) (by simp; omega)
  let idx : Parents 8#usize := ⟨first,nodes,hf,by decide⟩
  obtain ⟨out,ho,lo,eo⟩ := h_many_refines s pk hs (treeAddr p l) idx dst (by simp [ld]; omega)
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
    rw [eq,Split.bytes,e,Lower.hValue,dite_eq_left hjn]
    exact row_step p sk pk idx z n.val l hl hr j hj hjn

theorem upper_step (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (node height : U32) (prev : Usize)
    (nodes : Array Node 64#usize) (next : Array Node 32#usize)
    (last l : U32) (it it' : Levels) (hn : advance it = ok (some l, it'))
    (z : Nat) (hl : l.val = z+1) (n : Usize) (hc : (prev / 2#usize : Result Usize) = ok n) (bound : n.val ≤ 32)
    (first : U32) (ef : U32.wrapping_shl node (U32.wrapping_sub height l) = first)
    (hf : first.val < 512) (hr : row p sk pk (2*first.val) z (2*n.val) nodes) :
    ∃ (nodes' : Array Node 64#usize) (next' : Array Node 32#usize),
      xmss_node_bottom_up.default_loop1.body s node height it nodes next (treeAddr p last) prev =
        ok (.cont (it', nodes', next', treeAddr p l,n)) ∧
      row p sk pk first.val (z+1) n.val nodes' := by
  obtain ⟨dst,f,hd,ld,paste⟩ := transfer nodes next n (by simp; omega) (by simp; omega)
  let idx : Parents 64#usize := ⟨first,nodes,hf,by decide⟩
  obtain ⟨out,ho,lo,eo⟩ := h_many_top_refines s pk hs (treeAddr p l) idx dst (by simp [ld]; omega)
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
    rw [eq,Split.bytes,e,Upper.hValue,dite_eq_left hjn]
    exact row_step p sk pk idx z n.val l hl hr j hj hjn

end SlhSignRelease.Path.Xmss
