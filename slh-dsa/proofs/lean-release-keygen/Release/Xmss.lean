import Release.Reduce

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
open slh_dsa_gate_b.slh_dsa.wots.WotsParams
namespace SlhKeygenRelease.Xmss
open Direct Sponge Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def Leaves (s : Suite) (sk : Node) (pk : Bytes) : Prop :=
  ∀ (first : U32), first.val ≤ 504 → ∀ (dst : Slice Node), dst.val.length = 8 →
    ∃ out, wots_pk_gen_many.default s sk topAddress first dst = ok out ∧
      out.val.length = 8 ∧ ∀ j (hj : j < out.val.length),
        bytes out.val[j] = xmssNode shake_128s (bytes sk) (first.val+j) 0 pk Tree.top

def empty (n : Usize) := Array.repeat n (Array.repeat 16#usize 0#u8)

theorem empty_nodes (n : Usize) :
    Mono.array_from_fn_mut n xmss_subtree.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (empty n) := by
  apply tabulate
  intro i hi
  rw [xmss_subtree.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,default_node,bind_ok]
  simp only [empty, Array.repeat_val, List.getElem_replicate]

theorem subtree (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Leaves s sk pk) (node : U32) (hn : node.val < 64) :
    ∃ out, xmss_subtree.default s sk node 3#u32 topAddress = ok out ∧
      bytes out = xmssNode shake_128s (bytes sk) node.val 3 pk Tree.top := by
  have he : (node.wrapping_shl 3#u32).val = 8*node.val := by
    change (node.bv <<< (3:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨dst,f,hd,ld,paste⟩ := front (empty 8#usize) 8#usize (by decide)
  obtain ⟨o,ho,lo,eo⟩ := h _ (by rw [he]; omega) dst ld
  have hr : row (bytes sk) pk (8*node.val) 0 8 (f o) := by
    intro j hj hj'
    have eq := (paste o lo).1
    rw [List.take_of_length_le (by simp)] at eq
    have ej := eo j (by omega)
    rw [he] at ej
    simpa only [eq] using ej
  obtain ⟨v,hv,ev⟩ := lower_levels s (bytes sk) pk hs node hn _ (empty 4#usize) hr
  have next : Mono.array_from_fn_mut 4#usize
      xmss_subtree.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 4#usize) :=
    empty_nodes _
  refine ⟨v.val[0]'(by simp),?_,ev 0 (by decide) (by simp)⟩
  rw [xmss_subtree.default,lift,unit_shift 8#usize _ (by decide) rfl,bind_ok,empty_nodes,bind_ok,
    next,bind_ok,lift,bind_ok,hd,bind_pair]
  dsimp only
  erw [ho,bind_ok,tree_addr,bind_ok,core.ops.range.RangeInclusive.new,bind_ok,Mono.identity,bind_ok,
    hv,bind_ok,read_element _ _ (by decide),bind_ok,ha_clone_u8]
  rfl

theorem collect (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Leaves s sk pk) :
    ∃ nodes, xmss_node_bottom_up.default_loop0 3#u32 ⟨0#usize,64#usize⟩
      s sk topAddress 0#u32 (empty 64#usize) = ok nodes ∧ row (bytes sk) pk 0 3 64 nodes := by
  have go (n : Nat) (i : Usize) (a : Array Node 64#usize)
      (hn : i.val+n = 64) (hr : row (bytes sk) pk 0 3 i.val a) :
      ∃ nodes, xmss_node_bottom_up.default_loop0 3#u32 ⟨i,64#usize⟩
        s sk topAddress 0#u32 a = ok nodes ∧ row (bytes sk) pk 0 3 64 nodes := by
    induction n generalizing i a with
    | zero =>
      rw [Nat.add_zero] at hn
      refine ⟨a,?_,by rw [hn] at hr; exact hr⟩
      unfold xmss_node_bottom_up.default_loop0
      rw [loop.eq_1]; dsimp only
      rw [xmss_node_bottom_up.default_loop0.body, Wire.range_next_ge _ _ (by simp [hn]),bind_pair]
      dsimp only; rw [bind_ok]
    | succ n ih =>
      obtain ⟨k,hk,ek⟩ := Wire.range_next_lt i 64#usize (by simp;omega)
      let j := U32.wrapping_add 0#u32 (UScalar.cast .U32 i)
      have ej : j.val = i.val := by
        have ec : (UScalar.cast .U32 i).val = i.val := by
          change (i.bv.setWidth 32).toNat = i.val
          rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
        unfold j
        rw [U32.wrapping_add_val_eq, ec, Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]
        simp
      obtain ⟨x,hx,ex⟩ := subtree s sk pk hs h j (by omega)
      have hv : row (bytes sk) pk 0 3 k.val (a.set i x) := by
        intro m hm hm'
        simp only [Array.set_val_eq,Nat.zero_add]
        by_cases e : m = i.val
        · subst m; rw [List.getElem_set_self,ex,ej]
        · rw [List.getElem_set_ne (by omega)]
          simpa only [Nat.zero_add] using hr m (by omega) (by simp;omega)
      obtain ⟨out,ho,eo⟩ := ih k (a.set i x) (by omega) hv
      refine ⟨out,?_,eo⟩
      unfold xmss_node_bottom_up.default_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only
      rw [xmss_node_bottom_up.default_loop0.body,hk,bind_pair]
      dsimp only
      erw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac),bind_ok,
        Mono.result_expect,bind_ok,lift,bind_ok,hx,bind_ok,Array.index_mut_usize,
        read_element _ _ (by simp;omega),bind_tc_ok,bind_pair]
      erw [bind_ok]
      exact ho
  exact go 64 0#usize _ rfl (fun _ hj _ => False.elim (by simp at hj))

theorem bottom_up_of_leaves (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Leaves s sk pk) :
    ∃ out, xmss_node_bottom_up.default s sk 0#u32 9#u32 topAddress = ok out ∧
      bytes out = Tree.root (bytes sk) pk := by
  obtain ⟨a,ha,ea⟩ := collect s sk pk hs h
  obtain ⟨v,hv,ev⟩ := upper_levels s (bytes sk) pk hs a (empty 32#usize) ea
  have init : Mono.array_from_fn_mut 64#usize
      xmss_node_bottom_up.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 64#usize) :=
    empty_nodes _
  have next : Mono.array_from_fn_mut 32#usize
      xmss_node_bottom_up.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 32#usize) :=
    empty_nodes _
  refine ⟨v.val[0]'(by simp),?_,by rw [Tree.root_eq]; exact ev 0 (by decide) (by simp)⟩
  have pow : Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 3#u32) = 64#usize :=
    unit_shift _ _ (by decide) rfl
  rw [xmss_node_bottom_up.default,batch_height,bind_ok,lift,bind_ok,lift,pow,bind_ok,lift,
    bind_ok,lift,bind_ok,init,bind_ok,Mono.range_into_iter,bind_ok]
  erw [ha,bind_ok,next,bind_ok,tree_addr,bind_ok,bind_ok,core.ops.range.RangeInclusive.new,
    bind_ok,Mono.identity,bind_ok,hv,bind_ok,read_element _ _ (by decide),bind_ok,ha_clone_u8]
  rfl

end SlhKeygenRelease.Xmss
