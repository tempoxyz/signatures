import Release.Path.Reduce
import Release.Path.ConsecutiveLeaves

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
open slh_dsa_gate_b.slh_dsa.wots.WotsParams
namespace SlhSignRelease.Path.Xmss
open Direct Sponge SlhSignRelease.Path.Batch
open SlhSignRelease.Batch (ha_clone_u8)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (p : Site)

def empty (n : Usize) := Array.repeat n (Array.repeat 16#usize 0#u8)

theorem empty_nodes (n : Usize) :
    Mono.array_from_fn_mut n xmss_subtree.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (empty n) := by
  apply tabulate
  intro i hi
  rw [xmss_subtree.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,default_node,bind_ok]
  simp only [empty, Array.repeat_val, List.getElem_replicate]

theorem subtree (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Consecutive.Leaves p s sk pk) (node : U32) (hn : node.val < 64) :
    ∃ out, xmss_subtree.default s sk node 3#u32 p.base = ok out ∧
      Split.bytes out = xmssNode shake_128s (Split.bytes sk) node.val 3 pk p.top := by
  have he : (node.wrapping_shl 3#u32).val = 8*node.val := by
    change (node.bv <<< (3:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨dst,f,hd,ld,paste⟩ := front (empty 8#usize) 8#usize (by decide)
  obtain ⟨o,ho,lo,eo⟩ := h _ (by rw [he]; omega) dst ld
  have hr : row p (Split.bytes sk) pk (8*node.val) 0 8 (f o) := by
    intro j hj hj'
    have eq := (paste o lo).1
    rw [List.take_of_length_le (by simp)] at eq
    have ej := eo j (by omega)
    rw [he] at ej
    simpa only [eq] using ej
  obtain ⟨v,hv,ev⟩ := lower_levels p s (Split.bytes sk) pk hs node hn _ (empty 4#usize) hr
  have next : Mono.array_from_fn_mut 4#usize
      xmss_subtree.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 4#usize) :=
    empty_nodes _
  refine ⟨v.val[0]'(by simp),?_,ev 0 (by decide) (by simp)⟩
  rw [xmss_subtree.default,lift,unit_shift 8#usize _ (by decide) rfl,bind_ok,empty_nodes,bind_ok,
    next,bind_ok,lift,bind_ok,hd,bind_pair]
  dsimp only
  erw [ho,bind_ok,tree_addr p,bind_ok,core.ops.range.RangeInclusive.new,bind_ok,Mono.identity,bind_ok,
    hv,bind_ok,read_element _ _ (by decide),bind_ok,ha_clone_u8]
  rfl

theorem collect (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Consecutive.Leaves p s sk pk) (first : U32) (count : Usize)
    (bound : first.val + count.val ≤ 64) :
    ∃ nodes, xmss_node_bottom_up.default_loop0 3#u32 ⟨0#usize,count⟩
      s sk p.base first (empty 64#usize) = ok nodes ∧ row p (Split.bytes sk) pk first.val 3 count.val nodes := by
  have go (n : Nat) (i : Usize) (a : Array Node 64#usize)
      (hn : i.val+n = count.val) (hr : row p (Split.bytes sk) pk first.val 3 i.val a) :
      ∃ nodes, xmss_node_bottom_up.default_loop0 3#u32 ⟨i,count⟩
        s sk p.base first a = ok nodes ∧ row p (Split.bytes sk) pk first.val 3 count.val nodes := by
    induction n generalizing i a with
    | zero =>
      rw [Nat.add_zero] at hn
      refine ⟨a,?_,by rw [hn] at hr; exact hr⟩
      unfold xmss_node_bottom_up.default_loop0
      rw [loop.eq_1]; dsimp only
      rw [xmss_node_bottom_up.default_loop0.body, Wire.range_next_ge _ _ (by simp [hn]),bind_pair]
      dsimp only; rw [bind_ok]
    | succ n ih =>
      obtain ⟨k,hk,ek⟩ := Wire.range_next_lt i count (by omega)
      let j := U32.wrapping_add first (UScalar.cast .U32 i)
      have ej : j.val = first.val + i.val := by
        have ec : (UScalar.cast .U32 i).val = i.val := by
          change (i.bv.setWidth 32).toNat = i.val
          rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
        unfold j
        rw [U32.wrapping_add_val_eq, ec, Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]
      obtain ⟨x,hx,ex⟩ := subtree p s sk pk hs h j (by omega)
      have hv : row p (Split.bytes sk) pk first.val 3 k.val (a.set i x) := by
        intro m hm hm'
        simp only [Array.set_val_eq]
        by_cases e : m = i.val
        · subst m; rw [List.getElem_set_self,ex,ej]
        · rw [List.getElem_set_ne (by omega)]
          exact hr m (by omega) (by simp;omega)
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
  exact go count.val 0#usize _ (by simp) (fun _ hj _ => False.elim (by simp at hj))

theorem batch_height : slh_dsa.xmss.BATCH_HEIGHT = ok 3#u32 := by
  unfold slh_dsa.xmss.BATCH_HEIGHT slh_dsa.wots.KEYS Mono.usize_trailing_zeros
  have he (v : BitVec System.Platform.numBits) (hv : v.toNat = 8) : v.ctz.toNat = 3 := by
    have hu : v = BitVec.ofNat System.Platform.numBits 8 := by
      simpa [hv] using (BitVec.ofNat_toNat System.Platform.numBits v).symm
    rw [hu]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((8#usize).bv.ctz.setWidth 32).toNat = 3
  rw [BitVec.toNat_setWidth,he (Usize.bv 8#usize) rfl]


theorem bottom_up (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (h : Consecutive.Leaves p s sk pk) (node height : U32)
    (hl : 3 < height.val) (hh : height.val ≤ 8)
    (hn : node.val < 2^(9-height.val)) :
    ∃ out, xmss_node_bottom_up.default s sk node height p.base = ok out ∧
      Split.bytes out = xmssNode shake_128s (Split.bytes sk) node.val height.val pk p.top := by
  let d := height.wrapping_sub 3#u32
  have ed : d.val = height.val - 3 := by simp [d,UScalar.size_def];omega
  let count := Usize.wrapping_shl 1#usize d
  have ec : count.val = 2^d.val := by
    change ((1#usize).bv <<< (d.val % UScalarTy.Usize.numBits)).toNat = _
    have bd : d.val < UScalarTy.Usize.numBits := by
      change d.val < System.Platform.numBits
      rcases System.Platform.numBits_eq with e|e <;> omega
    rw [BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt bd,Nat.shiftLeft_eq,UScalar.bv_toNat,
      show (1#usize).val = 1 by rfl,one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) bd)]
  have bound : 2^d.val * node.val + 2^d.val ≤ 64 := by
    have h' := Nat.mul_le_mul_left (2^d.val) hn
    rw [Nat.mul_succ,← Nat.pow_add,show d.val + (9-height.val) = 6 by omega] at h'
    exact h'
  have ef := shift_index node d (by omega) (by omega)
  obtain ⟨a,ha,ea⟩ := collect p s sk pk hs h (node.wrapping_shl d) count (by omega)
  rw [ef,ec] at ea
  obtain ⟨v,hv,ev⟩ := upper_levels p s (Split.bytes sk) pk hs node height hh d.val 3
    (by omega) (by omega) bound a (empty 32#usize) count ec ⟨4#u32,height,false⟩
    (by rw [ite_eq_right (by omega)];exact ⟨4#u32,rfl,rfl⟩) 0#u32 ea
  have init : Mono.array_from_fn_mut 64#usize
      xmss_node_bottom_up.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 64#usize) :=
    empty_nodes _
  have next : Mono.array_from_fn_mut 32#usize
      xmss_node_bottom_up.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 32#usize) :=
    empty_nodes _
  refine ⟨v.val[0]'(by simp),?_,ev 0 (by decide) (by simp)⟩
  erw [xmss_node_bottom_up.default,batch_height,bind_ok,lift,bind_ok,lift,bind_ok,lift,
    bind_ok,lift,bind_ok,init,bind_ok,Mono.range_into_iter,bind_ok,ha,bind_ok,next,bind_ok,
    tree_addr p,bind_ok,bind_ok,core.ops.range.RangeInclusive.new,bind_ok,Mono.identity,bind_ok,
    hv,bind_ok,read_element _ _ (by decide),bind_ok,ha_clone_u8]
  rfl

end SlhSignRelease.Path.Xmss
