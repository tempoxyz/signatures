import Release.Path.AuthPath
import Release.Kernels
import Release.Coordinates

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Path
open SlhSignRelease.Path.Xmss (empty empty_nodes tree_addr)
open SlhSignRelease.Batch (ha_clone_u8)
namespace SlhParallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def base (j : Usize) (t : U64) : Site := ⟨UScalar.cast .U32 j,t,0#u32⟩

theorem convert_layer (j : Usize) (hj : j.val < 7) :
    Mono.try_u32 j = ok (.Ok (UScalar.cast .U32 j)) ∧ (UScalar.cast .U32 j).val = j.val := by
  refine ⟨?_,?_⟩
  · rw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac)]
  · change (j.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]

theorem init_addr : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default =
    ok (Ht.addr 0#u32 0#u64) := by
  rw [slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default,
    U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
  rfl

theorem node (p : Site) (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (i h : U32) (lo : 3 ≤ h.val) (hi : h.val ≤ 8) (hn : i.val < 2^(9-h.val)) :
    ∃ x, xmss_node.default s sk i h p.base = ok x ∧
      Split.bytes x = xmssNode shake_128s (Split.bytes sk) i.val h.val pk p.top := by
  have leaves := Consecutive.leaves p s pk hs sk
  rw [xmss_node.default,Path.Xmss.batch_height,bind_ok]
  by_cases e : h.val = 3
  · obtain rfl : h = 3#u32 := UScalar.eq_of_val_eq e
    rw [ite_eq_left (by decide)]
    exact Path.Xmss.subtree p s sk pk hs leaves _ hn
  · rw [ite_eq_right (show ¬h ≤ 3#u32 by change ¬h.val ≤ 3;omega)]
    exact Path.Xmss.bottom_up p s sk pk hs leaves _ _ (by omega) hi hn

theorem subtree_job (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (i : U32) (hi : i.val < 16) :
    ∃ x, run_job s sk a (.XmssSubtree j t i) = ok (.XmssSubtree x) ∧
      Split.bytes x = xmssNode shake_128s (Split.bytes sk) i.val 5 pk (base j t).top := by
  obtain ⟨x,hx,ex⟩ := node (base j t) s sk pk hs i 5#u32 (by decide) (by decide) hi
  refine ⟨x,?_,ex⟩
  rw [run_job,init_addr,bind_ok,(convert_layer j hj).1,bind_ok,Mono.result_expect,bind_ok,
    zerocopy.byteorder.U32BigEndian.set,bind_ok,zerocopy.byteorder.U64BigEndian.set,bind_ok,
    XMSS_JOB_HEIGHT]
  erw [hx,bind_ok]

theorem low_job (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (fa : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (i : U32) (hi : i.val < 512) :
    ∃ out, run_job s sk fa (.XmssLowAuth j t i) = ok (.XmssLowAuth out) ∧
      out.val.map Split.bytes = Subtrees.low (Split.bytes sk) pk (base j t).top i.val := by
  let p := base j t
  let a := i ^^^ 1#u32
  let b := siblingIndex i 1#u32
  let c := siblingIndex i 2#u32
  have ea : a.val = sibling (i.val / 2^0) := by
    change (i.bv ^^^ 1#32).toNat = _
    rw [BitVec.toNat_xor,UScalar.bv_toNat,← Fors.xor_one,pow_zero,Nat.div_one];rfl
  obtain ⟨eb,hb⟩ := sibling_index i 1#u32 hi (by decide)
  obtain ⟨ec,hc⟩ := sibling_index i 2#u32 hi (by decide)
  obtain ⟨v,w,z,hv,hw,hz,ex,ey,ez⟩ := low_nodes p s sk pk hs a b c hb hc
  let x := Fors.get (takeNodes 7#usize v) 0 (by decide)
  let y := Fors.get (takeNodes 3#usize w) 0 (by decide)
  obtain ⟨ed,bd⟩ := sibling_index i 3#u32 hi (by decide)
  obtain ⟨ee,be⟩ := sibling_index i 4#u32 hi (by decide)
  obtain ⟨d,hd,xd⟩ := node p s sk pk hs _ 3#u32 (by decide) (by decide) bd
  obtain ⟨e,he,xe⟩ := node p s sk pk hs _ 4#u32 (by decide) (by decide) be
  let v0 := Aeneas.Std.alloc.vec.Vec.with_capacity Node (UScalar.cast .Usize 5#u32)
  have e0 : v0.val = [] := rfl
  obtain ⟨v1,h1,e1⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v0 x (by rw [e0];scalar_tac))
  obtain ⟨v2,h2,e2⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v1 y (by simp [e1,e0];scalar_tac))
  obtain ⟨v3,h3,e3⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v2 z (by simp [e2,e1,e0];scalar_tac))
  obtain ⟨v4,h4,e4⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v3 d (by simp [e3,e2,e1,e0];scalar_tac))
  obtain ⟨v5,h5,e5⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec v4 e (by simp [e4,e3,e2,e1,e0];scalar_tac))
  refine ⟨v5,?_,?_⟩
  · have leaves : Mono.array_from_fn_mut 7#usize
        run_job.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 7#usize) :=
      empty_nodes _
    have parents : Mono.array_from_fn_mut 3#usize
        run_job.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 3#usize) :=
      empty_nodes _
    have hm : core.cmp.impls.OrdU32.min 9#u32 5#u32 = 5#u32 := by decide
    rw [run_job,init_addr,bind_ok,(convert_layer j hj).1,bind_ok,Mono.result_expect,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,zerocopy.byteorder.U64BigEndian.set,bind_ok,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,XMSS_JOB_HEIGHT,hm]
    simp only [lift,bind_ok,alloc.vec.VecArrayU816Global.with_capacity,
      ite_eq_left (show 5#u32 ≥ 3#u32 by decide),leaves,parents,Array.to_slice_mut,Aeneas.Std.uncurry]
    unfold alloc.vec.VecArrayU816Global.push
    erw [hv,bind_ok,tree_addr p,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      h_many_1_eq,hw,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,read_element _ _ (by decide),bind_ok,
      read_element _ _ (by decide),bind_ok,hz,bind_ok,read_element _ _ (by decide),bind_ok,
      ha_clone_u8,bind_ok,h1,bind_ok,read_element _ _ (by decide),
      bind_ok,ha_clone_u8,bind_ok,h2,bind_ok,
      h3,bind_ok,Mono.range_into_iter,bind_ok]
    have r3 : Mono.range_next_u32 ⟨3#u32,5#u32⟩ = ok (some 3#u32,⟨4#u32,5#u32⟩) := by
      obtain ⟨k,hk,ek,_⟩ := Fors.range32 3#u32 5#u32 (by decide)
      rw [hk,show k = 4#u32 from UScalar.eq_of_val_eq ek]
    have r4 : Mono.range_next_u32 ⟨4#u32,5#u32⟩ = ok (some 4#u32,⟨5#u32,5#u32⟩) := by
      obtain ⟨k,hk,ek,_⟩ := Fors.range32 4#u32 5#u32 (by decide)
      rw [hk,show k = 5#u32 from UScalar.eq_of_val_eq ek]
    have r5 : Mono.range_next_u32 ⟨5#u32,5#u32⟩ = ok (none,⟨5#u32,5#u32⟩) := by rfl
    unfold run_job_loop1
    rw [loop.eq_1];dsimp only
    rw [run_job_loop1.body,r3,bind_pair];dsimp only; unfold alloc.vec.VecArrayU816Global.push
    erw [lift,bind_ok,lift,bind_ok,hd,bind_ok,h4,bind_ok,bind_ok]
    dsimp only; rw [loop.eq_1];dsimp only
    rw [run_job_loop1.body,r4,bind_pair];dsimp only; unfold alloc.vec.VecArrayU816Global.push
    erw [lift,bind_ok,lift,bind_ok,he,bind_ok,h5,bind_ok,bind_ok]
    dsimp only; rw [loop.eq_1];dsimp only
    rw [run_job_loop1.body,r5,bind_pair,bind_ok];dsimp only;rw [bind_ok]
  · change Split.bytes x = xmssNode _ _ _ _ _ _ at ex
    change Split.bytes y = xmssNode _ _ (siblingIndex i 1#u32).val _ _ _ at ey
    change Split.bytes z = xmssNode _ _ (siblingIndex i 2#u32).val _ _ _ at ez
    rw [ea] at ex
    rw [eb] at ey
    rw [ec] at ez
    rw [ed] at xd
    rw [ee] at xe
    simp only [e5,e4,e3,e2,e1,e0,List.nil_append,List.cons_append,List.map_cons,List.map_nil,ex,ey,ez,xd,xe]
    rfl

end SlhParallel
