import Release.Enumerate
import Release.Address
import Release.Dispatch

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.keccak.backends.soft
open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.h.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhSignRelease
open Direct Sponge Lanes
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Direct.Scratch := Array U64 4#usize

theorem Direct.scratch_two (buf : Scratch) :
    ∃ (dst : Slice U64) (back : Slice U64 → Scratch),
      Mono.array_index_mut_range_to buf ⟨2#usize⟩ = ok (dst,back) ∧ dst.val.length = 2 ∧
      ∀ ws : Slice U64, ws.val.length = 2 → Mono.array_index_range_to (back ws) ⟨2#usize⟩ = ok ws := by
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range_to buf.to_slice ⟨2#usize⟩) _ =
    ok (dst,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range_to, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp), bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice],?_⟩
  intro ws hw
  rw [Mono.array_index_range_to, Mono.slice_index_range_to, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    ite_eq_left (by simp)]
  apply congrArg Result.ok
  apply Slice.ext
  simp only [Slice.from_val, Array.val_to_slice]
  simp [Array.from_slice, List.slice, List.setSlice!, hw]

theorem Direct.hash_closure (s : Suite) (addr : slh_dsa.address.ForsTree)
    (x y dst : Node) (seed : Bytes) (hs : Prepared s seed) :
    ∃ out : Node, call_once (s,addr,2#usize,x,y,dst) keccak_p =
      ok (s,addr,2#usize,x,y,out) ∧
      out.val.map Wire.byte = Spec.Fips205.H shake_128s seed (Address.tree addr)
        (x.val.map Wire.byte ++ y.val.map Wire.byte) := by
  obtain ⟨hl,_,_,ht⟩ := hs
  let msg := x.val.map Wire.byte ++ y.val.map Wire.byte
  have ml : msg.length = 32 := by simp [msg]
  obtain ⟨t,ht',_,et,_⟩ := template_refines_fips205 seed (Address.tree addr) msg hl (.inr ml)
  rw [ite_eq_right (by omega), ht] at ht'
  obtain rfl := Result.ok_injective ht'
  obtain ⟨ab,ha,ea⟩ := Address.tree_address_bytes addr
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes, Adrs.bytes, Spec.Fips205.toByte] using congrArg List.length ea
  let zero := Array.repeat 4#usize 0#u64
  obtain ⟨wa,a,hwa,la,hoa,eoa⟩ := enum_absorb s.template_h 2#usize ab zero.to_slice
    (.inr al) (by simp [al]) (by simp)
  have ar : (Array.from_slice zero wa).to_slice = wa := by
    apply Slice.ext
    rw [Array.val_to_slice, Array.from_slice_val _ _ (by simp [la])]
  obtain ⟨dx,bx,hdx,lx,hbx⟩ := scratch_two zero
  obtain ⟨wx,b,hwx,lwx,hob,eob⟩ := enum_absorb a 6#usize x.to_slice dx
    (.inl (by simp)) (by simp [lx]) (by simp [lx])
  obtain ⟨dy,by',hdy,ly,hby⟩ := scratch_two (bx wx)
  obtain ⟨wy,c,hwy,lwy,hoc,eoc⟩ := enum_absorb b 8#usize y.to_slice dy
    (.inl (by simp)) (by simp [ly]) (by simp [ly])
  have h0 : zero.to_slice.val.length = 4 := by simp
  rw [ea, h0] at eoa
  rw [Wire.bytes, Array.val_to_slice, lx] at eob
  rw [Wire.bytes, Array.val_to_slice, ly] at eoc
  have ep : keccak_p c = ok (words (finalize 136 31 (absorb 136
      (seed ++ (Address.tree addr).bytes ++ msg)))) := by
    rw [keccak_soft_refines, ← et]
    unfold msg
    rw [List.foldl_append, List.foldl_append]
    change ok (words (keccakF1600 (state c))) =
      ok (words (keccakF1600 (List.foldl _ (List.foldl _ (List.foldl _ (state s.template_h,
        8*(2#usize).val) _) _) _).1))
    rw [eoa]
    change (x.val.map Wire.byte).foldl (absorbByte 136) (state a, 8*((2#usize).val+4)) = _ at eob
    rw [eob]
    change (y.val.map Wire.byte).foldl (absorbByte 136) (state b, 8*((6#usize).val+2)) = _ at eoc
    rw [eoc]
  obtain ⟨out,ho,eo⟩ := store_node seed (Address.tree addr) msg dst
  refine ⟨Array.from_slice dst out,?_,eo⟩
  have iter (ws : Slice U64) : Mono.iter_enumerate (⟨ws,0⟩ : core.slice.iter.Iter U64) =
      ok (counted ws 0#usize) := rfl
  unfold call_once
  change Std.bind (slh_dsa.address.ForsTree.Insts.CoreConvertAsRefSliceU8.as_ref addr) _ = _
  rw [ha, bind_ok, lift, Array.to_slice_mut, bind_pair, hwa, bind_ok]
  dsimp only
  erw [ar, lift, bind_ok, core.slice.Slice.iter, bind_ok, iter, bind_ok,
    Mono.identity,
    bind_ok, hoa, bind_ok]
  erw [Mono.ha_as_slice, bind_ok, hdx, bind_pair, hwx, bind_ok]
  erw [hbx wx (by omega), bind_ok, core.slice.Slice.iter, bind_ok, iter, bind_ok,
    Mono.identity, bind_ok, left_loop, hob, bind_ok]
  erw [Mono.ha_as_slice, bind_ok, hdy, bind_pair, hwy, bind_ok]
  erw [hby wy (by omega), bind_ok, core.slice.Slice.iter, bind_ok, iter, bind_ok,
    Mono.identity, bind_ok, right_loop, hoc, bind_ok, ep, bind_ok, first_words, bind_ok, Mono.ha_as_mut_slice,
    Array.to_slice_mut, bind_pair, ho, bind_ok]

  rfl

open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

theorem h_refines (s : Suite) (addr : slh_dsa.address.ForsTree) (x y : Node)
    (seed : Bytes) (hs : Prepared s seed) :
    ∃ out : Node, h_1 s addr x y = ok out ∧ out.val.map Wire.byte =
      Spec.Fips205.H shake_128s seed (Address.tree addr) (x.val.map Wire.byte ++ y.val.map Wire.byte) := by
  let a := Array.repeat 16#usize 0#u8
  let ret (v : Node) := (s, addr, 2#usize, x, y, v)
  obtain ⟨out, call, eo⟩ := hash_closure s addr x y a seed hs
  have soft : keccak.Keccak.with_p1600.Closure_5.Insts.KeccakBackendsBackendClosure.call_once_2
      (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600.Closure_5.Insts.KeccakBackendsBackendClosure.call_once_2
    change Std.bind Backend.Insts.KeccakBackendsBackend.get_p1600 _ = _
    erw [Backend.Insts.KeccakBackendsBackend.get_p1600, bind_ok, call, bind_ok]; rfl
  have backend : keccak.Keccak.with_backend_25 s.keccak (ret a) = ok (ret out) := by
    erw [h_portable, soft]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have perm : keccak.Keccak.with_p1600_5 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600_5
    erw [backend]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have use : keccak.Keccak.with_f1600_5 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_f1600_5
    erw [perm]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  refine ⟨out, ?_, eo⟩
  erw [h_1, node_words, bind_ok, default_node, bind_ok, use, bind_ok]; rfl

theorem h_refines_fips205 (seed x y : Node) (addr : slh_dsa.address.ForsTree) :
    ∃ (s : Suite) (out : Node), new_from_pk_seed seed = ok s ∧ h_1 s addr x y = ok out ∧
      out.val.map Wire.byte = Spec.Fips205.H shake_128s (seed.val.map Wire.byte)
        (Address.tree addr) (x.val.map Wire.byte ++ y.val.map Wire.byte) := by
  obtain ⟨s,hs,es⟩ := new_from_pk_seed_refines seed
  obtain ⟨out,ho,eo⟩ := h_refines s addr x y _ es
  exact ⟨s,out,hs,ho,eo⟩

end SlhSignRelease
