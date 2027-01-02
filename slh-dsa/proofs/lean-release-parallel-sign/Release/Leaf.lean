import Release.Hash

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.keccak.backends.soft
open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.f.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhSignRelease
open Direct Sponge Lanes
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem Direct.f_closure (s : Suite) (addr : slh_dsa.address.ForsTree)
    (x dst : Node) (seed : Bytes) (hs : Prepared s seed) :
    ∃ out : Node, call_once (s,addr,2#usize,x,dst) keccak_p =
      ok (s,addr,2#usize,x,out) ∧
      out.val.map Wire.byte = Spec.Fips205.F shake_128s seed (Address.tree addr)
        (x.val.map Wire.byte) := by
  obtain ⟨hl,_,ht,_⟩ := hs
  let msg := x.val.map Wire.byte
  have ml : msg.length = 16 := by simp [msg]
  obtain ⟨t,ht',_,et,_⟩ := template_refines_fips205 seed (Address.tree addr) msg hl (.inl ml)
  rw [ite_eq_left ml, ht] at ht'
  obtain rfl := Result.ok_injective ht'
  obtain ⟨ab,ha,ea⟩ := Address.tree_address_bytes addr
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes, Adrs.bytes, Spec.Fips205.toByte] using congrArg List.length ea
  let zero := Array.repeat 4#usize 0#u64
  obtain ⟨wa,a,hwa,la,hoa,eoa⟩ := enum_absorb s.template_f 2#usize ab zero.to_slice
    (.inr al) (by simp [al]) (by simp)
  have ar : (Array.from_slice zero wa).to_slice = wa := by
    apply Slice.ext
    rw [Array.val_to_slice, Array.from_slice_val _ _ (by simp [la])]
  obtain ⟨dx,bx,hdx,lx,hbx⟩ := scratch_two zero
  obtain ⟨wx,b,hwx,lwx,hob,eob⟩ := enum_absorb a 6#usize x.to_slice dx
    (.inl (by simp)) (by simp [lx]) (by simp [lx])
  have h0 : zero.to_slice.val.length = 4 := by simp
  rw [ea, h0] at eoa
  rw [Wire.bytes, Array.val_to_slice, lx] at eob
  have ep : keccak_p b = ok (words (finalize 136 31 (absorb 136
      (seed ++ (Address.tree addr).bytes ++ msg)))) := by
    rw [keccak_soft_refines, ← et]
    unfold msg
    rw [List.foldl_append]
    change ok (words (keccakF1600 (state b))) =
      ok (words (keccakF1600 (List.foldl _ (List.foldl _ (state s.template_f,
        8*(2#usize).val) _) _).1))
    rw [eoa]
    change (x.val.map Wire.byte).foldl (absorbByte 136) (state a, 8*((2#usize).val+4)) = _ at eob
    rw [eob]
  obtain ⟨out,ho,eo⟩ := store_node seed (Address.tree addr) msg dst
  refine ⟨Array.from_slice dst out,?_,eo⟩
  have iter (ws : Slice U64) : Mono.iter_enumerate (⟨ws,0⟩ : core.slice.iter.Iter U64) =
      ok (counted ws 0#usize) := rfl
  have ha0 : call_once_loop0 2#usize s.template_f (counted wa 0#usize) = ok a := hoa
  have ha1 : call_once_loop1 2#usize a (counted wx 0#usize) = ok b := (left_loop a _).trans hob
  unfold call_once
  change Std.bind (slh_dsa.address.ForsTree.Insts.CoreConvertAsRefSliceU8.as_ref addr) _ = _
  rw [ha, bind_ok, lift, Array.to_slice_mut, bind_pair, hwa, bind_ok]
  dsimp only
  erw [ar, lift, bind_ok, core.slice.Slice.iter, bind_ok, iter, bind_ok,
    Mono.identity,
    bind_ok, ha0, bind_ok]
  erw [Mono.ha_as_slice, bind_ok, hdx, bind_pair, hwx, bind_ok]
  erw [hbx wx (by omega), bind_ok, core.slice.Slice.iter, bind_ok, iter, bind_ok,
    Mono.identity, bind_ok, ha1, bind_ok, ep, bind_ok, first_words, bind_ok, Mono.ha_as_mut_slice,
    Array.to_slice_mut, bind_pair, ho, bind_ok]
  rfl

open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

theorem f_refines (s : Suite) (addr : slh_dsa.address.ForsTree) (x : Node)
    (seed : Bytes) (hs : Prepared s seed) :
    ∃ out : Node, f s addr x = ok out ∧ out.val.map Wire.byte =
      Spec.Fips205.F shake_128s seed (Address.tree addr) (x.val.map Wire.byte) := by
  let a := Array.repeat 16#usize 0#u8
  let ret (v : Node) := (s, addr, 2#usize, x, v)
  obtain ⟨out, call, eo⟩ := f_closure s addr x a seed hs
  have soft : keccak.Keccak.with_p1600.Closure_6.Insts.KeccakBackendsBackendClosure.call_once_2
      (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600.Closure_6.Insts.KeccakBackendsBackendClosure.call_once_2
    change Std.bind Backend.Insts.KeccakBackendsBackend.get_p1600 _ = _
    erw [Backend.Insts.KeccakBackendsBackend.get_p1600, bind_ok, call, bind_ok]; rfl
  have backend : keccak.Keccak.with_backend_29 s.keccak (ret a) = ok (ret out) := by
    erw [f_portable, soft]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have perm : keccak.Keccak.with_p1600_6 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600_6
    erw [backend]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have use : keccak.Keccak.with_f1600_6 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_f1600_6
    erw [perm]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  refine ⟨out, ?_, eo⟩
  erw [f, node_words, bind_ok, default_node, bind_ok, use, bind_ok]; rfl

end SlhSignRelease
