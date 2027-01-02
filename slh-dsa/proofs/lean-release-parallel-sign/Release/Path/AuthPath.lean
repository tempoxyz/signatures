import Release.Path.Small

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhSignRelease.Path
open Direct Sponge
open SlhSignRelease.Path.Xmss (empty empty_nodes tree_addr)
open SlhSignRelease.Batch (ha_clone_u8)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def lowPath (x y z : Node) : Auth :=
  (((empty 9#usize).set 0#usize x).set 1#usize y).set 2#usize z

theorem edit (v : Auth) (i : Usize) (hi : i.val < 9) :
    Mono.ha_index_mut_usize v i = ok (Fors.get v i.val hi,v.set i) := by
  rw [Mono.ha_index_mut_usize,Array.index_mut_usize,read_element v i hi,bind_tc_ok];rfl

theorem start (p : Site) (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (hi : p.leaf.val < 512) :
    ∃ path, xmss_auth_path.default s sk p.leaf p.base =
      xmss_auth_path.default_loop ⟨3#u32,9#u32⟩ s sk p.leaf p.base path ∧
      correct p sk pk 3 path := by
  let a := p.leaf ^^^ 1#u32
  let b := siblingIndex p.leaf 1#u32
  let c := siblingIndex p.leaf 2#u32
  have ea : a.val = sibling (p.leaf.val / 2^0) := by
    change (p.leaf.bv ^^^ 1#32).toNat = _
    rw [BitVec.toNat_xor,UScalar.bv_toNat,← Fors.xor_one,pow_zero,Nat.div_one];rfl
  obtain ⟨eb,hb⟩ := sibling_index p.leaf 1#u32 hi (by decide)
  obtain ⟨ec,hc⟩ := sibling_index p.leaf 2#u32 hi (by decide)
  obtain ⟨v,w,z,hv,hw,hz,ex,ey,ez⟩ := low_nodes p s sk pk hs a b c hb hc
  let x := Fors.get (takeNodes 7#usize v) 0 (by decide)
  let y := Fors.get (takeNodes 3#usize w) 0 (by decide)
  refine ⟨lowPath x y z,?_,?_⟩
  · have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Auth) = ok (empty 9#usize) := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,empty]
    have leaves : Mono.array_from_fn_mut 7#usize
        xmss_auth_path.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 7#usize) :=
      empty_nodes _
    have parents : Mono.array_from_fn_mut 3#usize
        xmss_auth_path.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () = ok (empty 3#usize) :=
      empty_nodes _
    rw [xmss_auth_path.default,init,bind_ok,typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,
      ite_eq_left (by decide)]
    rw [lift,bind_ok,lift,bind_ok,lift,bind_ok,lift,bind_ok,lift,bind_ok,lift,bind_ok,
      lift,bind_ok,lift,bind_ok,lift,bind_ok,lift,bind_ok,lift,bind_ok,leaves,bind_ok,
      lift,bind_ok,lift,Array.to_slice_mut,bind_pair]
    erw [hv,bind_ok]; dsimp only
    erw [read_element _ _ (by decide),bind_ok,ha_clone_u8,bind_ok,
      edit _ _ (by decide),bind_pair,parents,bind_ok,tree_addr p,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,lift,bind_ok,lift,bind_ok,
      lift,bind_ok,Array.to_slice_mut,bind_pair,hw,bind_ok]
    erw [read_element _ _ (by decide),
      bind_ok,ha_clone_u8,bind_ok]
    erw [edit _ _ (by decide),bind_pair,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      read_element _ _ (by decide),bind_ok,read_element _ _ (by decide),bind_ok,hz,bind_ok,
      edit _ _ (by decide),bind_pair,bind_pair,Mono.range_into_iter,bind_ok]
    rfl
  · change Split.bytes x = xmssNode _ _ _ _ _ _ at ex
    change Split.bytes y = xmssNode _ _ (siblingIndex p.leaf 1#u32).val _ _ _ at ey
    change Split.bytes z = xmssNode _ _ (siblingIndex p.leaf 2#u32).val _ _ _ at ez
    rw [ea] at ex
    rw [eb] at ey
    rw [ec] at ez
    intro j hj hj'
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · simpa [lowPath,Fors.get,Array.set_val_eq] using (show Split.bytes x = expected p sk pk 0 from ex)
    · simpa [lowPath,Fors.get,Array.set_val_eq] using (show Split.bytes y = expected p sk pk 1 from ey)
    · simpa [lowPath,Fors.get,Array.set_val_eq] using (show Split.bytes z = expected p sk pk 2 from ez)

end SlhSignRelease.Path

namespace SlhSignRelease.Ht
open Direct

/-- The release authentication path terminates and emits the nine FIPS 205
    sibling nodes in order, for each layer and valid XMSS leaf. -/
theorem auth_path (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk) : AuthPath s sk pk := by
  intro j t i _ hi
  let p : Path.Site := ⟨j,t,i⟩
  obtain ⟨a,ha,ea⟩ := Path.start p s sk pk hs hi
  obtain ⟨v,hv,ev⟩ := Path.finish p s sk pk hs hi a ea
  exact ⟨v,ha.trans hv,ev⟩

end SlhSignRelease.Ht
