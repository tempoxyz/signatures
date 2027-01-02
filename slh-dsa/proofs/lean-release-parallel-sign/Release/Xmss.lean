import Release.Wots
import Release.XmssHash

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams.xmss_pk_from_sig
namespace SlhSignRelease
open Direct Sponge
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace Xmss

abbrev Auth := Array Node 9#usize
abbrev Tree := slh_dsa.address.HashTree

theorem bit (v : U32) : (v &&& 1#u32) = 0#u32 ↔ v.val % 2 = 0 := by
  have e : (v &&& 1#u32).val = v.val % 2 := by
    change (v.bv &&& 1#32).toNat = _
    rw [BitVec.toNat_and,UScalar.bv_toNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [← e]
  exact ⟨fun h => by rw [h];rfl,fun h => UScalar.eq_of_val_eq h⟩

def parent (v : U32) := U32.wrapping_shr v (IScalar.hcast .U32 1#i32)

theorem parent_val (v : U32) : (parent v).val = v.val / 2 := by
  change (v.bv >>> (1 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat]

theorem step_hash (s : Suite) (seed : Bytes) (hs : Prepared s seed) (auth : Auth)
    (j k : U32) (hj : j.val < 9) (hk : Mono.range_next_u32 ⟨j,9#u32⟩ = ok (some j,⟨k,9#u32⟩))
    (ak : U32.wrapping_add j 1#u32 = k) (x : Node) (a : Tree) (v : U32) :
    let b := {a with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
    let z := block shake_128s (auth.val.flatMap Split.bytes) j.val
    ∃ y, default_loop.body s auth ⟨j,9#u32⟩ x a v = ok (.cont (⟨k,9#u32⟩,y,b,parent v)) ∧
      Split.bytes y = H shake_128s seed (Address.hashTree b)
        (if v.val % 2 = 0 then Split.bytes x ++ z else z ++ Split.bytes x) := by
  let b := {a with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
  let u := UScalar.cast .Usize j
  have eu : u.val = j.val := Advance.cast_index j (by omega)
  let z := auth.val[u.val]'(by simp;omega)
  have ez : block shake_128s (auth.val.flatMap Split.bytes) j.val = Split.bytes z := by
    rw [← eu];exact fixed_chunk auth.val Split.bytes 16 node_length _ (by simp;omega)
  dsimp only
  rw [default_loop.body,hk,bind_pair];dsimp only
  simp only [lift,ak,bind_ok,zerocopy.byteorder.U32BigEndian.set,bit,Mono.ha_index_usize,
    ez]
  by_cases h : v.val % 2 = 0
  · obtain ⟨y,hy,ey⟩ := tree_h_refines s b x z seed hs
    refine ⟨y,?_,?_⟩
    · erw [ite_eq_left h,read_element auth u (by simp;omega),bind_ok,hy,bind_ok];rfl
    · rw [ite_eq_left h];exact ey
  · obtain ⟨y,hy,ey⟩ := tree_h_refines s b z x seed hs
    refine ⟨y,?_,?_⟩
    · erw [ite_eq_right h,read_element auth u (by simp;omega),bind_ok,hy,bind_ok];rfl
    · rw [ite_eq_right h];exact ey

theorem path (s : Suite) (seed : Bytes) (hs : Prepared s seed) (auth : Auth) (idx : U32)
    (a : Tree) (x : Node) :
    ∃ y, default_loop ⟨0#u32,9#u32⟩ s auth x a idx = ok y ∧
      Split.bytes y = climb shake_128s (Split.bytes x) idx.val idx.val
        (auth.val.flatMap Split.bytes) 9 seed (Address.hashTree a) := by
  let cur (n : Nat) := climb shake_128s (Split.bytes x) idx.val idx.val
    (auth.val.flatMap Split.bytes) n seed (Address.hashTree a)
  have go (n : Nat) (j : U32) (r : Node) (b : Tree) (v : U32) (hj : j.val + n = 9)
      (ev : v.val = idx.val / 2^j.val) (er : Split.bytes r = cur j.val)
      (eb : ∀ i k, Address.hashTree {b with tree_height := ⟨i⟩,tree_index := ⟨k⟩} =
        {Address.hashTree a with word2 := i.val,word3 := k.val}) :
      ∃ y, default_loop ⟨j,9#u32⟩ s auth r b v = ok y ∧ Split.bytes y = cur 9 := by
    induction n generalizing j r b v with
    | zero =>
      have done : default_loop.body s auth ⟨j,9#u32⟩ r b v = ok (.done r) := by
        rw [default_loop.body,Mono.range_next_u32,
          ite_eq_right (show ¬ j < 9#u32 by change ¬ j.val < 9;omega),bind_ok];rfl
      refine ⟨r,?_,by rw [show 9 = j.val by omega];exact er⟩
      unfold default_loop;rw [loop.eq_1];dsimp only;rw [done,bind_ok]
    | succ n ih =>
      have lt : j.val < 9 := by omega
      obtain ⟨k,hk,ek,ak⟩ := Recovery.range32 j 9#u32 lt
      obtain ⟨z,hz,ez⟩ := step_hash s seed hs auth j k lt hk ak r b v
      have ep : (parent v).val = idx.val / 2^k.val := by
        rw [parent_val,ev,ek,Nat.pow_succ,Nat.div_div_eq_div_mul]
      have en : Split.bytes z = cur k.val := by
        rw [eb,ep,ev,er,ek] at ez
        unfold cur
        rw [ek,climb_fold,climb_succ _ _ _ _ _ _ _ (by simp) le_rfl]
        exact ez
      obtain ⟨y,hy,ey⟩ := ih k z {b with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
        (parent v) (by omega) ep en eb
      refine ⟨y,?_,ey⟩
      unfold default_loop at hy ⊢
      rw [loop.eq_1];dsimp only;rw [hz,bind_ok];exact hy
  exact go 9 0#u32 x a idx rfl (by simp) rfl (fun _ _ => rfl)

end Xmss

def xmssBytes (sig : slh_dsa.xmss.XmssSig) : Bytes :=
  sig.sig.val.flatMap Split.bytes ++ sig.auth.val.flatMap Split.bytes

theorem xmss_length (sig : slh_dsa.xmss.XmssSig) : (xmssBytes sig).length = 704 := by
  rw [xmssBytes,List.length_append,flat_length _ _ 16 node_length,flat_length _ _ 16 node_length,
    Array.property,Array.property];rfl

theorem xmss_pk_from_sig_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (sig : slh_dsa.xmss.XmssSig) (idx : U32) (x : Node) (a : Wots.Address)
    (ha : a.type_const.val = 0#u32) (hc : a.chain_adrs.val = 0#u32) (hh : a.hash_adrs.val = 0#u32) :
    ∃ y, slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default s idx sig x a = ok y ∧
      Split.bytes y = xmssPkFromSig shake_128s idx.val (xmssBytes sig) (Split.bytes x) seed (Wots.view a) := by
  let b := {a with key_pair_adrs := ⟨idx⟩}
  have eb : Wots.view b =
      { (Wots.view a).setTypeAndClear WOTS_HASH with keypair := idx.val } := by
    simp [Wots.view,b,ha,hc,hh,Adrs.setTypeAndClear,WOTS_HASH]
  obtain ⟨r,hr,er⟩ := wots_pk_from_sig_refines s seed hs sig.sig x b
  have tree : ∃ c, slh_dsa.address.WotsHash.tree_adrs b = ok c ∧
      Address.hashTree c = (Wots.view a).setTypeAndClear TREE := by
    rw [slh_dsa.address.WotsHash.tree_adrs,slh_dsa.address.HashTree.Insts.Slh_dsaAddressAddress.TYPE_CONST,
      U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
    refine ⟨_,rfl,?_⟩
    simp [Address.hashTree,b,Wots.view,Adrs.setTypeAndClear,TREE]
  obtain ⟨c,ht,et⟩ := tree
  obtain ⟨y,hy,ey⟩ := Xmss.path s seed hs sig.auth idx c r
  refine ⟨y,?_,?_⟩
  · erw [slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default,Wots.clone_address,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,hr,bind_ok,ht,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,hy]
  · have lw : (sig.sig.val.flatMap Split.bytes).length = 560 := by
      rw [flat_length _ _ 16 node_length,Array.property];rfl
    have la : (sig.auth.val.flatMap Split.bytes).length = 144 := by
      rw [flat_length _ _ 16 node_length,Array.property];rfl
    rw [eb] at er
    rw [et,er] at ey
    simp only [xmssPkFromSig,xmssBytes,show shake_128s.len * shake_128s.n = 560 by rfl,
      show shake_128s.hp * shake_128s.n = 144 by rfl,← lw,← la,List.take_left,List.drop_left,
      List.take_length]
    exact ey

end SlhSignRelease
