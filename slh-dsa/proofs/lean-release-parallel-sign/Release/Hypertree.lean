import Release.Layers

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hypertree.HypertreeParams.ht_sign
namespace SlhSignRelease.Ht
open Direct Sponge
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def stateAt (sk : Node) (pk : Bytes) (x : Node) (tree : U64) (leaf : U32) (n : Nat) : State :=
  (List.range n).foldl (htStep shake_128s (Split.bytes sk) pk) ([],Split.bytes x,tree.val,leaf.val)

theorem layer (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (paths : AuthPath s sk pk) (x : Node) (tree : U64) (leaf : U32)
    (v : HtSig) (m : Node) (j : U32) (t : U64) (i : U32) (hj : j.val < 7) (hi : i.val < 512)
    (e : stateAt sk pk x tree leaf j.val = (written v j.val,Split.bytes m,t.val,i.val)) :
    ∃ (sig : Layer) (r : Node),
      slh_dsa.xmss.XmssParams.xmss_sign.default s m sk i (addr j t) = ok sig ∧
      slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default s i sig m (addr j t) = ok r ∧
      stateAt sk pk x tree leaf (j.val+1) =
        (written (v.set (UScalar.cast .Usize j) sig) (j.val+1),Split.bytes r,t.val/512,t.val%512) := by
  obtain ⟨sig,hg,eg⟩ := sign_layer s sk pk hs paths m j t i hj hi
  obtain ⟨r,hr,er⟩ := xmss_pk_from_sig_refines s pk hs sig i m (addr j t) rfl rfl rfl
  rw [addr_view] at er
  refine ⟨sig,r,hg,hr,?_⟩
  unfold stateAt at e ⊢
  rw [List.range_succ,List.foldl_append,e,List.foldl_cons,List.foldl_nil,step_spec _ _ _ _ _ _ _ sig eg,
    (set_slot v j hj sig).1,er]
  rfl

theorem pass (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (paths : AuthPath s sk pk) (x : Node) (tree : U64) (leaf : U32)
    (j k : U32) (hj : j.val < 7) (hk : Mono.range_next_u32 ⟨j,7#u32⟩ = ok (some j,⟨k,7#u32⟩))
    (v : HtSig) (r : Node) (t : U64) (l : U32) (u : Word) (z : Long)
    (e : stateAt sk pk x tree leaf j.val = (written v j.val,Split.bytes r,t.val/512,t.val%512)) :
    ∃ (w : HtSig) (r' : Node) (y : Node),
      default_loop.body s sk zero zero zero zero zero ⟨j,7#u32⟩ t l u z v r =
        ok (.cont (⟨k,7#u32⟩,up t,UScalar.cast .U32 (mask t),⟨j⟩,⟨up t⟩,w,r')) ∧
      (j.val+1 < 7 → r' = y) ∧
      stateAt sk pk x tree leaf (j.val+1) =
        (written w (j.val+1),Split.bytes y,(up t).val/512,(up t).val%512) := by
  obtain ⟨ht,el,et⟩ := indices t
  rw [← et,← el] at e
  obtain ⟨sig,y,hg,hy,ey⟩ := layer s sk pk hs paths x tree leaf v r j (up t)
    (UScalar.cast .U32 (mask t)) hj (by omega) e
  let w := v.set (UScalar.cast .Usize j) sig
  refine ⟨w,if j != 6#u32 then y else r,y,?_,?_,ey⟩
  · rw [default_loop.body,hk,bind_pair]; dsimp only
    simp only [typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U64,lift,bind_ok]
    erw [ht,bind_ok,Mono.result_expect,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
      zerocopy.byteorder.U64BigEndian.set,bind_ok,hg,bind_ok,Fors.edit v j hj,bind_pair]
    unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32
    have h6 : U32.wrapping_sub 7#u32 1#u32 = 6#u32 := by decide
    simp only [h6]
    split
    · erw [(set_slot v j hj sig).2,bind_ok,hy,bind_ok];rfl
    · rfl
  · intro hlt
    rw [ite_eq_left (bne_iff_ne.mpr (by scalar_tac))]

theorem remaining (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (paths : AuthPath s sk pk) (x : Node) (tree : U64) (leaf : U32)
    (n : Nat) (j : U32) (hj : j.val + n = 7) (v : HtSig)
    (r y : Node) (t : U64) (l : U32) (u : Word) (z : Long)
    (hy : j.val < 7 → r = y)
    (e : stateAt sk pk x tree leaf j.val = (written v j.val,Split.bytes y,t.val/512,t.val%512)) :
    ∃ out, default_loop ⟨j,7#u32⟩ s sk t l u zero z zero zero zero zero v r = ok out ∧
      htBytes out = (stateAt sk pk x tree leaf 7).1 := by
  induction n generalizing j v r y t l u z with
  | zero =>
    have done : default_loop.body s sk zero zero zero zero zero ⟨j,7#u32⟩ t l u z v r = ok (.done v) := by
      rw [default_loop.body,Mono.range_next_u32,
        ite_eq_right (show ¬ j < 7#u32 by change ¬ j.val < 7;omega),bind_ok];rfl
    refine ⟨v,?_,?_⟩
    · unfold default_loop;rw [loop.eq_1];dsimp only;rw [done,bind_ok]
    · rw [show 7 = j.val by omega,e]
      change htBytes v = written v j.val
      rw [written,List.take_of_length_le (by simp;omega)]
      rfl
  | succ n ih =>
    have lt : j.val < 7 := by omega
    obtain rfl := hy lt
    obtain ⟨k,hk,ek,_⟩ := Fors.range32 j 7#u32 lt
    obtain ⟨w,r',y',hw,hr',ey⟩ := pass s sk pk hs paths x tree leaf j k lt hk v r t l u z e
    rw [← ek] at hr' ey
    obtain ⟨out,ho,eo⟩ := ih k (by omega) w r' y' (up t) (UScalar.cast .U32 (mask t)) ⟨j⟩ ⟨up t⟩ hr' ey
    refine ⟨out,?_,eo⟩
    unfold default_loop at ho ⊢
    rw [loop.eq_1];dsimp only;rw [hw,bind_ok];exact ho

theorem init_addr :
    slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default = ok (addr 0#u32 0#u64) := by
  rw [slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default,
    U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
  rfl

def blank : HtSig := Array.repeat 7#usize
  ⟨Array.repeat 35#usize (Array.repeat 16#usize 0#u8),Array.repeat 9#usize (Array.repeat 16#usize 0#u8)⟩

theorem blank_init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result HtSig) = ok blank := by
  simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,blank]

theorem ht_sign_of_auth (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (paths : AuthPath s sk pk) (x : Node) (tree : U64) (leaf : U32) (hl : leaf.val < 512) :
    ∃ out, htCall s x sk tree leaf = ok out ∧ htBytes out =
        htSign shake_128s (Split.bytes x) (Split.bytes sk) pk tree.val leaf.val := by
  obtain ⟨sig,r,hg,hr,er⟩ := layer s sk pk hs paths x tree leaf blank x 0#u32 tree leaf
    (by decide) hl (by simp [stateAt,written])
  let w := blank.set (UScalar.cast .Usize 0#u32) sig
  obtain ⟨out,ho,eo⟩ := remaining s sk pk hs paths x tree leaf 6 1#u32 rfl w r r tree leaf zero ⟨tree⟩
    (fun _ => rfl) er
  refine ⟨out,?_,eo⟩
  have e0 : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by rw [Fors.index_cast];rfl)
  have write := Fors.edit blank 0#u32 (by decide)
  have read := (set_slot blank 0#u32 (by decide) sig).2
  rw [e0] at write
  unfold htCall
  erw [slh_dsa.hypertree.HypertreeParams.ht_sign.default,init_addr,bind_ok,
    zerocopy.byteorder.U64BigEndian.set,bind_ok,blank_init,bind_ok,hg,bind_ok,write,bind_pair]
  dsimp only
  rw [e0] at read
  erw [read,bind_ok,hr,bind_ok,Mono.range_into_iter,bind_ok,
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32]
  dsimp only [w] at ho
  rw [e0] at ho
  erw [ho,bind_ok]

end SlhSignRelease.Ht
