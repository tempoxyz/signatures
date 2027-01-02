import Release.Word

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204 MlDsaGateB.WitnessFast
open ml_dsa.encode module_lattice.algebra
namespace MlRelease.Codec
open Wire DecodeStrict Power
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem copy {N : Usize} (out : Array U8 N) (i j : Usize) (src : Slice U8)
    (len : i.val + src.val.length = j.val) (bound : j.val ≤ N.val) :
    ∃ dst back, Mono.array_index_mut_range out ⟨i,j⟩ = ok (dst,back) ∧
      Mono.slice_copy_from_slice dst src = ok src ∧
      ((back src).val.take j.val).map byte = (out.val.take i.val).map byte ++ bytes src := by
  have hrg : i ≤ j ∧ j.val ≤ out.to_slice.length := by
    change i.val ≤ j.val ∧ _
    simp;omega
  obtain ⟨dst,back,hd,hl,hb⟩ : ∃ (dst : Slice U8) (back : Slice U8 → Array U8 N),
      Mono.array_index_mut_range out ⟨i,j⟩ = ok (dst,back) ∧ dst.val.length = src.val.length ∧
      (back src).val = out.val.setSlice! i.val src.val := by
    unfold Mono.array_index_mut_range Array.to_slice_mut
    change ∃ dst back, Std.bind (Mono.slice_index_mut_range out.to_slice ⟨i,j⟩) _ = ok (dst,back) ∧ _
    unfold Mono.slice_index_mut_range core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    rw [ite_eq_left hrg,Sponge.bind_pair]
    refine ⟨_,_,rfl,?_,?_⟩
    · simp [List.slice];omega
    · rw [Array.from_slice_val _ _ (by simp)];simp
  have el : dst.len = src.len := by apply UScalar.eq_of_val_eq; simp [Slice.len,hl]
  refine ⟨dst,back,hd,?_,?_⟩
  · rw [Mono.slice_copy_from_slice,core.slice.Slice.copy_from_slice,ite_eq_left el]
  · have l : (out.val.take i.val ++ src.val).length = j.val := by
      rw [List.length_append,List.length_take,out.property,Nat.min_eq_left (by omega),len]
    rw [hb,List.setSlice!]
    simp only [out.property,Nat.min_eq_left (by omega : src.val.length ≤ N.val-i.val),
      List.take_length,List.take_left' l,List.map_append];rfl

private theorem five (v : U128) :
    ∃ s, Mono.array_index_range_to (core.num.U128.to_le_bytes v) ⟨5#usize⟩ = ok s ∧
      s.val.length = 5 ∧ bytes s = natToBytesLE v.val 5 := by
  unfold Mono.array_index_range_to Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
  rw [ite_eq_left (by simp)]
  refine ⟨_,rfl,by simp [List.slice],?_⟩
  simp only [bytes,Slice.from_val,Array.val_to_slice,List.slice,List.drop_zero,Nat.sub_zero,
    core.num.U128.to_le_bytes,Array.from_val]
  apply List.ext_getElem (by simp [nb_length])
  intro j _ hj
  have h : j < 5 := by simpa [nb_length] using hj
  rw [List.getElem_map,List.getElem_take,List.getElem_map]
  have e : v.bv.toLEBytes[j]'(by simp;omega) = (v.bv >>> (8*j)).setWidth 8 := by
    apply BitVec.eq_of_getElem_eq
    intro k hk
    rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hk (by omega)]
    simp; rfl
  have nb := nb_get v.val 5 j h
  rw [List.getElem?_eq_getElem hj] at nb
  rw [e,Option.some.inj nb]
  apply UInt8.toNat_inj.mp
  change ((v.bv >>> (8*j)).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact (Nat.mod_mod (v.val / 256^j) 256).symm

private theorem extend (cs : List Nat) (s o : Nat) (len : s ≤ cs.length) (e : 10*s = 8*o) :
    natToBytesLE (packNat 10 (cs.take s)) o ++
      natToBytesLE (packNat 10 ((cs.drop s).take 4)) 5 =
        natToBytesLE (packNat 10 (cs.take (s+4))) (o+5) := by
  have l : (cs.take s).length = s := by simp [len]
  have p : 2 ^ (10*(cs.take s).length) = 256 ^ o := by rw [l,e,Nat.pow_mul]
  have lt := packNat_lt 10 (cs.take s)
  rw [p] at lt
  rw [nb_append _ _ _ _ lt,← p,← pack_append]
  have eq := List.take_append_drop s (cs.take (s+4))
  rw [List.take_take,Nat.min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left] at eq
  rw [eq]

theorem public_row (p : Polynomial) (hp : ∀ x ∈ p.val, High x) :
    ∃ out, pack_poly p = ok out ∧ wire out = packPoly 10 (coeffs p) := by
  let inv (s o : Usize) (out : Array U8 320#usize) :=
    (out.val.take o.val).map byte = natToBytesLE (packNat 10 ((coeffs p).take s.val)) o.val
  have go (rem : Nat) (s o : Usize) (hs : s.val+4*rem=256) (ho : o.val+5*rem=320)
      (a : Array U8 320#usize) (ha : inv s o a) :
      ∃ out, pack_poly_loop0 p 4#usize 5#usize a s o = ok out ∧ wire out = packPoly 10 (coeffs p) := by
    induction rem generalizing s o a with
    | zero =>
      have es : s.val = 256 := by omega
      have eo : o.val = 320 := by omega
      refine ⟨a,?_,?_⟩
      · unfold pack_poly_loop0
        rw [loop.eq_1];simp [pack_poly_loop0.body,show ¬ s < 256#usize by scalar_tac]
      · unfold inv at ha
        rw [es,eo,List.take_of_length_le (by simp : a.val.length ≤ 320),
          List.take_of_length_le (by simp [coeffs] : (coeffs p).length ≤ 256)] at ha
        exact ha
    | succ n ih =>
      obtain ⟨w,hw,ew⟩ := word p hp s (by omega)
      obtain ⟨t,ht,et⟩ := wrapping_add_ok s 4#usize (by scalar_tac)
      obtain ⟨k,hk,ek⟩ := wrapping_add_ok o 5#usize (by scalar_tac)
      change t.val = s.val+4 at et
      change k.val = o.val+5 at ek
      obtain ⟨src,hsrc,ls,es⟩ := five w
      obtain ⟨dst,back,hd,cp,hb⟩ := copy a o k src (by omega) (by change k.val ≤ 320;omega)
      have step : pack_poly_loop0.body 4#usize 5#usize p a s o =
          ok (.cont (p,back src,t,k)) := by
        rw [pack_poly_loop0.body,ite_eq_left (show s < 256#usize by scalar_tac),
          Mono.range_into_iter,bind_ok,hw,Sponge.bind_pair]
        simp only [lift,bind_ok,ht,hk]
        apply bind_step hd
        apply bind_step hsrc
        apply bind_step cp; rfl
      have h' : inv t k (back src) := by
        unfold inv at ha ⊢
        rw [hb,ha,es,ew,et,ek]
        apply extend _ _ _ (by simp [coeffs];omega) (by omega)
      obtain ⟨out,hout,eout⟩ := ih t k (by omega) (by omega) _ h'
      refine ⟨out,?_,eout⟩
      unfold pack_poly_loop0 at hout ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hout
  obtain ⟨a,ha⟩ : ∃ a : Array U8 320#usize, Mono.ha_default = ok a := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  rw [pack_poly,ha,bind_ok,typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE,
    typenum.uint.UInt_14.Insts.TypenumMarker_traitsUnsigned.USIZE]
  exact go 64 0#usize 0#usize rfl rfl a (by simp [inv,natToBytesLE])

end MlRelease.Codec
