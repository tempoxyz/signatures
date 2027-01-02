import Release.MatVec
import MlDsaGateB.Codec

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open MlRelease.DecodeStrict MlRelease.Wire ml_dsa.encode module_lattice.algebra Spec.Fips204
namespace MlRelease
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem shift_or (a b : U32) (k : U32) (hk : k.val ≤ 18)
    (ha : a.val < 2^k.val) (hb : b.val < 64) :
    (a ||| b.wrapping_shl k : U32).val = a.val + b.val * 2^k.val := by
  have es : (b.wrapping_shl k).val = b.val * 2^k.val := by
    change (b.bv <<< (k.val % 32)).toNat = _
    rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    exact lt_of_le_of_lt (Nat.mul_le_mul (show b.val ≤ 64 by omega)
      (Nat.pow_le_pow_right (by decide) hk)) (by decide)
  have hor (x y : U32) : (x ||| y : U32).val = x.val ||| y.val := BitVec.toNat_or x.bv y.bv
  rw [hor, es, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.add_comm,
    Nat.shiftLeft_eq]

private theorem byte32 (v : U32) (j : Usize) (hj : j.val < 4) :
    ∃ b, Array.index_usize (core.num.U32.to_le_bytes v) j = ok b ∧
      byte b = UInt8.ofNat ((v.val / 2^(8*j.val)) % 256) := by
  refine ⟨_, array_index_ok _ _ hj, ?_⟩
  simp only [core.num.U32.to_le_bytes, Array.from_val, List.getElem_map]
  have e : v.bv.toLEBytes[j.val]'(by simp; omega) = (v.bv >>> (8*j.val)).setWidth 8 := by
    apply BitVec.eq_of_getElem_eq
    intro k hk
    rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hk (by omega)]
    simp; rfl
  rw [e]
  apply UInt8.toNat_inj.mp
  change ((v.bv >>> (8*j.val)).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_mod (v.val / 2^(8*j.val)) 256).symm

/-- One summand in the six-bit branch of the shared encoder. -/
private def group (p : _root_.Array Nat) (i : Nat) : Bytes :=
  let packed := p[4*i]! + p[4*i+1]! * 64 + p[4*i+2]! * 4096 + p[4*i+3]! * 262144
  [UInt8.ofNat (packed % 256), UInt8.ofNat ((packed / 256) % 256),
    UInt8.ofNat ((packed / 65536) % 256)]

private theorem write_byte (s : Slice U8) (j : Usize) (b : U8) (hj : j.val < s.val.length) :
    ∃ old, Slice.index_mut_usize s j = ok (old, s.set j) ∧
      (s.set j b).val.length = s.val.length ∧
      (s.set j b).val.take (j.val+1) = s.val.take j.val ++ [b] := by
  refine ⟨s.val[j.val], ?_, by simp, ?_⟩
  · unfold Slice.index_mut_usize
    rw [slice_index_ok s j hj, bind_tc_ok]
  · rw [Slice.set_val_eq, prefix_write _ _ _ hj]

private theorem pack_step (w : Polynomial) (i : Usize) (hi : i.val < 64)
    (hw : ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val < 44)
    (dst : Slice U8) (hl : dst.val.length = 192) :
    ∃ k out, encode_w1_6bit_inline_loop.body w ⟨i,64#usize⟩ dst = ok (.cont (⟨k,64#usize⟩,out)) ∧
      k.val = i.val+1 ∧ out.val.length = 192 ∧
      (out.val.take (3*k.val)).map byte = (dst.val.take (3*i.val)).map byte ++
        group (w.val.map (·.val)).toArray i.val := by
  obtain ⟨k,hk,ek⟩ := range_next_lt i 64#usize hi
  obtain ⟨j,hj,ej⟩ := wrapping_mul_ok 4#usize i (by scalar_tac)
  change j.val = 4 * i.val at ej
  obtain ⟨j1,h1,e1⟩ := wrapping_add_ok j 1#usize (by scalar_tac)
  obtain ⟨j2,h2,e2⟩ := wrapping_add_ok j 2#usize (by scalar_tac)
  obtain ⟨j3,h3,e3⟩ := wrapping_add_ok j 3#usize (by scalar_tac)
  simp only [show (1#usize).val = 1 by rfl, show (2#usize).val = 2 by rfl,
    show (3#usize).val = 3 by rfl, ej] at e1 e2 e3
  let a := w.val[j.val]'(by simp; omega)
  let b := w.val[j1.val]'(by simp; omega)
  let c := w.val[j2.val]'(by simp; omega)
  let d := w.val[j3.val]'(by simp; omega)
  have ha : a.val < 44 := hw _ (by omega)
  have hb : b.val < 44 := hw _ (by omega)
  have hc : c.val < 44 := hw _ (by omega)
  have hd : d.val < 44 := hw _ (by omega)
  let ab := a ||| U32.wrapping_shl b (IScalar.hcast .U32 6#i32)
  let abc := ab ||| U32.wrapping_shl c (IScalar.hcast .U32 12#i32)
  let v := abc ||| U32.wrapping_shl d (IScalar.hcast .U32 18#i32)
  have eab : ab.val = a.val + b.val * 64 := shift_or a b (IScalar.hcast .U32 6#i32)
    (by decide) (by change a.val < 64; omega) (by omega)
  have eabc : abc.val = ab.val + c.val * 4096 := shift_or ab c (IScalar.hcast .U32 12#i32)
    (by decide) (by change ab.val < 4096; omega) (by omega)
  have ev : v.val = abc.val + d.val * 262144 := shift_or abc d (IScalar.hcast .U32 18#i32)
    (by decide) (by change abc.val < 262144; omega) (by omega)
  obtain ⟨x,hx,ex⟩ := byte32 v 0#usize (by decide)
  obtain ⟨y,hy,ey⟩ := byte32 v 1#usize (by decide)
  obtain ⟨z,hz,ez⟩ := byte32 v 2#usize (by decide)
  obtain ⟨u,hu,eu⟩ := wrapping_mul_ok 3#usize i (by scalar_tac)
  change u.val = 3*i.val at eu
  obtain ⟨u1,hu1,eu1⟩ := wrapping_add_ok u 1#usize (by scalar_tac)
  obtain ⟨u2,hu2,eu2⟩ := wrapping_add_ok u 2#usize (by scalar_tac)
  change u1.val = u.val + 1 at eu1
  change u2.val = u.val + 2 at eu2
  obtain ⟨_,wx,lx,px⟩ := write_byte dst u x (by omega)
  obtain ⟨_,wy,ly,py⟩ := write_byte (dst.set u x) u1 y (by omega)
  obtain ⟨_,wz,lz,pz⟩ := write_byte ((dst.set u x).set u1 y) u2 z (by omega)
  refine ⟨k,_,?_,ek,lz.trans (ly.trans (lx.trans hl)),?_⟩
  · rw [encode_w1_6bit_inline_loop.body, hk, Sponge.bind_pair]
    simp only [lift, bind_ok, hj, h1, h2, h3, array_index_ok w j (by simp; omega),
      array_index_ok w j1 (by simp; omega), array_index_ok w j2 (by simp; omega),
      array_index_ok w j3 (by simp; omega)]
    erw [hx, bind_ok, hu, wx, Sponge.bind_pair, hy, bind_ok, hu1, wy, Sponge.bind_pair, hz, bind_ok, hu2, wz, Sponge.bind_pair]
  · rw [show 3*k.val = u2.val+1 by omega, pz, show u2.val = u1.val+1 by omega, py, eu1, px, eu]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, ex, ey, ez, ev, eabc, eab, group]
    simp only [a,b,c,d,ej,e1,e2,e3]
    have get (n : Nat) (hn : n < 256) :
        (w.val.map (·.val)).toArray[n]! = (w.val[n]'(by simp; omega)).val := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_toArray, List.getElem_map]
    rw [get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega)]
    rw [show 2^(8*(0#usize).val) = 1 by rfl, Nat.div_one]
    rfl

/-- Algorithm 28, one 192-byte row, with arbitrary prior buffer contents. -/
theorem encode_w1_refines (w : Polynomial) (dst : Slice U8)
    (hw : ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val < 44)
    (hl : dst.val.length = 192) :
    ∃ out, encode_w1_6bit_inline w dst = ok out ∧
      bytes out = encodeW1Poly mlDsa44.w1Bits (w.val.map (·.val)).toArray := by
  let p := (w.val.map (·.val)).toArray
  let inv (i : Nat) (s : Slice U8) :=
    (s.val.take (3*i)).map byte = (List.range i).flatMap (group p)
  have go (n : Nat) (i : Usize) (s : Slice U8) (hn : i.val + n = 64) (hs : s.val.length = 192)
      (hp : inv i.val s) :
      ∃ out, encode_w1_6bit_inline_loop ⟨i,64#usize⟩ w s = ok out ∧
        bytes out = (List.range 64).flatMap (group p) := by
    induction n generalizing i s with
    | zero =>
      have ei : i.val = 64 := by omega
      refine ⟨s, ?_, ?_⟩
      · have done : encode_w1_6bit_inline_loop.body w ⟨i,64#usize⟩ s = ok (.done s) := by
          rw [encode_w1_6bit_inline_loop.body, range_next_ge i 64#usize (by simp [ei]), bind_ok]; rfl
        unfold encode_w1_6bit_inline_loop
        rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
      · unfold inv at hp
        rw [ei, List.take_of_length_le (by omega)] at hp
        exact hp
    | succ n ih =>
      obtain ⟨k, t, step, ek, ht, et⟩ := pack_step w i (by omega) hw s hs
      have hp' : inv k.val t := by
        unfold inv at hp ⊢
        rw [et, hp, ek, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨out,ho,eo⟩ := ih k t (by omega) ht hp'
      refine ⟨out, ?_, eo⟩
      unfold encode_w1_6bit_inline_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [step, bind_ok]; exact ho
  obtain ⟨out,ho,eo⟩ := go 64 0#usize dst rfl hl (by simp [inv])
  refine ⟨out, ?_, eo⟩
  rw [encode_w1_6bit_inline, Mono.range_into_iter, bind_ok, ho]

open KeyMath ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams

private theorem segment (out : Array U8 768#usize) (i j : Usize)
    (len : i.val + 192 = j.val) (bound : j.val ≤ 768) :
    ∃ dst back, Mono.array_index_mut_range out ⟨i,j⟩ = ok (dst,back) ∧
      dst.val.length = 192 ∧ ∀ src : Slice U8, src.val.length = 192 →
      ((back src).val.take j.val).map byte = (out.val.take i.val).map byte ++ bytes src := by
  have hrg : i ≤ j ∧ j.val ≤ out.to_slice.length := by
    change i.val ≤ j.val ∧ _
    simp;omega
  unfold Mono.array_index_mut_range Array.to_slice_mut
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range out.to_slice ⟨i,j⟩) _ = ok (dst,back) ∧ _
  unfold Mono.slice_index_mut_range core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  rw [ite_eq_left hrg,Sponge.bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice];omega,?_⟩
  intro src ls
  have l : (out.val.take i.val ++ src.val).length = j.val := by
    rw [List.length_append,List.length_take,out.property,Nat.min_eq_left (by simp;omega),ls,len]
  rw [Array.from_slice_val _ _ (by simp)]
  simp only [Array.val_to_slice,Slice.from_val]
  rw [List.setSlice!]
  simp only [out.property,show (768#usize).val = 768 by rfl,Nat.min_eq_left (by omega : src.val.length ≤ 768-i.val),
    List.take_length,List.take_left' l,List.map_append];rfl

private def rowBytes (x : Vec) (i : Nat) := encodeW1Poly mlDsa44.w1Bits (vectorView x)[i]!

theorem w1_refines (x : Vec) (hx : ∀ p ∈ x.val, ∀ e ∈ p.val, e.val < 44) :
    ∃ out, encode_w1 x = ok out ∧ wire out = w1Encode mlDsa44 (vectorView x) := by
  let inv (i : Nat) (a : Array U8 768#usize) :=
    (a.val.take (i*192)).map byte = (List.range i).flatMap (rowBytes x)
  have go (rem : Nat) (i : Usize) (hr : i.val+rem=4) (a : Array U8 768#usize) (h : inv i.val a) :
      ∃ out, encode_w1_loop ⟨i,4#usize⟩ x a 192#usize = ok out ∧ inv 4 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 4 := by omega
      refine ⟨a,?_,e ▸ h⟩
      unfold encode_w1_loop
      rw [loop.eq_1];simp [encode_w1_loop.body,range_next_ge i 4#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < 4 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 4#usize hi
      obtain ⟨s,hs,es⟩ := wrapping_mul_ok i 192#usize (by scalar_tac)
      obtain ⟨e,he,ee⟩ := wrapping_add_ok s 192#usize (by scalar_tac)
      change s.val = i.val*192 at es
      change e.val = s.val+192 at ee
      obtain ⟨dst,back,hd,ld,hout⟩ := segment a s e ee.symm (by omega)
      let p := entry x i.val hi
      obtain ⟨b,hb,eb⟩ := encode_w1_refines p dst
        (fun _ _ => hx _ (List.getElem_mem _) _ (List.getElem_mem _)) ld
      have enc : encode_w1_poly p dst = ok b := by
        have ne : dst.len ≠ 128#usize := by
          intro eq
          have hlen : dst.len.val = 128 := by rw [eq];rfl
          simp [Slice.len,ld] at hlen
        simp [encode_w1_poly,has_avx512,has_avx2,ne,hb]
      have lb : b.val.length = 192 := by
        have l := congrArg List.length eb
        simp only [bytes,List.length_map,encodeW1Poly,show mlDsa44.w1Bits = 6 by rfl,↓reduceIte] at l
        rw [l]
        exact MlDsaGateB.Codec.flatMap_range_length 3 64 (by intros;rfl)
      have step : encode_w1_loop.body 192#usize ⟨i,4#usize⟩ x a =
          ok (.cont (⟨k,4#usize⟩,x,back b)) := by
        rw [encode_w1_loop.body,hk,Sponge.bind_pair];dsimp only
        simp only [lift,bind_ok,hs,he,ha_index_ok x i hi,Mono.identity]
        apply bind_step hd
        apply bind_step enc;rfl
      have h' : inv k.val (back b) := by
        unfold inv at h ⊢
        rw [show k.val*192 = e.val by omega,hout _ lb,es,h,ek,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,rowBytes,view_at x i.val hi,eb];rfl
      obtain ⟨out,ho,eo⟩ := ih k (by omega) _ h'
      refine ⟨out,?_,eo⟩
      unfold encode_w1_loop at ho ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ho
  obtain ⟨a,ha⟩ : ∃ a : Array U8 768#usize, Mono.ha_default = ok a := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  obtain ⟨out,ho,eo⟩ := go 4 0#usize rfl a (by simp [inv])
  refine ⟨out,?_,?_⟩
  · rw [encode_w1,ha,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE,
      typenum.uint.UInt_65.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · unfold inv at eo
    rw [List.take_of_length_le (by simp : out.val.length ≤ 4*192)] at eo
    exact eo

end MlRelease
