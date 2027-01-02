import Release.MatVec
import MlDsaGateB.Codec

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open MlRelease87.DecodeStrict MlRelease87.Wire ml_dsa.encode module_lattice.algebra Spec.Fips204
namespace MlRelease87
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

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

/-- One byte in the four-bit branch of Algorithm 28. -/
private def group (p : _root_.Array Nat) (i : Nat) : UInt8 :=
  UInt8.ofNat (p[2*i]! % 16 + p[2*i+1]! % 16 * 16)

private theorem join (a b : U8) (ha : a.val < 16) (hb : b.val < 16) :
    (a ||| U8.wrapping_shl b (IScalar.hcast .U32 4#i32) : U8).val = a.val + b.val * 16 := by
  change (a.bv ||| (b.bv <<< (4 : Nat))).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change a.val ||| (b.val * 2^4 % 256) = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.or_comm,← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (show a.val < 2^4 from ha),Nat.add_comm,Nat.shiftLeft_eq]

private theorem write_byte (s : Slice U8) (j : Usize) (b : U8) (hj : j.val < s.val.length) :
    ∃ old, Slice.index_mut_usize s j = ok (old, s.set j) ∧
      (s.set j b).val.length = s.val.length ∧
      (s.set j b).val.take (j.val+1) = s.val.take j.val ++ [b] := by
  refine ⟨s.val[j.val], ?_, by simp, ?_⟩
  · unfold Slice.index_mut_usize
    rw [slice_index_ok s j hj, bind_tc_ok]
  · rw [Slice.set_val_eq, prefix_write _ _ _ hj]

private theorem low (a : U32) (ha : a.val < 16) :
    ∃ b, Array.index_usize (core.num.U32.to_le_bytes a) 0#usize = ok b ∧ b.val = a.val := by
  obtain ⟨b,hb,e⟩ := byte32 a 0#usize (by decide)
  refine ⟨b,hb,?_⟩
  have v := congrArg UInt8.toNat e
  rw [UInt8.toNat_ofNat'] at v
  change b.val = a.val / 1 % 256 % 256 at v
  omega

private theorem pack_step (w : Polynomial) (i : Usize) (hi : i.val < 128)
    (hw : ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val < 16)
    (dst : Slice U8) (hl : dst.val.length = 128) :
    ∃ k out, encode_w1_4bit_inline_loop.body w ⟨i,128#usize⟩ dst = ok (.cont (⟨k,128#usize⟩,out)) ∧
      k.val = i.val+1 ∧ out.val.length = 128 ∧
      (out.val.take k.val).map byte = (dst.val.take i.val).map byte ++
        [group (w.val.map (·.val)).toArray i.val] := by
  obtain ⟨k,hk,ek⟩ := range_next_lt i 128#usize hi
  obtain ⟨j,hj,ej⟩ := wrapping_mul_ok 2#usize i (by scalar_tac)
  change j.val = 2 * i.val at ej
  obtain ⟨j1,h1,e1⟩ := wrapping_add_ok j 1#usize (by scalar_tac)
  change j1.val = j.val + 1 at e1
  let a := w.val[j.val]'(by simp; omega)
  let b := w.val[j1.val]'(by simp; omega)
  have ha : a.val < 16 := hw _ (by omega)
  have hb : b.val < 16 := hw _ (by omega)
  obtain ⟨x,hx,ex⟩ := low a ha
  obtain ⟨y,hy,ey⟩ := low b hb
  let v := x ||| U8.wrapping_shl y (IScalar.hcast .U32 4#i32)
  have ev : v.val = a.val + b.val * 16 := by rw [show v.val = _ from join x y (by omega) (by omega),ex,ey]
  obtain ⟨_,wr,l,p⟩ := write_byte dst i v (by omega)
  refine ⟨k,_,?_,ek,l.trans hl,?_⟩
  · rw [encode_w1_4bit_inline_loop.body, hk, Sponge.bind_pair]
    simp only [lift, bind_ok, hj, h1, array_index_ok w j (by simp; omega),
      array_index_ok w j1 (by simp; omega)]
    erw [hx, bind_ok, hy, bind_ok, wr, Sponge.bind_pair]
  · rw [ek,p,List.map_append,List.map_singleton]
    have get (n : Nat) (hn : n < 256) :
        (w.val.map (·.val)).toArray[n]! = (w.val[n]'(by simp; omega)).val := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_toArray, List.getElem_map]
    have ga : (w.val.map (·.val)).toArray[2*i.val]! = a.val := by
      rw [← ej,get _ (by omega)]
    have gb : (w.val.map (·.val)).toArray[2*i.val+1]! = b.val := by
      rw [← ej,← e1,get _ (by omega)]
    rw [group,ga,gb,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
    congr 2
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    change v.val = (a.val + b.val * 16) % 256
    omega

/-- Algorithm 28, one 128-byte row, with arbitrary prior buffer contents. -/
theorem encode_w1_refines (w : Polynomial) (dst : Slice U8)
    (hw : ∀ j (hj : j < 256), (w.val[j]'(by simp; omega)).val < 16)
    (hl : dst.val.length = 128) :
    ∃ out, encode_w1_4bit_inline w dst = ok out ∧
      bytes out = encodeW1Poly mlDsa87.w1Bits (w.val.map (·.val)).toArray := by
  let p := (w.val.map (·.val)).toArray
  let inv (i : Nat) (s : Slice U8) :=
    (s.val.take i).map byte = (List.range i).map (group p)
  have go (n : Nat) (i : Usize) (s : Slice U8) (hn : i.val + n = 128) (hs : s.val.length = 128)
      (hp : inv i.val s) :
      ∃ out, encode_w1_4bit_inline_loop ⟨i,128#usize⟩ w s = ok out ∧
        bytes out = (List.range 128).map (group p) := by
    induction n generalizing i s with
    | zero =>
      have ei : i.val = 128 := by omega
      refine ⟨s, ?_, ?_⟩
      · have done : encode_w1_4bit_inline_loop.body w ⟨i,128#usize⟩ s = ok (.done s) := by
          rw [encode_w1_4bit_inline_loop.body, range_next_ge i 128#usize (by simp [ei]), bind_ok]; rfl
        unfold encode_w1_4bit_inline_loop
        rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
      · unfold inv at hp
        rw [ei, List.take_of_length_le (by omega)] at hp
        exact hp
    | succ n ih =>
      obtain ⟨k, t, step, ek, ht, et⟩ := pack_step w i (by omega) hw s hs
      have hp' : inv k.val t := by
        unfold inv at hp ⊢
        rw [et, hp, ek, List.range_succ, List.map_append, List.map_singleton]
      obtain ⟨out,ho,eo⟩ := ih k t (by omega) ht hp'
      refine ⟨out, ?_, eo⟩
      unfold encode_w1_4bit_inline_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [step, bind_ok]; exact ho
  obtain ⟨out,ho,eo⟩ := go 128 0#usize dst rfl hl (by simp [inv])
  refine ⟨out, ?_, eo⟩
  rw [encode_w1_4bit_inline, Mono.range_into_iter, bind_ok, ho]

open KeyMath ml_dsa.MlDsa87.Insts.Ml_dsaParamSignatureParams

private theorem segment (out : Array U8 1024#usize) (i j : Usize)
    (len : i.val + 128 = j.val) (bound : j.val ≤ 1024) :
    ∃ dst back, Mono.array_index_mut_range out ⟨i,j⟩ = ok (dst,back) ∧
      dst.val.length = 128 ∧ ∀ src : Slice U8, src.val.length = 128 →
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
  simp only [out.property,show (1024#usize).val = 1024 by rfl,Nat.min_eq_left (by omega : src.val.length ≤ 1024-i.val),
    List.take_length,List.take_left' l,List.map_append];rfl

private def rowBytes (x : Vec) (i : Nat) := encodeW1Poly mlDsa87.w1Bits (vectorView x)[i]!

theorem w1_refines (x : Vec) (hx : ∀ p ∈ x.val, ∀ e ∈ p.val, e.val < 16) :
    ∃ out, encode_w1 x = ok out ∧ wire out = w1Encode mlDsa87 (vectorView x) := by
  let inv (i : Nat) (a : Array U8 1024#usize) :=
    (a.val.take (i*128)).map byte = (List.range i).flatMap (rowBytes x)
  have go (rem : Nat) (i : Usize) (hr : i.val+rem=8) (a : Array U8 1024#usize) (h : inv i.val a) :
      ∃ out, encode_w1_loop ⟨i,8#usize⟩ x a 128#usize = ok out ∧ inv 8 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 8 := by omega
      refine ⟨a,?_,e ▸ h⟩
      unfold encode_w1_loop
      rw [loop.eq_1];simp [encode_w1_loop.body,range_next_ge i 8#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < 8 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 8#usize hi
      obtain ⟨s,hs,es⟩ := wrapping_mul_ok i 128#usize (by scalar_tac)
      obtain ⟨e,he,ee⟩ := wrapping_add_ok s 128#usize (by scalar_tac)
      change s.val = i.val*128 at es
      change e.val = s.val+128 at ee
      obtain ⟨dst,back,hd,ld,hout⟩ := segment a s e ee.symm (by omega)
      let p := entry x i.val hi
      obtain ⟨b,hb,eb⟩ := encode_w1_refines p dst
        (fun _ _ => hx _ (List.getElem_mem _) _ (List.getElem_mem _)) ld
      have enc : encode_w1_poly p dst = ok b := by
        have len : dst.len = 128#usize := by
          apply UScalar.eq_of_val_eq; simp [Slice.len,ld]
        simp [encode_w1_poly,has_avx512,has_avx2,len,hb]
      have lb : b.val.length = 128 := by
        have l := congrArg List.length eb
        simpa [bytes,encodeW1Poly,show mlDsa87.w1Bits = 4 by rfl] using l
      have step : encode_w1_loop.body 128#usize ⟨i,8#usize⟩ x a =
          ok (.cont (⟨k,8#usize⟩,x,back b)) := by
        rw [encode_w1_loop.body,hk,Sponge.bind_pair];dsimp only
        simp only [lift,bind_ok,hs,he,ha_index_ok x i hi,Mono.identity]
        apply bind_step hd
        apply bind_step enc;rfl
      have h' : inv k.val (back b) := by
        unfold inv at h ⊢
        rw [show k.val*128 = e.val by omega,hout _ lb,es,h,ek,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,rowBytes,view_at x i.val hi,eb];rfl
      obtain ⟨out,ho,eo⟩ := ih k (by omega) _ h'
      refine ⟨out,?_,eo⟩
      unfold encode_w1_loop at ho ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ho
  obtain ⟨a,ha⟩ : ∃ a : Array U8 1024#usize, Mono.ha_default = ok a := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  obtain ⟨out,ho,eo⟩ := go 8 0#usize rfl a (by simp [inv])
  refine ⟨out,?_,?_⟩
  · rw [encode_w1,ha,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE,
      typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · unfold inv at eo
    rw [List.take_of_length_le (by simp : out.val.length ≤ 8*128)] at eo
    exact eo

end MlRelease87
