import Release.PublicRow
import Release.Seeds

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams
open ml_dsa.verifying.VerifyingKeyMlDsa65
namespace MlRelease.Codec
open Wire DecodeStrict Power KeyMath
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem concat {n m k : Usize} [c : ConcatSize n m k] (a : Array U8 n) (b : Array U8 m) :
    ∃ out : Array U8 k, Mono.ha_concat a b = ok out ∧ wire out = wire a ++ wire b := by
  have l : (a.val ++ b.val).length = k.val := by rw [List.length_append,a.property,b.property,c.size]
  refine ⟨Array.from _ l,?_,?_⟩
  · simp only [Mono.ha_concat,dite_eq_left l]
  · rw [wire,Array.from_val,List.map_append];rfl

def highBytes (x : Vec) (j : Nat) := packPoly 10 (vectorView x)[j]!.toList

private theorem encode_high (x : Vec) (hx : All High x) :
    ∃ out, encode_t1 x = ok out ∧ wire out = (List.range 6).flatMap (highBytes x) := by
  let inv (i : Nat) (a : Array U8 1920#usize) :=
    (a.val.take (i*320)).map byte = (List.range i).flatMap (highBytes x)
  have go (rem : Nat) (i : Usize) (hr : i.val+rem=6) (a : Array U8 1920#usize) (h : inv i.val a) :
      ∃ out, encode_t1_loop ⟨i,6#usize⟩ x a = ok out ∧ inv 6 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 6 := by omega
      refine ⟨a,?_,e ▸ h⟩
      unfold encode_t1_loop
      rw [loop.eq_1];simp [encode_t1_loop.body,range_next_ge i 6#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < 6 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 6#usize hi
      obtain ⟨b,hb,eb⟩ := public_row (entry x i.val hi) (hx _ (List.getElem_mem _))
      obtain ⟨s,hs,es⟩ := wrapping_mul_ok i 320#usize (by scalar_tac)
      obtain ⟨e,he,ee⟩ := wrapping_add_ok s 320#usize (by scalar_tac)
      change s.val = i.val*320 at es
      change e.val = s.val+320 at ee
      obtain ⟨dst,back,hd,cp,hout⟩ := copy a s e b.to_slice (by simp [ee]) (by change e.val ≤ 1920;omega)
      have step : encode_t1_loop.body ⟨i,6#usize⟩ x a =
          ok (.cont (⟨k,6#usize⟩,x,back b.to_slice)) := by
        rw [encode_t1_loop.body,hk,Sponge.bind_pair];dsimp only
        apply bind_step (ha_index_ok x i hi)
        apply bind_step hb
        simp only [lift,bind_ok,hs,he,Mono.ha_as_slice]
        apply bind_step hd
        apply bind_step cp; rfl
      have h' : inv k.val (back b.to_slice) := by
        unfold inv at h ⊢
        rw [show k.val*320 = e.val by omega,hout,es,h,ek,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,highBytes,view_at x i.val hi,residues,List.toList_toArray]
        rw [bytes,Array.val_to_slice]; exact congrArg (_ ++ ·) eb
      obtain ⟨out,ho,eo⟩ := ih k (by omega) _ h'
      refine ⟨out,?_,eo⟩
      unfold encode_t1_loop at ho ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ho
  obtain ⟨a,ha⟩ : ∃ a : Array U8 1920#usize, Mono.ha_default = ok a := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  obtain ⟨out,ho,eo⟩ := go 6 0#usize rfl a (by simp [inv])
  refine ⟨out,?_,?_⟩
  · rw [encode_t1,ha,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · unfold inv at eo
    rw [List.take_of_length_le (by simp : out.val.length ≤ 6*320)] at eo
    exact eo

theorem encode_pk_refines (rho : Seeds.Seed) (x : Vec) (hx : All High x) :
    ∃ out, encode_internal rho x = ok out ∧ wire out = encodePk mlDsa65 (wire rho) (vectorView x) := by
  obtain ⟨a,ha,ea⟩ := encode_high x hx
  obtain ⟨out,ho,eo⟩ := concat rho a
  refine ⟨out,?_,?_⟩
  · rw [encode_internal,ha,bind_ok,ha_clone_u8_ok,bind_ok,concat_vk];exact ho
  · rw [eo,ea];rfl

end MlRelease.Codec
