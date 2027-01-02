import Release.RoundVec
import MlDsaGateB.WitnessFastSponge

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204 MlDsaGateB.WitnessFast
open ml_dsa.encode module_lattice.algebra
namespace MlRelease.Codec
open Wire DecodeStrict Power
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem pack_append (w : Nat) (a b : List Nat) :
    packNat w (a ++ b) = packNat w a + 2^(w*a.length)*packNat w b := by
  induction a with
  | nil => simp [packNat]
  | cons x xs ih =>
    rw [List.cons_append,packNat,packNat,ih,List.length_cons,Nat.mul_succ,Nat.pow_add]
    ring

theorem packNat_lt (w : Nat) (cs : List Nat) : packNat w cs < 2 ^ (w * cs.length) := by
  induction cs with
  | nil => simp [packNat]
  | cons c cs ih =>
    have hc : c % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have h1 : 2 ^ w * (packNat w cs + 1) ≤ 2 ^ w * 2 ^ (w * cs.length) :=
      Nat.mul_le_mul_left _ ih
    rw [packNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (w * _) w, Nat.pow_add]
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

private theorem shift_or (a : U128) (b : U32) (k : Usize) (hk : k.val ≤ 30)
    (ha : a.val < 2^k.val) (hb : b.val < 1024) :
    (a ||| (core.convert.num.FromU128U32.from b).wrapping_shl (UScalar.cast .U32 k) : U128).val =
      a.val + 2^k.val * b.val := by
  let u := core.convert.num.FromU128U32.from b
  have cast : (UScalar.cast .U32 k).val = k.val := by
    change (k.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by change k.val < 2^32; omega)];rfl
  have es : (u.wrapping_shl (UScalar.cast .U32 k)).val = b.val * 2^k.val := by
    change (u.bv <<< ((UScalar.cast .U32 k).val % 128)).toNat = _
    rw [cast,Nat.mod_eq_of_lt (by omega),BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      UScalar.bv_toNat,show u.val = b.val from core.convert.num.FromU128U32.from_val_eq _]
    apply Nat.mod_eq_of_lt
    exact lt_of_le_of_lt (Nat.mul_le_mul hb.le (Nat.pow_le_pow_right (by decide) hk)) (by decide)
  have hor (x y : U128) : (x ||| y : U128).val = x.val ||| y.val := BitVec.toNat_or x.bv y.bv
  rw [hor,es,Nat.or_comm,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.add_comm,
    Nat.shiftLeft_eq,Nat.mul_comm]

def coeffs (p : Polynomial) := p.val.map (·.val)

theorem word (p : Polynomial) (hp : ∀ x ∈ p.val, High x) (s : Usize) (hs : s.val+4 ≤ 256) :
    ∃ w, pack_poly_loop0_loop0 ⟨0#usize,4#usize⟩ p s 0#u128 = ok (p,w) ∧
      w.val = packNat 10 (((coeffs p).drop s.val).take 4) := by
  let cs := (coeffs p).drop s.val
  have len : cs.length = 256-s.val := by simp [cs,coeffs]
  have go (rem : Nat) (j : Usize) (hr : j.val+rem=4) (a : U128)
      (ha : a.val = packNat 10 (cs.take j.val)) :
      ∃ w, pack_poly_loop0_loop0 ⟨j,4#usize⟩ p s a = ok (p,w) ∧
        w.val = packNat 10 (cs.take 4) := by
    induction rem generalizing j a with
    | zero =>
      have e : j.val = 4 := by omega
      refine ⟨a,?_,by rw [ha,e]⟩
      unfold pack_poly_loop0_loop0
      rw [loop.eq_1];simp [pack_poly_loop0_loop0.body,range_next_ge j 4#usize (by simp [e])]
    | succ n ih =>
      have hj : j.val < 4 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt j 4#usize hj
      obtain ⟨i,hi,ei⟩ := wrapping_add_ok s j (by scalar_tac)
      obtain ⟨m,hm,em⟩ := wrapping_mul_ok 10#usize j (by scalar_tac)
      change m.val = 10 * j.val at em
      have il : i.val < p.val.length := by simp; omega
      let b := p.val[i.val]
      let w := a ||| (core.convert.num.FromU128U32.from b).wrapping_shl (UScalar.cast .U32 m)
      have step : pack_poly_loop0_loop0.body s ⟨j,4#usize⟩ p a =
          ok (.cont (⟨k,4#usize⟩,p,w)) := by
        rw [pack_poly_loop0_loop0.body,hk,Sponge.bind_pair]
        simp only [lift,bind_ok,hi,ha_index_ok p i (by simp;omega),
          typenum.uint.UInt_14.Insts.TypenumMarker_traitsUnsigned.USIZE,hm];rfl
      have hb : b.val < 1024 := hp _ (List.getElem_mem _)
      have l : (cs.take j.val).length = j.val := by rw [List.length_take,Nat.min_eq_left (by omega)]
      have hw : w.val = packNat 10 (cs.take k.val) := by
        have hlt := packNat_lt 10 (cs.take j.val)
        rw [l] at hlt
        have jc : j.val < cs.length := by omega
        have eq : cs[j.val] = b.val := by simp [cs,coeffs,b,ei]
        unfold w
        rw [shift_or _ _ _ (by omega) (by rw [em,ha];exact hlt) hb,em,ha,ek,
          List.take_succ_eq_append_getElem jc,pack_append,l,eq,packNat,
          Nat.mod_eq_of_lt (show b.val < 2^10 from hb),packNat,Nat.mul_zero,Nat.add_zero]
      obtain ⟨out,ho,eo⟩ := ih k (by omega) w hw
      refine ⟨out,?_,eo⟩
      unfold pack_poly_loop0_loop0 at ho ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ho
  exact go 4 0#usize rfl 0#u128 (by simp [packNat])

end MlRelease.Codec
