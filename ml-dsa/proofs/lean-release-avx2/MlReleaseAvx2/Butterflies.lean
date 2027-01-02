import MlReleaseAvx2.Multiply

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.simd.avx2 MlRelease.Montgomery

namespace MlReleaseAvx2
set_option maxHeartbeats 1400000

/-- The inverse schedule supplies *negative* twiddles. Both directions
are expressed in terms of the actual modular multiplier of the pair. -/
def Twiddles (f : Factor32) (w : Nat → Nat) : Prop :=
  ∀ i, i < 8 → (companion f i).bv = (factor f i).bv * QINV_I32.bv ∧
    (-4190208 ≤ (factor f i).val ∧ (factor f i).val ≤ 4190208) ∧
    (factor f i).val % 8380417 = ((w i : Int) * 2^32) % 8380417

def residue (x : I32) : Nat := (x.val % 8380417).toNat

def Bounded (a : Reg) (B : Int) : Prop :=
  ∀ i, i < 8 → -B ≤ (lane a i).val ∧ (lane a i).val ≤ B

private theorem cancel_R (x y : Int) (h : x * 2^32 % 8380417 = y * 2^32 % 8380417) :
    x % 8380417 = y % 8380417 := by
  have e (a : Int) : a * 2^32 * 8265825 % 8380417 = a % 8380417 := by
    rw [mul_assoc,Int.mul_emod,show ((2:Int)^32 * 8265825) % 8380417 = 1 by decide,
      mul_one,Int.emod_emod]
  rw [← e x,← e y,Int.mul_emod,h,← Int.mul_emod]

private theorem cast_residue (x : I32) : (residue x : Int) = x.val % 8380417 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem twiddle_refines (h : Features) (a : Reg) (f : Factor32) (w : Nat → Nat)
    (hw : Twiddles f w) :
    ∃ r, multiply32 a f = ok r ∧ Bounded r 8380416 ∧
      ∀ i, i < 8 → residue (lane r i) = w i * residue (lane a i) % q := by
  obtain ⟨r,hr,er⟩ := multiply_refines h a f
    (fun i hi => ⟨(hw i hi).1, (hw i hi).2.1⟩)
  refine ⟨r,hr,fun i hi => ⟨(er i hi).1,(er i hi).2.1⟩,fun i hi => ?_⟩
  apply Int.ofNat_inj.mp
  rw [cast_residue,Int.natCast_emod,Int.natCast_mul,cast_residue,show (q : Int) = 8380417 by rfl,
    mul_comm (w i : Int),Int.mul_emod ((lane a i).val % 8380417),Int.emod_emod,← Int.mul_emod]
  apply cancel_R
  have e := (er i hi).2.2
  change _ % 8380417 = _ % 8380417 at e
  rw [e,Int.mul_emod,(hw i hi).2.2,← Int.mul_emod,mul_assoc]

private theorem add_mod (x y : I32) (lo : -(2^31 : Int) ≤ x.val+y.val)
    (hi : x.val+y.val < 2^31) :
    residue (x.wrapping_add y) = (residue x + residue y) % q := by
  apply Int.ofNat_inj.mp
  rw [cast_residue,I32.wrapping_add_val_eq,Int.bmod_eq_of_le (by omega) (by omega),
    Int.natCast_emod,Int.natCast_add,cast_residue,cast_residue,Int.add_emod x.val y.val]; rfl

private theorem sub_mod (x y : I32) (lo : -(2^31 : Int) ≤ x.val-y.val)
    (hi : x.val-y.val < 2^31) :
    residue (x.wrapping_sub y) = (residue x + q - residue y) % q := by
  have hy : residue y < q := by unfold residue q; omega
  apply Int.ofNat_inj.mp
  rw [cast_residue,I32.wrapping_sub_val_eq,Int.bmod_eq_of_le (by omega) (by omega),
    Int.natCast_emod,Int.ofNat_sub (by omega),Int.natCast_add,cast_residue,cast_residue,
    Int.sub_emod x.val y.val,show (q : Int) = 8380417 by rfl,add_sub_right_comm,Int.add_emod_right]

/-- All eight pairs of an extracted forward vector butterfly, including
the lazy-reduction bound for the next layer. -/
theorem forward_butterfly_refines (h : Features) (a b : Reg) (f : Factor32)
    (w : Nat → Nat) (hw : Twiddles f w) (B : Int) (hB : B ≤ 10*8380417)
    (ha : Bounded a B) :
    ∃ x y, butterfly32 a b f = ok (x,y) ∧ Bounded x (B+8380416) ∧ Bounded y (B+8380416) ∧
      ∀ i, i < 8 → nttButterflyPair (w i) [residue (lane a i)] [residue (lane b i)] =
        ([residue (lane x i)], [residue (lane y i)]) := by
  obtain ⟨r,hr,br,er⟩ := twiddle_refines h b f w hw
  obtain ⟨x,hx,ex⟩ := add32 h a r
  obtain ⟨y,hy,ey⟩ := sub32 h a r
  refine ⟨x,y,?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · simp [butterfly32,h.avx2,massert,hr,hx,hy]
  · have := ha i hi; have := br i hi
    rw [ex i hi,I32.wrapping_add_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · have := ha i hi; have := br i hi
    rw [ey i hi,I32.wrapping_sub_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · have := ha i hi; have := br i hi
    rw [ex i hi,ey i hi,add_mod _ _ (by omega) (by omega),sub_mod _ _ (by omega) (by omega),
      er i hi]; rfl

/-- The inverse SIMD code delays reduction of the sum. The difference
is multiplied by the negated twiddle, as in Algorithm 42. -/
theorem inverse_butterfly_refines (h : Features) (a b : Reg) (f : Factor32)
    (w : Nat → Nat) (hw : Twiddles f w) (B : Int) (hB : 2*B < 2^31)
    (ha : Bounded a B) (hb : Bounded b B) :
    ∃ x y, ml_dsa.ntt.kernel.avx2.inverse_butterfly a b f = ok (x,y) ∧
      Bounded x (2*B) ∧ Bounded y 8380416 ∧
      ∀ i, i < 8 → invNttButterflyPair (w i) [residue (lane a i)] [residue (lane b i)] =
        ([residue (lane x i)], [residue (lane y i)]) := by
  obtain ⟨d,hd,ed⟩ := sub32 h a b
  obtain ⟨x,hx,ex⟩ := add32 h a b
  obtain ⟨y,hy,by',ey⟩ := twiddle_refines h d f w hw
  refine ⟨x,y,?_,fun i hi => ?_,by',fun i hi => ?_⟩
  · simp [ml_dsa.ntt.kernel.avx2.inverse_butterfly,inverse_butterfly32,h.avx2,massert,hd,hx,hy]
  · have := ha i hi; have := hb i hi
    rw [ex i hi,I32.wrapping_add_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · have := ha i hi; have := hb i hi
    rw [ex i hi,ey i hi,ed i hi,add_mod _ _ (by omega) (by omega),sub_mod _ _ (by omega) (by omega)]
    rfl

end MlReleaseAvx2
