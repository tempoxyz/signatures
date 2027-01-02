import Release.FinishNTT
import Release.Twiddle

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery Spec.Ntt
namespace MlRelease65.Transform
open Montgomery
set_option maxHeartbeats 1100000

private theorem cancel_R (x y : Int) (h : x * 2^32 % 8380417 = y * 2^32 % 8380417) :
    x % 8380417 = y % 8380417 := by
  have e (a : Int) : a * 2^32 * 8265825 % 8380417 = a % 8380417 := by
    rw [mul_assoc,Int.mul_emod,show ((2:Int)^32 * 8265825) % 8380417 = 1 by decide,
      mul_one,Int.emod_emod]
  rw [← e x,← e y,Int.mul_emod,h,← Int.mul_emod]

theorem twiddle_mul (j : Nat) (a z m : I32) (h : Twiddle.Lane j z m) :
    ∃ y, I32.Insts.Module_latticeMontgomeryLane.fqmul a z m 8380417#i32 = ok y ∧
      Bounded 8380416 y ∧ y.val % 8380417 = (a.val * (zetas[j]! : Int)) % 8380417 := by
  obtain ⟨l,u,e,em⟩ := h
  obtain ⟨y,hy,ly,uy,ey⟩ := fqmul_lane_spec a z m em ⟨l,u⟩
  refine ⟨y,hy,⟨ly,uy⟩,cancel_R _ _ ?_⟩
  change _ % 8380417 = _ % 8380417 at e ey
  rw [ey,Int.mul_emod,e,← Int.mul_emod,mul_assoc]

def bounds (inv : Bool) (B : Int) : Int := if inv then 8380416 else B+8380416

def pair (inv : Bool) (j : Nat) (xs ys : List Nat) :=
  if inv then invNttButterflyPair ((q-zetas[j]!)%q) xs ys else nttButterflyPair zetas[j]! xs ys

noncomputable def op (inv : Bool) (z m a b : I32) : Result (I32 × I32) := do
  if inv then
    let u ← Mono.i32_add_wrapping a b
    let x ← ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce u
    let d ← Mono.i32_sub_wrapping b a
    let y ← I32.Insts.Module_latticeMontgomeryLane.fqmul d z m 8380417#i32
    ok (x,y)
  else
    let t ← I32.Insts.Module_latticeMontgomeryLane.fqmul b z m 8380417#i32
    let y ← Mono.i32_sub_wrapping a t
    let x ← Mono.i32_add_wrapping a t
    ok (x,y)

private theorem add_mod (a b : I32) :
    ((valQ a + valQ b) % q : Nat) = ((a.val+b.val)%8380417).toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_add,cast_valQ,cast_valQ,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.add_emod a.val b.val]; rfl

private theorem sub_mod (a b : I32) :
    ((valQ a + q - valQ b) % q : Nat) = ((a.val-b.val)%8380417).toNat := by
  have h := valQ_lt b
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.ofNat_sub (by unfold q;omega),Int.natCast_add,cast_valQ,cast_valQ,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.sub_emod a.val b.val,
    show (q : Int) = 8380417 by rfl,add_sub_right_comm,Int.add_emod_right]

private theorem mul_mod (b t : I32) (w : Nat)
    (e : t.val % 8380417 = (b.val * (w : Int)) % 8380417) :
    valQ t = w * valQ b % q := by
  apply Int.ofNat_inj.mp
  rw [cast_valQ,e,Int.natCast_emod,Int.natCast_mul,cast_valQ,show (q : Int) = 8380417 by rfl,
    mul_comm (w:Int),Int.mul_emod (b.val % 8380417),Int.emod_emod,← Int.mul_emod]

private theorem inverse_mod (a b y : I32) (w : Nat) (hw : w < q)
    (e : y.val % 8380417 = ((b.val-a.val) * (w : Int)) % 8380417) :
    valQ y = ((q-w)%q * ((valQ a + q - valQ b) % q)) % q := by
  have neg : (((q-w)%q : Nat) : Int) = (-(w:Int)) % 8380417 := by
    rw [Int.natCast_emod,Int.ofNat_sub (by omega),show (q : Int) = 8380417 by rfl,
      sub_eq_add_neg,Int.add_emod_left]
  apply Int.ofNat_inj.mp
  rw [cast_valQ,e,sub_mod,Int.natCast_emod,Int.natCast_mul,neg,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),show (q : Int) = 8380417 by rfl,
    ← Int.mul_emod,show (-(w:Int)) * (a.val-b.val) = (b.val-a.val) * w by ring]

/-- One scalar pair, with the signed range carried between layers.
The inverse code multiplies the reversed difference by the positive
twiddle; Algorithm 42 uses the opposite difference and negated twiddle. -/
theorem butterfly (inv : Bool) (j : Nat) (z m : I32) (hz : Twiddle.Lane j z m)
    (hw : zetas[j]! < q) (B : Int) (hB : B ≤ 10*8380417) (a b : I32)
    (ha : Bounded B a) (hb : Bounded B b) :
    ∃ x y, op inv z m a b = ok (x,y) ∧ Bounded (bounds inv B) x ∧ Bounded (bounds inv B) y ∧
      ∀ xs ys, pair inv j (valQ a :: xs) (valQ b :: ys) =
        (valQ x :: (pair inv j xs ys).1, valQ y :: (pair inv j xs ys).2) := by
  unfold Bounded at ha hb
  cases inv with
  | false =>
    obtain ⟨t,ht,bt,et⟩ := twiddle_mul j b z m hz
    have em := mul_mod _ _ _ et
    unfold Bounded at bt
    have ex : (a.wrapping_add t).val = a.val + t.val := by
      rw [I32.wrapping_add_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]
    have ey : (a.wrapping_sub t).val = a.val - t.val := by
      rw [I32.wrapping_sub_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]
    refine ⟨a.wrapping_add t,a.wrapping_sub t,?_,?_,?_,?_⟩
    · simp [op,ht,Mono.i32_add_wrapping,Mono.i32_sub_wrapping]
    · simp only [bounds,Bool.false_eq_true,↓reduceIte,Bounded,ex];omega
    · simp only [bounds,Bool.false_eq_true,↓reduceIte,Bounded,ey];omega
    · intro xs ys
      simp only [pair,Bool.false_eq_true,↓reduceIte,nttButterflyPair,← em,add_mod,sub_mod]
      unfold valQ
      rw [ex,ey]
  | true =>
    have ex : (a.wrapping_add b).val = a.val+b.val := by
      rw [I32.wrapping_add_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]
    have ed : (b.wrapping_sub a).val = b.val-a.val := by
      rw [I32.wrapping_sub_val_eq,Int.bmod_eq_of_le (by omega) (by omega)]
    obtain ⟨x,hx,lx,ux,eq⟩ := basefield_reduce_spec (a.wrapping_add b) (by omega)
    obtain ⟨y,hy,by',ey⟩ := twiddle_mul j (b.wrapping_sub a) z m hz
    rw [ed] at ey
    have e : valQ x = (valQ a + valQ b) % q := by
      rw [add_mod,← ex]; exact congrArg Int.toNat eq
    refine ⟨x,y,?_,⟨by change -8380416 ≤ x.val;omega,by change x.val ≤ 8380416;omega⟩,by',?_⟩
    · simp [op,Mono.i32_add_wrapping,Mono.i32_sub_wrapping,hx,hy]
    · intro xs ys
      simp only [pair,↓reduceIte,invNttButterflyPair,← e,← inverse_mod a b y _ hw ey]

end MlRelease65.Transform
