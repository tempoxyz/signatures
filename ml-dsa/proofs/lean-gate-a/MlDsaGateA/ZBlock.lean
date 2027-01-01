import MlDsaGateA.ZArithmetic
import MlDsaGateA.T1Group

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

structure ZLayout (p : Spec.Fips204.Params) (bits stride : Usize) (mask : Std.U64) (b : Std.U32) : Prop where
  supported : p.gamma1 = 131072 ∨ p.gamma1 = 524288
  width : bits.val = p.zBits
  step : stride.val = if p.zBits = 18 then 9 else 10
  sign : b.val = p.gamma1
  field : mask.val = 2^p.zBits - 1

variable {p : Spec.Fips204.Params} {bits stride : Usize} {mask : Std.U64} {b : Std.U32}

theorem ZLayout.facts (h : ZLayout p bits stride mask b) :
    (bits.val = 18 ∧ stride.val = 9 ∧ b.val = 131072 ∨
      bits.val = 20 ∧ stride.val = 10 ∧ b.val = 524288) ∧
    2^bits.val = 2*b.val ∧ bits.val ≤ 20 ∧ 9 ≤ stride.val ∧ stride.val ≤ 10 ∧
    p.zPolyBytes = 64 * stride.val := by
  rw [h.width, h.sign, h.step]
  rcases h.supported with h | h <;>
    simp [Spec.Fips204.Params.zPolyBytes, Spec.Fips204.Params.zBits, h]

def validZ (p : Spec.Fips204.Params) (x : Elem) : Prop :=
  x.val < 8380417 ∧ -((p.gamma1 - 1 : Nat) : Int) ≤ center x ∧ center x ≤ (p.gamma1 : Int)

theorem coeff_ok (h : ZLayout p bits stride mask b) (v : Std.U64) :
    ∃ x n, z_coeff v mask b = ok (x,n) ∧ validZ p (adjust x n) ∧
      center (adjust x n) = (p.gamma1 : Int) - (v.val % 2^bits.val : Nat) := by
  obtain ⟨_,hpow,hlim,_⟩ := h.facts
  obtain ⟨x,n,he,hx,hv⟩ := z_coeff_eq v mask b bits.val hlim (h.width.symm ▸ h.field) hpow
  rw [h.sign] at hv hpow
  have := Nat.mod_lt v.val (Nat.two_pow_pos bits.val)
  exact ⟨x,n,he,⟨hx,by omega,by omega⟩,hv⟩

def corrected (out neg : Polynomial) (n : Nat) : List Elem :=
  List.zipWith adjust (out.val.take n) (neg.val.take n)

theorem corrected_set (out neg : Polynomial) (i : Usize) (x n : Std.U32)
    (j : Nat) (hi : i.val = j) (hj : j < 256) :
    corrected (out.set i x) (neg.set i n) (j+1) = corrected out neg j ++ [adjust x n] := by
  subst j
  unfold corrected
  rw [Array.set_val_eq, Array.set_val_eq, prefix_write _ _ _ (by rw [out.property]; exact hj),
    prefix_write _ _ _ (by rw [neg.property]; exact hj), List.zipWith_append (by simp [out.property, neg.property])]
  rfl

/-- A single Rust four-coefficient step consumes either one group of the first
FIPS fold or two consecutive groups of the second fold. -/
def zPrefix (p : Spec.Fips204.Params) (a : _root_.Array UInt8) (off i : Nat) :=
  if p.zBits = 18 then
    (List.range i).foldl (zStep18 p.gamma1 a off) #[]
  else
    (List.range (2*i)).foldl (zStep20 p.gamma1 a off) #[]

def blockWord (p : Spec.Fips204.Params) (a : _root_.Array UInt8) (off i : Nat) :=
  if p.zBits = 18 then word9 a (off + 9*i)
  else word5 a (off + 5*(2*i)) + 2^40 * word5 a (off + 5*(2*i+1))

theorem zPrefix_step (h : ZLayout p bits stride mask b)
    (a : _root_.Array UInt8) (off i : Nat) (v0 v1 v2 v3 hi : Std.U64)
    (hw : blockWord p a off i = v0.val + 2^64 * hi.val)
    (h1 : v1.val = v0.val / 2^bits.val)
    (h2 : v2.val = v0.val / 2^(2*bits.val))
    (h3 : v3.val = v0.val / 2^(3*bits.val) + hi.val * 2^(64-3*bits.val)) :
    zPrefix p a off (i+1) =
      ((((zPrefix p a off i).push ((p.gamma1 : Int) - (v0.val % 2^bits.val : Nat))).push
      ((p.gamma1 : Int) - (v1.val % 2^bits.val : Nat))).push
      ((p.gamma1 : Int) - (v2.val % 2^bits.val : Nat))).push
      ((p.gamma1 : Int) - (v3.val % 2^bits.val : Nat)) := by
  have hwid := h.width
  have hv : v0.val < 2^64 := by scalar_tac
  unfold blockWord at hw
  unfold zPrefix
  by_cases h18 : p.zBits = 18
  · simp only [h18, ↓reduceIte, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hw ⊢
    rw [h18] at hwid
    rw [hwid] at h1 h2 h3 ⊢
    unfold zStep18
    simp only [_root_.Array.push_eq_push]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  · have h20 : bits.val = 20 := by rcases h.facts.1 with h | h <;> omega
    simp only [h18, ↓reduceIte, show 2*(i+1) = 2*i+1+1 by omega,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hw ⊢
    have hl := word5_lt a (off + 5*(2*i))
    have hh := word5_lt a (off + 5*(2*i+1))
    rw [h20] at h1 h2 h3 ⊢
    unfold zStep20
    simp only [_root_.Array.push_eq_push]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩

theorem split_high (h : ZLayout p bits stride mask b) (lo hi : Std.U64) (hhi : hi.val < 65536) :
    ∃ t a u : Usize, ∃ x y z w : Std.U64,
      Usize.wrapping_mul 3#usize bits = t ∧
      Std.U64.wrapping_shr lo (UScalar.cast .U32 t) = x ∧
      Usize.wrapping_sub 64#usize t = a ∧
      Std.U64.wrapping_shl hi (UScalar.cast .U32 a) = y ∧
      Std.U64.wrapping_shr lo (UScalar.cast .U32 bits) = z ∧
      Usize.wrapping_mul 2#usize bits = u ∧
      Std.U64.wrapping_shr lo (UScalar.cast .U32 u) = w ∧
      z.val = lo.val / 2^bits.val ∧ w.val = lo.val / 2^(2*bits.val) ∧
      (x ||| y : Std.U64).val = lo.val / 2^(3*bits.val) + hi.val * 2^(64-3*bits.val) := by
  obtain ⟨hw,_,hb,_⟩ := h.facts
  obtain ⟨t, ht, htv⟩ := wrapping_mul_ok 3#usize bits (by scalar_tac)
  obtain ⟨u, hu, huv⟩ := wrapping_mul_ok 2#usize bits (by scalar_tac)
  change t.val = 3 * bits.val at htv
  change u.val = 2 * bits.val at huv
  obtain ⟨a, ha, hav⟩ := usize_sub_ok 64#usize t (by change t.val ≤ 64; omega)
  change a.val = 64 - t.val at hav
  obtain ⟨x,hx,hxv⟩ := u64_shr_usize_ok lo t (by omega)
  obtain ⟨y,hy,hyv⟩ := u64_shl_usize_ok hi a (by omega)
  obtain ⟨z,hz,hzv⟩ := u64_shr_usize_ok lo bits (by omega)
  obtain ⟨w,hww,hwv⟩ := u64_shr_usize_ok lo u (by omega)
  have hlo : lo.val < 2^64 := by scalar_tac
  have hsmall : x.val < 2^a.val := by
    rcases hw with h | h
    · rw [show a.val = 10 by omega, hxv, show t.val = 54 by omega]; omega
    · rw [show a.val = 4 by omega, hxv, show t.val = 60 by omega]; omega
  have hsh : hi.val * 2^a.val < 2^64 := by
    rcases hw with h | h
    · rw [show a.val = 10 by omega]; omega
    · rw [show a.val = 4 by omega]; omega
  refine ⟨t,a,u,x,y,z,w,ht,hx,ha,hy,hz,hu,hww,hzv,huv ▸ hwv,?_⟩
  have hor : (x ||| y : Std.U64).val = x.val ||| y.val := BitVec.toNat_or x.bv y.bv
  rw [hor, hyv, Nat.mod_eq_of_lt hsh, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hsmall, Nat.shiftLeft_eq, Nat.add_comm,
    hxv, hav, htv]

end MlDsaGateA.DecodeStrict
