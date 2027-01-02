import Release.Compute

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
namespace MlRelease.Power
open Wire DecodeStrict Wide
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def high (x : U32) := ((x.wrapping_add 4096#u32).wrapping_sub 1#u32).wrapping_shr 13#u32
def low (x : U32) := core.num.U32.wrapping_sub x ((high x).wrapping_shl 13#u32)
def High (x : U32) := x.val < 1024
def Low (x : U32) := x.val < 8380417 ∧ -4095 ≤ centeredModQ x.val ∧ centeredModQ x.val ≤ 4096

private theorem rounded (x : U32) (h : x.val < 8380417) :
    (high x).val = (x.val + 4095) / 8192 := by
  have add : (x.wrapping_add 4096#u32).val = x.val + 4096 := by
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by change x.val + 4096 < 2^32;omega)];rfl
  obtain ⟨_,rfl,e⟩ := u32_shr_ok ((x.wrapping_add 4096#u32).wrapping_sub 1#u32) 13#u32 (by decide)
  rw [high,e]
  have sub := wrapping_sub_val (x.wrapping_add 4096#u32) 1#u32 (by rw [add];scalar_tac)
  rw [add] at sub
  change ((x.wrapping_add 4096#u32).wrapping_sub 1#u32).val = x.val + 4096 - 1 at sub
  rw [sub,show x.val + 4096 - 1 = x.val+4095 by omega];rfl

private theorem correction (x : U32) (h : x.val < 8380417) :
    (correct (low x)).val = intToModQ ((x.val : Int) - (high x).val * 8192) := by
  have eh := rounded x h
  let v := low x
  have hv : v.bv.toNat = (2^32 - (high x).val*8192 + x.val) % 2^32 := by
    change (x.bv - ((high x).bv <<< (13:Nat))).toNat = _
    rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      UScalar.bv_toNat,UScalar.bv_toNat,Nat.mod_eq_of_lt (show (high x).val * 2^13 < 2^32 by omega)];rfl
  change (v.bv + (v.bv.sshiftRight 31 &&& 8380417#32)).toNat = _
  simp only [intToModQ,Spec.Ntt.q]
  by_cases lt : x.val < (high x).val*8192
  · have em : v.bv.sshiftRight 31 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,BitVec.toInt_eq_toNat_cond]
      change _ = (-1 : Int); split <;> omega
    rw [em,BitVec.allOnes_and,BitVec.toNat_add,show (8380417#32).toNat = 8380417 by rfl]
    omega
  · have em : v.bv.sshiftRight 31 = 0#32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,BitVec.toInt_eq_toNat_cond]
      change _ = (0 : Int); split <;> omega
    rw [em,BitVec.zero_and,BitVec.add_zero]
    omega

theorem lane (x : U32) (h : x.val < 8380417) :
    High (high x) ∧ Low (correct (low x)) ∧
    (high x).val = (Spec.Rounding.power2Round x.val).1 ∧
    (correct (low x)).val = intToModQ (Spec.Rounding.power2Round x.val).2 := by
  simp only [High,Low,correction x h,rounded x h,Spec.Rounding.power2Round,
    Spec.Rounding.q,Spec.Rounding.twoPowD,Spec.Rounding.halfTwoPowD,
    centeredModQ,intToModQ,Spec.Ntt.q,Nat.mod_eq_of_lt h]
  split <;> split <;> omega

def transform (f : U32 → U32) (a : Block U32) : Block U32 :=
  Array.from (a.val.map f) (by simp)

theorem round_loop (x : Polynomial) (a b : Block U32) :
    power2round_array_inline_loop0 ⟨0#usize,256#usize⟩ x a b =
      ok (transform high x,transform low x) := by
  let inv (i : Nat) (a b : Block U32) := a.val.take i = (x.val.take i).map high ∧
    b.val.take i = (x.val.take i).map low
  have go (rem : Nat) (i : Usize) (hr : i.val+rem=256) (a b : Block U32) (h : inv i.val a b) :
      power2round_array_inline_loop0 ⟨i,256#usize⟩ x a b = ok (transform high x,transform low x) := by
    induction rem generalizing i a b with
    | zero =>
      have e : i.val = 256 := by omega
      have full : a = transform high x ∧ b = transform low x := by
        simp [Array.eq_iff,transform]
        unfold inv at h
        rw [e,List.take_of_length_le (by simp : a.val.length ≤ 256),
          List.take_of_length_le (by simp : b.val.length ≤ 256),
          List.take_of_length_le (by simp : x.val.length ≤ 256)] at h
        exact h
      rw [full.1,full.2]
      unfold power2round_array_inline_loop0
      rw [loop.eq_1];simp [power2round_array_inline_loop0.body,range_next_ge i 256#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < 256 := by omega
      have il : i.val < x.val.length := by simpa using hi
      obtain ⟨k,hk,ek⟩ := range_next_lt i 256#usize hi
      let z := x.val[i.val]
      let a' := a.set i (high z)
      let b' := b.set i (low z)
      have step : power2round_array_inline_loop0.body x ⟨i,256#usize⟩ a b =
          ok (.cont (⟨k,256#usize⟩,a',b')) := by
        rw [power2round_array_inline_loop0.body,hk,Sponge.bind_pair]
        dsimp only
        apply bind_step (array_index_ok x i hi)
        simp only [lift,bind_ok,power2round_array_inline.D]
        apply bind_step (array_index_mut_ok a i hi)
        have e : Array.index_usize a' i = ok (high z) := by
          rw [array_index_ok a' i hi];simp [a']
        apply bind_step e
        apply bind_step (array_index_mut_ok b i hi);rfl
      have h' : inv k.val a' b' := by
        unfold inv a' b'
        rw [ek,Array.set_val_eq,Array.set_val_eq,prefix_write _ _ _ (by simp [hi]),
          prefix_write _ _ _ (by simp [hi]),List.take_succ_eq_append_getElem il]
        simp only [h.1,h.2,z,List.map_append,List.map_singleton,and_self]
      specialize ih k (by omega) a' b' h'
      unfold power2round_array_inline_loop0 at ih ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ih
  exact go 256 0#usize rfl a b (by simp [inv])

end MlRelease.Power
