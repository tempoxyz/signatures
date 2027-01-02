import Release.ZArithmetic
import Release.Parallel

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.ntt.kernel.wide
namespace MlRelease.Wide
set_option maxHeartbeats 2500000

private def folded (x : Nat) : Nat :=
  let m := x / 8388608 % 8388608
  x % 8388608 + m % 1024 * 8192 + m / 1024 * 8191 +
    x / 70368744177664 * 49145 + 8380417 - m

private def twice (x : Nat) : Nat := x / 8388608 * 8191 + x % 8388608

private theorem folds (x : Nat) (hx : x < 2^50) :
    folded x < 2^27 ∧ twice (folded x) < 2 * 8380417 ∧
    twice (folded x) % 8380417 = x % 8380417 := by
  let m := x / 8388608 % 8388608
  have hm : m < 8388608 := Nat.mod_lt _ (by decide)
  have h : folded x < 2^27 := by simp only [folded]; omega
  refine ⟨h, by unfold twice; omega, ?_⟩
  have e : x + 8380417 = folded x + 8380417 * (x / 70368744177664 * 8396807 +
      m / 1024 + m) := by
    have hd : x / 8388608 / 8388608 = x / 70368744177664 := Nat.div_div_eq_div_mul _ _ _
    simp only [folded, m]; omega
  have f : folded x = twice (folded x) + 8380417 * (folded x / 8388608) := by
    unfold twice; omega
  have e' := congrArg (· % 8380417) e
  simp only [Nat.add_mod_right, Nat.add_mul_mod_self_left] at e'
  rw [f, Nat.add_mul_mod_self_left] at e'
  exact e'.symm

private theorem mask (x m : U32) (n : Nat) (hm : m.val = 2^n - 1) :
    (x &&& m : U32).val = x.val % 2^n := by
  have h : (x &&& m : U32).val = x.val &&& m.val := BitVec.toNat_and _ _
  rw [h,hm,Nat.and_two_pow_sub_one_eq_mod]

private theorem shr (x : U32) (n : U32) (hn : n.val < 32) :
    (x.wrapping_shr n).val = x.val / 2^n.val := by
  obtain ⟨_,rfl,h⟩ := DecodeStrict.u32_shr_ok x n hn
  exact h

private theorem shl13 (x : U32) :
    (x.wrapping_shl 13#u32).val = x.val * 8192 % 4294967296 := by
  change (x.bv <<< (13:Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; rfl

private theorem trunc (x : U64) :
    ∃ y, U32.Insts.Module_latticeTruncateTruncateU64.truncate x = ok y ∧
      y.val = x.val % 4294967296 := by
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  refine ⟨UScalar.cast .U32 (x &&& m), ?_, ?_⟩
  · unfold U32.Insts.Module_latticeTruncateTruncateU64.truncate
    simp only [lift,bind_ok]; rfl
  · change ((x.bv &&& m.bv).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,UScalar.bv_toNat,UScalar.bv_toNat,
      show m.val = 2^32 - 1 by rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]

def fold1 (l m h : U32) : U32 :=
  let a : U32 := l &&& 8388607#u32
  let b : U32 := m &&& 8388607#u32
  let c := U32.wrapping_add a (U32.wrapping_shl (b &&& 1023#u32) 13#u32)
  let d := U32.wrapping_add c (U32.wrapping_mul (U32.wrapping_shr b 10#u32) 8191#u32)
  U32.wrapping_sub (U32.wrapping_add (U32.wrapping_add d (U32.wrapping_mul h 49145#u32)) 8380417#u32) b

def fold2 (s : U32) : U32 :=
  ((s.wrapping_shr 23#u32).wrapping_mul 8191#u32).wrapping_add (s &&& 8388607#u32)

private theorem fold1_val (l m h : U32) (x : Nat) (hx : x < 2^50)
    (hl : l.val = x % 4294967296) (hm : m.val = x / 8388608 % 4294967296)
    (hh : h.val = x / 70368744177664 % 4294967296) :
    (fold1 l m h).val = folded x := by
  have ha : (l &&& 8388607#u32 : U32).val = x % 8388608 := by
    rw [mask _ _ 23 rfl, hl, Nat.mod_mod_of_dvd _ (by decide)]; rfl
  have hb : (m &&& 8388607#u32 : U32).val = x / 8388608 % 8388608 := by
    rw [mask _ _ 23 rfl, hm, Nat.mod_mod_of_dvd _ (by decide)]; rfl
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  dsimp only [fold1, folded]
  rw [U32.wrapping_sub_val_eq, U32.wrapping_add_val_eq, U32.wrapping_add_val_eq,
    U32.wrapping_add_val_eq, U32.wrapping_add_val_eq, U32.wrapping_mul_val_eq,
    U32.wrapping_mul_val_eq, shl13, shr _ _ (by decide), mask _ 1023#u32 10 rfl, ha, hb, hh,
    show UScalar.size .U32 = 4294967296 by rw [UScalar.size_def]; rfl, show (10#u32).val = 10 by rfl,
    show (8191#u32).val = 8191 by rfl, show (49145#u32).val = 49145 by rfl,
    show (8380417#u32).val = 8380417 by rfl]
  omega

private theorem fold2_val (s : U32) (hs : s.val < 2^27) :
    (fold2 s).val = twice s.val := by
  unfold fold2 twice
  rw [U32.wrapping_add_val_eq,U32.wrapping_mul_val_eq,mask _ _ 23 rfl,
    shr _ _ (by decide),show UScalar.size .U32 = 4294967296 by rw [UScalar.size_def]; rfl,
    show (23#u32).val = 23 by rfl,show (8191#u32).val = 8191 by rfl]
  omega

def signMask (x : U32) : U32 := ⟨x.bv.sshiftRight 31⟩

def correct (x : U32) : U32 := core.num.U32.wrapping_add x (signMask x &&& 8380417#u32)

private theorem correct_val (s : U32) (hs : s.val < 2 * 8380417) :
    (correct (core.num.U32.wrapping_sub s 8380417#u32)).val = s.val % 8380417 := by
  let v := core.num.U32.wrapping_sub s 8380417#u32
  have hv : v.bv.toNat = (2^32 - 8380417 + s.val) % 2^32 := by
    change (s.bv - 8380417#32).toNat = _
    rw [BitVec.toNat_sub]; rfl
  change (v.bv + (v.bv.sshiftRight 31 &&& 8380417#32)).toNat = _
  by_cases h : s.val < 8380417
  · have em : v.bv.sshiftRight 31 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,BitVec.toInt_eq_toNat_cond]
      change _ = (-1 : Int); split <;> omega
    rw [em, BitVec.allOnes_and, BitVec.toNat_add,show (8380417#32).toNat = 8380417 by rfl]
    omega
  · have em : v.bv.sshiftRight 31 = 0#32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,BitVec.toInt_eq_toNat_cond]
      change _ = (0 : Int); split <;> omega
    rw [em,BitVec.zero_and,BitVec.add_zero]
    omega

theorem lane (x : U64) (hx : x.val < 2^50) :
    ∃ l m h v,
      U32.Insts.Module_latticeTruncateTruncateU64.truncate x = ok l ∧
      U32.Insts.Module_latticeTruncateTruncateU64.truncate (x.wrapping_shr 23#u32) = ok m ∧
      U32.Insts.Module_latticeTruncateTruncateU64.truncate (x.wrapping_shr 46#u32) = ok h ∧
      core.num.U32.wrapping_sub (fold2 (fold1 l m h)) 8380417#u32 = v ∧
      (correct v).val = x.val % Spec.Ntt.q := by
  obtain ⟨l,hl,el⟩ := trunc x
  obtain ⟨m,hm,em⟩ := trunc (x.wrapping_shr 23#u32)
  obtain ⟨h,hh,eh⟩ := trunc (x.wrapping_shr 46#u32)
  obtain ⟨_,rfl,e1⟩ := DecodeStrict.u64_shr_ok x 23#u32 (by decide)
  obtain ⟨_,rfl,e2⟩ := DecodeStrict.u64_shr_ok x 46#u32 (by decide)
  rw [e1] at em
  rw [e2] at eh
  have ef := fold1_val l m h _ hx el em eh
  obtain ⟨hf,ht,eq⟩ := folds _ hx
  have et := fold2_val (fold1 l m h) (ef.symm ▸ hf)
  rw [ef] at et
  refine ⟨l,m,h,_,hl,hm,hh,rfl,?_⟩
  rw [correct_val _ (et.symm ▸ ht),et,eq]; rfl

end MlRelease.Wide
