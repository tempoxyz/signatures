/- The 128-bit digest is written with sixteen byte stores, sourcing both
high-byte registers, 32-bit shifts and 64-bit shifts. -/
import HarnessX86.Frame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

open Janus.Arm64 (elem)
open Janus.Tactic (elem_mod_two_pow elem_lt)

def emitLE (m : Memory) (d x : Nat) : Nat → Memory
  | 0 => m
  | k+1 => (emitLE m d x k).writeLE (d+k) 1 (elem x 8 k)

theorem emitLE_ok (m : Memory) (d x n : Nat) : emitLE m d x n = m.writeLE d n x := by
  induction n with
  | zero =>
    refine mem_ext rfl (fun a => ?_)
    simp [writeLE,emitLE,show ¬ (d ≤ a ∧ a < d) by omega]
  | succ n ih =>
    rw [emitLE,ih]
    refine mem_ext rfl (fun a => ?_)
    by_cases h : a = d+n
    · subst a
      rw [bytes_writeLE_inside _ (by omega) (by omega),bytes_writeLE_inside _ (by omega) (by omega)]
      simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one,Nat.add_sub_cancel_left,elem]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,Nat.mod_mod,show 256^n = 2^(8*n) by rw [Nat.pow_mul]]
    rw [bytes_writeLE_outside _ (by omega)]
    simp only [writeLE,show (d ≤ a ∧ a < d+(n+1)) = (d ≤ a ∧ a < d+n) by apply propext; omega]

def s32 (x k : Nat) : Nat :=
  (((((BitVec.ofNat 64 x).setWidth 32).setWidth 64).setWidth 32) >>> k).toNat % 256

def s64 (x k : Nat) : Nat := ((BitVec.ofNat 64 x) >>> k).toNat % 256

theorem s32_eq (x i : Nat) (hi : i < 4) : s32 x (8*i) = elem x 8 i := by
  unfold s32
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod]
  change elem (x % 2^64 % 2^32) 8 i = _
  rw [elem_mod_two_pow (by omega),elem_mod_two_pow (by omega)]

theorem s64_eq (x i : Nat) (hi : i < 8) : s64 x (8*i) = elem x 8 i := by
  unfold s64
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  exact elem_mod_two_pow (by omega)

def byteWrites (m : Memory) (d x : Nat) : Memory :=
  let m0 := m.writeLE d 1 (x % 256)
  let m1 := m0.writeLE (d+1) 1 ((BitVec.ofNat 64 x).extractLsb' 8 8).toNat
  let m2 := m1.writeLE (d+2) 1 (s32 x 16)
  let m3 := m2.writeLE (d+3) 1 (s32 x 24)
  let m4 := m3.writeLE (d+4) 1 (s64 x 32)
  let m5 := m4.writeLE (d+5) 1 (s64 x 40)
  let m6 := m5.writeLE (d+6) 1 (s64 x 48)
  m6.writeLE (d+7) 1 (s64 x 56)

theorem byteWrites_ok (m : Memory) (d x : Nat) : byteWrites m d x = m.writeLE d 8 x := by
  have b1 : ((BitVec.ofNat 64 x).extractLsb' 8 8).toNat = elem x 8 1 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    exact elem_mod_two_pow (x:=x) (i:=1) (e:=8) (k:=64) (by decide)
  rw [← emitLE_ok]
  unfold byteWrites
  simp only [b1, show s32 x 16 = elem x 8 2 from s32_eq x 2 (by decide),
    show s32 x 24 = elem x 8 3 from s32_eq x 3 (by decide),
    show s64 x 32 = elem x 8 4 from s64_eq x 4 (by decide),
    show s64 x 40 = elem x 8 5 from s64_eq x 5 (by decide),
    show s64 x 48 = elem x 8 6 from s64_eq x 6 (by decide),
    show s64 x 56 = elem x 8 7 from s64_eq x 7 (by decide)]
  have b0 : x % 256 = elem x 8 0 := by simp [elem]
  rw [b0]
  rfl

end HarnessX86.Process
