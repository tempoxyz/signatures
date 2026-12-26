/- The PSHUFLW/PSHUFHW + PACKUSWB sequence that serializes four
32-bit address fields. Prove element selection and the absence of saturation. -/
import HarnessX86.Frame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

open Janus.Arm64 (elem ofElems)
open Janus.Tactic (elem_lt elem_ofElems elem_mod_2_128 ofElems_lt)

/-- Low-word shuffle with mask 0x1b, before the high-word shuffle. -/
def lowRev (x : Nat) : Nat :=
  ((x / 281474976710656 % 65536 + 65536 * (x / 4294967296 % 65536) +
    4294967296 * (x / 65536 % 65536) + 281474976710656 * (x / 1 % 65536) +
    x / 18446744073709551616 * 18446744073709551616) % 2^128)

def rev4x2 (x : Nat) : Nat :=
  let y := lowRev (x % 2^128)
  ExecSSE.pimmOp .pshufhw y y 27 % 2^128

def pack4 (x : Nat) : Nat :=
  ExecSSE.pintOp (.packus 16) (rev4x2 (unpackLoBytes 8 x 0))
    (rev4x2 (ExecSSE.pintOp (.unpckh 8) x 0))

theorem elem_pair (x i : Nat) :
    elem x 16 i = elem x 8 (2*i) + 256 * elem x 8 (2*i+1) := by
  unfold elem
  rw [show 8 * (2*i) = 16*i by omega, show 8 * (2*i+1) = 16*i+8 by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul]
  omega

theorem lo_elem (x : Nat) (k i : Nat) (hi : i < k) :
    elem (unpackLoBytes k x 0) 16 i = elem x 8 i := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    rw [unpackLoBytes]
    cases i with
    | zero => simp [elem]; omega
    | succ i =>
      rw [show elem x 8 (i+1) = elem (x / 256) 8 i by
            unfold elem
            rw [Nat.div_div_eq_div_mul, show 8*(i+1) = 8 + 8*i by omega, Nat.pow_add],
          ← ih (x / 256) i (by omega)]
      unfold elem
      rw [show 16*(i+1) = 16+16*i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
      have q : (x % 256 + 65536 * unpackLoBytes k (x / 256) 0) / 2^16 =
          unpackLoBytes k (x / 256) 0 := by omega
      rw [q]

theorem hi_elem (x i : Nat) (hi : i < 8) :
    elem (ExecSSE.pintOp (.unpckh 8) x 0) 16 i = elem x 8 (8+i) := by
  rw [elem_pair]
  unfold ExecSSE.pintOp ExecSSE.lanes
  rw [elem_ofElems _ (by omega),elem_ofElems _ (by omega)]
  simp only [show (2*i)%2 = 0 by omega,show (2*i+1)%2 ≠ 0 by omega,
    ite_true, ite_false, show 2*i/2 = i by omega, Nat.mod_eq_of_lt (elem_lt _ _ _)]
  simp [elem]

theorem low_elem (x i : Nat) (hi : i < 8) :
    elem (lowRev x) 16 i = elem x 16 (if i < 4 then 3-i else i) := by
  unfold lowRev
  rw [elem_mod_2_128 (by omega)]
  let y := ofElems 16 4 fun j => elem x 16 (3-j)
  have hy : y < 18446744073709551616 := ofElems_lt _ _ _
  change elem (_ + _ * _) _ _ = _
  have eq : x / 281474976710656 % 65536 + 65536 * (x / 4294967296 % 65536) +
      4294967296 * (x / 65536 % 65536) + 281474976710656 * (x / 1 % 65536) = y := by
    simp [y,ofElems,elem]
  rw [eq]
  split
  next hl =>
    rw [← Janus.Tactic.elem_mod_two_pow (k:=64) (by omega)]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    rw [show elem y 16 i = _ from elem_ofElems (fun j => elem x 16 (3-j)) hl,
      Nat.mod_eq_of_lt (elem_lt _ _ _)]
  next hh =>
    unfold elem
    rw [show 16*i = 64 + 16*(i-4) by omega,Nat.pow_add]
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [show (y + x / 18446744073709551616 * 18446744073709551616) / 2^64 =
       x / 2^64 by omega]

def revIndex (i : Nat) : Nat := i/4*4 + (3-i%4)

theorem rev_elem (x i : Nat) (hi : i < 8) :
    elem (rev4x2 x) 16 i = elem x 16 (revIndex i) := by
  unfold rev4x2 ExecSSE.pimmOp ExecSSE.lanes
  rw [elem_mod_2_128 (by omega),elem_ofElems _ (by omega)]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) [revIndex,low_elem, elem_mod_2_128, Nat.mod_eq_of_lt (elem_lt _ _ _)]

theorem sat_of_byte (v : Nat) (h : v < 256) : ExecSSE.satU 8 (Janus.Arm64.sint 16 v) = v := by
  unfold ExecSSE.satU Janus.Arm64.sint
  rw [ite_eq_left (by omega)]; omega

theorem pack_elem (x i : Nat) (hi : i < 16) : elem (pack4 x) 8 i = elem x 8 (revIndex i) := by
  unfold pack4 ExecSSE.pintOp ExecSSE.lanes ExecSSE.sel
  rw [elem_ofElems _ (by omega)]
  split
  next h =>
    rw [rev_elem _ _ (by omega), lo_elem _ _ _ (by unfold revIndex; omega),
        sat_of_byte _ (elem_lt _ _ _),Nat.mod_eq_of_lt (elem_lt _ _ _)]
  next h =>
    rw [rev_elem _ _ (by omega)]
    change ExecSSE.satU 8 (Janus.Arm64.sint 16 (elem
      (ExecSSE.pintOp (.unpckh 8) x 0) 16 (revIndex (i-8)))) % 256 = _
    rw [hi_elem _ _ (by unfold revIndex; omega),sat_of_byte _ (elem_lt _ _ _),
      Nat.mod_eq_of_lt (elem_lt _ _ _), show 8 + revIndex (i-8) = revIndex i by unfold revIndex; omega]

end HarnessX86.Process
