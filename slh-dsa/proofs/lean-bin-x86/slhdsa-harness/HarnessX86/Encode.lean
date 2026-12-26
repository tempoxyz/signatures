/- Big-endian FIPS 205 encodings from the AMD64 byte-swap and vector instructions. -/
import HarnessX86.Shuffle
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

open Janus.Arm64 (elem revBytesNat)
open Janus.Tactic (elem_lt elem_ofElems elem_mod_two_pow elem_readLE_8)

theorem rev_bound (k x : Nat) : revBytesNat k x < 256 ^ k := by
  induction k generalizing x with
  | zero => simp [revBytesNat]
  | succ k ih =>
    have hb := ih (x/256)
    have ha := Nat.mul_le_mul_right (256^k) (show x % 256 ≤ 255 by omega)
    rw [revBytesNat, Nat.pow_succ]; omega

theorem rev_elem8 (x k i : Nat) (hi : i < k) :
    elem (revBytesNat k x) 8 i = elem x 8 (k-1-i) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [revBytesNat]
    have hb := rev_bound k (x/256)
    by_cases he : k = i
    · subst i
      unfold elem
      rw [Nat.pow_mul,show k+1-1-k = 0 by omega]
      change (x % 256 * 256 ^ k + revBytesNat k (x/256)) / 256 ^ k % 256 = x / 1 % 256
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by exact Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hb]; simp
    · rw [Nat.add_comm, ← elem_mod_two_pow (k:=8*k) (by omega),Nat.pow_mul,
         Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb, ih _ (by omega)]
      unfold elem
      rw [Nat.div_div_eq_div_mul, show 8 * (k+1-1-i) = 8 + 8*(k-1-i) by omega, Nat.pow_add]

theorem leBytes_rev (x n : Nat) : leBytes (revBytesNat n x) n = Spec.toByte x n := by
  apply List.map_congr_left
  intro i hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    show 256^i = 2^(8*i) by rw [Nat.pow_mul]]
  exact rev_elem8 _ _ _ (List.mem_range.mp hi)

theorem toByte64 (x : Nat) (hx : x < 2^64) :
    Spec.toByte x 12 = leBytes 0 4 ++ Spec.toByte x 8 := by
  change Spec.toByte x (4+8) = _
  unfold Spec.toByte
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have h : x < 2 ^ (8 * (4+8-1-i)) :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.zero_div]

theorem joinE {l lx27 r rx27 : Bytes} (h : l = lx27) (k : r = rx27) : l ++ r = lx27 ++ rx27 := h ▸ k ▸ rfl

theorem pack_bytes (m : Memory) (a : Nat) :
    leBytes (pack4 (m.readLE a 16)) 16 =
      Spec.toByte (m.readLE a 4) 4 ++ Spec.toByte (m.readLE (a+4) 4) 4 ++
      Spec.toByte (m.readLE (a+8) 4) 4 ++ Spec.toByte (m.readLE (a+12) 4) 4 := by
  have part (j : Nat) (hj : j < 4) :
      (List.range 4).map (fun i => BitVec.ofNat 8 (pack4 (m.readLE a 16) / 256^(4*j+i))) =
        Spec.toByte (m.readLE (a+4*j) 4) 4 := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      show 256^(4*j+i) = 2 ^ (8*(4*j+i)) by rw [Nat.pow_mul]]
    change elem _ 8 (4*j+i) = elem _ 8 (4-1-i)
    rw [pack_elem _ _ (by omega),elem_readLE_8 _ (by unfold revIndex; omega),
        elem_readLE_8 _ (by omega), Nat.add_assoc, show revIndex (4*j+i) = 4*j+(4-1-i) by
          unfold revIndex; omega]
  unfold leBytes
  rw [show 16 = (4+4+4)+4 by rfl, List.range_add, List.range_add, List.range_add]
  simp only [List.map_append,List.map_map]
  exact joinE (joinE
    (joinE (by simpa using part 0 (by decide)) (part 1 (by decide)))
    (part 2 (by decide))) (part 3 (by decide))

end HarnessX86.Process
