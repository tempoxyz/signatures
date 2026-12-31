/-
Automated Janus symbolic-execution binary correctness proof of live-linked `mldsa_mod_plus_minus`
(`ml_dsa::proof_harness::elem_power2round(x).1`, 23 instructions, 95 bytes).
-/
import MldsaX86.Helpers
import Janus.Amd64.Tactic

namespace MldsaX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

/-- 6. Headline binary correctness theorem for live-linked `mldsa_mod_plus_minus`
(`ml_dsa::proof_harness::elem_power2round(x).1`, centered reduction mod+- 2^13).
Uses the three System V x86-64 red-zone bytes `[SP - 3, SP)` for ctutils barriers. -/
theorem mldsa_mod_plus_minus_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_modPlusMinus)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 3 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 3) 3 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).truncate 32 = modPlusMinusSpec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 3 ≤ a ∧ a < SP) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hx' : (s0.regs 7).setWidth 32 = x := by simpa [BitVec.truncate_eq_setWidth] using hx
  have hxNat : (s0.regs 7).toNat % 4294967296 = x.toNat := reg_toNat_mod_eq hx'
  have hraw : (s0.regs 7).toNat % 8192 % 4294967296 = (x &&& 8191#32).toNat := by
    rw [BitVec.toNat_and, show (8191#32).toNat = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  janus64_run
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold modPlusMinusSpec q
    simp only [BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64, setWidth_8_64_32_8, hx', hraw,
      ct_barrier_eq_zero, ite_not_eq]
  · simp [BitVec.ofNat_add]
  · intro a ha
    simp only [bytes_writeLE_outside _ (show a < SP - 1 ∨ SP - 1 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 3 ∨ SP - 3 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 2 ∨ SP - 2 + 1 ≤ a by omega)]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MldsaX86
