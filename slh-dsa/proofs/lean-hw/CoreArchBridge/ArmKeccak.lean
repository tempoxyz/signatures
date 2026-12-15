module
public import CoreArchBridge.Helpers
public import Ksha3.FunsExternal
public import Kneon.FunsExternal
public import Kmixed.FunsExternal
public import Kapplebulk.FunsExternal
public import Kmixedperm.FunsExternal
public import Peerarmkeccak.FunsExternal

@[expose] public section

/-! # Machine-Checked Equivalence: ARM Keccak External Models ↔ `CoreArch`

Pure kernel-checked proofs (standard Lean axioms only)
verifying that all 6 ARM Keccak `*FunsExternal.lean` models (`Ksha3`, `Kneon`,
`Kmixed`, `Kapplebulk`, `Kmixedperm`, `Peerarmkeccak`) match `Aeneas.Std.CoreArch.Raw.AArch64`.
-/

namespace CoreArchBridge.ArmKeccak

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.AArch64

theorem ksha3_vbcaxq_u64_eq (a b c : Fin 2 → BitVec 64) :
    ∃ r, Ksha3Rust.core.core_arch.aarch64.neon.generated.vbcaxq_u64 a b c = .ok r ∧
      u64x2ToBV r = vbcaxq_u64 (u64x2ToBV a) (u64x2ToBV b) (u64x2ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [u64x2ToBV, vbcaxq_u64, getLane_xor, getLane_and, getLane_not]

theorem ksha3_veor3q_u64_eq (a b c : Fin 2 → BitVec 64) :
    ∃ r, Ksha3Rust.core.core_arch.aarch64.neon.generated.veor3q_u64 a b c = .ok r ∧
      u64x2ToBV r = veor3q_u64 (u64x2ToBV a) (u64x2ToBV b) (u64x2ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [u64x2ToBV, veor3q_u64, getLane_xor]

theorem ksha3_vrax1q_u64_eq (a b : Fin 2 → BitVec 64) :
    ∃ r, Ksha3Rust.core.core_arch.aarch64.neon.generated.vrax1q_u64 a b = .ok r ∧
      u64x2ToBV r = vrax1q_u64 (u64x2ToBV a) (u64x2ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [u64x2ToBV, vrax1q_u64, rotl64]

theorem ksha3_vxarq_u64_eq (n : I32) (a b : Fin 2 → BitVec 64) :
    ∃ r, Ksha3Rust.core.core_arch.aarch64.neon.generated.vxarq_u64 n a b = .ok r ∧
      u64x2ToBV r = vxarq_u64 n.bv.toNat (u64x2ToBV a) (u64x2ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [u64x2ToBV, vxarq_u64, rotr64]

theorem ksha3_vdupq_n_u64_eq (x : U64) :
    ∃ r, Ksha3Rust.core.core_arch.arm_shared.neon.generated.vdupq_n_u64 x = .ok r ∧
      u64x2ToBV r = vdupq_n_u64 x.bv := by
  refine ⟨_, rfl, rfl⟩

theorem ksha3_veorq_u64_eq (a b : Fin 2 → BitVec 64) :
    ∃ r, Ksha3Rust.core.core_arch.arm_shared.neon.generated.veorq_u64 a b = .ok r ∧
      u64x2ToBV r = veorq_u64 (u64x2ToBV a) (u64x2ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [u64x2ToBV, veorq_u64, getLane_xor]

theorem kneon_vbicq_u64_eq (a b : Fin 2 → BitVec 64) :
    ∃ r, KneonRust.core.core_arch.arm_shared.neon.generated.vbicq_u64 a b = .ok r ∧
      u64x2ToBV r = vbicq_u64 (u64x2ToBV a) (u64x2ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [u64x2ToBV, vbicq_u64, getLane_and, getLane_not]

theorem kneon_vshlq_n_u64_eq (n : I32) (a : Fin 2 → BitVec 64) :
    ∃ r, KneonRust.core.core_arch.arm_shared.neon.generated.vshlq_n_u64 n a = .ok r ∧
      u64x2ToBV r = vshlq_n_u64 n.bv.toNat (u64x2ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  simp [u64x2ToBV, vshlq_n_u64]

theorem kneon_vsriq_n_u64_eq (n : I32) (a b : Fin 2 → BitVec 64)
    (h1 : 1 ≤ n.bv.toNat) (h2 : n.bv.toNat ≤ 64) :
    ∃ r, KneonRust.core.core_arch.aarch64.neon.generated.vsriq_n_u64 n a b = .ok r ∧
      u64x2ToBV r = vsriq_n_u64 n.bv.toNat (u64x2ToBV a) (u64x2ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  have hshift_eq : ∀ (x y : BitVec 64) (k : Nat), 1 ≤ k → k ≤ 64 →
      (x &&& (BitVec.allOnes 64 <<< (64 - k))) ||| (y >>> k) =
      if k ≥ 64 then x else (x &&& ~~~((1#64 <<< (64 - k)) - 1#64)) ||| (y >>> k) := by
    intro x y k hk1 hk2
    by_cases h64 : k ≥ 64
    · have hk64 : k = 64 := by omega
      subst hk64
      simp only [ge_iff_le, le_refl, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
                 BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, hj, decide_true, Bool.true_and]
      simp [hj]
    · simp only [h64, ↓reduceIte]
      have hmask : BitVec.allOnes 64 <<< (64 - k) = ~~~((1#64 <<< (64 - k)) - 1#64) := by
        have hpow : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
        have hpow64 : 2 ^ (64 - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        have h1mod : (1 : Nat) % 2 ^ 64 = 1 := rfl
        have h1_64 : (1#64).toNat = 1 := rfl
        have h1s : (1#64 <<< (64 - k)).toNat = 2 ^ (64 - k) := by
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          rw [h1mod, Nat.one_mul, Nat.mod_eq_of_lt hpow64]
        have hnat : ((1#64 <<< (64 - k)) - 1#64).toNat = 2 ^ (64 - k) - 1 := by
          rw [BitVec.toNat_sub_of_le]
          · rw [h1s, h1_64]
          · show (1#64).toNat ≤ (1#64 <<< (64 - k)).toNat
            rw [h1s, h1_64]; exact hpow
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
            BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat, hnat,
            Nat.testBit_two_pow_sub_one]
        by_cases hlt : j < 64 - k
        · simp [hj, hlt]
        · have hsub : j - (64 - k) < 64 := by omega
          simp [hj, hlt, hsub]
      rw [hmask]
  unfold u64x2ToBV vsriq_n_u64
  rw [getLane_ofU64x2_0, getLane_ofU64x2_1, getLane_ofU64x2_0, getLane_ofU64x2_1]
  simp only [hshift_eq _ _ _ h1 h2]

theorem kmixedperm_vcreate_u64_eq (w : U64) :
    ∃ r, KmixedpermRust.core.core_arch.arm_shared.neon.generated.vcreate_u64 w = .ok r ∧
      r = vcreate_u64 w.bv := by
  refine ⟨_, rfl, rfl⟩

theorem kmixedperm_vcombine_u64_eq (lo hi : BitVec 64) :
    ∃ r, KmixedpermRust.core.core_arch.arm_shared.neon.generated.vcombine_u64 lo hi = .ok r ∧
      u64x2ToBV r = vcombine_u64 lo hi := by
  refine ⟨_, rfl, rfl⟩

theorem kmixedperm_vgetq_lane_u64_eq (i : I32) (v : Fin 2 → BitVec 64) (hi : i.bv.toNat < 2) :
    ∃ r, KmixedpermRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 i v = .ok r ∧
      r.bv = vgetq_lane_u64 i.bv.toNat (u64x2ToBV v) := by
  refine ⟨⟨v ⟨i.bv.toNat, hi⟩⟩, by simp [KmixedpermRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, hi], ?_⟩
  have hcase : i.bv.toNat = 0 ∨ i.bv.toNat = 1 := by omega
  rcases hcase with h0 | h1
  · simp [vgetq_lane_u64, u64x2ToBV, h0]
  · simp [vgetq_lane_u64, u64x2ToBV, h1]

theorem kapplebulk_vgetq_lane_u64_eq (i : I32) (v : Fin 2 → BitVec 64) (hi : i.bv.toNat < 2) :
    ∃ r, KapplebulkRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 i v = .ok r ∧
      r.bv = vgetq_lane_u64 i.bv.toNat (u64x2ToBV v) := by
  refine ⟨⟨v ⟨i.bv.toNat, hi⟩⟩, by simp [KapplebulkRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, hi], ?_⟩
  have hcase : i.bv.toNat = 0 ∨ i.bv.toNat = 1 := by omega
  rcases hcase with h0 | h1
  · simp [vgetq_lane_u64, u64x2ToBV, h0]
  · simp [vgetq_lane_u64, u64x2ToBV, h1]

theorem kmixed_vbicq_u64_eq (a b : Fin 2 → BitVec 64) :
    ∃ r, KmixedRust.core.core_arch.arm_shared.neon.generated.vbicq_u64 a b = .ok r ∧
      u64x2ToBV r = vbicq_u64 (u64x2ToBV a) (u64x2ToBV b) :=
  kneon_vbicq_u64_eq a b

theorem kmixed_vshlq_n_u64_eq (n : I32) (a : Fin 2 → BitVec 64) :
    ∃ r, KmixedRust.core.core_arch.arm_shared.neon.generated.vshlq_n_u64 n a = .ok r ∧
      u64x2ToBV r = vshlq_n_u64 n.bv.toNat (u64x2ToBV a) :=
  kneon_vshlq_n_u64_eq n a

theorem kmixed_vsriq_n_u64_eq (n : I32) (a b : Fin 2 → BitVec 64)
    (h1 : 1 ≤ n.bv.toNat) (h2 : n.bv.toNat ≤ 64) :
    ∃ r, KmixedRust.core.core_arch.aarch64.neon.generated.vsriq_n_u64 n a b = .ok r ∧
      u64x2ToBV r = vsriq_n_u64 n.bv.toNat (u64x2ToBV a) (u64x2ToBV b) :=
  kneon_vsriq_n_u64_eq n a b h1 h2

theorem peerarm_vcreate_u64_eq (a : U64) :
    ∃ r, PeerArmRust.core.core_arch.arm_shared.neon.generated.vcreate_u64 a = .ok r ∧
      r = vcreate_u64 a.bv :=
  kmixedperm_vcreate_u64_eq a

theorem peerarm_vcombine_u64_eq (lo hi : BitVec 64) :
    ∃ r, PeerArmRust.core.core_arch.arm_shared.neon.generated.vcombine_u64 lo hi = .ok r ∧
      u64x2ToBV r = vcombine_u64 lo hi :=
  kmixedperm_vcombine_u64_eq lo hi

theorem peerarm_vgetq_lane_u64_eq (i : I32) (v : Fin 2 → BitVec 64) (hi : i.bv.toNat < 2) :
    ∃ r, PeerArmRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 i v = .ok r ∧
      r.bv = vgetq_lane_u64 i.bv.toNat (u64x2ToBV v) := by
  refine ⟨⟨v ⟨i.bv.toNat, hi⟩⟩, by simp [PeerArmRust.core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, hi], ?_⟩
  have hcase : i.bv.toNat = 0 ∨ i.bv.toNat = 1 := by omega
  rcases hcase with h0 | h1
  · simp [vgetq_lane_u64, u64x2ToBV, h0]
  · simp [vgetq_lane_u64, u64x2ToBV, h1]

end CoreArchBridge.ArmKeccak
