module
public import MlDsaAvx512.NttAlgebra

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result
open Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-! ## Verify-path scalar specifications

The verify path in ML-DSA computes:
  1. Forward NTT of the message polynomial (unreduced — no Barrett/canonical after each layer)
  2. Dot-minus-Montgomery16 for the matrix-vector product
  3. Inverse NTT of the result
  4. UseHint to recover high-order bits

This module establishes scalar reference definitions and algebraic correctness
theorems for the unreduced forward NTT, bridging it to the already-proven
`mathFwdNtt256` via the relationship:
  `scalarFwdNtt256 = canonicalLane ∘ reduceLane ∘ scalarFwdNtt256Unreduced`

Since `scalarFwdNtt256` is definitionally equal to applying `canonicalLane ∘ reduceLane`
to `scalarFwdNtt256Unreduced`, all existing algebraic correctness results about
`scalarFwdNtt256` lift directly to the unreduced variant modulo q.
-/

/-- Forward NTT without final reduce+canonical (8 layers of scalar Cooley-Tukey butterflies).
    This corresponds to the unreduced AVX-512 NTT `ml_dsa_avx512_ntt_256_unreduced`,
    which omits the Barrett reduction and canonical normalization applied after each
    pair in the last four layers of the standard `ml_dsa_avx512_ntt_256`. -/
def scalarFwdNtt256Unreduced (z zb : Nat → BitVec 32) (f0 : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
  let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
  let f3 := scalarFwdLayer 32  (fun b => z (4 + b)) (fun b => zb (4 + b)) f2
  let f4 := scalarFwdLayer 16  (fun b => z (8 + b)) (fun b => zb (8 + b)) f3
  let f5 := scalarFwdLayer 8   (fun b => z (16 + b)) (fun b => zb (16 + b)) f4
  let f6 := scalarFwdLayer 4   (fun b => z (32 + b)) (fun b => zb (32 + b)) f5
  let f7 := scalarFwdLayer 2   (fun b => z (64 + b)) (fun b => zb (64 + b)) f6
  scalarFwdLayer 1 (fun b => z (128 + b)) (fun b => zb (128 + b)) f7 i

/-- **Unreduced-to-reduced NTT definitional equivalence:**
    the standard scalar NTT is exactly `canonicalLane ∘ reduceLane` applied to the
    unreduced scalar NTT.  Proof is `rfl` — the two definitions unfold to the same
    expression up to the final `canonicalLane (reduceLane ·)` wrapper. -/
theorem scalarFwdNtt256_eq_canonReduce_unreduced (z zb : Nat → BitVec 32) (f0 : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256 z zb f0 i = canonicalLane (reduceLane (scalarFwdNtt256Unreduced z zb f0 i)) := by
  unfold scalarFwdNtt256 scalarFwdNtt256Unreduced
  rfl

/-- **Unreduced NTT algebraic correctness (via canonReduce):**
    for ML-DSA concrete twiddle factors and any input polynomial with entries in `(-q, q)`,
    applying `canonicalLane ∘ reduceLane` to the unreduced scalar NTT yields the same
    canonical output as the standard scalar NTT:  values in `[0, q)` equal to `mathFwdNtt256`.

    This is the key bridge: the AVX-512 verify path can run the unreduced NTT and defer
    reduction to a later point, knowing that the mathematical result is preserved mod q. -/
theorem scalarFwdNtt256Unreduced_canonReduce_concrete_spec
    (f0 : Nat → BitVec 32)
    (hf0 : ∀ i < 256, -QInt < (f0 i).toInt ∧ (f0 i).toInt < QInt) :
    ∀ i < 256,
      let out := canonicalLane (reduceLane (scalarFwdNtt256Unreduced mlDsaZetaStd mlDsaZetaBar f0 i))
      (0 ≤ out.toInt ∧ out.toInt < QInt ∧ out.toNat < QNat ∧
      out.toInt = mathFwdNtt256 (fun j => (f0 j).toInt) i) :=
  scalarFwdNtt256_concrete_bounds_and_mod f0 hf0

/-! ## Proof-harness butterfly wrapper specs -/

private theorem proof_harness_butterfly_splat_spec (a b : __m512i) (z zb : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.proof_harness.avx512_butterfly_splat a b z zb ⦃ res =>
      ∀ i < 16,
        let t := shoupMulLane (getLane b.bits 32 i) z.bv zb.bv
        getLane res.1.bits 32 i = getLane a.bits 32 i + t ∧
        getLane res.2.bits 32 i = getLane a.bits 32 i - t ⦄ := by
  unfold ml_dsa.proof_harness.avx512_butterfly_splat
  simp only [massert, hfeat, ↓reduceIte]
  step*
  exact butterfly_splat_inner_spec a b z zb hfeat

private theorem proof_harness_fwd_short_pair_spec
    (a b z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (z4f z4bf z5f z5bf z6f z6bf z7f z7bf : Nat → BitVec 32)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z4f (fwdZ4Blk l))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = z4bf (fwdZ4Blk l))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z5f (fwdZ5Blk l))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = z5bf (fwdZ5Blk l))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z6f (fwdZ6Blk l))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = z6bf (fwdZ6Blk l))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z7f (fwdZ7Blk l))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = z7bf (fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
    let f4 := scalarFwdShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0
    ml_dsa.proof_harness.avx512_fwd_short_pair_with a b z4 z4q z5 z5q z6 z6q z7 z7q ⦃ res =>
      (∀ i < 16, getLane res.1.bits 32 i = f4 i) ∧
      (∀ i < 16, getLane res.2.bits 32 i = f4 (16 + i)) ⦄ := by
  unfold ml_dsa.proof_harness.avx512_fwd_short_pair_with
  simp only [massert, hfeat, ↓reduceIte]
  step*
  exact fwd_short_pair_inner_spec a b z4 z4q z5 z5q z6 z6q z7 z7q
    z4f z4bf z5f z5bf z6f z6bf z7f z7bf
    hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat

/-! ## Unreduced NTT loop specs -/

private theorem unreduced_loop0_spec
    (z zb f0 : Nat → BitVec 32)
    (z0 z0b z1_0 z1_0b z1_1 z1_1b : I32)
    (hz0 : z0.bv = z 1) (hz0b : z0b.bv = zb 1)
    (hz10 : z1_0.bv = z 2) (hz10b : z1_0b.bv = zb 2)
    (hz11 : z1_1.bv = z 3) (hz11b : z1_1b.bv = zb 3)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
    let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r % 4 < s.val then f2 (16 * r + l) else f0 (16 * r + l)) →
      ml_dsa_avx512_ntt_256_unreduced_loop0
        { start := s, «end» := 4#usize } v z0 z0b z1_0 z1_0b z1_1 z1_1b ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = f2 (16 * r + l) ⦄ := by
  intro f1 f2 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa_avx512_ntt_256_unreduced_loop0 loop
      ml_dsa_avx512_ntt_256_unreduced_loop0.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa_avx512_ntt_256_unreduced_loop0 loop
    have hbody : ml_dsa_avx512_ntt_256_unreduced_loop0.body z0 z0b z1_0 z1_0b z1_1 z1_1b
        { start := s, «end» := 4#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r % 4 < s1.val then f2 (16 * r + l) else f0 (16 * r + l) ⦄ := by
      unfold ml_dsa_avx512_ntt_256_unreduced_loop0.body
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with proof_harness_butterfly_splat_spec mi mi1 z0 z0b hfeat as ⟨v0, v2, hv02⟩
      step*
      step with proof_harness_butterfly_splat_spec mi2 mi3 z0 z0b hfeat as ⟨v1, v3, hv13⟩
      step with proof_harness_butterfly_splat_spec v0 v1 z1_0 z1_0b hfeat as ⟨v01, v11, hv01⟩
      step with proof_harness_butterfly_splat_spec v2 v3 z1_1 z1_1b hfeat as ⟨v21, v31, hv21⟩
      step*
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      have hi0 : ∀ l < 16, getLane mi.bits 32 l = f0 (16 * s.val + l) := fun l hl => by
        rw [mi_post]; simpa [show ¬(s.val % 4 < s.val) by omega] using hinv s.val (by omega) l hl
      have hi1 : ∀ l < 16, getLane mi1.bits 32 l = f0 (16 * (s.val + 8) + l) := fun l hl => by
        have h := hinv (s.val + 8) (by omega) l hl
        simp only [show ¬((s.val + 8) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [mi1_post, i1_post, h]
      have hi2 : ∀ l < 16, getLane mi2.bits 32 l = f0 (16 * (s.val + 4) + l) := fun l hl => by
        have h := hinv (s.val + 4) (by omega) l hl
        simp only [show ¬((s.val + 4) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [mi2_post, i2_post, h]
      have hi3 : ∀ l < 16, getLane mi3.bits 32 l = f0 (16 * (s.val + 12) + l) := fun l hl => by
        have h := hinv (s.val + 12) (by omega) l hl
        simp only [show ¬((s.val + 12) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [mi3_post, i3_post, h]
      have hv0_eq : getLane v0.bits 32 l = f1 (16 * s.val + l) := by
        rw [(hv02 l hl).1, hi0 l hl, hi1 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * s.val + l) / 256 = 0 by omega,
              show (16 * s.val + l) % 256 < 128 by omega,
              show 16 * s.val + l + 128 = 16 * (s.val + 8) + l by omega]
      have hv2_eq : getLane v2.bits 32 l = f1 (16 * (s.val + 8) + l) := by
        rw [(hv02 l hl).2, hi0 l hl, hi1 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 8) + l) / 256 = 0 by omega,
              show ¬((16 * (s.val + 8) + l) % 256 < 128) by omega,
              show 16 * (s.val + 8) + l - 128 = 16 * s.val + l by omega]
      have hv1_eq : getLane v1.bits 32 l = f1 (16 * (s.val + 4) + l) := by
        rw [(hv13 l hl).1, hi2 l hl, hi3 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 4) + l) / 256 = 0 by omega,
              show (16 * (s.val + 4) + l) % 256 < 128 by omega,
              show 16 * (s.val + 4) + l + 128 = 16 * (s.val + 12) + l by omega]
      have hv3_eq : getLane v3.bits 32 l = f1 (16 * (s.val + 12) + l) := by
        rw [(hv13 l hl).2, hi2 l hl, hi3 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 12) + l) / 256 = 0 by omega,
              show ¬((16 * (s.val + 12) + l) % 256 < 128) by omega,
              show 16 * (s.val + 12) + l - 128 = 16 * (s.val + 4) + l by omega]
      by_cases hr3 : r = s.val + 12
      · subst hr3
        simp only [a_post, Array.set_val_eq, i3_post, List.getElem_set_self,
                   show (s.val + 12) % 4 < s1.val by omega, ↓reduceIte]
        rw [(hv21 l hl).2, hv2_eq, hv3_eq, hz11, hz11b]
        simp [f2, scalarFwdLayer, show (16 * (s.val + 12) + l) / 128 = 1 by omega,
              show ¬((16 * (s.val + 12) + l) % 128 < 64) by omega,
              show 16 * (s.val + 12) + l - 64 = 16 * (s.val + 8) + l by omega]
      · by_cases hr1 : r = s.val + 8
        · subst hr1
          simp only [a_post, v6_post, Array.set_val_eq, List.getElem_set_ne (show i3.val ≠ s.val + 8 by omega),
                     i1_post, List.getElem_set_self, show (s.val + 8) % 4 < s1.val by omega, ↓reduceIte]
          rw [(hv21 l hl).1, hv2_eq, hv3_eq, hz11, hz11b]
          simp [f2, scalarFwdLayer, show (16 * (s.val + 8) + l) / 128 = 1 by omega,
                show (16 * (s.val + 8) + l) % 128 < 64 by omega,
                show 16 * (s.val + 8) + l + 64 = 16 * (s.val + 12) + l by omega]
        · by_cases hr2 : r = s.val + 4
          · subst hr2
            simp only [a_post, v6_post, v5_post, Array.set_val_eq,
                       List.getElem_set_ne (show i3.val ≠ s.val + 4 by omega),
                       List.getElem_set_ne (show i1.val ≠ s.val + 4 by omega),
                       i2_post, List.getElem_set_self, show (s.val + 4) % 4 < s1.val by omega, ↓reduceIte]
            rw [(hv01 l hl).2, hv0_eq, hv1_eq, hz10, hz10b]
            simp [f2, scalarFwdLayer, show (16 * (s.val + 4) + l) / 128 = 0 by omega,
                  show ¬((16 * (s.val + 4) + l) % 128 < 64) by omega,
                  show 16 * (s.val + 4) + l - 64 = 16 * s.val + l by omega]
          · by_cases hr0 : r = s.val
            · subst hr0
              simp only [a_post, v6_post, v5_post, v4_post, Array.set_val_eq,
                         List.getElem_set_ne (show i3.val ≠ s.val by omega),
                         List.getElem_set_ne (show i1.val ≠ s.val by omega),
                         List.getElem_set_ne (show i2.val ≠ s.val by omega),
                         List.getElem_set_self, show s.val % 4 < s1.val by omega, ↓reduceIte]
              rw [(hv01 l hl).1, hv0_eq, hv1_eq, hz10, hz10b]
              simp [f2, scalarFwdLayer, show (16 * s.val + l) / 128 = 0 by omega,
                    show (16 * s.val + l) % 128 < 64 by omega,
                    show 16 * s.val + l + 64 = 16 * (s.val + 4) + l by omega]
            · simp only [a_post, v6_post, v5_post, v4_post, Array.set_val_eq,
                         List.getElem_set_ne (show i3.val ≠ r by omega),
                         List.getElem_set_ne (show i1.val ≠ r by omega),
                         List.getElem_set_ne (show i2.val ≠ r by omega),
                         List.getElem_set_ne (show s.val ≠ r by omega)]
              rw [hinv r hr l hl]
              have hiff : r % 4 < s1.val ↔ r % 4 < s.val := by omega
              simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

set_option maxHeartbeats 400000 in
private theorem unreduced_loop1_spec
    (z zb f0 : Nat → BitVec 32)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (16 + 2 * k + fwdZ4Blk l))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (16 + 2 * k + fwdZ4Blk l))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (32 + 4 * k + fwdZ5Blk l))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (32 + 4 * k + fwdZ5Blk l))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (64 + 8 * k + fwdZ6Blk l))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (64 + 8 * k + fwdZ6Blk l))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (128 + 16 * k + fwdZ7Blk l))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (128 + 16 * k + fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
    let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 4 < s.val then scalarFwdNtt256Unreduced z zb f0 (16 * r + l) else f2 (16 * r + l)) →
      ml_dsa_avx512_ntt_256_unreduced_loop1
        { start := s, «end» := 4#usize } v z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l =
              scalarFwdNtt256Unreduced z zb f0 (16 * r + l) ⦄ := by
  intro f1 f2 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa_avx512_ntt_256_unreduced_loop1 loop
      ml_dsa_avx512_ntt_256_unreduced_loop1.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl
    simpa [show r / 4 < s.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa_avx512_ntt_256_unreduced_loop1 loop
    set f3 := scalarFwdLayer 32 (fun b => z (4 + b)) (fun b => zb (4 + b)) f2
    set f4 := scalarFwdLayer 16 (fun b => z (8 + b)) (fun b => zb (8 + b)) f3
    set f5 := scalarFwdLayer 8  (fun b => z (16 + b)) (fun b => zb (16 + b)) f4
    set f6 := scalarFwdLayer 4  (fun b => z (32 + b)) (fun b => zb (32 + b)) f5
    set f7 := scalarFwdLayer 2  (fun b => z (64 + b)) (fun b => zb (64 + b)) f6
    set f8 := scalarFwdLayer 1  (fun b => z (128 + b)) (fun b => zb (128 + b)) f7
    have hshort_eq : ∀ (k : Nat) (hk : k < 8) (a b : __m512i),
        (∀ l < 16, getLane a.bits 32 l = f4 (32 * k + l)) →
        (∀ l < 16, getLane b.bits 32 l = f4 (32 * k + 16 + l)) →
        ∀ j < 32,
          scalarFwdShort32
            (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
            (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
            (fun b => z (64 + 8 * k + b)) (fun b => zb (64 + 8 * k + b))
            (fun b => z (128 + 16 * k + b)) (fun b => zb (128 + 16 * k + b))
            (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) j =
          f8 (32 * k + j) := by
      intro k hk a b ha hb j hj
      have h0 : ∀ i < 32, (if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) = f4 (32 * k + i) := by
        intro i hi; by_cases h16 : i < 16
        · simp [h16, ha i h16]
        · simp [h16, hb (i - 16) (by omega), show 32 * k + 16 + (i - 16) = 32 * k + i by omega]
      unfold scalarFwdShort32
      have hL4 : ∀ i < 32,
          scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
            (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) i = f5 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr h0 hi (by decide) (by decide)]
        simpa [f5, Nat.add_assoc, show 32 * k / 16 = 2 * k by omega] using
          scalarFwdLayer_shift 8 (32 * k) (by decide) (fun b => z (16 + b)) (fun b => zb (16 + b)) f4 ⟨2 * k, by omega⟩ i
      have hL5 : ∀ i < 32,
          scalarFwdLayer 4 (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
            (scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
              (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16))) i = f6 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr hL4 hi (by decide) (by decide)]
        simpa [f6, Nat.add_assoc, show 32 * k / 8 = 4 * k by omega] using
          scalarFwdLayer_shift 4 (32 * k) (by decide) (fun b => z (32 + b)) (fun b => zb (32 + b)) f5 ⟨4 * k, by omega⟩ i
      have hL6 : ∀ i < 32,
          scalarFwdLayer 2 (fun b => z (64 + 8 * k + b)) (fun b => zb (64 + 8 * k + b))
            (scalarFwdLayer 4 (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
              (scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
                (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)))) i = f7 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr hL5 hi (by decide) (by decide)]
        simpa [f7, Nat.add_assoc, show 32 * k / 4 = 8 * k by omega] using
          scalarFwdLayer_shift 2 (32 * k) (by decide) (fun b => z (64 + b)) (fun b => zb (64 + b)) f6 ⟨8 * k, by omega⟩ i
      rw [scalarFwdLayer_congr hL6 hj (by decide) (by decide)]
      simpa [f8, Nat.add_assoc, show 32 * k / 2 = 16 * k by omega] using
        scalarFwdLayer_shift 1 (32 * k) (by decide) (fun b => z (128 + b)) (fun b => zb (128 + b)) f7 ⟨16 * k, by omega⟩ j
    have hbody : ml_dsa_avx512_ntt_256_unreduced_loop1.body z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q
        { start := s, «end» := 4#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 4 < s1.val then scalarFwdNtt256Unreduced z zb f0 (16 * r + l) else f2 (16 * r + l) ⦄ := by
      unfold ml_dsa_avx512_ntt_256_unreduced_loop1.body
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with proof_harness_butterfly_splat_spec a0 a2 z2 z2b hfeat as ⟨a01, a21, ha02⟩
      step with proof_harness_butterfly_splat_spec a1 a3 z2 z2b hfeat as ⟨a11, a31, ha13⟩
      step*
      step with proof_harness_butterfly_splat_spec a01 a11 i5 i6 hfeat as ⟨a02, a12, ha01⟩
      step*
      step with proof_harness_fwd_short_pair_spec a02 a12 mi mi1 mi2 mi3 mi4 mi5 mi6 mi7
        (fun b => z (16 + 2 * k0.val + b)) (fun b => zb (16 + 2 * k0.val + b))
        (fun b => z (32 + 4 * k0.val + b)) (fun b => zb (32 + 4 * k0.val + b))
        (fun b => z (64 + 8 * k0.val + b)) (fun b => zb (64 + 8 * k0.val + b))
        (fun b => z (128 + 16 * k0.val + b)) (fun b => zb (128 + 16 * k0.val + b))
        (fun l hl => by rw [mi_post]; exact hz4 k0.val (by omega) l hl)
        (fun l hl => by rw [mi1_post]; exact hz4q k0.val (by omega) l hl)
        (fun l hl => by rw [mi2_post]; exact hz5 k0.val (by omega) l hl)
        (fun l hl => by rw [mi3_post]; exact hz5q k0.val (by omega) l hl)
        (fun l hl => by rw [mi4_post]; exact hz6 k0.val (by omega) l hl)
        (fun l hl => by rw [mi5_post]; exact hz6q k0.val (by omega) l hl)
        (fun l hl => by rw [mi6_post]; exact hz7 k0.val (by omega) l hl)
        (fun l hl => by rw [mi7_post]; exact hz7q k0.val (by omega) l hl)
        hfeat as ⟨a03, a13, ha03, ha13_s⟩
      step*
      step with proof_harness_butterfly_splat_spec a21 a31 i8 i9 hfeat as ⟨a22, a32, ha23⟩
      step*
      step with proof_harness_fwd_short_pair_spec a22 a32 mi8 mi9 mi10 mi11 mi12 mi13 mi14 mi15
        (fun b => z (16 + 2 * k1.val + b)) (fun b => zb (16 + 2 * k1.val + b))
        (fun b => z (32 + 4 * k1.val + b)) (fun b => zb (32 + 4 * k1.val + b))
        (fun b => z (64 + 8 * k1.val + b)) (fun b => zb (64 + 8 * k1.val + b))
        (fun b => z (128 + 16 * k1.val + b)) (fun b => zb (128 + 16 * k1.val + b))
        (fun l hl => by rw [mi8_post]; exact hz4 k1.val (by omega) l hl)
        (fun l hl => by rw [mi9_post]; exact hz4q k1.val (by omega) l hl)
        (fun l hl => by rw [mi10_post]; exact hz5 k1.val (by omega) l hl)
        (fun l hl => by rw [mi11_post]; exact hz5q k1.val (by omega) l hl)
        (fun l hl => by rw [mi12_post]; exact hz6 k1.val (by omega) l hl)
        (fun l hl => by rw [mi13_post]; exact hz6q k1.val (by omega) l hl)
        (fun l hl => by rw [mi14_post]; exact hz7 k1.val (by omega) l hl)
        (fun l hl => by rw [mi15_post]; exact hz7q k1.val (by omega) l hl)
        hfeat as ⟨a23, a33, ha23_s, ha33_s⟩
      step*
      have ha0_f2 : ∀ l < 16, getLane a0.bits 32 l = f2 (16 * (4 * s.val) + l) := fun l hl => by
        rw [a0_post]; simpa [base_post, show ¬((4 * s.val) / 4 < s.val) by omega] using hinv (4 * s.val) (by omega) l hl
      have ha1_f2 : ∀ l < 16, getLane a1.bits 32 l = f2 (16 * (4 * s.val + 1) + l) := fun l hl => by
        rw [a1_post]; simpa [i_post, base_post, show ¬((4 * s.val + 1) / 4 < s.val) by omega] using hinv (4 * s.val + 1) (by omega) l hl
      have ha2_f2 : ∀ l < 16, getLane a2.bits 32 l = f2 (16 * (4 * s.val + 2) + l) := fun l hl => by
        rw [a2_post]; simpa [i1_post, base_post, show ¬((4 * s.val + 2) / 4 < s.val) by omega] using hinv (4 * s.val + 2) (by omega) l hl
      have ha3_f2 : ∀ l < 16, getLane a3.bits 32 l = f2 (16 * (4 * s.val + 3) + l) := fun l hl => by
        rw [a3_post]; simpa [i2_post, base_post, show ¬((4 * s.val + 3) / 4 < s.val) by omega] using hinv (4 * s.val + 3) (by omega) l hl
      have hz2_eq : z2.bv = z (4 + s.val) := by rw [z2_post]; simpa [i3_post] using hz_long (4 + s.val) (by omega)
      have hz2b_eq : z2b.bv = zb (4 + s.val) := by rw [z2b_post]; simpa [i3_post] using hzb_long (4 + s.val) (by omega)
      have ha01_f3 : ∀ l < 16, getLane a01.bits 32 l = f3 (16 * (4 * s.val) + l) := fun l hl => by
        rw [(ha02 l hl).1, ha0_f2 l hl, ha2_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val) + l) / 64 = s.val by omega,
              show (16 * (4 * s.val) + l) % 64 < 32 by omega,
              show 16 * (4 * s.val) + l + 32 = 16 * (4 * s.val + 2) + l by omega]
      have ha21_f3 : ∀ l < 16, getLane a21.bits 32 l = f3 (16 * (4 * s.val + 2) + l) := fun l hl => by
        rw [(ha02 l hl).2, ha0_f2 l hl, ha2_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 2) + l) / 64 = s.val by omega,
              show ¬((16 * (4 * s.val + 2) + l) % 64 < 32) by omega,
              show 16 * (4 * s.val + 2) + l - 32 = 16 * (4 * s.val) + l by omega]
      have ha11_f3 : ∀ l < 16, getLane a11.bits 32 l = f3 (16 * (4 * s.val + 1) + l) := fun l hl => by
        rw [(ha13 l hl).1, ha1_f2 l hl, ha3_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 1) + l) / 64 = s.val by omega,
              show (16 * (4 * s.val + 1) + l) % 64 < 32 by omega,
              show 16 * (4 * s.val + 1) + l + 32 = 16 * (4 * s.val + 3) + l by omega]
      have ha31_f3 : ∀ l < 16, getLane a31.bits 32 l = f3 (16 * (4 * s.val + 3) + l) := fun l hl => by
        rw [(ha13 l hl).2, ha1_f2 l hl, ha3_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 3) + l) / 64 = s.val by omega,
              show ¬((16 * (4 * s.val + 3) + l) % 64 < 32) by omega,
              show 16 * (4 * s.val + 3) + l - 32 = 16 * (4 * s.val + 1) + l by omega]
      have hi5_eq : i5.bv = z (8 + k0.val) := by rw [i5_post]; simpa [i4_post] using hz_long (8 + k0.val) (by omega)
      have hi6_eq : i6.bv = zb (8 + k0.val) := by rw [i6_post]; simpa [i4_post] using hzb_long (8 + k0.val) (by omega)
      have hi8_eq : i8.bv = z (8 + k1.val) := by rw [i8_post]; simpa [i7_post] using hz_long (8 + k1.val) (by omega)
      have hi9_eq : i9.bv = zb (8 + k1.val) := by rw [i9_post]; simpa [i7_post] using hzb_long (8 + k1.val) (by omega)
      have ha02_f4 : ∀ l < 16, getLane a02.bits 32 l = f4 (32 * k0.val + l) := fun l hl => by
        rw [(ha01 l hl).1, ha01_f3 l hl, ha11_f3 l hl, hi5_eq, hi6_eq, k0_post,
            show 32 * (2 * s.val) + l = 16 * (4 * s.val) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val) + l) / 32 = 2 * s.val by omega,
              show (16 * (4 * s.val) + l) % 32 < 16 by omega,
              show 16 * (4 * s.val) + l + 16 = 16 * (4 * s.val + 1) + l by omega]
      have ha12_f4 : ∀ l < 16, getLane a12.bits 32 l = f4 (32 * k0.val + 16 + l) := fun l hl => by
        rw [(ha01 l hl).2, ha01_f3 l hl, ha11_f3 l hl, hi5_eq, hi6_eq, k0_post,
            show 32 * (2 * s.val) + 16 + l = 16 * (4 * s.val + 1) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 1) + l) / 32 = 2 * s.val by omega,
              show ¬((16 * (4 * s.val + 1) + l) % 32 < 16) by omega,
              show 16 * (4 * s.val + 1) + l - 16 = 16 * (4 * s.val) + l by omega]
      have ha22_f4 : ∀ l < 16, getLane a22.bits 32 l = f4 (32 * k1.val + l) := fun l hl => by
        rw [(ha23 l hl).1, ha21_f3 l hl, ha31_f3 l hl, hi8_eq, hi9_eq, k1_post, k0_post,
            show 32 * (2 * s.val + 1) + l = 16 * (4 * s.val + 2) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 2) + l) / 32 = 2 * s.val + 1 by omega,
              show (16 * (4 * s.val + 2) + l) % 32 < 16 by omega,
              show 16 * (4 * s.val + 2) + l + 16 = 16 * (4 * s.val + 3) + l by omega]
      have ha32_f4 : ∀ l < 16, getLane a32.bits 32 l = f4 (32 * k1.val + 16 + l) := fun l hl => by
        rw [(ha23 l hl).2, ha21_f3 l hl, ha31_f3 l hl, hi8_eq, hi9_eq, k1_post, k0_post,
            show 32 * (2 * s.val + 1) + 16 + l = 16 * (4 * s.val + 3) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 3) + l) / 32 = 2 * s.val + 1 by omega,
              show ¬((16 * (4 * s.val + 3) + l) % 32 < 16) by omega,
              show 16 * (4 * s.val + 3) + l - 16 = 16 * (4 * s.val + 2) + l by omega]
      have hf8_eq : ∀ j, f8 j = scalarFwdNtt256Unreduced z zb f0 j := fun _ => rfl
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr3 : r = 4 * s.val + 3
      · subst hr3
        simp only [a_post, Array.set_val_eq, i2_post, base_post, List.getElem_set_self,
                   show (4 * s.val + 3) / 4 < s1.val by omega, ↓reduceIte]
        rw [ha33_s l hl, hshort_eq k1.val (by omega) a22 a32 ha22_f4 ha32_f4 (16 + l) (by omega),
            show 32 * k1.val + (16 + l) = 16 * (4 * s.val + 3) + l by omega, hf8_eq]
      · by_cases hr2 : r = 4 * s.val + 2
        · subst hr2
          simp only [a_post, v3_post, Array.set_val_eq,
                     List.getElem_set_ne (show i2.val ≠ 4 * s.val + 2 by omega),
                     i1_post, base_post, List.getElem_set_self,
                     show (4 * s.val + 2) / 4 < s1.val by omega, ↓reduceIte]
          rw [ha23_s l hl, hshort_eq k1.val (by omega) a22 a32 ha22_f4 ha32_f4 l (by omega),
              show 32 * k1.val + l = 16 * (4 * s.val + 2) + l by omega, hf8_eq]
        · by_cases hr1 : r = 4 * s.val + 1
          · subst hr1
            simp only [a_post, v3_post, v2_post, Array.set_val_eq,
                       List.getElem_set_ne (show i2.val ≠ 4 * s.val + 1 by omega),
                       List.getElem_set_ne (show i1.val ≠ 4 * s.val + 1 by omega),
                       i_post, base_post, List.getElem_set_self,
                       show (4 * s.val + 1) / 4 < s1.val by omega, ↓reduceIte]
            rw [ha13_s l hl, hshort_eq k0.val (by omega) a02 a12 ha02_f4 ha12_f4 (16 + l) (by omega),
                show 32 * k0.val + (16 + l) = 16 * (4 * s.val + 1) + l by omega, hf8_eq]
          · by_cases hr0 : r = 4 * s.val
            · subst hr0
              simp only [a_post, v3_post, v2_post, v1_post, Array.set_val_eq,
                         List.getElem_set_ne (show i2.val ≠ 4 * s.val by omega),
                         List.getElem_set_ne (show i1.val ≠ 4 * s.val by omega),
                         List.getElem_set_ne (show i.val ≠ 4 * s.val by omega),
                         base_post, List.getElem_set_self,
                         show (4 * s.val) / 4 < s1.val by omega, ↓reduceIte]
              rw [ha03 l hl, hshort_eq k0.val (by omega) a02 a12 ha02_f4 ha12_f4 l (by omega),
                  show 32 * k0.val + l = 16 * (4 * s.val) + l by omega, hf8_eq]
            · simp only [a_post, v3_post, v2_post, v1_post, Array.set_val_eq,
                         List.getElem_set_ne (show i2.val ≠ r by omega),
                         List.getElem_set_ne (show i1.val ≠ r by omega),
                         List.getElem_set_ne (show i.val ≠ r by omega),
                         List.getElem_set_ne (show base.val ≠ r by omega)]
              rw [hinv r hr l hl]
              have hiff : r / 4 < s1.val ↔ r / 4 < s.val := by omega
              simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

/-! ## Full 256-coefficient unreduced AVX-512F NTT scalar equivalence -/

/-- **Live MIR equivalence of full 256-coefficient unreduced AVX-512F NTT
    (`ml_dsa_avx512_ntt_256_unreduced`):**
    for any 256 coefficients packed in 16 ZMM registers `v` and twiddle tables matching
    `ZETAS_STD` / `build_short_tables(false)`, `ml_dsa_avx512_ntt_256_unreduced` produces
    the exact same 256 unreduced coefficients as `scalarFwdNtt256Unreduced`. -/
theorem avx512_ntt_256_unreduced_equiv_scalar
    (v : Aeneas.Std.Array __m512i 16#usize)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (z zb : Nat → BitVec 32)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (16 + 2 * k + fwdZ4Blk l))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (16 + 2 * k + fwdZ4Blk l))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (32 + 4 * k + fwdZ5Blk l))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (32 + 4 * k + fwdZ5Blk l))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (64 + 8 * k + fwdZ6Blk l))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (64 + 8 * k + fwdZ6Blk l))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (128 + 16 * k + fwdZ7Blk l))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (128 + 16 * k + fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_ntt_256_unreduced v z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q ⦃ out =>
      ∀ i < 256, polyOfRegs out i = scalarFwdNtt256Unreduced z zb (polyOfRegs v) i ⦄ := by
  unfold ml_dsa_avx512_ntt_256_unreduced
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  step*
  have hl0 := unreduced_loop0_spec z zb (polyOfRegs v) z0 z0b z1_0 z1_0b z1_1 z1_1b
    (by rw [z0_post]; exact hz_long 1 (by decide))
    (by rw [z0b_post]; exact hzb_long 1 (by decide))
    (by rw [z1_0_post]; exact hz_long 2 (by decide))
    (by rw [z1_0b_post]; exact hzb_long 2 (by decide))
    (by rw [z1_1_post]; exact hz_long 3 (by decide))
    (by rw [z1_1b_post]; exact hzb_long 3 (by decide))
    hfeat 4 0#usize v (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r % 4 < (0#usize).val) by scalar_tac, ↓reduceIte, polyOfRegs,
                 show 16 * r + l < 256 by omega, ↓reduceDIte,
                 show (16 * r + l) / 16 = r by omega, show (16 * r + l) % 16 = l by omega])
  step with hl0 as ⟨v1, hv1⟩
  have hl1 := unreduced_loop1_spec z zb (polyOfRegs v) z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q
    hz_long hzb_long hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat 4 0#usize v1 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 4 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv1 r hr l hl)
  step with hl1 as ⟨out, hout⟩
  rename_i i hi
  simp only [polyOfRegs, hi, ↓reduceDIte]
  simpa [show 16 * (i / 16) + i % 16 = i by omega] using hout (i / 16) (by omega) (i % 16) (by omega)

/-! ## Totality theorems for verify-path functions -/

/-- **Totality of `ml_dsa_avx512_dot_minus_montgomery16`:**
    given a valid AVX-512F feature flag and compatible slice lengths,
    the dot-minus-Montgomery16 function always returns `ok`. -/
theorem avx512_dot_minus_montgomery16_total
    (a : Slice __m512i) (b : Slice __m512i)
    (c d : __m512i)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_dot_minus_montgomery16 a b c d ⦃ _ => True ⦄ := by
  unfold ml_dsa_avx512_dot_minus_montgomery16
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  step*
  suffices h : ml_dsa_avx512_dot_minus_montgomery16_loop a b even even 0#usize ⦃ _ => True ⦄ by
    step with h as ⟨even1_odd, _⟩
    step*
    unfold ml_dsa.proof_harness.avx512_montgomery_reduce
    simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
    unfold ml_dsa.ntt.kernel.avx512.montgomery_reduce ml_dsa.ntt.kernel.avx512.pack_montgomery_halves
    step*
  · -- loop totality
    have hloop : ∀ (rem : Nat) (even odd : __m512i) (j : Usize),
        j.val + rem = (Slice.len a).val →
        ml_dsa_avx512_dot_minus_montgomery16_loop a b even odd j ⦃ _ => True ⦄ := by
      intro rem
      induction rem with
      | zero =>
        intro even odd j hj
        unfold ml_dsa_avx512_dot_minus_montgomery16_loop loop
          ml_dsa_avx512_dot_minus_montgomery16_loop.body
        have : ¬(j.val < (Slice.len a).val) := by omega
        simp only [show ¬(j < Slice.len a) from this, ↓reduceIte]
        step*
      | succ rem ih =>
        intro even odd j hj
        unfold ml_dsa_avx512_dot_minus_montgomery16_loop loop
          ml_dsa_avx512_dot_minus_montgomery16_loop.body
        have hjlt : j.val < (Slice.len a).val := by omega
        have hjltb : j.val < (Slice.len b).val := by omega
        simp only [show j < Slice.len a from hjlt, ↓reduceIte]
        step*
        apply ih _ _ _ (by scalar_tac)
    exact hloop (Slice.len a).val even even 0#usize (by scalar_tac)

/-- **Totality of `ml_dsa.ntt.kernel.avx512.use_hint_16`:**
    given a valid AVX-512F feature flag, the UseHint function always returns `ok`. -/
theorem avx512_use_hint_16_total
    (x : __m512i) (hint_mask : U16) (is_44 : Bool)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.use_hint_16 x hint_mask is_44 ⦃ _ => True ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.use_hint_16
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  cases is_44 <;> simp <;> step*

/-! The pinned specifications quantify over arbitrary registers. Reinterpret their
lanes as signed coefficient arrays to call the live four-byte-aligned kernel.
The load lemma below proves that this view is bit-for-bit lossless. -/

abbrev VerifyChunk := Aeneas.Std.Array I32 16#usize
abbrev VerifyRow := Aeneas.Std.Array VerifyChunk 16#usize
abbrev RegRow := Aeneas.Std.Array __m512i 16#usize

def unpackChunk (x : __m512i) : VerifyChunk :=
  Aeneas.Std.Array.from (List.ofFn (fun i : Fin 16 => (⟨getLane x.bits 32 i.val⟩ : I32)))
    (by rw [List.length_ofFn]; rfl)

def unpackRow (x : RegRow) : VerifyRow :=
  Aeneas.Std.Array.from (x.val.map unpackChunk) (by simp)

def unpackRows (x : Slice RegRow) : Slice VerifyRow :=
  Slice.from (x.val.map unpackRow) (by simp)

@[simp, scalar_tac_simps] theorem unpackRows_length (x : Slice RegRow) :
    (unpackRows x).val.length = x.val.length := by
  simp [unpackRows]

@[simp] theorem unpackRows_len (x : Slice RegRow) :
    Slice.len (unpackRows x) = Slice.len x := by
  apply UScalar.eq_of_val_eq
  simp

def packChunk (x : VerifyChunk) : __m512i :=
  ⟨ofU32x16
    (x.val[0]'(by rw [x.property]; decide)).bv
    (x.val[1]'(by rw [x.property]; decide)).bv
    (x.val[2]'(by rw [x.property]; decide)).bv
    (x.val[3]'(by rw [x.property]; decide)).bv
    (x.val[4]'(by rw [x.property]; decide)).bv
    (x.val[5]'(by rw [x.property]; decide)).bv
    (x.val[6]'(by rw [x.property]; decide)).bv
    (x.val[7]'(by rw [x.property]; decide)).bv
    (x.val[8]'(by rw [x.property]; decide)).bv
    (x.val[9]'(by rw [x.property]; decide)).bv
    (x.val[10]'(by rw [x.property]; decide)).bv
    (x.val[11]'(by rw [x.property]; decide)).bv
    (x.val[12]'(by rw [x.property]; decide)).bv
    (x.val[13]'(by rw [x.property]; decide)).bv
    (x.val[14]'(by rw [x.property]; decide)).bv
    (x.val[15]'(by rw [x.property]; decide)).bv⟩

set_option maxHeartbeats 1000000 in
@[simp] theorem pack_unpack (x : __m512i) : packChunk (unpackChunk x) = x := by
  cases x with
  | mk bits =>
    simp only [packChunk, unpackChunk, Aeneas.Std.Array.from_val, List.getElem_ofFn]
    congr 1
    simp only [ofU32x16, ofU32x8, getLane, I32.bv]
    repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)]
    exact BitVec.extractLsb'_eq_self

@[local step] private theorem load_verify_chunk_spec (x : VerifyChunk)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.load_verify_chunk x ⦃ v => v = packChunk x ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.load_verify_chunk
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  step*
  subst_vars
  rfl

/-! ## SIMD lane helper lemmas (local copies using public `getLane_packLanes`) -/

private theorem vp_getLane64_packLanes (f : Nat → BitVec 64) {k : Nat} (hk : k < 8) :
    getLane (packLanes 512 64 8 f) 64 k = f k :=
  getLane_packLanes f k hk (by omega)

private theorem vp_getLane32_of_getLane64_even (v : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane v 32 (2 * k) = (getLane v 64 k).truncate 32 := by
  ext j hj
  simp [getLane, BitVec.getLsbD_extractLsb', hj, show j < 64 by omega,
        show 2 * k * 32 + j = k * 64 + j by omega]

private theorem vp_getLane32_of_getLane64_odd (v : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane v 32 (2 * k + 1) = ((getLane v 64 k) >>> 32).truncate 32 := by
  ext j hj
  simp [getLane, BitVec.getLsbD_extractLsb', hj, show 32 + j < 64 by omega,
        show (2 * k + 1) * 32 + j = k * 64 + (32 + j) by omega]

private theorem getLane64_zero {k : Nat} (hk : k < 8) : getLane 0#512 64 k = 0#64 := by
  ext j hj; simp [getLane, BitVec.getLsbD_extractLsb', hj, BitVec.getLsbD_zero]

private theorem getLane64_add_epi64 (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_add_epi64 a b) 64 k = getLane a 64 k + getLane b 64 k := by
  unfold X86.mm512_add_epi64; exact vp_getLane64_packLanes _ hk

private theorem getLane64_sub_epi64 (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_sub_epi64 a b) 64 k = getLane a 64 k - getLane b 64 k := by
  unfold X86.mm512_sub_epi64; exact vp_getLane64_packLanes _ hk

private theorem getLane64_mul_epi32_even (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_mul_epi32 a b) 64 k =
      (getLane a 32 (2 * k)).signExtend 64 * (getLane b 32 (2 * k)).signExtend 64 := by
  unfold X86.mm512_mul_epi32
  rw [vp_getLane64_packLanes _ hk]

private theorem getLane64_srli64_32 (a : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_srli_epi64 32 a) 64 k = getLane a 64 k >>> 32 := by
  unfold X86.mm512_srli_epi64
  simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
  exact vp_getLane64_packLanes _ hk

private theorem getLane32_srli64_even (a : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_srli_epi64 32 a) 32 (2 * k) = getLane a 32 (2 * k + 1) := by
  rw [vp_getLane32_of_getLane64_even _ hk, getLane64_srli64_32 a hk,
      ← vp_getLane32_of_getLane64_odd a hk]

private theorem getLane64_mul_epi32_odd (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_mul_epi32 (X86.mm512_srli_epi64 32 a) (X86.mm512_srli_epi64 32 b)) 64 k =
      (getLane a 32 (2 * k + 1)).signExtend 64 * (getLane b 32 (2 * k + 1)).signExtend 64 := by
  rw [getLane64_mul_epi32_even _ _ hk, getLane32_srli64_even a hk, getLane32_srli64_even b hk]

/-- Montgomery-reduce spec at the proof_harness level (without outer massert). -/
private theorem proof_harness_montgomery_reduce_spec (even odd : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.proof_harness.avx512_montgomery_reduce even odd ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        if i % 2 = 0 then montgomeryReduceLane (getLane even.bits 64 (i / 2))
        else montgomeryReduceLane (getLane odd.bits 64 (i / 2)) ⦄ := by
  have h := montgomery_reduce_lane_spec even odd hfeat
  unfold ml_dsa_avx512_montgomery_reduce at h
  simpa [massert, hfeat] using h


/-! ## 32-bit lane helper lemmas for UseHint -/

private theorem vp_getLane32_packLanes (f : Nat → BitVec 32) {k : Nat} (hk : k < 16) :
    getLane (packLanes 512 32 16 f) 32 k = f k :=
  getLane_packLanes f k hk (by omega)

private theorem getLane32_zero {k : Nat} (hk : k < 16) :
    getLane 0#512 32 k = 0#32 := by
  ext j hj; simp [getLane, BitVec.getLsbD_extractLsb', hj, BitVec.getLsbD_zero]

private theorem getLane32_set1_epi32 (v : BitVec 32) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_set1_epi32 v) 32 k = v := by
  unfold X86.mm512_set1_epi32; exact vp_getLane32_packLanes _ hk

private theorem getLane32_add_epi32 (a b : BitVec 512) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_add_epi32 a b) 32 k = getLane a 32 k + getLane b 32 k := by
  unfold X86.mm512_add_epi32; exact vp_getLane32_packLanes _ hk

private theorem getLane32_sub_epi32 (a b : BitVec 512) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_sub_epi32 a b) 32 k = getLane a 32 k - getLane b 32 k := by
  unfold X86.mm512_sub_epi32; exact vp_getLane32_packLanes _ hk

private theorem getLane32_mullo_epi32 (a b : BitVec 512) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_mullo_epi32 a b) 32 k = getLane a 32 k * getLane b 32 k := by
  unfold X86.mm512_mullo_epi32; exact vp_getLane32_packLanes _ hk

private theorem getLane32_srli_epi32 {imm : Nat} (him : imm < 32) (a : BitVec 512) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_srli_epi32 imm a) 32 k = getLane a 32 k >>> imm := by
  unfold X86.mm512_srli_epi32
  simp only [show ¬(imm ≥ 32) from by omega, ↓reduceIte]
  exact vp_getLane32_packLanes _ hk

private theorem getLane32_mask_mov_epi32 (src : BitVec 512) (k_mask : BitVec 16) (a : BitVec 512)
    {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_mask_mov_epi32 src k_mask a) 32 i =
      if k_mask.getLsbD i then getLane a 32 i else getLane src 32 i := by
  unfold X86.mm512_mask_mov_epi32; exact vp_getLane32_packLanes _ hi

private theorem getLane32_mask_add_epi32 (src : BitVec 512) (k_mask : BitVec 16) (a b : BitVec 512)
    {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_mask_add_epi32 src k_mask a b) 32 i =
      if k_mask.getLsbD i then getLane a 32 i + getLane b 32 i else getLane src 32 i := by
  unfold X86.mm512_mask_add_epi32; exact vp_getLane32_packLanes _ hi

private theorem getLane32_mask_blend_epi32 (k_mask : BitVec 16) (a b : BitVec 512)
    {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_mask_blend_epi32 k_mask a b) 32 i =
      if k_mask.getLsbD i then getLane b 32 i else getLane a 32 i := by
  unfold X86.mm512_mask_blend_epi32; exact vp_getLane32_packLanes _ hi

private theorem getLane32_and_si512 (a b : BitVec 512) {k : Nat} (hk : k < 16) :
    getLane (X86.mm512_and_si512 a b) 32 k = getLane a 32 k &&& getLane b 32 k := by
  unfold X86.mm512_and_si512; ext j hj
  simp [getLane, BitVec.getLsbD_extractLsb', hj, BitVec.getLsbD_and]

private theorem getLsbD_cmplt_epu32_mask (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    (X86.mm512_cmplt_epu32_mask a b).getLsbD i = BitVec.ult (getLane a 32 i) (getLane b 32 i) := by
  unfold X86.mm512_cmplt_epu32_mask; exact X86.getLsbD_packMask16 _ _ hi

private theorem getLsbD_cmplt_epi32_mask (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    (X86.mm512_cmplt_epi32_mask a b).getLsbD i = BitVec.slt (getLane a 32 i) (getLane b 32 i) := by
  unfold X86.mm512_cmplt_epi32_mask; exact X86.getLsbD_packMask16 _ _ hi

private theorem getLsbD_cmpeq_epi32_mask (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    (X86.mm512_cmpeq_epi32_mask a b).getLsbD i = (getLane a 32 i == getLane b 32 i) := by
  unfold X86.mm512_cmpeq_epi32_mask; exact X86.getLsbD_packMask16 _ _ hi

/-! ## Scalar dot-minus-Montgomery16 definitions and correctness -/

def dotAccLane64 : Nat → (Nat → BitVec 512) → (Nat → BitVec 512) → Nat → BitVec 64
  | 0, _, _, _ => 0#64
  | n + 1, a, b, i => dotAccLane64 n a b i +
      (getLane (a n) 32 i).signExtend 64 * (getLane (b n) 32 i).signExtend 64

def sliceBits (s : Slice __m512i) (j : Nat) : BitVec 512 :=
  if h : j < s.val.length then (s.val[j]).bits else 0#512

def scalarDotMinusAcc64 (n : Nat) (a b : Nat → BitVec 512)
    (c d : BitVec 512) (i : Nat) : BitVec 64 :=
  dotAccLane64 n a b i - (getLane c 32 i).signExtend 64 * (getLane d 32 i).signExtend 64

private theorem dot_minus_loop_lane_spec
    (a : Slice __m512i) (b : Slice __m512i)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ∀ (rem : Nat) (even odd : __m512i) (j : Usize),
      j.val + rem = (Slice.len a).val →
      (∀ k < 8, getLane even.bits 64 k = dotAccLane64 j.val (sliceBits a) (sliceBits b) (2 * k)) →
      (∀ k < 8, getLane odd.bits 64 k = dotAccLane64 j.val (sliceBits a) (sliceBits b) (2 * k + 1)) →
      ml_dsa_avx512_dot_minus_montgomery16_loop a b even odd j ⦃ res =>
        (∀ k < 8, getLane res.1.bits 64 k = dotAccLane64 (Slice.len a).val (sliceBits a) (sliceBits b) (2 * k)) ∧
        (∀ k < 8, getLane res.2.bits 64 k = dotAccLane64 (Slice.len a).val (sliceBits a) (sliceBits b) (2 * k + 1)) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro even odd j hj heven hodd
    unfold ml_dsa_avx512_dot_minus_montgomery16_loop loop
      ml_dsa_avx512_dot_minus_montgomery16_loop.body
    have : ¬(j.val < (Slice.len a).val) := by omega
    simp only [show ¬(j < Slice.len a) from this, ↓reduceIte]
    step*
    exact ⟨fun k hk => by rw [show j.val = (Slice.len a).val by omega] at heven; exact heven k hk,
           fun k hk => by rw [show j.val = (Slice.len a).val by omega] at hodd; exact hodd k hk⟩
  | succ rem ih =>
    intro even odd j hj heven hodd
    unfold ml_dsa_avx512_dot_minus_montgomery16_loop loop
      ml_dsa_avx512_dot_minus_montgomery16_loop.body
    have hjlt : j.val < (Slice.len a).val := by omega
    have hjltb : j.val < (Slice.len b).val := by omega
    simp only [show j < Slice.len a from hjlt, ↓reduceIte]
    step*
    have hlena : ↑j < a.val.length := by scalar_tac
    have hlenb : ↑j < b.val.length := by scalar_tac
    have hsa : (↑a : List __m512i)[(↑j : Nat)].bits = sliceBits a ↑j := by
      unfold sliceBits; split <;> [rfl; omega]
    have hsb : (↑b : List __m512i)[(↑j : Nat)].bits = sliceBits b ↑j := by
      unfold sliceBits; split <;> [rfl; omega]
    apply ih _ _ _ (by scalar_tac)
    · -- Even invariant maintenance
      intro k hk
      subst_vars
      rw [getLane64_add_epi64 _ _ hk, getLane64_mul_epi32_even _ _ hk, heven k hk, hsa, hsb]
      have : x.val = j.val.succ := by omega
      rw [show (x : Usize).val = (j : Usize).val.succ from this]; rfl
    · -- Odd invariant maintenance
      intro k hk
      subst_vars
      simp only [show (U32.bv 32#u32).toNat = 32 from rfl]
      rw [getLane64_add_epi64 _ _ hk, getLane64_mul_epi32_odd _ _ hk, hodd k hk, hsa, hsb]
      have : x.val = j.val.succ := by omega
      rw [show (x : Usize).val = (j : Usize).val.succ from this]; rfl

/-- **Full lane-level scalar specification of `dot_minus_montgomery16`** -/
theorem avx512_dot_minus_montgomery16_spec
    (a : Slice __m512i) (b : Slice __m512i) (c d : __m512i)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_dot_minus_montgomery16 a b c d ⦃ res =>
      ∀ i < 16, getLane res.bits 32 i =
        montgomeryReduceLane (scalarDotMinusAcc64 (Slice.len a).val
          (sliceBits a) (sliceBits b) c.bits d.bits i) ⦄ := by
  unfold ml_dsa_avx512_dot_minus_montgomery16
  simp only [massert, hfeat, ↓reduceIte]
  step*
  apply WP.spec_bind (dot_minus_loop_lane_spec a b hab hfeat (Slice.len a).val even even 0#usize
    (by have : (↑(0#usize) : Nat) = 0 := rfl; omega)
    (by intro k hk; rw [even_post]; simp only [show X86.mm512_setzero_si512 = (0#512) from rfl]; rw [getLane64_zero hk]; rfl)
    (by intro k hk; rw [even_post]; simp only [show X86.mm512_setzero_si512 = (0#512) from rfl]; rw [getLane64_zero hk]; rfl))
  intro ⟨even1, odd⟩ ⟨heven1, hodd⟩
  step*
  -- Expand intermediate SIMD variable chains
  have heven2_bits : even2.bits =
      X86.mm512_sub_epi64 even1.bits (X86.mm512_mul_epi32 c.bits d.bits) := by
    simp only [even2_post, mi_post]
  have hodd1_bits : odd1.bits = X86.mm512_sub_epi64 odd.bits
      (X86.mm512_mul_epi32 (X86.mm512_srli_epi64 32 c.bits)
                           (X86.mm512_srli_epi64 32 d.bits)) := by
    simp only [odd1_post, mi3_post, mi1_post, mi2_post,
               show (U32.bv 32#u32).toNat = 32 from rfl]
  apply WP.spec_mono (proof_harness_montgomery_reduce_spec _ _ hfeat)
  intro res hres i hi
  rw [hres i hi]
  split
  · -- Even lane (i % 2 = 0)
    rename_i hmod
    have hk : i / 2 < 8 := by omega
    congr 1
    rw [heven2_bits, getLane64_sub_epi64 _ _ hk, getLane64_mul_epi32_even c.bits d.bits hk,
        heven1 (i / 2) hk, show 2 * (i / 2) = i from by omega]; rfl
  · -- Odd lane (i % 2 ≠ 0)
    rename_i hmod
    have hk : i / 2 < 8 := by omega
    congr 1
    rw [hodd1_bits, getLane64_sub_epi64 _ _ hk, getLane64_mul_epi32_odd c.bits d.bits hk,
        hodd (i / 2) hk, show 2 * (i / 2) + 1 = i from by omega]; rfl

/-! ## Column variant: ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col -/

/-- Extract column `col` from a slice of 16-element arrays. -/
def sliceBitsCol (s : Slice (Aeneas.Std.Array __m512i 16#usize)) (j col : Nat) : BitVec 512 :=
  if hj : j < s.val.length then
    if hcol : col < (s.val[j]).val.length then ((s.val[j]).val[col]).bits else 0#512
  else 0#512

private theorem sliceBitsCol_access (s : Slice (Aeneas.Std.Array __m512i 16#usize))
    {j : Nat} (hj : j < s.val.length)
    {col : Nat} (hcol : col < (s.val[j]).val.length) :
    ((s.val[j]).val[col]).bits = sliceBitsCol s j col := by
  unfold sliceBitsCol; split_ifs <;> rfl

private theorem dot_minus_col_loop_lane_spec
    (a : Slice (Aeneas.Std.Array __m512i 16#usize))
    (b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (col : Usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hcol : col.val < 16)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ∀ (rem : Nat) (even odd : __m512i) (j : Usize),
      j.val + rem = (Slice.len a).val →
      (∀ k < 8, getLane even.bits 64 k = dotAccLane64 j.val (sliceBitsCol a · col.val) (sliceBitsCol b · col.val) (2 * k)) →
      (∀ k < 8, getLane odd.bits 64 k = dotAccLane64 j.val (sliceBitsCol a · col.val) (sliceBitsCol b · col.val) (2 * k + 1)) →
      ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col_loop (Slice.len a) (unpackRows a) (unpackRows b) col even odd j ⦃ res =>
        (∀ k < 8, getLane res.1.bits 64 k = dotAccLane64 (Slice.len a).val (sliceBitsCol a · col.val) (sliceBitsCol b · col.val) (2 * k)) ∧
        (∀ k < 8, getLane res.2.bits 64 k = dotAccLane64 (Slice.len a).val (sliceBitsCol a · col.val) (sliceBitsCol b · col.val) (2 * k + 1)) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro even odd j hj heven hodd
    unfold ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col_loop loop
      ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col_loop.body
    have : ¬(j.val < (Slice.len a).val) := by omega
    simp only [show ¬(j < Slice.len a) from this, ↓reduceIte]
    step*
    exact ⟨fun k hk => by rw [show j.val = (Slice.len a).val by omega] at heven; exact heven k hk,
           fun k hk => by rw [show j.val = (Slice.len a).val by omega] at hodd; exact hodd k hk⟩
  | succ rem ih =>
    intro even odd j hj heven hodd
    unfold ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col_loop loop
      ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col_loop.body
    have hjlt : j.val < (Slice.len a).val := by omega
    have hjltb : j.val < (Slice.len b).val := by omega
    simp only [show j < Slice.len a from hjlt, ↓reduceIte]
    step*
    apply ih _ _ _ (by scalar_tac)
    · -- Even invariant maintenance
      intro k hk; subst_vars
      simp only [unpackRows, unpackRow, Slice.from_val, Aeneas.Std.Array.from_val, List.getElem_map, pack_unpack]
      rw [getLane64_add_epi64 _ _ hk, getLane64_mul_epi32_even _ _ hk, heven k hk]
      have hx : x.val = j.val.succ := by omega
      rw [show (x : Usize).val = (j : Usize).val.succ from hx]
      have hja : j.val < a.val.length := by scalar_tac
      have hjb : j.val < b.val.length := by scalar_tac
      rw [sliceBitsCol_access a hja (by have := (a.val[j.val]).property; scalar_tac),
          sliceBitsCol_access b hjb (by have := (b.val[j.val]).property; scalar_tac)]; rfl
    · -- Odd invariant maintenance
      intro k hk; subst_vars
      simp only [unpackRows, unpackRow, Slice.from_val, Aeneas.Std.Array.from_val, List.getElem_map, pack_unpack]
      simp only [show (U32.bv 32#u32).toNat = 32 from rfl]
      rw [getLane64_add_epi64 _ _ hk, getLane64_mul_epi32_odd _ _ hk, hodd k hk]
      have hx : x.val = j.val.succ := by omega
      rw [show (x : Usize).val = (j : Usize).val.succ from hx]
      have hja : j.val < a.val.length := by scalar_tac
      have hjb : j.val < b.val.length := by scalar_tac
      rw [sliceBitsCol_access a hja (by have := (a.val[j.val]).property; scalar_tac),
          sliceBitsCol_access b hjb (by have := (b.val[j.val]).property; scalar_tac)]; rfl

private theorem offset_col_spec
    (a : Slice (Aeneas.Std.Array __m512i 16#usize))
    (b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (base off : Usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hcol : (base.val + off.val) < 16)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col (Slice.len a) off
      (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) base ⦃ res =>
      ∀ i < 16, getLane res.bits 32 i =
        montgomeryReduceLane (scalarDotMinusAcc64 (Slice.len a).val
          (sliceBitsCol a · (base.val + off.val)) (sliceBitsCol b · (base.val + off.val))
          (c.val[(base.val + off.val)]'(by rw [c.property]; scalar_tac)).bits
          (d.val[(base.val + off.val)]'(by rw [d.property]; scalar_tac)).bits i) ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col
  simp [massert, hfeat]
  step as ⟨col, hsum⟩
  have hc : col.val < 16 := by omega
  simp only [← hsum]
  step*
  apply WP.spec_bind (dot_minus_col_loop_lane_spec a b col hab hc hfeat (Slice.len a).val even even 0#usize
    (by have : (↑(0#usize) : Nat) = 0 := rfl; omega)
    (by intro k hk; rw [even_post]; simp only [show X86.mm512_setzero_si512 = (0#512) from rfl]; rw [getLane64_zero hk]; rfl)
    (by intro k hk; rw [even_post]; simp only [show X86.mm512_setzero_si512 = (0#512) from rfl]; rw [getLane64_zero hk]; rfl))
  intro ⟨even1, odd⟩ ⟨heven1, hodd⟩
  step*
  -- Expand intermediate SIMD variable chains
  have hvc_bits : vc.bits = (c.val[col.val]'(by rw [c.property]; scalar_tac)).bits := by
    simp only [vc_post, *, unpackRow, Aeneas.Std.Array.from_val, List.getElem_map, pack_unpack]
  have hvd_bits : vd.bits = (d.val[col.val]'(by rw [d.property]; scalar_tac)).bits := by
    simp only [vd_post, *, unpackRow, Aeneas.Std.Array.from_val, List.getElem_map, pack_unpack]
  have heven2_bits : even2.bits =
      X86.mm512_sub_epi64 even1.bits (X86.mm512_mul_epi32 vc.bits vd.bits) := by
    simp only [even2_post, mi_post]
  have hodd1_bits : odd1.bits = X86.mm512_sub_epi64 odd.bits
      (X86.mm512_mul_epi32 (X86.mm512_srli_epi64 32 vc.bits)
                           (X86.mm512_srli_epi64 32 vd.bits)) := by
    simp only [odd1_post, mi3_post, mi1_post, mi2_post,
               show (U32.bv 32#u32).toNat = 32 from rfl]
  have hm := proof_harness_montgomery_reduce_spec even2 odd1 hfeat
  simp [ml_dsa.proof_harness.avx512_montgomery_reduce, massert, hfeat] at hm
  apply WP.spec_mono hm
  intro res hres i hi
  rw [hres i hi]
  split
  · -- Even lane (i % 2 = 0)
    rename_i hmod
    have hk : i / 2 < 8 := by omega
    congr 1
    rw [heven2_bits, getLane64_sub_epi64 _ _ hk, getLane64_mul_epi32_even vc.bits vd.bits hk,
        heven1 (i / 2) hk, show 2 * (i / 2) = i from by omega, hvc_bits, hvd_bits]; rfl
  · -- Odd lane (i % 2 ≠ 0)
    rename_i hmod
    have hk : i / 2 < 8 := by omega
    congr 1
    rw [hodd1_bits, getLane64_sub_epi64 _ _ hk, getLane64_mul_epi32_odd vc.bits vd.bits hk,
        hodd (i / 2) hk, show 2 * (i / 2) + 1 = i from by omega, hvc_bits, hvd_bits]; rfl


/-- **Full lane-level scalar specification of ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col:**
    each of 16 output lanes equals the Montgomery-reduced dot-minus accumulation
    of the col-th column of the input array slices. -/
theorem avx512_dot_minus_montgomery16_col_spec
    (a : Slice (Aeneas.Std.Array __m512i 16#usize))
    (b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (col : Usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hcol : col.val < 16)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col (Slice.len a) 0#usize
      (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) col ⦃ res =>
      ∀ i < 16, getLane res.bits 32 i =
        montgomeryReduceLane (scalarDotMinusAcc64 (Slice.len a).val
          (sliceBitsCol a · col.val) (sliceBitsCol b · col.val)
          (c.val[col.val]'(by rw [c.property]; scalar_tac)).bits
          (d.val[col.val]'(by rw [d.property]; scalar_tac)).bits i) ⦄ := by
  simpa only [show (0#usize).val = 0 from rfl, Nat.add_zero] using
    offset_col_spec a b c d col 0#usize hab (by scalar_tac) hfeat

/-- **Totality of `ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col`:**
    given a valid AVX-512F feature flag, compatible slice lengths and a valid column index,
    the column dot-minus-Montgomery16 function always returns `ok`. -/
theorem avx512_dot_minus_montgomery16_col_total
    (a : Slice (Aeneas.Std.Array __m512i 16#usize))
    (b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (col : Usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hcol : col.val < 16)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col (Slice.len a) 0#usize
      (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) col ⦃ _ => True ⦄ := by
  exact WP.spec_mono (avx512_dot_minus_montgomery16_col_spec a b c d col hab hcol hfeat)
    (fun _ _ => True.intro)

/-! ## UseHint16 scalar specification and correctness -/

/-- Scalar per-lane UseHint computation matching the AVX-512 implementation.
    For each 32-bit lane, computes the high-order bits decomposition and
    optionally adjusts by one step if the hint bit is set. -/
def scalarUseHintLane (x_lane : BitVec 32) (hint_bit : Bool) (is_44 : Bool) : BitVec 32 :=
  let a1 := (x_lane + 127#32) >>> 7
  let r1 := if is_44 then
    let t := (a1 * 11275#32 + (1#32 <<< 23)) >>> 24
    if BitVec.ult 43#32 t then 0#32 else t
  else
    (a1 * 1025#32 + (1#32 <<< 21)) >>> 22 &&& 15#32
  if !hint_bit then r1
  else
    let two_gamma2 : BitVec 32 := if is_44 then 190464#32 else 523776#32
    let gamma2 : BitVec 32 := if is_44 then 95232#32 else 261888#32
    let r0_raw := x_lane - r1 * two_gamma2
    let r0 := if BitVec.slt r0_raw 0#32 then r0_raw + Q32 else r0_raw
    if is_44 then
      let r1_up_raw := r1 + 1#32
      let r1_up := if r1_up_raw == 44#32 then 0#32 else r1_up_raw
      let r1_dn := if r1 == 0#32 then 43#32 else r1 - 1#32
      if BitVec.ult (r0 - 1#32) gamma2 then r1_up else r1_dn
    else
      let delta : BitVec 32 := if BitVec.ult (r0 - 1#32) gamma2 then 1#32 else (BitVec.ofInt 32 (-1))
      (r1 + delta) &&& 15#32

/-- **Full lane-level scalar specification of use_hint_16:**
    each of 16 output lanes equals the scalar UseHint applied to the
    corresponding input lane, hint mask bit, and mode flag. -/
theorem avx512_use_hint_16_spec
    (x : __m512i) (hint_mask : Std.U16) (is_44 : Bool)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.use_hint_16 x hint_mask is_44 ⦃ res =>
      ∀ i < 16, getLane res.bits 32 i =
        scalarUseHintLane (getLane x.bits 32 i) (hint_mask.bv.getLsbD i) is_44 ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.use_hint_16
  simp only [massert, hfeat, ↓reduceIte]
  cases is_44 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*
  all_goals
    try intro i i_post
    have hi : i < 16 := i_post
    simp only [*, scalarUseHintLane, Q32, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
      show (I32.bv 8380417#i32) = 8380417#32 from rfl,
      show (I32.bv 1#i32) = 1#32 from rfl,
      show (I32.bv 15#i32) = 15#32 from rfl,
      show (I32.bv 43#i32) = 43#32 from rfl,
      show (I32.bv 44#i32) = 44#32 from rfl,
      show (I32.bv 127#i32) = 127#32 from rfl,
      show (I32.bv 1025#i32) = 1025#32 from rfl,
      show (I32.bv 11275#i32) = 11275#32 from rfl,
      show (I32.bv 95232#i32) = 95232#32 from rfl,
      show (I32.bv 190464#i32) = 190464#32 from rfl,
      show (I32.bv 261888#i32) = 261888#32 from rfl,
      show (I32.bv 523776#i32) = 523776#32 from rfl,
      show (I32.bv (-1)#i32) = BitVec.ofInt 32 (-1) from rfl,
      show (U16.bv 0#u16) = 0#16 from rfl, BitVec.getLsbD_zero,
      show (U32.bv 7#u32).toNat = 7 from rfl,
      show (U32.bv 22#u32).toNat = 22 from rfl,
      show (U32.bv 24#u32).toNat = 24 from rfl,
      show X86.mm512_setzero_si512 = 0#512 from rfl,
      getLane32_zero hi, getLane32_and_si512 _ _ hi,
      getLane32_srli_epi32 (show 7 < 32 by decide) _ hi,
      getLane32_srli_epi32 (show 22 < 32 by decide) _ hi,
      getLane32_srli_epi32 (show 24 < 32 by decide) _ hi,
      getLane32_add_epi32 _ _ hi, getLane32_sub_epi32 _ _ hi,
      getLane32_mullo_epi32 _ _ hi, getLane32_set1_epi32 _ hi,
      getLane32_mask_mov_epi32 _ _ _ hi, getLane32_mask_add_epi32 _ _ _ _ hi,
      getLane32_mask_blend_epi32 _ _ _ hi, getLsbD_cmplt_epu32_mask _ _ hi,
      getLsbD_cmplt_epi32_mask _ _ hi, getLsbD_cmpeq_epi32_mask _ _ hi]
  all_goals cases h : hint_mask.bv.getLsbD i <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.and_assoc, BitVec.and_self]

/-! ## Fused verify row

The extraction interleaves the column dot products and the first six inverse
layers, then interleaves the last two layers with UseHint.  We relate each
register to the corresponding 16 consecutive coefficients of the scalar row. -/

/-- The scalar input of the inverse transform, in coefficient order. -/
def scalarDotMinusPoly
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize) (i : Nat) : BitVec 32 :=
  if hi : i < 256 then
    montgomeryReduceLane (scalarDotMinusAcc64 (Slice.len a).val
      (sliceBitsCol a · (i / 16)) (sliceBitsCol b · (i / 16))
      (c.val[i / 16]'(by rw [c.property]; scalar_tac)).bits
      (d.val[i / 16]'(by rw [d.property]; scalar_tac)).bits (i % 16))
  else 0#32

private def RegAt (f : Nat → BitVec 32) (r : Nat) (v : __m512i) : Prop :=
  ∀ l < 16, getLane v.bits 32 l = f (16 * r + l)

private theorem dot_col_at
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize) (base off : Usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b) (hc : (base.val + off.val) < 16)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.dot_minus_montgomery16_col (Slice.len a) off
      (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) base ⦃ v =>
      RegAt (scalarDotMinusPoly a b c d) (base.val + off.val) v ⦄ := by
  apply WP.spec_mono (offset_col_spec a b c d base off hab hc hfeat)
  intro v hv l hl
  simp only [scalarDotMinusPoly, show 16 * (base.val + off.val) + l < 256 by omega, ↓reduceDIte,
    show (16 * (base.val + off.val) + l) / 16 = (base.val + off.val) by omega,
    show (16 * (base.val + off.val) + l) % 16 = l by omega, hv l hl]

private def invFirstFour (z zb f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvShort32 (fun b => z (31 - b)) (fun b => zb (31 - b))
    (fun b => z (63 - b)) (fun b => zb (63 - b))
    (fun b => z (127 - b)) (fun b => zb (127 - b))
    (fun b => z (255 - b)) (fun b => zb (255 - b)) f

private def invFirstSix (z zb f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 32 (fun b => z (7 - b)) (fun b => zb (7 - b))
    (scalarInvLayer 16 (fun b => z (15 - b)) (fun b => zb (15 - b)) (invFirstFour z zb f))

/-- A short transform at offset 32*k can be proved layer by layer on just
    the 32 input coefficients that the two registers contain. -/
private theorem inv_local_layer (len m base k : Nat) (z zb f g : Nat → BitVec 32)
    (hlen : 0 < len) (hle : len ≤ 8) (hdvd : 2 * len ∣ 32)
    (hoff : 32 * k = (m * k) * (2 * len))
    (h : ∀ j < 32, g j = f (32 * k + j)) :
    ∀ j < 32, scalarInvLayer len (fun b => z (base - (m * k + b)))
      (fun b => zb (base - (m * k + b))) g j =
      scalarInvLayer len (fun b => z (base - b)) (fun b => zb (base - b)) f (32 * k + j) := by
  intro j hj
  rw [scalarInvLayer_congr h hj hle hdvd]
  have hdiv : 32 * k / (2 * len) = m * k := by
    rw [hoff, Nat.mul_div_cancel _ (by omega)]
  simpa only [hdiv] using scalarInvLayer_shift len (32 * k) hlen
    (fun b => z (base - b)) (fun b => zb (base - b)) f ⟨m * k, hoff⟩ j

private theorem inv_short_at (k : Nat) (z zb f : Nat → BitVec 32)
    (x y z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (hx : RegAt f (2 * k) x) (hy : RegAt f (2 * k + 1) y)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z (31 - (2 * k + invZ4Blk l)))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = zb (31 - (2 * k + invZ4Blk l)))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z (63 - (4 * k + invZ5Blk l)))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = zb (63 - (4 * k + invZ5Blk l)))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z (127 - (8 * k + invZ6Blk l)))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = zb (127 - (8 * k + invZ6Blk l)))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z (255 - (16 * k + invZ7Blk l)))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = zb (255 - (16 * k + invZ7Blk l)))
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.inv_short_pair_with x y z4 z4q z5 z5q z6 z6q z7 z7q ⦃ p =>
      RegAt (invFirstFour z zb f) (2 * k) p.1 ∧
      RegAt (invFirstFour z zb f) (2 * k + 1) p.2 ⦄ := by
  have hs := inv_short_pair_equiv_scalar x y z4 z4q z5 z5q z6 z6q z7 z7q
    (fun b => z (31 - (2 * k + b))) (fun b => zb (31 - (2 * k + b)))
    (fun b => z (63 - (4 * k + b))) (fun b => zb (63 - (4 * k + b)))
    (fun b => z (127 - (8 * k + b))) (fun b => zb (127 - (8 * k + b)))
    (fun b => z (255 - (16 * k + b))) (fun b => zb (255 - (16 * k + b)))
    hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat
  simp [ml_dsa_avx512_inv_short_pair, ml_dsa.proof_harness.avx512_inv_short_pair_with, massert, hfeat] at hs
  apply WP.spec_mono hs
  intro p hp
  have h0 : ∀ j < 32, (if j < 16 then getLane x.bits 32 j else getLane y.bits 32 (j - 16)) =
      f (32 * k + j) := by
    intro j hj
    split
    · rw [hx j (by omega), show 16 * (2 * k) + j = 32 * k + j by omega]
    · rw [hy (j - 16) (by omega), show 16 * (2 * k + 1) + (j - 16) = 32 * k + j by omega]
  have h1 := inv_local_layer 1 16 255 k z zb _ _ (by decide) (by decide) (by decide) (by omega) h0
  have h2 := inv_local_layer 2 8 127 k z zb _ _ (by decide) (by decide) (by decide) (by omega) h1
  have h3 := inv_local_layer 4 4 63 k z zb _ _ (by decide) (by decide) (by decide) (by omega) h2
  have h4 := inv_local_layer 8 2 31 k z zb _ _ (by decide) (by decide) (by decide) (by omega) h3
  constructor
  · intro l hl
    rw [show 16 * (2 * k) + l = 32 * k + l by omega]
    exact (hp.1 ⟨l, hl⟩).trans (h4 l (by omega))
  · intro l hl
    rw [show 16 * (2 * k + 1) + l = 32 * k + (16 + l) by omega]
    exact (hp.2 ⟨l, hl⟩).trans (h4 (16 + l) (by omega))

private theorem inv_splat_spec (x y : __m512i) (u v : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.inv_butterfly_splat x y u v ⦃ p =>
      ∀ l < 16, getLane p.1.bits 32 l = getLane x.bits 32 l + getLane y.bits 32 l ∧
        getLane p.2.bits 32 l = shoupMulLane (getLane x.bits 32 l - getLane y.bits 32 l) u.bv v.bv ⦄ := by
  simpa [ml_dsa_avx512_inv_butterfly_splat, ml_dsa.proof_harness.avx512_inv_butterfly_splat, massert, hfeat] using
    inv_butterfly_splat_lane_spec x y u v hfeat

/-- The same register-pair rule applies to the length 16, 32 and 64 layers. -/
private theorem inv_splat_at (len base k r t : Nat) (z zb f : Nat → BitVec 32)
    (x y : __m512i) (u v : I32) (hx : RegAt f r x) (hy : RegAt f t y)
    (hu : u.bv = z (base - k)) (hv : v.bv = zb (base - k))
    (hd : 16 * r + len = 16 * t)
    (hpos : ∀ l < 16, (16 * r + l) % (2 * len) < len ∧
      ¬((16 * t + l) % (2 * len) < len) ∧ (16 * t + l) / (2 * len) = k)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g := scalarInvLayer len (fun b => z (base - b)) (fun b => zb (base - b)) f
    ml_dsa.ntt.kernel.avx512.inv_butterfly_splat x y u v ⦃ p =>
      RegAt g r p.1 ∧ RegAt g t p.2 ⦄ := by
  intro g
  apply WP.spec_mono (inv_splat_spec x y u v hfeat)
  intro p hp
  constructor
  · intro l hl
    simp only [g, scalarInvLayer, (hpos l hl).1, ↓reduceIte, (hp l hl).1, hx l hl,
      hy l hl, show 16 * r + l + len = 16 * t + l by omega]
  · intro l hl
    simp only [g, scalarInvLayer, (hpos l hl).2.1, (hpos l hl).2.2, ↓reduceIte,
      (hp l hl).2, hx l hl, hy l hl, hu, hv, show 16 * t + l - len = 16 * r + l by omega]

set_option maxHeartbeats 1400000 in
private theorem fused_loop0_spec
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (z zb : Nat → BitVec 32)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (31 - (2 * k + invZ4Blk l)))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (31 - (2 * k + invZ4Blk l)))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (63 - (4 * k + invZ5Blk l)))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (63 - (4 * k + invZ5Blk l)))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (127 - (8 * k + invZ6Blk l)))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (127 - (8 * k + invZ6Blk l)))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (255 - (16 * k + invZ7Blk l)))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (255 - (16 * k + invZ7Blk l)))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f := scalarDotMinusPoly a b c d
    let g := invFirstSix z zb f
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16), r / 4 < s.val →
        RegAt g r (v.val[r]'(by rw [v.property]; scalar_tac))) →
      ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0 (Slice.len a) { start := s, «end» := 4#usize }
        (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d)
        z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q v ⦃ out =>
        ∀ r (hr : r < 16), RegAt g r (out.val[r]'(by rw [out.property]; scalar_tac)) ⦄ := by
  intro f g rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0 loop ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨res, hres⟩
    subst hres
    step*
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0 loop
    have hbody : ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0.body (Slice.len a)
        (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) z_long zb_long
        z4 z4q z5 z5q z6 z6q z7 z7q { start := s, «end» := 4#usize } v ⦃ res =>
        ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
          ∀ r (hr : r < 16), r / 4 < s1.val →
            RegAt g r (v1.val[r]'(by rw [v1.property]; scalar_tac)) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop0.body
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac)
        as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      have hb1 : base.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have hb2 : base.val + (2#usize).val ≤ Usize.max := by scalar_tac
      have hb3 : base.val + (3#usize).val ≤ Usize.max := by scalar_tac
      have hb1' : base.val + 1 < 16 := by omega
      have hb2' : base.val + 2 < 16 := by omega
      have hb3' : base.val + 3 < 16 := by omega
      step with dot_col_at a b c d base 0#usize hab (by scalar_tac) hfeat as ⟨x0, hx0⟩
      rw [show base.val + 0 = 2 * k0.val by scalar_tac] at hx0
      step with dot_col_at a b c d base 1#usize hab (by scalar_tac) hfeat as ⟨x1, hx1⟩
      rw [show base.val + 1 = 2 * k0.val + 1 by scalar_tac] at hx1
      step*
      step with inv_short_at k0.val z zb f x0 x1 mi mi1 mi2 mi3 mi4 mi5 mi6 mi7 hx0 hx1
        (fun l hl => by rw [mi_post]; exact hz4 k0.val (by omega) l hl)
        (fun l hl => by rw [mi1_post]; exact hz4q k0.val (by omega) l hl)
        (fun l hl => by rw [mi2_post]; exact hz5 k0.val (by omega) l hl)
        (fun l hl => by rw [mi3_post]; exact hz5q k0.val (by omega) l hl)
        (fun l hl => by rw [mi4_post]; exact hz6 k0.val (by omega) l hl)
        (fun l hl => by rw [mi5_post]; exact hz6q k0.val (by omega) l hl)
        (fun l hl => by rw [mi6_post]; exact hz7 k0.val (by omega) l hl)
        (fun l hl => by rw [mi7_post]; exact hz7q k0.val (by omega) l hl)
        hfeat as ⟨y0, y1, hy0, hy1⟩
      have hm0 := (hz_long (15 - k0.val) (by omega)).1
      have hmb0 := (hzb_long (15 - k0.val) (by omega)).1
      step*
      have hu0 : i1.bv = z (15 - k0.val) := by
        rw [i32_bv_neg_of_val i1_post, i_post]
        simpa [idx0_post] using (hz_long (15 - k0.val) (by omega)).2
      have hv0 : i3.bv = zb (15 - k0.val) := by
        rw [i32_bv_neg_of_val i3_post, i2_post]
        simpa [idx0_post] using (hzb_long (15 - k0.val) (by omega)).2
      step with inv_splat_at 16 15 k0.val (2 * k0.val) (2 * k0.val + 1) z zb (invFirstFour z zb f)
        y0 y1 i1 i3 hy0 hy1 hu0 hv0 (by omega) (by intro l hl; omega) hfeat
        as ⟨y01, y11, hy01, hy11⟩
      step with dot_col_at a b c d base 2#usize hab (by scalar_tac) hfeat as ⟨x2, hx2⟩
      rw [show base.val + 2 = 2 * k1.val by scalar_tac] at hx2
      step with dot_col_at a b c d base 3#usize hab (by scalar_tac) hfeat as ⟨x3, hx3⟩
      rw [show base.val + 3 = 2 * k1.val + 1 by scalar_tac] at hx3
      step*
      step with inv_short_at k1.val z zb f x2 x3 mi8 mi9 mi10 mi11 mi12 mi13 mi14 mi15 hx2 hx3
        (fun l hl => by rw [mi8_post]; exact hz4 k1.val (by omega) l hl)
        (fun l hl => by rw [mi9_post]; exact hz4q k1.val (by omega) l hl)
        (fun l hl => by rw [mi10_post]; exact hz5 k1.val (by omega) l hl)
        (fun l hl => by rw [mi11_post]; exact hz5q k1.val (by omega) l hl)
        (fun l hl => by rw [mi12_post]; exact hz6 k1.val (by omega) l hl)
        (fun l hl => by rw [mi13_post]; exact hz6q k1.val (by omega) l hl)
        (fun l hl => by rw [mi14_post]; exact hz7 k1.val (by omega) l hl)
        (fun l hl => by rw [mi15_post]; exact hz7q k1.val (by omega) l hl)
        hfeat as ⟨y2, y3, hy2, hy3⟩
      have hm1 := (hz_long (15 - k1.val) (by omega)).1
      have hmb1 := (hzb_long (15 - k1.val) (by omega)).1
      step*
      have hu1 : i5.bv = z (15 - k1.val) := by
        rw [i32_bv_neg_of_val i5_post, i4_post]
        simpa [idx1_post] using (hz_long (15 - k1.val) (by omega)).2
      have hv1 : i7.bv = zb (15 - k1.val) := by
        rw [i32_bv_neg_of_val i7_post, i6_post]
        simpa [idx1_post] using (hzb_long (15 - k1.val) (by omega)).2
      step with inv_splat_at 16 15 k1.val (2 * k1.val) (2 * k1.val + 1) z zb (invFirstFour z zb f)
        y2 y3 i5 i7 hy2 hy3 hu1 hv1 (by omega) (by intro l hl; omega) hfeat
        as ⟨y21, y31, hy21, hy31⟩
      have hm2 := (hz_long (7 - s.val) (by omega)).1
      have hmb2 := (hzb_long (7 - s.val) (by omega)).1
      step*
      have hu2 : z2.bv = z (7 - s.val) := by
        rw [i32_bv_neg_of_val z2_post, i8_post]
        simpa [idx2_post] using (hz_long (7 - s.val) (by omega)).2
      have hv2 : z2b.bv = zb (7 - s.val) := by
        rw [i32_bv_neg_of_val z2b_post, i9_post]
        simpa [idx2_post] using (hzb_long (7 - s.val) (by omega)).2
      step with inv_splat_at 32 7 s.val (2 * k0.val) (2 * k1.val) z zb _
        y01 y21 z2 z2b hy01 hy21 hu2 hv2 (by omega) (by intro l hl; omega) hfeat
        as ⟨y02, y22, hy02, hy22⟩
      step with inv_splat_at 32 7 s.val (2 * k0.val + 1) (2 * k1.val + 1) z zb _
        y11 y31 z2 z2b hy11 hy31 hu2 hv2 (by omega) (by intro l hl; omega) hfeat
        as ⟨y12, y32, hy12, hy32⟩
      step*
      refine ⟨s1, a1, rfl, hs1, fun r hr hprev => ?_⟩
      simp only [a1_post, tmp3_post, tmp2_post, tmp1_post, Array.set_val_eq, List.getElem_set]
      split
      · rw [show r = 2 * k1.val + 1 by omega]; exact hy32
      split
      · rw [show r = 2 * k1.val by omega]; exact hy22
      split
      · rw [show r = 2 * k0.val + 1 by omega]; exact hy12
      split
      · rw [show r = 2 * k0.val by omega]; exact hy02
      exact hinv r hr (by omega)
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

/-- Apply each bit of the 16 hint masks to its own inverse-transform coefficient. -/
def scalarUseHintPoly (masks : Aeneas.Std.Array U16 16#usize) (mode : Bool)
    (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  if hi : i < 256 then
    scalarUseHintLane (f i)
      ((masks.val[i / 16]'(by rw [masks.property]; scalar_tac)).bv.getLsbD (i % 16)) mode
  else 0#32

private def invFinish (last last_b scale scale_b : I32) (f : Nat → BitVec 32)
    (i : Nat) : BitVec 32 :=
  if i < 128 then
    canonicalLane (shoupMulLane (f i + f (i + 128)) scale.bv scale_b.bv)
  else
    canonicalLane (shoupMulLane (f (i - 128) - f i) last.bv last_b.bv)

private theorem finish_mul_spec (x : __m512i) (scale scale_b : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.mul_splat x scale scale_b ⦃ y =>
      ∀ l < 16, getLane y.bits 32 l = shoupMulLane (getLane x.bits 32 l) scale.bv scale_b.bv ⦄ := by
  simpa [ml_dsa_avx512_mul_splat, ml_dsa.proof_harness.avx512_mul_splat, massert, hfeat] using mul_splat_lane_spec x scale scale_b hfeat

private theorem finish_canonical_spec (x : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.canonical x ⦃ y =>
      ∀ l < 16, getLane y.bits 32 l = canonicalLane (getLane x.bits 32 l) ⦄ := by
  simpa [ml_dsa_avx512_canonical, ml_dsa.proof_harness.avx512_canonical, massert, hfeat, canonicalLane] using canonical_lane_spec x hfeat

private theorem finish_pair_at (last last_b scale scale_b : I32) (f : Nat → BitVec 32)
    (r t : Nat) (hr : r < 8) (ht : t = r + 8)
    (x y lo hi scaled lo' hi' : __m512i) (hx : RegAt f r x) (hy : RegAt f t y)
    (hp : ∀ l < 16, getLane lo.bits 32 l = getLane x.bits 32 l + getLane y.bits 32 l ∧
        getLane hi.bits 32 l = shoupMulLane (getLane x.bits 32 l - getLane y.bits 32 l) last.bv last_b.bv)
    (hs : ∀ l < 16, getLane scaled.bits 32 l = shoupMulLane (getLane lo.bits 32 l) scale.bv scale_b.bv)
    (hlow : ∀ l < 16, getLane lo'.bits 32 l = canonicalLane (getLane scaled.bits 32 l))
    (hhigh : ∀ l < 16, getLane hi'.bits 32 l = canonicalLane (getLane hi.bits 32 l)) :
    RegAt (invFinish last last_b scale scale_b f) r lo' ∧
    RegAt (invFinish last last_b scale scale_b f) t hi' := by
  constructor
  · intro l hl
    simp only [hlow l hl, hs l hl, (hp l hl).1, hx l hl, hy l hl, invFinish,
      show 16 * r + l < 128 by omega, ↓reduceIte, show 16 * r + l + 128 = 16 * t + l by omega]
  · intro l hl
    simp only [hhigh l hl, (hp l hl).2, hx l hl, hy l hl, invFinish,
      show ¬16 * t + l < 128 by omega, ↓reduceIte, show 16 * t + l - 128 = 16 * r + l by omega]

private theorem hint_at (masks : Aeneas.Std.Array U16 16#usize) (mode : Bool)
    (f : Nat → BitVec 32) (r : Nat) (hr : r < 16) (x y : __m512i) (hx : RegAt f r x)
    (mask : U16) (hm : mask = masks.val[r]'(by rw [masks.property]; scalar_tac))
    (hy : ∀ l < 16, getLane y.bits 32 l =
      scalarUseHintLane (getLane x.bits 32 l) (mask.bv.getLsbD l) mode) :
    RegAt (scalarUseHintPoly masks mode f) r y := by
  intro l hl
  simp only [hy l hl, hx l hl, hm, scalarUseHintPoly, show 16 * r + l < 256 by omega,
    ↓reduceDIte, show (16 * r + l) / 16 = r by omega, show (16 * r + l) % 16 = l by omega]

set_option maxHeartbeats 900000 in
private theorem fused_loop1_spec (masks : Aeneas.Std.Array U16 16#usize) (mode : Bool)
    (last last_b scale scale_b : I32)
    (tmp : Aeneas.Std.Array __m512i 16#usize) (u ub v vb : I32)
    (z zb f : Nat → BitVec 32)
    (htmp : ∀ r (hr : r < 16), RegAt f r (tmp.val[r]'(by rw [tmp.property]; scalar_tac)))
    (hu : u.bv = z 3) (hub : ub.bv = zb 3) (hv : v.bv = z 2) (hvb : vb.bv = zb 2)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g := scalarInvLayer 64 (fun b => z (3 - b)) (fun b => zb (3 - b)) f
    let result := scalarUseHintPoly masks mode (invFinish last last_b scale scale_b g)
    ∀ (rem : Nat) (s : Usize) (out : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16), r % 4 < s.val →
        RegAt result r (out.val[r]'(by rw [out.property]; scalar_tac))) →
      ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1 { start := s, «end» := 4#usize }
        masks mode last last_b scale scale_b tmp out u ub v vb ⦃ res =>
        ∀ r (hr : r < 16), RegAt result r (res.val[r]'(by rw [res.property]; scalar_tac)) ⦄ := by
  intro g result rem
  induction rem with
  | zero =>
    intro s out hs hinv
    unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1 loop ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨res, hres⟩
    subst hres
    step*
  | succ rem ih =>
    intro s out hs hinv
    unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1 loop
    have hbody : ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1.body masks mode last last_b scale scale_b
        tmp u ub v vb { start := s, «end» := 4#usize } out ⦃ res =>
        ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
          ∀ r (hr : r < 16), r % 4 < s1.val →
            RegAt result r (v1.val[r]'(by rw [v1.property]; scalar_tac)) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.fused_verify_row_loop1.body
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac)
        as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with inv_splat_at 64 3 0 s.val i1.val z zb f t0 t1 u ub
        (by rw [t0_post]; exact htmp _ (by omega)) (by rw [t1_post]; exact htmp _ (by omega))
        hu hub (by omega) (by intro l hl; omega) hfeat as ⟨v0, v1, hv0, hv1⟩
      step with inv_splat_at 64 3 1 i2.val i3.val z zb f t2 t3 v vb
        (by rw [t2_post]; exact htmp _ (by omega)) (by rw [t3_post]; exact htmp _ (by omega))
        hv hvb (by omega) (by intro l hl; omega) hfeat as ⟨v2, v3, hv2, hv3⟩
      step with inv_splat_spec v0 v2 last last_b hfeat as ⟨lo0, hi0, hp0⟩
      step with finish_mul_spec lo0 scale scale_b hfeat as ⟨mi, hm0⟩
      step with finish_canonical_spec mi hfeat as ⟨mi1, hc0⟩
      step*
      step with avx512_use_hint_16_spec mi1 i4 mode hfeat as ⟨mi2, hh0⟩
      step*
      step with finish_canonical_spec hi0 hfeat as ⟨mi3, hc2⟩
      step*
      step with avx512_use_hint_16_spec mi3 i5 mode hfeat as ⟨mi4, hh2⟩
      step*
      step with inv_splat_spec v1 v3 last last_b hfeat as ⟨lo1, hi1, hp1⟩
      step with finish_mul_spec lo1 scale scale_b hfeat as ⟨mi5, hm1⟩
      step with finish_canonical_spec mi5 hfeat as ⟨mi6, hc1⟩
      step*
      step with avx512_use_hint_16_spec mi6 i6 mode hfeat as ⟨mi7, hh1⟩
      step*
      step with finish_canonical_spec hi1 hfeat as ⟨mi8, hc3⟩
      step*
      step with avx512_use_hint_16_spec mi8 i7 mode hfeat as ⟨mi9, hh3⟩
      step*
      have hp02 := finish_pair_at last last_b scale scale_b g s.val i2.val (by omega) (by omega)
        v0 v2 lo0 hi0 mi mi1 mi3 hv0 hv2 hp0 hm0 hc0 hc2
      have hp13 := finish_pair_at last last_b scale scale_b g i1.val i3.val (by omega) (by omega)
        v1 v3 lo1 hi1 mi5 mi6 mi8 hv1 hv3 hp1 hm1 hc1 hc3
      refine ⟨s1, a, rfl, hs1, fun r hr hprev => ?_⟩
      simp only [a_post, out3_post, out2_post, out1_post, Array.set_val_eq, List.getElem_set]
      split
      · rw [show r = i3.val by omega]
        exact hint_at masks mode _ _ (by omega) _ _ hp13.2 i7 i7_post hh3
      split
      · rw [show r = i1.val by omega]
        exact hint_at masks mode _ _ (by omega) _ _ hp13.1 i6 i6_post hh1
      split
      · rw [show r = i2.val by omega]
        exact hint_at masks mode _ _ (by omega) _ _ hp02.2 i5 i5_post hh2
      split
      · rw [show r = s.val by omega]
        exact hint_at masks mode _ _ (by omega) _ _ hp02.1 i4 i4_post hh0
      exact hinv r hr (by omega)
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

/-- Functional equivalence of the extracted fused verifier with the scalar
    dot-minus, full scaled inverse transform and per-coefficient UseHint. -/
theorem avx512_fused_verify_row_spec
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (h_masks : Aeneas.Std.Array U16 16#usize) (is_44 : Bool)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (last last_b scale scale_b : I32)
    (zf zb : Nat → BitVec 32)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = zf j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = zf (31 - (2 * k + invZ4Blk l)))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (31 - (2 * k + invZ4Blk l)))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = zf (63 - (4 * k + invZ5Blk l)))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (63 - (4 * k + invZ5Blk l)))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = zf (127 - (8 * k + invZ6Blk l)))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (127 - (8 * k + invZ6Blk l)))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = zf (255 - (16 * k + invZ7Blk l)))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (255 - (16 * k + invZ7Blk l)))
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.fused_verify_row (Slice.len a)
      (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) h_masks is_44 z_long zb_long
      z4 z4q z5 z5q z6 z6q z7 z7q last last_b scale scale_b ⦃ out =>
      ∀ i < 256, polyOfRegs out i = scalarUseHintPoly h_masks is_44
        (scalarInvNtt256 zf zb last.bv last_b.bv scale.bv scale_b.bv (scalarDotMinusPoly a b c d)) i ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.fused_verify_row
  simp only [massert, hfeat, ↓reduceIte]
  step*
  apply WP.spec_bind (fused_loop0_spec a b c d hab z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q
    zf zb hz_long hzb_long hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat 4 0#usize _ (by decide)
    (fun r _ h => by have : (0#usize).val = 0 := rfl; omega))
  intro tmp htmp
  have hm3 := (hz_long 3 (by decide)).1
  have hmb3 := (hzb_long 3 (by decide)).1
  have hm2 := (hz_long 2 (by decide)).1
  have hmb2 := (hzb_long 2 (by decide)).1
  step*
  have hu : z1_0.bv = zf 3 := by
    rw [i32_bv_neg_of_val z1_0_post, i_post]; exact (hz_long 3 (by decide)).2
  have hub : z1_0b.bv = zb 3 := by
    rw [i32_bv_neg_of_val z1_0b_post, i1_post]; exact (hzb_long 3 (by decide)).2
  have hv : z1_1.bv = zf 2 := by
    rw [i32_bv_neg_of_val z1_1_post, i2_post]; exact (hz_long 2 (by decide)).2
  have hvb : z1_1b.bv = zb 2 := by
    rw [i32_bv_neg_of_val z1_1b_post, i3_post]; exact (hzb_long 2 (by decide)).2
  apply WP.spec_mono (fused_loop1_spec h_masks is_44 last last_b scale scale_b tmp
    z1_0 z1_0b z1_1 z1_1b zf zb (invFirstSix zf zb (scalarDotMinusPoly a b c d))
    htmp hu hub hv hvb hfeat 4 0#usize _ (by decide)
    (fun r _ h => by have : (0#usize).val = 0 := rfl; omega))
  intro out hout j hj
  have h := hout (j / 16) (by omega) (j % 16) (by omega)
  rw [show 16 * (j / 16) + j % 16 = j by omega] at h
  simp only [polyOfRegs, hj, ↓reduceDIte]
  exact h

end MlDsaAvx512
