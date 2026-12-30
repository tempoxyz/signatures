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

/-- **Totality of `ml_dsa_avx512_use_hint_16`:**
    given a valid AVX-512F feature flag, the UseHint function always returns `ok`. -/
theorem avx512_use_hint_16_total
    (x : __m512i) (hint_mask : U16) (is_44 : Bool)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_use_hint_16 x hint_mask is_44 ⦃ _ => True ⦄ := by
  unfold ml_dsa_avx512_use_hint_16
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  cases is_44 <;> simp <;> step*

/-- **Totality of `dot_minus_montgomery16_col`:**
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
    dot_minus_montgomery16_col a b c d col ⦃ _ => True ⦄ := by
  unfold dot_minus_montgomery16_col
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  step*
  suffices h : dot_minus_montgomery16_col_loop a b col even even 0#usize ⦃ _ => True ⦄ by
    step with h as ⟨even1_odd, _⟩
    step*
    unfold ml_dsa.proof_harness.avx512_montgomery_reduce
    simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
    unfold ml_dsa.ntt.kernel.avx512.montgomery_reduce ml_dsa.ntt.kernel.avx512.pack_montgomery_halves
    step*
  · -- loop totality
    have hloop : ∀ (rem : Nat) (even odd : __m512i) (j : Usize),
        j.val + rem = (Slice.len a).val →
        dot_minus_montgomery16_col_loop a b col even odd j ⦃ _ => True ⦄ := by
      intro rem
      induction rem with
      | zero =>
        intro even odd j hj
        unfold dot_minus_montgomery16_col_loop loop
          dot_minus_montgomery16_col_loop.body
        have : ¬(j.val < (Slice.len a).val) := by omega
        simp only [show ¬(j < Slice.len a) from this, ↓reduceIte]
        step*
      | succ rem ih =>
        intro even odd j hj
        unfold dot_minus_montgomery16_col_loop loop
          dot_minus_montgomery16_col_loop.body
        have hjlt : j.val < (Slice.len a).val := by omega
        have hjltb : j.val < (Slice.len b).val := by omega
        simp only [show j < Slice.len a from hjlt, ↓reduceIte]
        step*
        apply ih _ _ _ (by scalar_tac)
    exact hloop (Slice.len a).val even even 0#usize (by scalar_tac)

end MlDsaAvx512
