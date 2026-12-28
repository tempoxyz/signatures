import MlDsaExtracted.NttAvx2TopSpec

set_option maxHeartbeats 400000
set_option linter.internalConstructors false

namespace MlDsaExtracted.NttAvx2InvSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge
open MlDsaExtracted.MontSpec
open MlDsaExtracted.ZetasSpec
open MlDsaExtracted.NttPortableSpec
open MlDsaExtracted.NttAvx2Spec
open MlDsaExtracted.NttAvx2NttSpec
open MlDsaExtracted.NttAvx2TopSpec

abbrev M256 := CoreArch.core.core_arch.x86.__m256i

private theorem bind_ok_prod {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [bind_ok]

private theorem bind_ok_prod3 {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  simp [bind_ok]

private theorem bind_ok_prod4 {α β γ δ ε : Type _} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← ok (a, b, c, d); f x y z w) = f a b c d := by
  simp [bind_ok]

private theorem fin8_elim {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (l : Fin 8) : P l := by
  fin_cases l <;> assumption

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop]; simp [h]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h1 : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop]; simp [h1, h2]

private theorem r_zmod_mul_inv : R_ZMOD * R_ZMOD⁻¹ = 1 := by
  rw [r_zmod_eq, ZMod.mul_inv_eq_gcd]
  have hgcd : Nat.gcd (ZMod.val ((4193792 : Nat) : MLDSA.Coeff)) MLDSA.modulus = 1 := by decide
  erw [hgcd]; rfl

private theorem mul_r_inv (a c : MLDSA.Coeff) : a * (c * R_ZMOD) * R_ZMOD⁻¹ = c * a := by
  calc a * (c * R_ZMOD) * R_ZMOD⁻¹ = c * a * (R_ZMOD * R_ZMOD⁻¹) := by ring
    _ = c * a := by rw [r_zmod_mul_inv, mul_one]

private theorem mul_neg_zeta_r_inv (a b z : MLDSA.Coeff) :
    (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) := by
  calc (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) * (R_ZMOD * R_ZMOD⁻¹) := by ring
    _ = z * (b - a) := by rw [r_zmod_mul_inv, mul_one]

private theorem vec32Coeffs_blk (v : Array M256 32#usize) (blk : Fin 32) (l : Fin 8) :
    vec32Coeffs v ⟨8 * blk.val + l.val, by omega⟩ =
      ((vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val : MLDSA.Coeff) := by
  unfold vec32Coeffs
  have hd : (8 * blk.val + l.val) / 8 = blk.val := by omega
  have hm : (8 * blk.val + l.val) % 8 = l.val := by omega
  simp only [hd, hm]

private theorem range_next_usize_lt (k hi : Usize) (hlt : k.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := k, «end» := hi } =
      ok (some k, { start := ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩, «end» := hi }) := by
  have hadd : k + 1#usize = ok ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩ := by
    obtain ⟨k', hk', hk'_val⟩ := of_wp (e := k + 1#usize) (P := fun x => x.val = k.val + 1) (by step; omega)
    have hlt_nb : k.val + 1 < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt hlt hi.hBounds
    rw [hk']; congr 1; apply UScalar.eq_of_val_eq
    change k'.val = (BitVec.ofNat System.Platform.numBits (k.val + 1)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, hk'_val]
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt_u : k < hi := by scalar_tac
  simp only [hlt_u, ↓reduceIte, hadd, bind_ok]

private theorem range_next_usize_ge (k hi : Usize) (hge : hi.val ≤ k.val) :
    Aeneas.Std.Mono.range_next_usize { start := k, «end» := hi } =
      ok (none, { start := k, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hnl : ¬(k < hi) := by scalar_tac
  simp [hnl]

private theorem usize_mul_ok (a b : Usize) (h : a.val * b.val < 2 ^ System.Platform.numBits) :
    ∃ u : Usize, a * b = ok u ∧ u.val = a.val * b.val :=
  of_wp (e := a * b) (P := fun u => u.val = a.val * b.val) (by
    step
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp only [UScalar.cMax, UScalarTy.numBits, hnb] at h ⊢ <;> omega)

private theorem usize_add_ok (a b : Usize) (h : a.val + b.val < 2 ^ System.Platform.numBits) :
    ∃ u : Usize, a + b = ok u ∧ u.val = a.val + b.val :=
  of_wp (e := a + b) (P := fun u => u.val = a.val + b.val) (by
    step
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp only [UScalar.cMax, UScalarTy.numBits, hnb] at h ⊢ <;> omega)

private theorem slice8_index_ok (s : Slice M256) (i : Usize) (hlen : s.val.length = 8) (hi : i.val < 8) :
    Slice.index_usize s i = ok (s.val[i.val]'(by omega)) := by
  obtain ⟨u, hu, heq⟩ := of_wp (e := Slice.index_usize s i)
    (P := fun u => u = s.val[i.val]'(by omega)) (by step; assumption)
  rw [hu, heq]

private theorem array8_index_mut_ok (x : Array M256 8#usize) (i : Usize) (hi : i.val < 8) :
    ∃ (cur : M256) (back : M256 → Array M256 8#usize),
      Array.index_mut_usize x i = ok (cur, back) ∧
      ∀ v, (back v).val = x.val.set i.val v := by
  obtain ⟨⟨cur, back⟩, hidx, hback⟩ := of_wp (e := Array.index_mut_usize x i)
    (P := fun p => ∀ v, (p.2 v).val = x.val.set i.val v) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
  exact ⟨cur, back, hidx, hback⟩

private theorem array32_index_mut_ok (v : Array M256 32#usize) (i : Usize) (hi : i.val < 32) :
    ∃ (cur : M256) (back : M256 → Array M256 32#usize),
      Array.index_mut_usize v i = ok (cur, back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  obtain ⟨⟨cur, back⟩, hidx, hback⟩ := of_wp (e := Array.index_mut_usize v i)
    (P := fun p => ∀ x, (p.2 x).val = v.val.set i.val x) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
  exact ⟨cur, back, hidx, hback⟩

private theorem pow2_numBits_gt_1000 : 1000 < 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

-- ============================================================================
-- Section 6A: Inverse AVX2 NTT — Pair (Stages 7, 6, 5)
-- ============================================================================

private theorem avx2_ntt_inverse_pair_spec
    (mi mi1 : M256) (pairIdx : Usize) (hp : pairIdx.val < 16)
    (g0 : Fin 256 → MLDSA.Coeff)
    (hmi_bd : ∀ l : Fin 8, -Q_INT < (vecLane mi l).val ∧ (vecLane mi l).val < Q_INT)
    (hmi1_bd : ∀ l : Fin 8, -Q_INT < (vecLane mi1 l).val ∧ (vecLane mi1 l).val < Q_INT)
    (hmi_eq : ∀ l : Fin 8, ((vecLane mi l).val : MLDSA.Coeff) = g0 ⟨16 * pairIdx.val + l.val, by omega⟩)
    (hmi1_eq : ∀ l : Fin 8, ((vecLane mi1 l).val : MLDSA.Coeff) = g0 ⟨16 * pairIdx.val + 8 + l.val, by omega⟩)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ mi2 mi3 : M256,
      (∀ {γ : Type} (k : M256 → M256 → Result γ),
        (do
          let (a, b) ← ml_dsa.ntt.avx2.swap_halves mi mi1
          let (a1, b1) ← ml_dsa.ntt.avx2.swap_pairs a b
          let (a2, b2) ← ml_dsa.ntt.avx2.split_lanes a1 b1
          let l ← ml_dsa.ntt.avx2.NTT_INVERSE_LEN_1
          let f ← ml_dsa.ntt.avx2.Lanes.factor l pairIdx
          let (a3, b3) ← ml_dsa.ntt.avx2.inverse_butterfly a2 b2 f
          let (a4, b4) ← ml_dsa.ntt.avx2.interleave_lanes a3 b3
          let (a5, b5) ← ml_dsa.ntt.avx2.swap_pairs a4 b4
          let l1 ← ml_dsa.ntt.avx2.NTT_INVERSE_LEN_2
          let f1 ← ml_dsa.ntt.avx2.Lanes.factor l1 pairIdx
          let (a6, b6) ← ml_dsa.ntt.avx2.inverse_butterfly a5 b5 f1
          let (a7, b7) ← ml_dsa.ntt.avx2.swap_pairs a6 b6
          let l2 ← ml_dsa.ntt.avx2.NTT_INVERSE_LEN_4
          let f2 ← ml_dsa.ntt.avx2.Lanes.factor l2 pairIdx
          let (a8, b8) ← ml_dsa.ntt.avx2.inverse_butterfly a7 b7 f2
          let (mi2, mi3) ← ml_dsa.ntt.avx2.swap_halves a8 b8
          k mi2 mi3) = k mi2 mi3) ∧
      (∀ l : Fin 8,
        -(8 * Q_INT) < (vecLane mi2 l).val ∧ (vecLane mi2 l).val < 8 * Q_INT ∧
        -(8 * Q_INT) < (vecLane mi3 l).val ∧ (vecLane mi3 l).val < 8 * Q_INT ∧
        ((vecLane mi2 l).val : MLDSA.Coeff) =
          vcvioInverseStage 5 (vcvioInverseStage 6 (vcvioInverseStage 7 g0)) ⟨16 * pairIdx.val + l.val, by omega⟩ ∧
        ((vecLane mi3 l).val : MLDSA.Coeff) =
          vcvioInverseStage 5 (vcvioInverseStage 6 (vcvioInverseStage 7 g0)) ⟨16 * pairIdx.val + 8 + l.val, by omega⟩) := by
  set g1 := vcvioInverseStage 7 g0
  set g2 := vcvioInverseStage 6 g1
  set g3 := vcvioInverseStage 5 g2
  -- 1. swap_halves -> swap_pairs -> split_lanes
  obtain ⟨a, b, hsw0, hsw0_eq⟩ := avx2_swap_halves_spec mi mi1 havx2
  obtain ⟨a1, b1, hsp0, hsp0_eq⟩ := avx2_swap_pairs_spec a b havx2
  obtain ⟨a2, b2, hsl0, hsl0_eq⟩ := avx2_split_lanes_spec a1 b1 havx2
  have ha2_bd : ∀ l : Fin 8, -Q_INT < (vecLane a2 l).val ∧ (vecLane a2 l).val < Q_INT :=
    fin8_elim (by rw [hsl0_eq.1, hsp0_eq.1, hsw0_eq.1]; exact hmi_bd 0)
      (by rw [hsl0_eq.2.1, hsp0_eq.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.1]; exact hmi_bd 2)
      (by rw [hsl0_eq.2.2.1, hsp0_eq.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.1]; exact hmi_bd 4)
      (by rw [hsl0_eq.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.1]; exact hmi_bd 6)
      (by rw [hsl0_eq.2.2.2.2.1, hsp0_eq.2.2.2.2.1, hsw0_eq.2.2.2.2.1]; exact hmi1_bd 0)
      (by rw [hsl0_eq.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.1]; exact hmi1_bd 2)
      (by rw [hsl0_eq.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmi1_bd 4)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmi1_bd 6)
  have hb2_bd : ∀ l : Fin 8, -Q_INT < (vecLane b2 l).val ∧ (vecLane b2 l).val < Q_INT :=
    fin8_elim (by rw [hsl0_eq.2.2.2.2.2.2.2.2.1, hsp0_eq.2.1, hsw0_eq.2.1]; exact hmi_bd 1)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.1]; exact hmi_bd 3)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.1]; exact hmi_bd 5)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmi_bd 7)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.1]; exact hmi1_bd 1)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.1]; exact hmi1_bd 3)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmi1_bd 5)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hmi1_bd 7)
  have ha2_eq : ∀ l : Fin 8, ((vecLane a2 l).val : MLDSA.Coeff) = g0 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ :=
    fin8_elim (by rw [hsl0_eq.1, hsp0_eq.1, hsw0_eq.1]; simpa using hmi_eq 0)
      (by rw [hsl0_eq.2.1, hsp0_eq.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.1]; simpa using hmi_eq 2)
      (by rw [hsl0_eq.2.2.1, hsp0_eq.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 4)
      (by rw [hsl0_eq.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 6)
      (by rw [hsl0_eq.2.2.2.2.1, hsp0_eq.2.2.2.2.1, hsw0_eq.2.2.2.2.1]; simpa using hmi1_eq 0)
      (by rw [hsl0_eq.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.1]; simpa using hmi1_eq 2)
      (by rw [hsl0_eq.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 4)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 6)
  have hb2_eq : ∀ l : Fin 8, ((vecLane b2 l).val : MLDSA.Coeff) = g0 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ :=
    fin8_elim (by rw [hsl0_eq.2.2.2.2.2.2.2.2.1, hsp0_eq.2.1, hsw0_eq.2.1]; simpa using hmi_eq 1)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.1]; simpa using hmi_eq 3)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 5)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 7)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.1]; simpa using hmi1_eq 1)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 3)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp0_eq.2.2.2.2.2.2.2.1, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 5)
      (by rw [hsl0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hsp0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hmi1_eq 7)
  -- 2. Stage 7 inverse_butterfly (NTT_INVERSE_LEN_1)
  obtain ⟨L1, hL1, hL1_spec⟩ := avx2_lanes_new_spec 255#usize 1#usize true (by decide) (by decide)
  have hL1' : ml_dsa.ntt.avx2.NTT_INVERSE_LEN_1 = ok L1 := by unfold ml_dsa.ntt.avx2.NTT_INVERSE_LEN_1; exact hL1
  obtain ⟨f, hf, hf_lanes⟩ := avx2_lanes_factor_spec L1 pairIdx hp
  have hf_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL1_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf_lanes l).1, (hf_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a3, b3, hbf1, hbf1_spec⟩ := avx2_inverse_butterfly_spec a2 b2 f Q_INT
    (by unfold Q_INT; norm_num) ha2_bd hb2_bd hf_cond havx havx2
  have ha3_eq : ∀ l : Fin 8, ((vecLane a3 l).val : MLDSA.Coeff) = g1 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ := fun l => by
    have hbf := (hbf1_spec l).2.2.2.2.1
    rw [ha2_eq l, hb2_eq l] at hbf
    have hv := vcvioInverseStage_left 7 g0 (8 * pairIdx.val + l.val) (by show _ < 128; omega) 0 (by decide)
    dsimp only at hv
    have h1 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 0 = 16 * pairIdx.val + 2 * l.val := by
      show _ * (2 * 1) + 0 = _; omega
    have h2 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 2 ^ (7 - (7 : Fin 8).val) + 0 =
        16 * pairIdx.val + 2 * l.val + 1 := by
      show _ * (2 * 1) + 1 + 0 = _; omega
    have hv' : g1 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ =
        g0 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ + g0 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ := by
      simpa only [g1, h1, h2] using hv
    rw [hbf, hv']
  have hb3_eq : ∀ l : Fin 8, ((vecLane b3 l).val : MLDSA.Coeff) = g1 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ := fun l => by
    have hbf := (hbf1_spec l).2.2.2.2.2
    have hfz := (hL1_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [↓reduceIte, show (1#usize).val = 1 from rfl, show (255#usize).val = 255 from rfl, Nat.div_one] at hfz
    rw [(hf_lanes l).1, hfz, ha2_eq l, hb2_eq l, mul_neg_zeta_r_inv] at hbf
    have hv := vcvioInverseStage_right 7 g0 (8 * pairIdx.val + l.val) (by show _ < 128; omega) 0 (by decide)
    dsimp only at hv
    have h1 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 0 = 16 * pairIdx.val + 2 * l.val := by
      show _ * (2 * 1) + 0 = _; omega
    have h2 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 2 ^ (7 - (7 : Fin 8).val) + 0 =
        16 * pairIdx.val + 2 * l.val + 1 := by
      show _ * (2 * 1) + 1 + 0 = _; omega
    have hz : 2 ^ ((7 : Fin 8).val + 1) - 1 - (8 * pairIdx.val + l.val) = 255 - (pairIdx.val * 8 + l.val) := by
      show 256 - 1 - _ = _; omega
    have hv' : g1 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ =
        vcvioZeta (255 - (pairIdx.val * 8 + l.val)) *
          (g0 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ - g0 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩) := by
      simpa only [g1, h1, h2, hz] using hv
    rw [hbf, hv']
  -- 3. interleave_lanes -> swap_pairs
  obtain ⟨a4, b4, hil, hil_eq⟩ := avx2_interleave_lanes_spec a3 b3 havx2
  obtain ⟨a5, b5, hsp1, hsp1_eq⟩ := avx2_swap_pairs_spec a4 b4 havx2
  have hq1_le : Q_INT ≤ 2 * Q_INT := by unfold Q_INT; norm_num
  have hb3_bd2 : ∀ l : Fin 8, -(2 * Q_INT) < (vecLane b3 l).val ∧ (vecLane b3 l).val < 2 * Q_INT := fun l =>
    ⟨by have := (hbf1_spec l).2.2.1; omega, by have := (hbf1_spec l).2.2.2.1; omega⟩
  have ha5_bd : ∀ l : Fin 8, -(2 * Q_INT) < (vecLane a5 l).val ∧ (vecLane a5 l).val < 2 * Q_INT :=
    fin8_elim (by rw [hsp1_eq.1, hil_eq.1]; exact ⟨(hbf1_spec 0).1, (hbf1_spec 0).2.1⟩)
      (by rw [hsp1_eq.2.1, hil_eq.2.1]; exact hb3_bd2 0)
      (by rw [hsp1_eq.2.2.1, hil_eq.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 2).1, (hbf1_spec 2).2.1⟩)
      (by rw [hsp1_eq.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.1]; exact hb3_bd2 2)
      (by rw [hsp1_eq.2.2.2.2.1, hil_eq.2.2.2.2.1]; exact ⟨(hbf1_spec 4).1, (hbf1_spec 4).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.1, hil_eq.2.2.2.2.2.1]; exact hb3_bd2 4)
      (by rw [hsp1_eq.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 6).1, (hbf1_spec 6).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb3_bd2 6)
  have hb5_bd : ∀ l : Fin 8, -(2 * Q_INT) < (vecLane b5 l).val ∧ (vecLane b5 l).val < 2 * Q_INT :=
    fin8_elim (by rw [hsp1_eq.2.2.2.2.2.2.2.2.1, hil_eq.2.2.1]; exact ⟨(hbf1_spec 1).1, (hbf1_spec 1).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.1]; exact hb3_bd2 1)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 3).1, (hbf1_spec 3).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb3_bd2 3)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 5).1, (hbf1_spec 5).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.1]; exact hb3_bd2 5)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 7).1, (hbf1_spec 7).2.1⟩)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hb3_bd2 7)
  have ha5_eq : ∀ l : Fin 8, ((vecLane a5 l).val : MLDSA.Coeff) =
      g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ :=
    fin8_elim (by rw [hsp1_eq.1, hil_eq.1]; simpa using ha3_eq 0)
      (by rw [hsp1_eq.2.1, hil_eq.2.1]; simpa using hb3_eq 0)
      (by rw [hsp1_eq.2.2.1, hil_eq.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 2)
      (by rw [hsp1_eq.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 2)
      (by rw [hsp1_eq.2.2.2.2.1, hil_eq.2.2.2.2.1]; simpa using ha3_eq 4)
      (by rw [hsp1_eq.2.2.2.2.2.1, hil_eq.2.2.2.2.2.1]; simpa using hb3_eq 4)
      (by rw [hsp1_eq.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 6)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 6)
  have hb5_eq : ∀ l : Fin 8, ((vecLane b5 l).val : MLDSA.Coeff) =
      g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ :=
    fin8_elim (by rw [hsp1_eq.2.2.2.2.2.2.2.2.1, hil_eq.2.2.1]; simpa using ha3_eq 1)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.1]; simpa using hb3_eq 1)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 3)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 3)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.1]; simpa using ha3_eq 5)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.1]; simpa using hb3_eq 5)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 7)
      (by rw [hsp1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hb3_eq 7)
  -- 4. Stage 6 inverse_butterfly (NTT_INVERSE_LEN_2)
  obtain ⟨L2, hL2, hL2_spec⟩ := avx2_lanes_new_spec 127#usize 2#usize true (by decide) (by decide)
  have hL2' : ml_dsa.ntt.avx2.NTT_INVERSE_LEN_2 = ok L2 := by unfold ml_dsa.ntt.avx2.NTT_INVERSE_LEN_2; exact hL2
  obtain ⟨f1, hf1, hf1_lanes⟩ := avx2_lanes_factor_spec L2 pairIdx hp
  have hf1_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f1.zeta l).val ∧ (vecLane f1.zeta l).val ≤ 4190208 ∧
      (vecLane f1.zeta_qinv l).bv = (vecLane f1.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL2_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf1_lanes l).1, (hf1_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a6, b6, hbf2, hbf2_spec⟩ := avx2_inverse_butterfly_spec a5 b5 f1 (2 * Q_INT)
    (by unfold Q_INT; norm_num) ha5_bd hb5_bd hf1_cond havx havx2
  have ha6_eq : ∀ l : Fin 8, ((vecLane a6 l).val : MLDSA.Coeff) =
      g2 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ := fun l => by
    have hbf := (hbf2_spec l).2.2.2.2.1
    rw [ha5_eq l, hb5_eq l] at hbf
    have hv := vcvioInverseStage_left 6 g1 (4 * pairIdx.val + l.val / 2) (by show _ < 64; omega) (l.val % 2) (by show _ < 2; omega)
    dsimp only at hv
    have h1 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2 := by
      show _ * (2 * 2) + _ = _; omega
    have h2 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + 2 ^ (7 - (6 : Fin 8).val) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2 := by
      show _ * (2 * 2) + 2 + _ = _; omega
    have hv' : g2 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ =
        g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ +
          g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ := by
      simpa only [g2, h1, h2] using hv
    rw [hbf, hv']
  have hb6_eq : ∀ l : Fin 8, ((vecLane b6 l).val : MLDSA.Coeff) =
      g2 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ := fun l => by
    have hbf := (hbf2_spec l).2.2.2.2.2
    have hfz := (hL2_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [↓reduceIte, show (2#usize).val = 2 from rfl, show (127#usize).val = 127 from rfl] at hfz
    rw [(hf1_lanes l).1, hfz, ha5_eq l, hb5_eq l, mul_neg_zeta_r_inv] at hbf
    have hv := vcvioInverseStage_right 6 g1 (4 * pairIdx.val + l.val / 2) (by show _ < 64; omega) (l.val % 2) (by show _ < 2; omega)
    dsimp only at hv
    have h1 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2 := by
      show _ * (2 * 2) + _ = _; omega
    have h2 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + 2 ^ (7 - (6 : Fin 8).val) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2 := by
      show _ * (2 * 2) + 2 + _ = _; omega
    have hz : 2 ^ ((6 : Fin 8).val + 1) - 1 - (4 * pairIdx.val + l.val / 2) = 127 - (pairIdx.val * 4 + l.val / 2) := by
      show 128 - 1 - _ = _; omega
    have hv' : g2 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ =
        vcvioZeta (127 - (pairIdx.val * 4 + l.val / 2)) *
          (g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ -
            g1 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩) := by
      simpa only [g2, h1, h2, hz] using hv
    rw [hbf, hv']
  -- 5. swap_pairs
  obtain ⟨a7, b7, hsp2, hsp2_eq⟩ := avx2_swap_pairs_spec a6 b6 havx2
  have hq4 : 4 * Q_INT = 2 * (2 * Q_INT) := by ring
  have ha6_bd4 : ∀ l : Fin 8, -(4 * Q_INT) < (vecLane a6 l).val ∧ (vecLane a6 l).val < 4 * Q_INT := fun l => by
    rw [hq4]; exact ⟨(hbf2_spec l).1, (hbf2_spec l).2.1⟩
  have hb6_bd4 : ∀ l : Fin 8, -(4 * Q_INT) < (vecLane b6 l).val ∧ (vecLane b6 l).val < 4 * Q_INT := fun l =>
    ⟨by have := (hbf2_spec l).2.2.1; omega, by have := (hbf2_spec l).2.2.2.1; omega⟩
  have ha7_bd : ∀ l : Fin 8, -(4 * Q_INT) < (vecLane a7 l).val ∧ (vecLane a7 l).val < 4 * Q_INT :=
    fin8_elim (by rw [hsp2_eq.1]; exact ha6_bd4 0) (by rw [hsp2_eq.2.1]; exact ha6_bd4 1)
      (by rw [hsp2_eq.2.2.1]; exact hb6_bd4 0) (by rw [hsp2_eq.2.2.2.1]; exact hb6_bd4 1)
      (by rw [hsp2_eq.2.2.2.2.1]; exact ha6_bd4 4) (by rw [hsp2_eq.2.2.2.2.2.1]; exact ha6_bd4 5)
      (by rw [hsp2_eq.2.2.2.2.2.2.1]; exact hb6_bd4 4) (by rw [hsp2_eq.2.2.2.2.2.2.2.1]; exact hb6_bd4 5)
  have hb7_bd : ∀ l : Fin 8, -(4 * Q_INT) < (vecLane b7 l).val ∧ (vecLane b7 l).val < 4 * Q_INT :=
    fin8_elim (by rw [hsp2_eq.2.2.2.2.2.2.2.2.1]; exact ha6_bd4 2)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.1]; exact ha6_bd4 3)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.1]; exact hb6_bd4 2)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb6_bd4 3)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ha6_bd4 6)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ha6_bd4 7)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb6_bd4 6)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hb6_bd4 7)
  have ha7_eq : ∀ l : Fin 8, ((vecLane a7 l).val : MLDSA.Coeff) =
      g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ :=
    fin8_elim (by rw [hsp2_eq.1]; simpa using ha6_eq 0) (by rw [hsp2_eq.2.1]; simpa using ha6_eq 1)
      (by rw [hsp2_eq.2.2.1]; simpa using hb6_eq 0) (by rw [hsp2_eq.2.2.2.1]; simpa using hb6_eq 1)
      (by rw [hsp2_eq.2.2.2.2.1]; simpa using ha6_eq 4) (by rw [hsp2_eq.2.2.2.2.2.1]; simpa using ha6_eq 5)
      (by rw [hsp2_eq.2.2.2.2.2.2.1]; simpa using hb6_eq 4) (by rw [hsp2_eq.2.2.2.2.2.2.2.1]; simpa using hb6_eq 5)
  have hb7_eq : ∀ l : Fin 8, ((vecLane b7 l).val : MLDSA.Coeff) =
      g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ :=
    fin8_elim (by rw [hsp2_eq.2.2.2.2.2.2.2.2.1]; simpa using ha6_eq 2)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.1]; simpa using ha6_eq 3)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb6_eq 2)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb6_eq 3)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha6_eq 6)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha6_eq 7)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb6_eq 6)
      (by rw [hsp2_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hb6_eq 7)
  -- 6. Stage 5 inverse_butterfly (NTT_INVERSE_LEN_4)
  obtain ⟨L4, hL4, hL4_spec⟩ := avx2_lanes_new_spec 63#usize 4#usize true (by decide) (by decide)
  have hL4' : ml_dsa.ntt.avx2.NTT_INVERSE_LEN_4 = ok L4 := by unfold ml_dsa.ntt.avx2.NTT_INVERSE_LEN_4; exact hL4
  obtain ⟨f2, hf2, hf2_lanes⟩ := avx2_lanes_factor_spec L4 pairIdx hp
  have hf2_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f2.zeta l).val ∧ (vecLane f2.zeta l).val ≤ 4190208 ∧
      (vecLane f2.zeta_qinv l).bv = (vecLane f2.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL4_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf2_lanes l).1, (hf2_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a8, b8, hbf3, hbf3_spec⟩ := avx2_inverse_butterfly_spec a7 b7 f2 (4 * Q_INT)
    (by unfold Q_INT; norm_num) ha7_bd hb7_bd hf2_cond havx havx2
  have ha8_eq : ∀ l : Fin 8, ((vecLane a8 l).val : MLDSA.Coeff) =
      g3 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ := fun l => by
    have hbf := (hbf3_spec l).2.2.2.2.1
    rw [ha7_eq l, hb7_eq l] at hbf
    have hv := vcvioInverseStage_left 5 g2 (2 * pairIdx.val + l.val / 4) (by show _ < 32; omega) (l.val % 4) (by show _ < 4; omega)
    dsimp only at hv
    have h1 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4 := by
      show _ * (2 * 4) + _ = _; omega
    have h2 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + 2 ^ (7 - (5 : Fin 8).val) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4 := by
      show _ * (2 * 4) + 4 + _ = _; omega
    have hv' : g3 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ =
        g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ +
          g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ := by
      simpa only [g3, h1, h2] using hv
    rw [hbf, hv']
  have hb8_eq : ∀ l : Fin 8, ((vecLane b8 l).val : MLDSA.Coeff) =
      g3 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ := fun l => by
    have hbf := (hbf3_spec l).2.2.2.2.2
    have hfz := (hL4_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [↓reduceIte, show (4#usize).val = 4 from rfl, show (63#usize).val = 63 from rfl] at hfz
    rw [(hf2_lanes l).1, hfz, ha7_eq l, hb7_eq l, mul_neg_zeta_r_inv] at hbf
    have hv := vcvioInverseStage_right 5 g2 (2 * pairIdx.val + l.val / 4) (by show _ < 32; omega) (l.val % 4) (by show _ < 4; omega)
    dsimp only at hv
    have h1 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4 := by
      show _ * (2 * 4) + _ = _; omega
    have h2 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + 2 ^ (7 - (5 : Fin 8).val) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4 := by
      show _ * (2 * 4) + 4 + _ = _; omega
    have hz : 2 ^ ((5 : Fin 8).val + 1) - 1 - (2 * pairIdx.val + l.val / 4) = 63 - (pairIdx.val * 2 + l.val / 4) := by
      show 64 - 1 - _ = _; omega
    have hv' : g3 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ =
        vcvioZeta (63 - (pairIdx.val * 2 + l.val / 4)) *
          (g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ -
            g2 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩) := by
      simpa only [g3, h1, h2, hz] using hv
    rw [hbf, hv']
  -- 7. swap_halves -> (mi2, mi3)
  obtain ⟨mi2, mi3, hsw1, hsw1_eq⟩ := avx2_swap_halves_spec a8 b8 havx2
  have hq8 : 8 * Q_INT = 2 * (4 * Q_INT) := by ring
  have ha8_bd8 : ∀ l : Fin 8, -(8 * Q_INT) < (vecLane a8 l).val ∧ (vecLane a8 l).val < 8 * Q_INT := fun l => by
    rw [hq8]; exact ⟨(hbf3_spec l).1, (hbf3_spec l).2.1⟩
  have hb8_bd8 : ∀ l : Fin 8, -(8 * Q_INT) < (vecLane b8 l).val ∧ (vecLane b8 l).val < 8 * Q_INT := fun l =>
    ⟨by have := (hbf3_spec l).2.2.1; omega, by have := (hbf3_spec l).2.2.2.1; omega⟩
  refine ⟨mi2, mi3, ?_, ?_⟩
  · intro γ k
    rw [hsw0, bind_ok_prod, hsp0, bind_ok_prod, hsl0, bind_ok_prod,
        hL1', bind_ok, hf, bind_ok, hbf1, bind_ok_prod,
        hil, bind_ok_prod, hsp1, bind_ok_prod,
        hL2', bind_ok, hf1, bind_ok, hbf2, bind_ok_prod,
        hsp2, bind_ok_prod,
        hL4', bind_ok, hf2, bind_ok, hbf3, bind_ok_prod,
        hsw1, bind_ok_prod]
  · refine fin8_elim
      (by rw [hsw1_eq.1, hsw1_eq.2.2.2.2.2.2.2.2.1]; exact ⟨(ha8_bd8 0).1, (ha8_bd8 0).2, (ha8_bd8 4).1, (ha8_bd8 4).2, by simpa using ha8_eq 0, by simpa using ha8_eq 4⟩)
      (by rw [hsw1_eq.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.1]; exact ⟨(ha8_bd8 1).1, (ha8_bd8 1).2, (ha8_bd8 5).1, (ha8_bd8 5).2, by simpa using ha8_eq 1, by simpa using ha8_eq 5⟩)
      (by rw [hsw1_eq.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(ha8_bd8 2).1, (ha8_bd8 2).2, (ha8_bd8 6).1, (ha8_bd8 6).2, by simpa using ha8_eq 2, by simpa using ha8_eq 6⟩)
      (by rw [hsw1_eq.2.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(ha8_bd8 3).1, (ha8_bd8 3).2, (ha8_bd8 7).1, (ha8_bd8 7).2, by simpa using ha8_eq 3, by simpa using ha8_eq 7⟩)
      (by rw [hsw1_eq.2.2.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hb8_bd8 0).1, (hb8_bd8 0).2, (hb8_bd8 4).1, (hb8_bd8 4).2, by simpa using hb8_eq 0, by simpa using hb8_eq 4⟩)
      (by rw [hsw1_eq.2.2.2.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hb8_bd8 1).1, (hb8_bd8 1).2, (hb8_bd8 5).1, (hb8_bd8 5).2, by simpa using hb8_eq 1, by simpa using hb8_eq 5⟩)
      (by rw [hsw1_eq.2.2.2.2.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hb8_bd8 2).1, (hb8_bd8 2).2, (hb8_bd8 6).1, (hb8_bd8 6).2, by simpa using hb8_eq 2, by simpa using hb8_eq 6⟩)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.1, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ⟨(hb8_bd8 3).1, (hb8_bd8 3).2, (hb8_bd8 7).1, (hb8_bd8 7).2, by simpa using hb8_eq 3, by simpa using hb8_eq 7⟩)

-- ============================================================================
-- Section 6B: Inverse AVX2 NTT — Loop 0 (Stages 7, 6, 5, 4, 3)
-- ============================================================================

private theorem avx2_ntt_inverse_loop0_loop0_spec
    (e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256))
    (j : Usize) (hj : j.val < 4)
    (block : Slice M256) (hblen : block.val.length = 8)
    (g0 : Fin 256 → MLDSA.Coeff)
    (hb_bd : ∀ (m l : Fin 8),
      -Q_INT < (vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val ∧
      (vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val < Q_INT)
    (hb_eq : ∀ (m l : Fin 8),
      ((vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val : MLDSA.Coeff) =
        g0 ⟨64 * j.val + 8 * m.val + l.val, by omega⟩)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∀ (rem : Nat) (p0 : Usize)
      (back : Slice M256 →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
        core.slice.iter.ChunksExactMut M256)
      (x : Array M256 8#usize),
      p0.val + rem = 4 →
      ∃ (x_f : Array M256 8#usize)
        (back_f : Slice M256 → core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256),
        ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0 { start := p0, «end» := 4#usize } back e j block x =
          ok (e.iter, e.count, x_f, back_f) ∧
        (∀ s cem, back_f s cem = back s { e with iter := cem }) ∧
        (∀ (m : Fin 8), m.val < 2 * p0.val →
          x_f.val[m.val]'(by rw [x_f.property]; exact m.isLt) = x.val[m.val]'(by rw [x.property]; exact m.isLt)) ∧
        (∀ (m : Fin 8) (l : Fin 8), 2 * p0.val ≤ m.val →
          -(8 * Q_INT) < (vecLane (x_f.val[m.val]'(by rw [x_f.property]; exact m.isLt)) l).val ∧
          (vecLane (x_f.val[m.val]'(by rw [x_f.property]; exact m.isLt)) l).val < 8 * Q_INT ∧
          ((vecLane (x_f.val[m.val]'(by rw [x_f.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            vcvioInverseStage 5 (vcvioInverseStage 6 (vcvioInverseStage 7 g0))
              ⟨64 * j.val + 8 * m.val + l.val, by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro p0 back x hp0
    refine ⟨x, fun s cem => back s { e with iter := cem }, ?_, fun _ _ => rfl,
      fun _ _ => rfl, fun m _ hge => by omega⟩
    unfold ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0
    apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0.body
    rw [range_next_usize_ge p0 4#usize (by show 4 ≤ p0.val; omega), bind_ok_prod]
  | succ rem ih =>
    intro p0 back x hp0
    have hp0_lt : p0.val < 4 := by omega
    set p1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (p0.val + 1)⟩
    have hp1_val : p1.val = p0.val + 1 := by
      have hlt_nb : p0.val + 1 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      change (BitVec.ofNat System.Platform.numBits (p0.val + 1)).toNat = p0.val + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
    have hnext := range_next_usize_lt p0 4#usize (by show p0.val < 4; omega)
    have hnb := pow2_numBits_gt_1000
    obtain ⟨i, hi, hi_val⟩ := usize_mul_ok 4#usize j (by have : (4#usize).val = 4 := rfl; rw [this]; omega)
    have hi_val' : i.val = 4 * j.val := by have h4 : (4#usize).val = 4 := rfl; rw [h4] at hi_val; exact hi_val
    obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok i p0 (by omega)
    have hi1_val' : i1.val = 4 * j.val + p0.val := by omega
    obtain ⟨i2, hi2, hi2_val⟩ := usize_mul_ok 2#usize p0 (by have : (2#usize).val = 2 := rfl; rw [this]; omega)
    have hi2_val' : i2.val = 2 * p0.val := by have h2 : (2#usize).val = 2 := rfl; rw [h2] at hi2_val; exact hi2_val
    set mi := block.val[i2.val]'(by omega)
    have hmi : Slice.index_usize block i2 = ok mi := slice8_index_ok block i2 hblen (by omega)
    obtain ⟨i3, hi3, hi3_val⟩ := usize_add_ok i2 1#usize (by have : (1#usize).val = 1 := rfl; rw [this]; omega)
    have hi3_val' : i3.val = 2 * p0.val + 1 := by have h1 : (1#usize).val = 1 := rfl; rw [h1] at hi3_val; omega
    set mi1 := block.val[i3.val]'(by omega)
    have hmi1 : Slice.index_usize block i3 = ok mi1 := slice8_index_ok block i3 hblen (by omega)
    have hmi_bd' : ∀ l : Fin 8, -Q_INT < (vecLane mi l).val ∧ (vecLane mi l).val < Q_INT := fun l =>
      hb_bd ⟨i2.val, by omega⟩ l
    have hmi1_bd' : ∀ l : Fin 8, -Q_INT < (vecLane mi1 l).val ∧ (vecLane mi1 l).val < Q_INT := fun l =>
      hb_bd ⟨i3.val, by omega⟩ l
    have hmi_eq' : ∀ l : Fin 8, ((vecLane mi l).val : MLDSA.Coeff) = g0 ⟨16 * i1.val + l.val, by omega⟩ := fun l => by
      have h := hb_eq ⟨i2.val, by omega⟩ l; dsimp only at h
      have hidx : 64 * j.val + 8 * i2.val + l.val = 16 * i1.val + l.val := by omega
      simpa only [hidx] using h
    have hmi1_eq' : ∀ l : Fin 8, ((vecLane mi1 l).val : MLDSA.Coeff) = g0 ⟨16 * i1.val + 8 + l.val, by omega⟩ := fun l => by
      have h := hb_eq ⟨i3.val, by omega⟩ l; dsimp only at h
      have hidx : 64 * j.val + 8 * i3.val + l.val = 16 * i1.val + 8 + l.val := by omega
      simpa only [hidx] using h
    obtain ⟨mi2, mi3, hpair, hpair_spec⟩ := avx2_ntt_inverse_pair_spec mi mi1 i1 (by omega) g0
      hmi_bd' hmi1_bd' hmi_eq' hmi1_eq' havx havx2
    obtain ⟨_, x0_back, hx0_idx, hx0_back⟩ := array8_index_mut_ok x i2 (by omega)
    set x1 := x0_back mi2
    obtain ⟨_, x1_back, hx1_idx, hx1_back⟩ := array8_index_mut_ok x1 i3 (by omega)
    set x2 := x1_back mi3
    set back' : Slice M256 →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
        core.slice.iter.ChunksExactMut M256 :=
      fun s e1 => let ⟨cem, _⟩ := e1; back s { e with iter := cem }
    set it1 : core.ops.range.Range Usize := { start := p1, «end» := 4#usize }
    obtain ⟨x_f, back_f, hrec, hbf_back, hbf_lt, hbf_ge⟩ := ih p1 back' x2 (by omega)
    refine ⟨x_f, back_f, ?_, fun s cem => by rw [hbf_back], ?_, ?_⟩
    · unfold ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0
      apply loop_step_cont (a' := (it1, back', x2))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0.body
        rw [hnext, bind_ok_prod]; dsimp only
        rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hmi, bind_ok, hi3, bind_ok, hmi1, bind_ok]
        rw [hpair]
        rw [hx0_idx, bind_ok_prod, bind_ok, hx1_idx, bind_ok_prod]
      · exact hrec
    · intro m hm
      rw [hbf_lt m (by omega)]
      have hne1 : i3.val ≠ m.val := by omega
      have hne0 : i2.val ≠ m.val := by omega
      simp only [x2, hx1_back, x1, hx0_back, List.getElem_set_ne hne1, List.getElem_set_ne hne0]
    · intro m l hge
      by_cases hm2 : 2 * p1.val ≤ m.val
      · exact hbf_ge m l hm2
      · rw [hbf_lt m (by omega)]
        by_cases heq1 : m.val = i3.val
        · have hget : x2.val[m.val]'(by rw [x2.property]; exact m.isLt) = mi3 := by
            simp only [x2, hx1_back, heq1, List.getElem_set_self]
          rw [hget]
          have h := hpair_spec l
          have hidx : 16 * i1.val + 8 + l.val = 64 * j.val + 8 * m.val + l.val := by omega
          exact ⟨h.2.2.1, h.2.2.2.1, by simpa only [hidx] using h.2.2.2.2.2⟩
        · have heq0 : m.val = i2.val := by omega
          have hne1 : i3.val ≠ m.val := Ne.symm heq1
          have hget : x2.val[m.val]'(by rw [x2.property]; exact m.isLt) = mi2 := by
            have h1 : x2.val = x1.val.set i3.val mi3 := hx1_back mi3
            have h0 : x1.val = x.val.set i2.val mi2 := hx0_back mi2
            simp only [h1, h0]
            rw [List.getElem_set_ne hne1]
            simp only [heq0, List.getElem_set_self]
          rw [hget]
          have h := hpair_spec l
          have hidx : 16 * i1.val + l.val = 64 * j.val + 8 * m.val + l.val := by omega
          exact ⟨h.1, h.2.1, by simpa only [hidx] using h.2.2.2.2.1⟩

private theorem avx2_ntt_inverse_loop0_spec
    (v0 : Array M256 32#usize)
    (g0 : Fin 256 → MLDSA.Coeff)
    (hv0_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT < (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val ∧
      (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val < Q_INT)
    (hv0_eq : ∀ i : Fin 256, vec32Coeffs v0 i = g0 i)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ (cem_f : core.slice.iter.ChunksExactMut M256)
      (hflen : cem_f.slice.val.length = 32),
      ml_dsa.ntt.avx2.ntt_inverse_loop0 (fun cem1 => cem1)
        { slice := Slice.from v0.val (by rw [v0.property]; scalar_tac), chunk_size := 8, i := 0 } 0#usize =
        ok cem_f ∧
      (∀ (blk : Fin 32) (l : Fin 8),
        -(32 * Q_INT) < (vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val ∧
        (vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val < 32 * Q_INT ∧
        ((vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val : MLDSA.Coeff) =
          vcvioInverseStage 3 (vcvioInverseStage 4 (vcvioInverseStage 5
            (vcvioInverseStage 6 (vcvioInverseStage 7 g0)))) ⟨8 * blk.val + l.val, by omega⟩) := by
  set g3 := vcvioInverseStage 5 (vcvioInverseStage 6 (vcvioInverseStage 7 g0))
  set g4 := vcvioInverseStage 4 g3
  set g5 := vcvioInverseStage 3 g4
  set s0 : Slice M256 := Slice.from v0.val (by rw [v0.property]; scalar_tac)
  have hs0_len : s0.val.length = 32 := by simp [s0, v0.property]
  have hloop : ∀ (rem : Nat) (j0 : Usize)
      (back : core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256),
      j0.val + rem = 4 →
      (∀ (cem : core.slice.iter.ChunksExactMut M256) (hclen : cem.slice.val.length = 32),
        (∀ (blk : Fin 32) (l : Fin 8), 8 * j0.val ≤ blk.val →
          -(32 * Q_INT) < (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val ∧
          (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val < 32 * Q_INT ∧
          ((vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val : MLDSA.Coeff) = g5 ⟨8 * blk.val + l.val, by omega⟩) →
        ∃ (hbl : (back cem).slice.val.length = 32),
          ∀ (blk : Fin 32) (l : Fin 8),
            -(32 * Q_INT) < (vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val ∧
            (vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val < 32 * Q_INT ∧
            ((vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val : MLDSA.Coeff) = g5 ⟨8 * blk.val + l.val, by omega⟩) →
      ∃ (cem_f : core.slice.iter.ChunksExactMut M256)
        (hflen : cem_f.slice.val.length = 32),
        ml_dsa.ntt.avx2.ntt_inverse_loop0 back
          { slice := s0, chunk_size := 8, i := 8 * j0.val } j0 = ok cem_f ∧
        (∀ (blk : Fin 32) (l : Fin 8),
          -(32 * Q_INT) < (vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val ∧
          (vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val < 32 * Q_INT ∧
          ((vecLane (cem_f.slice.val[blk.val]'(by rw [hflen]; exact blk.isLt)) l).val : MLDSA.Coeff) = g5 ⟨8 * blk.val + l.val, by omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro j0 back hj0 hback
      have hge : ¬(8 * j0.val + 8 ≤ s0.val.length) := by rw [hs0_len]; omega
      set cem0 : core.slice.iter.ChunksExactMut M256 := { slice := s0, chunk_size := 8, i := 8 * j0.val }
      obtain ⟨hbl, hres⟩ := hback cem0 hs0_len (fun blk _ h => by omega)
      refine ⟨back cem0, hbl, ?_, hres⟩
      unfold ml_dsa.ntt.avx2.ntt_inverse_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop0.body
      unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
      simp only [cem0, hge, ↓reduceIte, bind_ok_prod3]
    | succ rem ih =>
      intro j0 back hj0 hback
      have hj0_lt : j0.val < 4 := by omega
      have hle : 8 * j0.val + 8 ≤ s0.val.length := by rw [hs0_len]; omega
      set j1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (j0.val + 1)⟩
      have hj1_val : j1.val = j0.val + 1 := by
        have hlt_nb : j0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (j0.val + 1)).toNat = j0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      set cem0 : core.slice.iter.ChunksExactMut M256 := { slice := s0, chunk_size := 8, i := 8 * j0.val }
      set cem1 : core.slice.iter.ChunksExactMut M256 := { slice := s0, chunk_size := 8, i := 8 * j0.val + 8 }
      set block : Slice M256 := Slice.from ((s0.val.drop (8 * j0.val)).take 8) (by
        have h1 : ((s0.val.drop (8 * j0.val)).take 8).length ≤ s0.val.length := by simp
        exact Nat.le_trans h1 s0.property)
      have hblen : block.val.length = 8 := by
        simp only [block, Slice.from_val, List.length_take, List.length_drop, hs0_len]; omega
      have hb_get : ∀ m : Fin 8,
          block.val[m.val]'(by rw [hblen]; exact m.isLt) =
            v0.val[8 * j0.val + m.val]'(by rw [v0.property]; show 8 * j0.val + m.val < 32; omega) := fun m => by
        have hbv : block.val = (s0.val.drop (8 * j0.val)).take 8 := Slice.from_val _ _
        have hsv : s0.val = v0.val := Slice.from_val _ _
        simp only [hbv, hsv, List.getElem_take, List.getElem_drop]
      have hb_bd : ∀ (m l : Fin 8),
          -Q_INT < (vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val ∧
          (vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val < Q_INT := fun m l => by
        rw [hb_get m]; exact hv0_bd ⟨8 * j0.val + m.val, by omega⟩ l
      have hb_eq : ∀ (m l : Fin 8),
          ((vecLane (block.val[m.val]'(by rw [hblen]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g0 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l => by
        rw [hb_get m, ← hv0_eq ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩]
        have hidx : 64 * j0.val + 8 * m.val + l.val = 8 * (8 * j0.val + m.val) + l.val := by omega
        simp only [hidx, vec32Coeffs_blk v0 ⟨8 * j0.val + m.val, by omega⟩ l]
      -- set1_epi32 0
      have hset0_ex : ∃ z0 : M256, CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 0#i32 = ok z0 :=
        ⟨{ bits := CoreArch.Raw.X86.mm256_set1_epi32 0#32 },
         by unfold CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 TargetFeature.require; simp [havx]⟩
      obtain ⟨z0, hset0⟩ := hset0_ex
      set x0 : Array M256 8#usize := Array.repeat 8#usize z0
      set e1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) :=
        { iter := cem1, count := j1 }
      set next_back : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
          Option (Usize × Slice M256) →
          core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) :=
        fun e' o =>
          match o with
          | none => e'
          | some (_, s') =>
            let cur := e'.iter.slice.val
            let updated := cur.take (8 * j0.val) ++ s'.val ++ cur.drop (8 * j0.val + 8)
            if hlen : updated.length ≤ Usize.max then
              { e' with iter := { e'.iter with slice := Slice.from updated hlen } }
            else e'
      -- Stages 7, 6, 5 via ntt_inverse_loop0_loop0
      obtain ⟨x1, back1, hinner, hback1_eq, _, hx1_spec⟩ :=
        avx2_ntt_inverse_loop0_loop0_spec e1 j0 hj0_lt block hblen g0 hb_bd hb_eq havx havx2
          4 0#usize (fun s e' => (next_back e' (some (j0, s))).iter) x0 (by decide)
      have hx1_bd : ∀ (m l : Fin 8),
          -(8 * Q_INT) < (vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val ∧
          (vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val < 8 * Q_INT := fun m l =>
        ⟨(hx1_spec m l (Nat.zero_le _)).1, (hx1_spec m l (Nat.zero_le _)).2.1⟩
      have hx1_g3 : ∀ (m l : Fin 8),
          ((vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g3 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l =>
        (hx1_spec m l (Nat.zero_le _)).2.2
      have hnb := pow2_numBits_gt_1000
      -- Stage 4: ntt_inverse_layer x1 16 (4*j0)
      obtain ⟨i2, hi2, hi2_val⟩ := usize_mul_ok 4#usize j0 (by have : (4#usize).val = 4 := rfl; rw [this]; omega)
      have hi2_val' : i2.val = 4 * j0.val := by have h4 : (4#usize).val = 4 := rfl; rw [h4] at hi2_val; exact hi2_val
      obtain ⟨x2, hx2, hx2_bd, hx2_eq⟩ := avx2_ntt_inverse_layer_spec x1 16#usize i2 (8 * Q_INT)
        (by decide) (by decide) (by show i2.val + 3 < 16; omega)
        (by unfold Q_INT; norm_num) (by unfold Q_INT; norm_num) hx1_bd havx havx2
      have hx2_bd16 : ∀ (m l : Fin 8),
          -(16 * Q_INT) < (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val ∧
          (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val < 16 * Q_INT := fun m l => by
        have h := hx2_bd m l; exact ⟨by omega, by omega⟩
      have hx2_g4 : ∀ (m l : Fin 8),
          ((vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l => by
        set blk : Fin 4 := ⟨m.val / 2, by omega⟩
        by_cases hev : m.val % 2 = 0
        · have hm_eq : 2 * blk.val = m.val := by simp [blk]; omega
          have h := (hx2_eq blk l).1
          simp only [hm_eq] at h
          rw [h, hx1_g3 m l, hx1_g3 ⟨m.val + 1, by omega⟩ l]
          have hv := vcvioInverseStage_left 4 g3 (4 * j0.val + blk.val) (by show _ < 16; omega) l.val (by show _ < 8; omega)
          dsimp only at hv
          have h1 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + l.val =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 8) + _ = _; simp [blk]; omega
          have h2 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + 2 ^ (7 - (4 : Fin 8).val) + l.val =
              64 * j0.val + 8 * (m.val + 1) + l.val := by show _ * (2 * 8) + 8 + _ = _; simp [blk]; omega
          have hv' : g4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              g3 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ + g3 ⟨64 * j0.val + 8 * (m.val + 1) + l.val, by omega⟩ := by
            simpa only [g4, h1, h2] using hv
          rw [hv']
        · have hm_eq : 2 * blk.val + 1 = m.val := by simp [blk]; omega
          have hm_lo : 2 * blk.val = m.val - 1 := by simp [blk]; omega
          have h := (hx2_eq blk l).2
          simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx1_g3 ⟨m.val - 1, by omega⟩ l, hx1_g3 m l]
          have hv := vcvioInverseStage_right 4 g3 (4 * j0.val + blk.val) (by show _ < 16; omega) l.val (by show _ < 8; omega)
          dsimp only at hv
          have h1 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + l.val =
              64 * j0.val + 8 * (m.val - 1) + l.val := by show _ * (2 * 8) + _ = _; simp [blk]; omega
          have h2 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + 2 ^ (7 - (4 : Fin 8).val) + l.val =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 8) + 8 + _ = _; simp [blk]; omega
          have hz : 2 ^ ((4 : Fin 8).val + 1) - 1 - (4 * j0.val + blk.val) = 2 * (16#usize).val - 1 - (i2.val + blk.val) := by
            have h16 : (16#usize).val = 16 := rfl; rw [h16]; show 32 - 1 - _ = _; omega
          have hv' : g4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              vcvioZeta (2 * (16#usize).val - 1 - (i2.val + blk.val)) *
                (g3 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ - g3 ⟨64 * j0.val + 8 * (m.val - 1) + l.val, by omega⟩) := by
            simpa only [g4, h1, h2, hz] using hv
          rw [hv']
      -- Stage 3: ntt_inverse_layer_1 x2 8 (2*j0)
      obtain ⟨i3, hi3, hi3_val⟩ := usize_mul_ok 2#usize j0 (by have : (2#usize).val = 2 := rfl; rw [this]; omega)
      have hi3_val' : i3.val = 2 * j0.val := by have h2 : (2#usize).val = 2 := rfl; rw [h2] at hi3_val; exact hi3_val
      obtain ⟨x3, hx3, hx3_bd, hx3_eq⟩ := avx2_ntt_inverse_layer_1_spec x2 8#usize i3 (16 * Q_INT)
        (by decide) (by decide) (by show i3.val + 1 < 8; omega)
        (by unfold Q_INT; norm_num) (by unfold Q_INT; norm_num) hx2_bd16 havx havx2
      have hx3_bd32 : ∀ (m l : Fin 8),
          -(32 * Q_INT) < (vecLane (x3.val[m.val]'(by rw [x3.property]; exact m.isLt)) l).val ∧
          (vecLane (x3.val[m.val]'(by rw [x3.property]; exact m.isLt)) l).val < 32 * Q_INT := fun m l => by
        have h := hx3_bd m l; exact ⟨by omega, by omega⟩
      have hx3_g5 : ∀ (m l : Fin 8),
          ((vecLane (x3.val[m.val]'(by rw [x3.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l => by
        set blk : Fin 2 := ⟨m.val / 4, by omega⟩
        by_cases hrem : m.val % 4 < 2
        · have hm_eq : 4 * blk.val + m.val % 4 = m.val := by simp [blk]; omega
          have h := (hx3_eq blk ⟨m.val % 4, hrem⟩ l).1
          dsimp only at h; simp only [hm_eq] at h
          rw [h, hx2_g4 m l, hx2_g4 ⟨m.val + 2, by omega⟩ l]
          have hv := vcvioInverseStage_left 3 g4 (2 * j0.val + blk.val) (by show _ < 8; omega) (8 * (m.val % 4) + l.val) (by show _ < 16; omega)
          dsimp only at hv
          have h1 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + (8 * (m.val % 4) + l.val) =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 16) + _ = _; simp [blk]; omega
          have h2 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + 2 ^ (7 - (3 : Fin 8).val) + (8 * (m.val % 4) + l.val) =
              64 * j0.val + 8 * (m.val + 2) + l.val := by show _ * (2 * 16) + 16 + _ = _; simp [blk]; omega
          have hv' : g5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              g4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ + g4 ⟨64 * j0.val + 8 * (m.val + 2) + l.val, by omega⟩ := by
            simpa only [g5, h1, h2] using hv
          rw [hv']
        · have hm_eq : 4 * blk.val + (m.val % 4 - 2) + 2 = m.val := by simp [blk]; omega
          have hm_lo : 4 * blk.val + (m.val % 4 - 2) = m.val - 2 := by simp [blk]; omega
          have h := (hx3_eq blk ⟨m.val % 4 - 2, by omega⟩ l).2
          dsimp only at h; simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx2_g4 ⟨m.val - 2, by omega⟩ l, hx2_g4 m l]
          have hv := vcvioInverseStage_right 3 g4 (2 * j0.val + blk.val) (by show _ < 8; omega) (8 * (m.val % 4 - 2) + l.val) (by show _ < 16; omega)
          dsimp only at hv
          have h1 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + (8 * (m.val % 4 - 2) + l.val) =
              64 * j0.val + 8 * (m.val - 2) + l.val := by show _ * (2 * 16) + _ = _; simp [blk]; omega
          have h2 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + 2 ^ (7 - (3 : Fin 8).val) + (8 * (m.val % 4 - 2) + l.val) =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 16) + 16 + _ = _; simp [blk]; omega
          have hz : 2 ^ ((3 : Fin 8).val + 1) - 1 - (2 * j0.val + blk.val) = 2 * (8#usize).val - 1 - (i3.val + blk.val) := by
            have h8 : (8#usize).val = 8 := rfl; rw [h8]; show 16 - 1 - _ = _; omega
          have hv' : g5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              vcvioZeta (2 * (8#usize).val - 1 - (i3.val + blk.val)) *
                (g4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ - g4 ⟨64 * j0.val + 8 * (m.val - 2) + l.val, by omega⟩) := by
            simpa only [g5, h1, h2, hz] using hv
          rw [hv']
      -- slice_copy_from_slice block (Array.to_slice x3)
      have hcopy : Aeneas.Std.Mono.slice_copy_from_slice block (Array.to_slice x3) = ok (Array.to_slice x3) := by
        unfold Aeneas.Std.Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
        have hlen_eq : block.val.length = (Array.to_slice x3).val.length := by
          simp [hblen, Array.to_slice, x3.property]
        simp [hlen_eq]
      set block1 := Array.to_slice x3
      have hb1_len : block1.val.length = 8 := by simp [block1, Array.to_slice, x3.property]
      set back_next : core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256 :=
        fun cem2 => back (back1 block1 cem2)
      have hback_next : ∀ (cem : core.slice.iter.ChunksExactMut M256) (hclen : cem.slice.val.length = 32),
          (∀ (blk : Fin 32) (l : Fin 8), 8 * j1.val ≤ blk.val →
            -(32 * Q_INT) < (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val ∧
            (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val < 32 * Q_INT ∧
            ((vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val : MLDSA.Coeff) = g5 ⟨8 * blk.val + l.val, by omega⟩) →
          ∃ (hbl : (back_next cem).slice.val.length = 32),
            ∀ (blk : Fin 32) (l : Fin 8),
              -(32 * Q_INT) < (vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val ∧
              (vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val < 32 * Q_INT ∧
              ((vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val : MLDSA.Coeff) = g5 ⟨8 * blk.val + l.val, by omega⟩ := by
        intro cem hclen hc_spec
        have hulen : (cem.slice.val.take (8 * j0.val) ++ block1.val ++ cem.slice.val.drop (8 * j0.val + 8)).length = 32 := by
          simp [hclen, hb1_len]; omega
        have hle_max : (cem.slice.val.take (8 * j0.val) ++ block1.val ++ cem.slice.val.drop (8 * j0.val + 8)).length ≤ Usize.max := by
          rw [hulen]; scalar_tac
        have hslice_eq : (back1 block1 cem).slice.val =
            cem.slice.val.take (8 * j0.val) ++ block1.val ++ cem.slice.val.drop (8 * j0.val + 8) := by
          rw [hback1_eq]; dsimp only [next_back]
          rw [dif_pos hle_max]
          simp only [Slice.from_val]
        have hlen1 : (back1 block1 cem).slice.val.length = 32 := by rw [hslice_eq, hulen]
        apply hback (back1 block1 cem) hlen1
        intro blk l hge
        simp only [hslice_eq]
        by_cases hlt_hi : blk.val < 8 * j0.val + 8
        · have h_elt : (cem.slice.val.take (8 * j0.val) ++ block1.val ++ cem.slice.val.drop (8 * j0.val + 8))[blk.val]'(by omega) =
              block1.val[blk.val - 8 * j0.val]'(by omega) := by
            have hmin : min (8 * j0.val) 32 = 8 * j0.val := Nat.min_eq_left (by omega)
            have hlt_a : blk.val < (cem.slice.val.take (8 * j0.val) ++ block1.val).length := by
              simp only [List.length_append, List.length_take, hclen, hb1_len, hmin]; omega
            have hle_b : (cem.slice.val.take (8 * j0.val)).length ≤ blk.val := by
              simp only [List.length_take, hclen, hmin]; omega
            rw [List.getElem_append_left hlt_a, List.getElem_append_right hle_b]
            simp only [List.length_take, hclen, hmin]
          have hb1_val : block1.val = x3.val := by simp [block1, Array.to_slice]
          simp only [h_elt]; simp only [hb1_val]
          have hbd := hx3_bd32 ⟨blk.val - 8 * j0.val, by omega⟩ l
          have hg5 := hx3_g5 ⟨blk.val - 8 * j0.val, by omega⟩ l
          dsimp only at hbd hg5
          have hidx : 64 * j0.val + 8 * (blk.val - 8 * j0.val) + l.val = 8 * blk.val + l.val := by omega
          exact ⟨hbd.1, hbd.2, by simpa only [hidx] using hg5⟩
        · have h_elt : (cem.slice.val.take (8 * j0.val) ++ block1.val ++ cem.slice.val.drop (8 * j0.val + 8))[blk.val]'(by omega) =
              cem.slice.val[blk.val]'(by omega) := by
            have hmin : min (8 * j0.val) 32 = 8 * j0.val := Nat.min_eq_left (by omega)
            have hle_a : (cem.slice.val.take (8 * j0.val) ++ block1.val).length ≤ blk.val := by
              simp only [List.length_append, List.length_take, hclen, hb1_len, hmin]; omega
            rw [List.getElem_append_right hle_a, List.getElem_drop]
            congr 1; simp only [List.length_append, List.length_take, hclen, hb1_len, hmin]; omega
          simp only [h_elt]
          exact hc_spec blk l (by omega)
      have hcem1_eq : cem1 = { slice := s0, chunk_size := 8, i := 8 * j1.val } := by
        have h8j : 8 * j0.val + 8 = 8 * j1.val := by omega
        simp only [cem1, h8j]
      obtain ⟨cem_f, hflen, hrec, hspec⟩ := ih j1 back_next (by omega) hback_next
      refine ⟨cem_f, hflen, ?_, hspec⟩
      unfold ml_dsa.ntt.avx2.ntt_inverse_loop0
      apply loop_step_cont (a' := (back_next, cem1, j1))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop0.body
        have hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
            { iter := cem0, count := j0 } = ok (some (j0, block), e1, next_back) := by
          unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
          dsimp only [cem0, block, e1, cem1, j1, next_back]
          rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
          congr 1; congr 1; congr 1
          funext e' o; cases o with | none => rfl | some p => cases p; rfl
        rw [hnext, bind_ok_prod3]; dsimp only
        change (do let mi ← CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 0#i32
                   let x := Array.repeat 8#usize mi
                   let iter ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 4#usize }
                   let (cem1_1, i1_1, x1_1, back1_1) ← ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0 iter
                     (fun s e' => (next_back e' (some (j0, s))).iter) e1 j0 block x
                   let i2_1 ← 4#usize * j0
                   let x2_1 ← ml_dsa.ntt.avx2.ntt_inverse_layer x1_1 16#usize i2_1
                   let i3_1 ← 2#usize * j0
                   let x3_1 ← ml_dsa.ntt.avx2.ntt_inverse_layer_1 x2_1 8#usize i3_1
                   let s ← lift (Array.to_slice x3_1)
                   let block1_1 ← Aeneas.Std.Mono.slice_copy_from_slice block s
                   ok (cont (fun cem2 => back (back1_1 block1_1 cem2), cem1_1, i1_1))) = _
        unfold Aeneas.Std.Mono.range_into_iter lift
        simp only [hset0, bind_tc_ok]
        have hinner' : ml_dsa.ntt.avx2.ntt_inverse_loop0_loop0 { start := 0#usize, «end» := 4#usize }
            (fun s e' => (next_back e' (some (j0, s))).iter) e1 j0 block (Array.repeat 8#usize z0) =
            ok (e1.iter, e1.count, x1, back1) := hinner
        simp only [hinner', hi2, hx2, hi3, hx3, bind_tc_ok]
        rw [hcopy]; simp only [bind_tc_ok]; rfl
      · rw [hcem1_eq]; exact hrec
  exact hloop 4 0#usize (fun cem1 => cem1) (by decide) (fun cem hclen hc => ⟨hclen, fun blk l => hc blk l (Nat.zero_le _)⟩)

-- ============================================================================
-- Section 6C: Inverse AVX2 NTT — Loop 1 (Stages 2, 1, 0 + INVERSE_256 scale)
-- ============================================================================

private theorem avx2_ntt_inverse_loop1_loop0_spec
    (scale : ml_dsa.ntt.avx2.Factor) (offset : Usize) (hoff : offset.val < 4)
    (x3 : Array M256 8#usize)
    (hscale : ∀ l : Fin 8,
      -4190208 ≤ (vecLane scale.zeta l).val ∧ (vecLane scale.zeta l).val ≤ 4190208 ∧
      (vecLane scale.zeta_qinv l).bv = (vecLane scale.zeta l).bv * QINV_I32.bv ∧
      ((vecLane scale.zeta l).val : MLDSA.Coeff) = MLDSA.Concrete.nInv * R_ZMOD)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∀ (rem : Nat) (m0 : Usize) (v0 : Array M256 32#usize),
      m0.val + rem = 8 →
      ∃ v1 : Array M256 32#usize,
        ml_dsa.ntt.avx2.ntt_inverse_loop1_loop0
          { iter := { rem := x3.val.drop m0.val }, count := m0 } v0 scale offset = ok v1 ∧
        (∀ blk : Fin 32, ¬(blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4) →
          v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) =
            v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) ∧
        (∀ (blk : Fin 32) (l : Fin 8), blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4 →
          -Q_INT < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
          (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < Q_INT ∧
          ((vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val : MLDSA.Coeff) =
            MLDSA.Concrete.nInv *
              ((vecLane (x3.val[blk.val / 4]'(by rw [x3.property]; show blk.val / 4 < 8; omega)) l).val : MLDSA.Coeff)) := by
  intro rem
  induction rem with
  | zero =>
    intro m0 v0 hm0
    have hdrop : x3.val.drop m0.val = [] := List.drop_eq_nil_iff.mpr (by rw [x3.property]; show 8 ≤ m0.val; omega)
    refine ⟨v0, ?_, fun _ _ => rfl, fun blk _ hc => by omega⟩
    unfold ml_dsa.ntt.avx2.ntt_inverse_loop1_loop0
    apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop1_loop0.body
    unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
    simp [hdrop]
  | succ rem ih =>
    intro m0 v0 hm0
    have hm_lt : m0.val < 8 := by omega
    have hdrop : x3.val.drop m0.val = (x3.val[m0.val]'(by rw [x3.property]; exact hm_lt)) :: x3.val.drop (m0.val + 1) :=
      List.drop_eq_getElem_cons (by rw [x3.property]; exact hm_lt)
    set xm := x3.val[m0.val]'(by rw [x3.property]; exact hm_lt)
    set m1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (m0.val + 1)⟩
    have hm1_val : m1.val = m0.val + 1 := by
      have hlt_nb : m0.val + 1 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      change (BitVec.ofNat System.Platform.numBits (m0.val + 1)).toNat = m0.val + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
    obtain ⟨mi, hmi, hmi_spec⟩ := avx2_multiply_spec xm scale havx havx2
      (fun l => ⟨(hscale l).1, (hscale l).2.1, (hscale l).2.2.1⟩)
    have hnb := pow2_numBits_gt_1000
    obtain ⟨i, hi, hi_val⟩ := usize_mul_ok 4#usize m0 (by have : (4#usize).val = 4 := rfl; rw [this]; omega)
    have hi_val' : i.val = 4 * m0.val := by have h4 : (4#usize).val = 4 := rfl; rw [h4] at hi_val; exact hi_val
    obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok offset i (by omega)
    have hi1_val' : i1.val = offset.val + 4 * m0.val := by omega
    obtain ⟨_, v_back, hv_idx, hv_back⟩ := array32_index_mut_ok v0 i1 (by omega)
    set v_next := v_back mi
    obtain ⟨vf, hvf, hvf_ne, hvf_eq⟩ := ih m1 v_next (by omega)
    refine ⟨vf, ?_, ?_, ?_⟩
    · unfold ml_dsa.ntt.avx2.ntt_inverse_loop1_loop0
      set st : core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter :=
        { iter := { rem := x3.val.drop (m0.val + 1) }, count := m1 }
      apply loop_step_cont (a' := (st, v_next))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop1_loop0.body
        have hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
            { iter := { rem := x3.val.drop m0.val }, count := m0 } = ok (some (m0, xm), st) := by
          unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
          rw [hdrop]
        rw [hnext, bind_ok_prod]; dsimp only
        change (do let mi_1 ← ml_dsa.ntt.avx2.multiply xm scale
                   let i_1 ← 4#usize * m0
                   let i1_1 ← offset + i_1
                   let (_, b) ← Array.index_mut_usize v0 i1_1
                   ok (cont (st, b mi_1))) = _
        simp only [hmi, hi, hi1, hv_idx, bind_tc_ok]; rfl
      · simp only [st, ← hm1_val]; exact hvf
    · intro blk hne
      rw [hvf_ne blk (by intro h; exact hne ⟨h.1, by omega⟩)]
      have hne_i1 : i1.val ≠ blk.val := by omega
      simp only [v_next, hv_back, List.getElem_set_ne hne_i1]
    · intro blk l hc
      by_cases hm1 : m1.val ≤ blk.val / 4
      · exact hvf_eq blk l ⟨hc.1, hm1⟩
      · have heq : blk.val = i1.val := by omega
        have hdiv : blk.val / 4 = m0.val := by omega
        rw [hvf_ne blk (by intro h; exact hm1 h.2)]
        have hget : v_next.val[blk.val]'(by rw [v_next.property]; exact blk.isLt) = mi := by
          simp only [v_next, hv_back, heq, List.getElem_set_self]
        rw [hget]
        have hs := hmi_spec l
        refine ⟨hs.1, hs.2.1, ?_⟩
        rw [hs.2.2, (hscale l).2.2.2, mul_r_inv]
        simp only [xm, hdiv]

private theorem avx2_ntt_inverse_loop1_spec
    (v0 : Array M256 32#usize)
    (scale : ml_dsa.ntt.avx2.Factor)
    (g5 : Fin 256 → MLDSA.Coeff)
    (hv0_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -(32 * Q_INT) < (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val ∧
      (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val < 32 * Q_INT)
    (hv0_eq : ∀ i : Fin 256, vec32Coeffs v0 i = g5 i)
    (hscale : ∀ l : Fin 8,
      -4190208 ≤ (vecLane scale.zeta l).val ∧ (vecLane scale.zeta l).val ≤ 4190208 ∧
      (vecLane scale.zeta_qinv l).bv = (vecLane scale.zeta l).bv * QINV_I32.bv ∧
      ((vecLane scale.zeta l).val : MLDSA.Coeff) = MLDSA.Concrete.nInv * R_ZMOD)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ v1 : Array M256 32#usize,
      ml_dsa.ntt.avx2.ntt_inverse_loop1 { start := 0#usize, «end» := 4#usize } v0 scale = ok v1 ∧
      (∀ (blk : Fin 32) (l : Fin 8),
        -Q_INT < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
        (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < Q_INT) ∧
      (∀ i : Fin 256,
        vec32Coeffs v1 i =
          MLDSA.Concrete.nInv * vcvioInverseStage 0 (vcvioInverseStage 1 (vcvioInverseStage 2 g5)) i) := by
  set g6 := vcvioInverseStage 2 g5
  set g7 := vcvioInverseStage 1 g6
  set g8 := vcvioInverseStage 0 g7
  have hloop : ∀ (rem : Nat) (off0 : Usize) (v : Array M256 32#usize),
      off0.val + rem = 4 →
      (∀ (blk : Fin 32), off0.val ≤ blk.val % 4 →
        v.val[blk.val]'(by rw [v.property]; exact blk.isLt) =
          v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) →
      (∀ (blk : Fin 32) (l : Fin 8), blk.val % 4 < off0.val →
        -Q_INT < (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val ∧
        (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val < Q_INT ∧
        vec32Coeffs v ⟨8 * blk.val + l.val, by omega⟩ = MLDSA.Concrete.nInv * g8 ⟨8 * blk.val + l.val, by omega⟩) →
      ∃ vf : Array M256 32#usize,
        ml_dsa.ntt.avx2.ntt_inverse_loop1 { start := off0, «end» := 4#usize } v scale = ok vf ∧
        (∀ (blk : Fin 32) (l : Fin 8),
          -Q_INT < (vecLane (vf.val[blk.val]'(by rw [vf.property]; exact blk.isLt)) l).val ∧
          (vecLane (vf.val[blk.val]'(by rw [vf.property]; exact blk.isLt)) l).val < Q_INT ∧
          vec32Coeffs vf ⟨8 * blk.val + l.val, by omega⟩ = MLDSA.Concrete.nInv * g8 ⟨8 * blk.val + l.val, by omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro off0 v hoff _ hdone
      refine ⟨v, ?_, fun blk l => hdone blk l (by omega)⟩
      unfold ml_dsa.ntt.avx2.ntt_inverse_loop1
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop1.body
      rw [range_next_usize_ge off0 4#usize (by show 4 ≤ off0.val; omega), bind_ok_prod]
    | succ rem ih =>
      intro off0 v hoff huntouched hdone
      have hoff_lt : off0.val < 4 := by omega
      set off1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (off0.val + 1)⟩
      have hoff1_val : off1.val = off0.val + 1 := by
        have hlt_nb : off0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (off0.val + 1)).toNat = off0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      have hnext := range_next_usize_lt off0 4#usize (by show off0.val < 4; omega)
      set x : Array M256 8#usize :=
        Array.from ((List.range 8).map (fun m => v.val.getD (4 * m + off0.val) ⟨0#256⟩)) (by simp)
      have hx_get : ∀ (m : Fin 8),
          x.val[m.val]'(by rw [x.property]; exact m.isLt) =
            v0.val[4 * m.val + off0.val]'(by rw [v0.property]; show 4 * m.val + off0.val < 32; omega) := fun m => by
        have hlt32 : 4 * m.val + off0.val < v.val.length := by rw [v.property]; show 4 * m.val + off0.val < 32; omega
        have hmod : (4 * m.val + off0.val) % 4 = off0.val := by omega
        simp only [x, Array.from_val, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt32, Option.getD_some]
        exact huntouched ⟨4 * m.val + off0.val, by omega⟩ (by simp [hmod])
      have hx_bd : ∀ (m l : Fin 8),
          -(32 * Q_INT) < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
          (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < 32 * Q_INT := fun m l => by
        rw [hx_get m]; exact hv0_bd ⟨4 * m.val + off0.val, by omega⟩ l
      have hx_g5 : ∀ (m l : Fin 8),
          ((vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g5 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := fun m l => by
        rw [hx_get m, ← hv0_eq ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩]
        exact (vec32Coeffs_blk v0 ⟨4 * m.val + off0.val, by omega⟩ l).symm
      -- Stage 2: ntt_inverse_layer x 4 0
      obtain ⟨x1, hx1, hx1_bd, hx1_eq⟩ := avx2_ntt_inverse_layer_spec x 4#usize 0#usize (32 * Q_INT)
        (by decide) (by decide) (by decide) (by unfold Q_INT; norm_num) (by unfold Q_INT; norm_num) hx_bd havx havx2
      have hx1_bd64 : ∀ (m l : Fin 8),
          -(64 * Q_INT) < (vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val ∧
          (vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val < 64 * Q_INT := fun m l => by
        have h := hx1_bd m l; exact ⟨by omega, by omega⟩
      have hx1_g6 : ∀ (m l : Fin 8),
          ((vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g6 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := fun m l => by
        set blk : Fin 4 := ⟨m.val / 2, by omega⟩
        by_cases hev : m.val % 2 = 0
        · have hm_eq : 2 * blk.val = m.val := by simp [blk]; omega
          have h := (hx1_eq blk l).1
          simp only [hm_eq] at h
          rw [h, hx_g5 m l, hx_g5 ⟨m.val + 1, by omega⟩ l]
          have hv := vcvioInverseStage_left 2 g5 blk.val (by show _ < 4; omega) (8 * off0.val + l.val) (by show _ < 32; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + (8 * off0.val + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show _ * (2 * 32) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + 2 ^ (7 - (2 : Fin 8).val) + (8 * off0.val + l.val) =
              8 * (4 * (m.val + 1) + off0.val) + l.val := by show _ * (2 * 32) + 32 + _ = _; simp [blk]; omega
          have hv' : g6 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              g5 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ + g5 ⟨8 * (4 * (m.val + 1) + off0.val) + l.val, by omega⟩ := by
            simpa only [g6, h1, h2] using hv
          rw [hv']
        · have hm_eq : 2 * blk.val + 1 = m.val := by simp [blk]; omega
          have hm_lo : 2 * blk.val = m.val - 1 := by simp [blk]; omega
          have h := (hx1_eq blk l).2
          simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx_g5 ⟨m.val - 1, by omega⟩ l, hx_g5 m l]
          have hv := vcvioInverseStage_right 2 g5 blk.val (by show _ < 4; omega) (8 * off0.val + l.val) (by show _ < 32; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + (8 * off0.val + l.val) =
              8 * (4 * (m.val - 1) + off0.val) + l.val := by show _ * (2 * 32) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + 2 ^ (7 - (2 : Fin 8).val) + (8 * off0.val + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show _ * (2 * 32) + 32 + _ = _; simp [blk]; omega
          have hz : 2 ^ ((2 : Fin 8).val + 1) - 1 - blk.val = 2 * (4#usize).val - 1 - ((0#usize).val + blk.val) := by
            have h4 : (4#usize).val = 4 := rfl; have h0 : (0#usize).val = 0 := rfl
            rw [h4, h0]; show 8 - 1 - _ = _; omega
          have hv' : g6 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              vcvioZeta (2 * (4#usize).val - 1 - ((0#usize).val + blk.val)) *
                (g5 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ - g5 ⟨8 * (4 * (m.val - 1) + off0.val) + l.val, by omega⟩) := by
            simpa only [g6, h1, h2, hz] using hv
          rw [hv']
      -- Stage 1: ntt_inverse_layer_1 x1 2 0
      obtain ⟨x2, hx2, hx2_bd, hx2_eq⟩ := avx2_ntt_inverse_layer_1_spec x1 2#usize 0#usize (64 * Q_INT)
        (by decide) (by decide) (by decide) (by unfold Q_INT; norm_num) (by unfold Q_INT; norm_num) hx1_bd64 havx havx2
      have hx2_bd128 : ∀ (m l : Fin 8),
          -(128 * Q_INT) < (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val ∧
          (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val < 128 * Q_INT := fun m l => by
        have h := hx2_bd m l; exact ⟨by omega, by omega⟩
      have hx2_g7 : ∀ (m l : Fin 8),
          ((vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g7 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := fun m l => by
        set blk : Fin 2 := ⟨m.val / 4, by omega⟩
        by_cases hrem : m.val % 4 < 2
        · have hm_eq : 4 * blk.val + m.val % 4 = m.val := by simp [blk]; omega
          have h := (hx2_eq blk ⟨m.val % 4, hrem⟩ l).1
          dsimp only at h; simp only [hm_eq] at h
          rw [h, hx1_g6 m l, hx1_g6 ⟨m.val + 2, by omega⟩ l]
          have hv := vcvioInverseStage_left 1 g6 blk.val (by show _ < 2; omega) (8 * (4 * (m.val % 4) + off0.val) + l.val) (by show _ < 64; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + (8 * (4 * (m.val % 4) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show _ * (2 * 64) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + 2 ^ (7 - (1 : Fin 8).val) + (8 * (4 * (m.val % 4) + off0.val) + l.val) =
              8 * (4 * (m.val + 2) + off0.val) + l.val := by show _ * (2 * 64) + 64 + _ = _; simp [blk]; omega
          have hv' : g7 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              g6 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ + g6 ⟨8 * (4 * (m.val + 2) + off0.val) + l.val, by omega⟩ := by
            simpa only [g7, h1, h2] using hv
          rw [hv']
        · have hm_eq : 4 * blk.val + (m.val % 4 - 2) + 2 = m.val := by simp [blk]; omega
          have hm_lo : 4 * blk.val + (m.val % 4 - 2) = m.val - 2 := by simp [blk]; omega
          have h := (hx2_eq blk ⟨m.val % 4 - 2, by omega⟩ l).2
          dsimp only at h; simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx1_g6 ⟨m.val - 2, by omega⟩ l, hx1_g6 m l]
          have hv := vcvioInverseStage_right 1 g6 blk.val (by show _ < 2; omega) (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) (by show _ < 64; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) =
              8 * (4 * (m.val - 2) + off0.val) + l.val := by show _ * (2 * 64) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + 2 ^ (7 - (1 : Fin 8).val) + (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show _ * (2 * 64) + 64 + _ = _; simp [blk]; omega
          have hz : 2 ^ ((1 : Fin 8).val + 1) - 1 - blk.val = 2 * (2#usize).val - 1 - ((0#usize).val + blk.val) := by
            have h2' : (2#usize).val = 2 := rfl; have h0 : (0#usize).val = 0 := rfl
            rw [h2', h0]; show 4 - 1 - _ = _; omega
          have hv' : g7 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              vcvioZeta (2 * (2#usize).val - 1 - ((0#usize).val + blk.val)) *
                (g6 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ - g6 ⟨8 * (4 * (m.val - 2) + off0.val) + l.val, by omega⟩) := by
            simpa only [g7, h1, h2, hz] using hv
          rw [hv']
      -- Stage 0: ntt_inverse_layer_2 x2 1 0
      obtain ⟨x3, hx3, _, hx3_eq⟩ := avx2_ntt_inverse_layer_2_spec x2 1#usize 0#usize (128 * Q_INT)
        (by decide) (by decide) (by decide) (by unfold Q_INT; norm_num) (by unfold Q_INT; norm_num) hx2_bd128 havx havx2
      have hx3_g8 : ∀ (m l : Fin 8),
          ((vecLane (x3.val[m.val]'(by rw [x3.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            g8 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := fun m l => by
        by_cases hm4 : m.val < 4
        · have h := (hx3_eq ⟨m.val, hm4⟩ l).1
          dsimp only at h
          rw [h, hx2_g7 m l, hx2_g7 ⟨m.val + 4, by omega⟩ l]
          have hv := vcvioInverseStage_left 0 g7 0 (by decide) (8 * (4 * m.val + off0.val) + l.val) (by show _ < 128; omega)
          dsimp only at hv
          have h1 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + (8 * (4 * m.val + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := Nat.zero_add _
          have h2 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + 2 ^ (7 - (0 : Fin 8).val) + (8 * (4 * m.val + off0.val) + l.val) =
              8 * (4 * (m.val + 4) + off0.val) + l.val := by
            rw [Nat.zero_mul, Nat.zero_add]; change 128 + (8 * (4 * m.val + off0.val) + l.val) = _; omega
          have hv' : g8 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              g7 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ + g7 ⟨8 * (4 * (m.val + 4) + off0.val) + l.val, by omega⟩ := by
            simpa only [g8, h1, h2] using hv
          rw [hv']
        · have hm_eq : m.val - 4 + 4 = m.val := by omega
          have h := (hx3_eq ⟨m.val - 4, by omega⟩ l).2
          dsimp only at h; simp only [hm_eq] at h
          rw [h, hx2_g7 ⟨m.val - 4, by omega⟩ l, hx2_g7 m l]
          have hv := vcvioInverseStage_right 0 g7 0 (by decide) (8 * (4 * (m.val - 4) + off0.val) + l.val) (by show _ < 128; omega)
          dsimp only at hv
          have h1 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + (8 * (4 * (m.val - 4) + off0.val) + l.val) =
              8 * (4 * (m.val - 4) + off0.val) + l.val := Nat.zero_add _
          have h2 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + 2 ^ (7 - (0 : Fin 8).val) + (8 * (4 * (m.val - 4) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by
            rw [Nat.zero_mul, Nat.zero_add]; change 128 + (8 * (4 * (m.val - 4) + off0.val) + l.val) = _; omega
          have hz : 2 ^ ((0 : Fin 8).val + 1) - 1 - 0 = 2 * (1#usize).val - 1 - (0#usize).val := rfl
          have hv' : g8 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              vcvioZeta (2 * (1#usize).val - 1 - (0#usize).val) *
                (g7 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ - g7 ⟨8 * (4 * (m.val - 4) + off0.val) + l.val, by omega⟩) := by
            simpa only [g8, h1, h2, hz] using hv
          rw [hv']
      -- Scale by INVERSE_256 and write back via ntt_inverse_loop1_loop0
      obtain ⟨v1, hv1, hv1_ne, hv1_eq⟩ := avx2_ntt_inverse_loop1_loop0_spec scale off0 hoff_lt x3 hscale havx havx2 8 0#usize v (by decide)
      have hunt1 : ∀ (blk : Fin 32), off1.val ≤ blk.val % 4 →
          v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) =
            v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt) := fun blk hge => by
        rw [hv1_ne blk (by intro h; omega)]
        exact huntouched blk (by omega)
      have hdone1 : ∀ (blk : Fin 32) (l : Fin 8), blk.val % 4 < off1.val →
          -Q_INT < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
          (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < Q_INT ∧
          vec32Coeffs v1 ⟨8 * blk.val + l.val, by omega⟩ = MLDSA.Concrete.nInv * g8 ⟨8 * blk.val + l.val, by omega⟩ := fun blk l hlt => by
        by_cases heq : blk.val % 4 = off0.val
        · have hc : blk.val % 4 = off0.val ∧ (0#usize).val ≤ blk.val / 4 := ⟨heq, Nat.zero_le _⟩
          have h := hv1_eq blk l hc
          rw [vec32Coeffs_blk v1 blk l]
          refine ⟨h.1, h.2.1, ?_⟩
          rw [h.2.2]
          have hg8 := hx3_g8 ⟨blk.val / 4, by omega⟩ l
          dsimp only at hg8
          have hblk_eq : 4 * (blk.val / 4) + off0.val = blk.val := by omega
          simp only [hblk_eq] at hg8
          rw [hg8]
        · have hne : ¬(blk.val % 4 = off0.val ∧ (0#usize).val ≤ blk.val / 4) := fun h => heq h.1
          rw [vec32Coeffs_blk v1 blk l, hv1_ne blk hne]
          have hd := hdone blk l (by omega)
          rw [vec32Coeffs_blk v blk l] at hd
          exact hd
      obtain ⟨vf, hvf, hvf_spec⟩ := ih off1 v1 (by omega) hunt1 hdone1
      refine ⟨vf, ?_, hvf_spec⟩
      unfold ml_dsa.ntt.avx2.ntt_inverse_loop1
      apply loop_step_cont (a' := ({ start := off1, «end» := 4#usize }, v1))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_inverse_loop1.body
        rw [hnext, bind_ok_prod]; dsimp only
        have hfn : Aeneas.Std.Mono.array_from_fn (v, off0) = ok x := rfl
        rw [hfn, bind_ok, hx1, bind_ok, hx2, bind_ok, hx3, bind_ok]
        unfold Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter
          Aeneas.Std.Mono.iter_enumerate
          core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1
        simp only [bind_ok]
        have hdrop0 : x3.val.drop (0#usize).val = x3.val := rfl
        rw [← hdrop0, hv1, bind_ok]
      · exact hvf
  obtain ⟨v1, hv1, hv1_spec⟩ := hloop 4 0#usize v0 (by decide) (fun _ _ => rfl)
    (fun _ _ h => by have : (0#usize).val = 0 := rfl; omega)
  refine ⟨v1, hv1, fun blk l => ⟨(hv1_spec blk l).1, (hv1_spec blk l).2.1⟩, fun i => ?_⟩
  set blk : Fin 32 := ⟨i.val / 8, by omega⟩
  set l : Fin 8 := ⟨i.val % 8, by omega⟩
  have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
  rw [hi_eq]; exact (hv1_spec blk l).2.2

theorem avx2_ntt_inverse_spec
    (input : Array module_lattice.algebra.Elem 256#usize)
    (hcan : elemArrayCanonical input)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ out : Array module_lattice.algebra.Elem 256#usize,
      ml_dsa.ntt.avx2.ntt_inverse input = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.invNTT ⟨Vector.ofFn (elemArrayToCoeffs input)⟩).get i := by
  unfold ml_dsa.ntt.avx2.ntt_inverse
  obtain ⟨v0, hv0, hv0_spec⟩ := avx2_load_spec input hcan
  have hv0_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT < (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val ∧
      (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val < Q_INT := fun blk l => by
    have h := hv0_spec blk l; exact ⟨by unfold Q_INT at *; omega, h.2.1⟩
  have hv0_coeffs : vec32Coeffs v0 = elemArrayToCoeffs input := by
    funext i
    set blk : Fin 32 := ⟨i.val / 8, by omega⟩
    set l : Fin 8 := ⟨i.val % 8, by omega⟩
    have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
    rw [hi_eq, vec32Coeffs_blk v0 blk l]; exact (hv0_spec blk l).2.2
  obtain ⟨cem_f, hflen, hloop0, hloop0_spec⟩ :=
    avx2_ntt_inverse_loop0_spec v0 (elemArrayToCoeffs input) hv0_bd (fun i => congrFun hv0_coeffs i) havx havx2
  obtain ⟨s256, hs256, hs256_lo, hs256_hi, hs256_eq⟩ := avx2_inverse_256_spec
  obtain ⟨scale, hscale, hscale_lanes⟩ := avx2_factor_splat_spec s256 havx
  have hscale_spec : ∀ l : Fin 8,
      -4190208 ≤ (vecLane scale.zeta l).val ∧ (vecLane scale.zeta l).val ≤ 4190208 ∧
      (vecLane scale.zeta_qinv l).bv = (vecLane scale.zeta l).bv * QINV_I32.bv ∧
      ((vecLane scale.zeta l).val : MLDSA.Coeff) = MLDSA.Concrete.nInv * R_ZMOD := fun l => by
    have hl := hscale_lanes l
    rw [hl.1, hl.2]; exact ⟨hs256_lo, hs256_hi, rfl, hs256_eq⟩
  set a : Array M256 32#usize := Array.from cem_f.slice.val hflen
  set g5 := vcvioInverseStage 3 (vcvioInverseStage 4 (vcvioInverseStage 5
    (vcvioInverseStage 6 (vcvioInverseStage 7 (elemArrayToCoeffs input)))))
  have ha_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -(32 * Q_INT) < (vecLane (a.val[blk.val]'(by rw [a.property]; exact blk.isLt)) l).val ∧
      (vecLane (a.val[blk.val]'(by rw [a.property]; exact blk.isLt)) l).val < 32 * Q_INT := fun blk l => by
    simp only [a, Array.from_val]; exact ⟨(hloop0_spec blk l).1, (hloop0_spec blk l).2.1⟩
  have ha_eq : ∀ i : Fin 256, vec32Coeffs a i = g5 i := fun i => by
    set blk : Fin 32 := ⟨i.val / 8, by omega⟩
    set l : Fin 8 := ⟨i.val % 8, by omega⟩
    have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
    rw [hi_eq, vec32Coeffs_blk a blk l]
    simp only [a, Array.from_val]
    exact (hloop0_spec blk l).2.2
  obtain ⟨v1, hv1, hv1_bd, hv1_eq⟩ := avx2_ntt_inverse_loop1_spec a scale g5 ha_bd ha_eq hscale_spec havx havx2
  have hv1_bd' : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT ≤ (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
      (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < Q_INT := fun blk l =>
    ⟨by have := (hv1_bd blk l).1; omega, (hv1_bd blk l).2⟩
  obtain ⟨out, hout, hout_can, hout_eq⟩ := avx2_store_spec v1 havx havx2 hv1_bd'
  refine ⟨out, ?_, hout_can, ?_⟩
  · rw [hv0, bind_ok]
    unfold Array.to_slice_mut lift core.slice.Slice.chunks_exact_mut
      Aeneas.Std.Mono.iter_enumerate_mut
      core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok_prod]
    simp only [show (8#usize).val > 0 by decide, ↓reduceIte]
    rw [bind_ok_prod, bind_ok_prod, bind_ok_prod]
    have hs_eq : v0.to_slice = Slice.from v0.val (by rw [v0.property]; scalar_tac) := rfl
    have h8_eq : (8#usize).val = 8 := rfl
    simp only [hs_eq, h8_eq]
    rw [hloop0, bind_ok, hs256, bind_ok, hscale, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter
    rw [bind_ok]
    have ha_eq' : v0.from_slice cem_f.slice = a := by
      unfold Array.from_slice
      simp only [hflen, show (32#usize).val = 32 from rfl, ↓reduceDIte, a, Array.from]
    rw [ha_eq', hv1, bind_ok]
    exact hout
  · intro i
    set blk : Fin 32 := ⟨i.val / 8, by omega⟩
    set l : Fin 8 := ⟨i.val % 8, by omega⟩
    have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
    rw [hi_eq, hout_eq blk l, ← vec32Coeffs_blk v1 blk l, hv1_eq]
    have hinv := vcvioInvNtt_eq_stages ⟨Vector.ofFn (elemArrayToCoeffs input)⟩ ⟨8 * blk.val + l.val, by omega⟩
    rw [hinv]
    dsimp only [g5]
    have heq : elemArrayToCoeffs input = (fun j : Fin 256 => (Vector.ofFn (elemArrayToCoeffs input)).get j) :=
      funext (fun j => (Vector.get_ofFn _ j).symm)
    (conv_lhs => rw [heq]); rfl

-- ============================================================================
-- Section 7: Top-level CPUID-dispatched NTT & Inverse NTT
-- ============================================================================

theorem ml_dsa_ntt_polynomial_spec
    (p : module_lattice.algebra.Polynomial)
    (hcan : elemArrayCanonical p)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ out : module_lattice.algebra.NttPolynomial,
      module_lattice.algebra.Polynomial.Insts.Ml_dsaNttNtt.ntt p = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs p))).coeffs.get i := by
  unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaNttNtt.ntt
    ml_dsa.ntt.avx2_cpuid.get
    module_lattice.algebra.NttPolynomialBaseField.new
  rw [bind_ok]
  cases h : target_feature_enabled "avx2"
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨out, hout, hcan_out, heq⟩ := montgomery_ntt_spec p hcan
    have hdo : (do let z ← ml_dsa.ntt.ZETAS
                   let a ← module_lattice.montgomery.ntt p z
                   ok a) = ok out := by
      obtain ⟨z, hz, _, _, _, _⟩ := ml_dsa_ntt_zetas_spec
      rw [hz, bind_ok] at hout ⊢; rw [hout, bind_ok]
    exact ⟨out, hdo, hcan_out, heq⟩
  · simp only [↓reduceIte]
    obtain ⟨out, hout, hcan_out, heq⟩ := avx2_ntt_spec p hcan (havx h) h
    rw [hout, bind_ok]
    exact ⟨out, rfl, hcan_out, heq⟩

theorem ml_dsa_ntt_inverse_polynomial_spec
    (p : module_lattice.algebra.NttPolynomial)
    (hcan : elemArrayCanonical p)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ out : module_lattice.algebra.Polynomial,
      module_lattice.algebra.NttPolynomial.Insts.Ml_dsaNttNttInverse.ntt_inverse p = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.invNTT ⟨Vector.ofFn (elemArrayToCoeffs p)⟩).get i := by
  unfold module_lattice.algebra.NttPolynomial.Insts.Ml_dsaNttNttInverse.ntt_inverse
    ml_dsa.ntt.avx2_cpuid.get
    module_lattice.algebra.PolynomialBaseField.new
  rw [bind_ok]
  cases h : target_feature_enabled "avx2"
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨out, hout, hcan_out, heq⟩ := montgomery_ntt_inverse_spec p hcan
    have hdo : (do let z ← ml_dsa.ntt.ZETAS
                   let a ← module_lattice.montgomery.ntt_inverse p z
                   ok a) = ok out := by
      obtain ⟨z, hz, _, _, _, _⟩ := ml_dsa_ntt_zetas_spec
      rw [hz, bind_ok] at hout ⊢; rw [hout, bind_ok]
    exact ⟨out, hdo, hcan_out, heq⟩
  · simp only [↓reduceIte]
    obtain ⟨out, hout, hcan_out, heq⟩ := avx2_ntt_inverse_spec p hcan (havx h) h
    rw [hout, bind_ok]
    exact ⟨out, rfl, hcan_out, heq⟩

end MlDsaExtracted.NttAvx2InvSpec
