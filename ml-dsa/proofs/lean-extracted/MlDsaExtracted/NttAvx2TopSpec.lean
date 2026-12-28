import MlDsaExtracted.NttAvx2NttSpec

set_option maxHeartbeats 400000
set_option linter.internalConstructors false

namespace MlDsaExtracted.NttAvx2TopSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge
open MlDsaExtracted.MontSpec
open MlDsaExtracted.ZetasSpec
open MlDsaExtracted.NttPortableSpec
open MlDsaExtracted.NttAvx2Spec
open MlDsaExtracted.NttAvx2NttSpec

abbrev M256 := CoreArch.core.core_arch.x86.__m256i

private theorem result_bind_assoc {α β γ : Type _} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    (do let b ← (do let a ← x; f a); g b) = (do let a ← x; let b ← f a; g b) :=
  bind_assoc x f g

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

private theorem mul_zeta_r_inv (b z : MLDSA.Coeff) : b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b := by
  calc b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b * (R_ZMOD * R_ZMOD⁻¹) := by ring
    _ = z * b := by rw [r_zmod_mul_inv, mul_one]

private theorem mul_neg_zeta_r_inv (a b z : MLDSA.Coeff) :
    (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) := by
  calc (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) * (R_ZMOD * R_ZMOD⁻¹) := by ring
    _ = z * (b - a) := by rw [r_zmod_mul_inv, mul_one]

/-- Coefficient view of a 32-vector AVX2 register array `Array M256 32#usize`. -/
def vec32Coeffs (v : Array M256 32#usize) : Fin 256 → MLDSA.Coeff :=
  fun i => ((vecLane (v.val[i.val / 8]'(by rw [v.property]; show i.val / 8 < 32; omega)) ⟨i.val % 8, by omega⟩).val : MLDSA.Coeff)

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

private theorem array8_index_ok (x : Array M256 8#usize) (i : Usize) (hi : i.val < 8) :
    Array.index_usize x i = ok (x.val[i.val]'(by rw [x.property]; exact hi)) := by
  obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize x i)
    (P := fun u => u = x.val[i.val]'(by rw [x.property]; exact hi)) (by step; assumption)
  rw [hu, heq]

private theorem slice8_index_mut_ok (s : Slice M256) (i : Usize) (hlen : s.val.length = 8) (hi : i.val < 8) :
    ∃ (cur : M256) (back : M256 → Slice M256),
      Slice.index_mut_usize s i = ok (cur, back) ∧
      ∀ v, (back v).val = s.val.set i.val v := by
  obtain ⟨⟨cur, back⟩, hidx, hback⟩ := of_wp (e := Slice.index_mut_usize s i)
    (P := fun p => ∀ v, (p.2 v).val = s.val.set i.val v) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
  exact ⟨cur, back, hidx, hback⟩

private theorem numBits_ge32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

private theorem pow2_numBits_gt_1000 : 1000 < 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

-- ============================================================================
-- Section 5A: Forward AVX2 NTT — Loop 0 (Stages 0, 1, 2)
-- ============================================================================

private theorem avx2_ntt_loop0_loop0_spec
    (offset : Usize) (hoff : offset.val < 4)
    (x3 : Array M256 8#usize) :
    ∀ (rem : Nat) (m0 : Usize) (v0 : Array M256 32#usize),
      m0.val + rem = 8 →
      ∃ v1 : Array M256 32#usize,
        ml_dsa.ntt.avx2.ntt_loop0_loop0
          { iter := { rem := x3.val.drop m0.val }, count := m0 } v0 offset = ok v1 ∧
        (∀ blk : Fin 32,
          v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) =
            if blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4 then
              x3.val[blk.val / 4]'(by rw [x3.property]; show blk.val / 4 < 8; omega)
            else
              v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) := by
  intro rem
  induction rem with
  | zero =>
    intro m0 v0 hm0
    have hdrop : x3.val.drop m0.val = [] := List.drop_eq_nil_iff.mpr (by rw [x3.property]; show 8 ≤ m0.val; omega)
    refine ⟨v0, ?_, fun blk => ?_⟩
    · unfold ml_dsa.ntt.avx2.ntt_loop0_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop0_loop0.body
      unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
      simp [hdrop]
    · have : ¬(blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4) := by omega
      simp [this]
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
    obtain ⟨i, hi, hi_val⟩ := of_wp (e := 4#usize * m0) (P := fun u => u.val = 4 * m0.val) (by step; scalar_tac)
    obtain ⟨i1, hi1, hi1_val⟩ := of_wp (e := offset + i) (P := fun u => u.val = offset.val + 4 * m0.val) (by step; scalar_tac)
    have hi1_lt : i1.val < 32 := by omega
    obtain ⟨⟨_, v_back⟩, hv_idx, hv_back⟩ := of_wp (e := Array.index_mut_usize v0 i1)
      (P := fun p => ∀ x, (p.2 x).val = v0.val.set i1.val x) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
    set v_next := v_back xm
    obtain ⟨vf, hvf, hvf_get⟩ := ih m1 v_next (by omega)
    refine ⟨vf, ?_, fun blk => ?_⟩
    · unfold ml_dsa.ntt.avx2.ntt_loop0_loop0
      apply loop_step_cont (a' := ({ iter := { rem := x3.val.drop (m0.val + 1) }, count := m1 }, v_next))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop0_loop0.body
        set st : core.iter.adapters.enumerate.Enumerate core.array.iter.IntoIter :=
          { iter := { rem := x3.val.drop (m0.val + 1) }, count := m1 }
        have hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
            { iter := { rem := x3.val.drop m0.val }, count := m0 } = ok (some (m0, xm), st) := by
          unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
          rw [hdrop]
        rw [hnext, bind_ok_prod]; dsimp only
        change (do let i_1 ← 4#usize * m0; let i1_1 ← offset + i_1; let (_, b) ← Array.index_mut_usize v0 i1_1
                   ok (cont (st, b xm))) = _
        simp only [hi, hi1, hv_idx, bind_tc_ok]; rfl
      · simp only [← hm1_val]; exact hvf
    · rw [hvf_get blk, hm1_val]
      by_cases h1 : blk.val % 4 = offset.val ∧ m0.val + 1 ≤ blk.val / 4
      · have h2 : blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4 := ⟨h1.1, by omega⟩
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]
        by_cases heq : blk.val = i1.val
        · have h2 : blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4 := by omega
          have hdiv : blk.val / 4 = m0.val := by omega
          simp only [h2, ↓reduceIte, hdiv, le_refl, and_self]
          simp only [v_next, hv_back, heq, List.getElem_set_self, xm]
        · have h2 : ¬(blk.val % 4 = offset.val ∧ m0.val ≤ blk.val / 4) := by omega
          simp only [h2, ↓reduceIte, v_next, hv_back, List.getElem_set_ne (Ne.symm heq)]

private theorem avx2_ntt_loop0_spec
    (v0 : Array M256 32#usize)
    (hv0 : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT < (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val ∧
      (vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l).val < Q_INT)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ v1 : Array M256 32#usize,
      ml_dsa.ntt.avx2.ntt_loop0 { start := 0#usize, «end» := 4#usize } v0 = ok v1 ∧
      (∀ (blk : Fin 32) (l : Fin 8),
        -(4 * Q_INT) < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
        (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < 4 * Q_INT) ∧
      (∀ i : Fin 256,
        vec32Coeffs v1 i =
          vcvioForwardStage 2 (vcvioForwardStage 1 (vcvioForwardStage 0 (vec32Coeffs v0))) i) := by
  set f0 := vec32Coeffs v0
  set f1 := vcvioForwardStage 0 f0
  set f2 := vcvioForwardStage 1 f1
  set f3 := vcvioForwardStage 2 f2
  have hloop : ∀ (rem : Nat) (off0 : Usize) (v : Array M256 32#usize),
      off0.val + rem = 4 →
      (∀ (blk : Fin 32), off0.val ≤ blk.val % 4 →
        v.val[blk.val]'(by rw [v.property]; exact blk.isLt) =
          v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) →
      (∀ (blk : Fin 32) (l : Fin 8), blk.val % 4 < off0.val →
        -(4 * Q_INT) < (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val ∧
        (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val < 4 * Q_INT ∧
        vec32Coeffs v ⟨8 * blk.val + l.val, by omega⟩ = f3 ⟨8 * blk.val + l.val, by omega⟩) →
      ∃ vf : Array M256 32#usize,
        ml_dsa.ntt.avx2.ntt_loop0 { start := off0, «end» := 4#usize } v = ok vf ∧
        (∀ (blk : Fin 32) (l : Fin 8),
          -(4 * Q_INT) < (vecLane (vf.val[blk.val]'(by rw [vf.property]; exact blk.isLt)) l).val ∧
          (vecLane (vf.val[blk.val]'(by rw [vf.property]; exact blk.isLt)) l).val < 4 * Q_INT ∧
          vec32Coeffs vf ⟨8 * blk.val + l.val, by omega⟩ = f3 ⟨8 * blk.val + l.val, by omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro off0 v hoff _ hdone
      refine ⟨v, ?_, fun blk l => hdone blk l (by omega)⟩
      unfold ml_dsa.ntt.avx2.ntt_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop0.body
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
            v0.val[4 * m.val + off0.val]'(by rw [v0.property]; show 4 * m.val + off0.val < 32; omega) := by
        intro m
        have hlt32 : 4 * m.val + off0.val < v.val.length := by rw [v.property]; show 4 * m.val + off0.val < 32; omega
        have hmod : (4 * m.val + off0.val) % 4 = off0.val := by omega
        simp only [x, Array.from_val, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt32, Option.getD_some]
        exact huntouched ⟨4 * m.val + off0.val, by omega⟩ (by simp [hmod])
      have hx_bd : ∀ (m l : Fin 8),
          -Q_INT < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
          (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < Q_INT := fun m l => by
        rw [hx_get m]; exact hv0 ⟨4 * m.val + off0.val, by omega⟩ l
      -- Stage 0: ntt_layer x 1 0
      obtain ⟨x1, hx1, hx1_bd, hx1_eq⟩ := avx2_ntt_layer_spec x 1#usize 0#usize Q_INT
        (by decide) (by unfold Q_INT; norm_num) hx_bd havx havx2
      have hx1_f1 : ∀ (m l : Fin 8),
          ((vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
        intro m l
        by_cases hm4 : m.val < 4
        · have h := (hx1_eq ⟨m.val, hm4⟩ l).1
          dsimp only at h; rw [h, hx_get ⟨m.val, by omega⟩, hx_get ⟨m.val + 4, by omega⟩]
          have hv := vcvioForwardStage_left 0 f0 0 (by decide) (8 * (4 * m.val + off0.val) + l.val) (by show _ < 128; omega)
          dsimp only at hv
          have h1 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + (8 * (4 * m.val + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := Nat.zero_add _
          have h2 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + 2 ^ (7 - (0 : Fin 8).val) + (8 * (4 * m.val + off0.val) + l.val) =
              8 * (4 * (m.val + 4) + off0.val) + l.val := by
            rw [Nat.zero_mul, Nat.zero_add]; change 128 + (8 * (4 * m.val + off0.val) + l.val) = _; omega
          have hz : 2 ^ (0 : Fin 8).val + 0 = 1 := rfl
          have hv' : vcvioForwardStage 0 f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ +
                vcvioZeta 1 * f0 ⟨8 * (4 * (m.val + 4) + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 0 f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; simp only [f0, vec32Coeffs_blk v0 ⟨4 * m.val + off0.val, by omega⟩ l,
            vec32Coeffs_blk v0 ⟨4 * (m.val + 4) + off0.val, by omega⟩ l]; rfl
        · have h := (hx1_eq ⟨m.val - 4, by omega⟩ l).2
          dsimp only at h
          have hm_eq : m.val - 4 + 4 = m.val := by omega
          simp only [hm_eq] at h
          rw [h, hx_get ⟨m.val - 4, by omega⟩, hx_get m]
          have hv := vcvioForwardStage_right 0 f0 0 (by decide) (8 * (4 * (m.val - 4) + off0.val) + l.val) (by show _ < 128; omega)
          dsimp only at hv
          have h1 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + (8 * (4 * (m.val - 4) + off0.val) + l.val) =
              8 * (4 * (m.val - 4) + off0.val) + l.val := Nat.zero_add _
          have h2 : 0 * (2 * 2 ^ (7 - (0 : Fin 8).val)) + 2 ^ (7 - (0 : Fin 8).val) + (8 * (4 * (m.val - 4) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by
            rw [Nat.zero_mul, Nat.zero_add]; change 128 + (8 * (4 * (m.val - 4) + off0.val) + l.val) = _; omega
          have hz : 2 ^ (0 : Fin 8).val + 0 = 1 := rfl
          have hv' : vcvioForwardStage 0 f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f0 ⟨8 * (4 * (m.val - 4) + off0.val) + l.val, by omega⟩ -
                vcvioZeta 1 * f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 0 f0 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; simp only [f0, vec32Coeffs_blk v0 ⟨4 * (m.val - 4) + off0.val, by omega⟩ l,
            vec32Coeffs_blk v0 ⟨4 * m.val + off0.val, by omega⟩ l]; rfl
      -- Stage 1: ntt_layer_1 x1 2 0
      obtain ⟨x2, hx2, hx2_bd, hx2_eq⟩ := avx2_ntt_layer_1_spec x1 2#usize 0#usize (Q_INT + Q_INT)
        (by decide) (by unfold Q_INT; norm_num) hx1_bd havx havx2
      have hx2_f2 : ∀ (m l : Fin 8),
          ((vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
        intro m l
        set blk : Fin 2 := ⟨m.val / 4, by omega⟩
        by_cases hrem : m.val % 4 < 2
        · have hm_eq : 4 * blk.val + m.val % 4 = m.val := by simp [blk]; omega
          have h := (hx2_eq blk ⟨m.val % 4, hrem⟩ l).1
          dsimp only at h; simp only [hm_eq] at h
          rw [h, hx1_f1 m l, hx1_f1 ⟨m.val + 2, by omega⟩ l]
          have hv := vcvioForwardStage_left 1 f1 blk.val (by show blk.val < 2; omega) (8 * (4 * (m.val % 4) + off0.val) + l.val) (by show _ < 64; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + (8 * (4 * (m.val % 4) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show blk.val * (2 * 64) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + 2 ^ (7 - (1 : Fin 8).val) + (8 * (4 * (m.val % 4) + off0.val) + l.val) =
              8 * (4 * (m.val + 2) + off0.val) + l.val := by show blk.val * (2 * 64) + 64 + _ = _; simp [blk]; omega
          have hz : 2 ^ (1 : Fin 8).val = 2 := rfl
          have hv' : vcvioForwardStage 1 f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ +
                vcvioZeta (2 + blk.val) * f1 ⟨8 * (4 * (m.val + 2) + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 1 f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; rfl
        · have hm_eq : 4 * blk.val + (m.val % 4 - 2) + 2 = m.val := by simp [blk]; omega
          have hm_lo : 4 * blk.val + (m.val % 4 - 2) = m.val - 2 := by simp [blk]; omega
          have h := (hx2_eq blk ⟨m.val % 4 - 2, by omega⟩ l).2
          dsimp only at h; simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx1_f1 ⟨m.val - 2, by omega⟩ l, hx1_f1 m l]
          have hv := vcvioForwardStage_right 1 f1 blk.val (by show blk.val < 2; omega) (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) (by show _ < 64; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) =
              8 * (4 * (m.val - 2) + off0.val) + l.val := by show blk.val * (2 * 64) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (1 : Fin 8).val)) + 2 ^ (7 - (1 : Fin 8).val) + (8 * (4 * (m.val % 4 - 2) + off0.val) + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show blk.val * (2 * 64) + 64 + _ = _; simp [blk]; omega
          have hz : 2 ^ (1 : Fin 8).val = 2 := rfl
          have hv' : vcvioForwardStage 1 f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f1 ⟨8 * (4 * (m.val - 2) + off0.val) + l.val, by omega⟩ -
                vcvioZeta (2 + blk.val) * f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 1 f1 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; rfl
      -- Stage 2: ntt_layer_2 x2 4 0
      obtain ⟨x3, hx3, hx3_bd, hx3_eq⟩ := avx2_ntt_layer_2_spec x2 4#usize 0#usize (Q_INT + Q_INT + Q_INT)
        (by decide) (by unfold Q_INT; norm_num) hx2_bd havx havx2
      have hx3_f3 : ∀ (m l : Fin 8),
          ((vecLane (x3.val[m.val]'(by rw [x3.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            f3 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
        intro m l
        set blk : Fin 4 := ⟨m.val / 2, by omega⟩
        by_cases hev : m.val % 2 = 0
        · have hm_eq : 2 * blk.val = m.val := by simp [blk]; omega
          have h := (hx3_eq blk l).1
          simp only [hm_eq] at h
          rw [h, hx2_f2 m l, hx2_f2 ⟨m.val + 1, by omega⟩ l]
          have hv := vcvioForwardStage_left 2 f2 blk.val (by show blk.val < 4; omega) (8 * off0.val + l.val) (by show _ < 32; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + (8 * off0.val + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show blk.val * (2 * 32) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + 2 ^ (7 - (2 : Fin 8).val) + (8 * off0.val + l.val) =
              8 * (4 * (m.val + 1) + off0.val) + l.val := by show blk.val * (2 * 32) + 32 + _ = _; simp [blk]; omega
          have hz : 2 ^ (2 : Fin 8).val = 4 := rfl
          have hv' : vcvioForwardStage 2 f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ +
                vcvioZeta (4 + blk.val) * f2 ⟨8 * (4 * (m.val + 1) + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 2 f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; rfl
        · have hm_eq : 2 * blk.val + 1 = m.val := by simp [blk]; omega
          have hm_lo : 2 * blk.val = m.val - 1 := by simp [blk]; omega
          have h := (hx3_eq blk l).2
          simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx2_f2 ⟨m.val - 1, by omega⟩ l, hx2_f2 m l]
          have hv := vcvioForwardStage_right 2 f2 blk.val (by show blk.val < 4; omega) (8 * off0.val + l.val) (by show _ < 32; omega)
          dsimp only at hv
          have h1 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + (8 * off0.val + l.val) =
              8 * (4 * (m.val - 1) + off0.val) + l.val := by show blk.val * (2 * 32) + _ = _; simp [blk]; omega
          have h2 : blk.val * (2 * 2 ^ (7 - (2 : Fin 8).val)) + 2 ^ (7 - (2 : Fin 8).val) + (8 * off0.val + l.val) =
              8 * (4 * m.val + off0.val) + l.val := by show blk.val * (2 * 32) + 32 + _ = _; simp [blk]; omega
          have hz : 2 ^ (2 : Fin 8).val = 4 := rfl
          have hv' : vcvioForwardStage 2 f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ =
              f2 ⟨8 * (4 * (m.val - 1) + off0.val) + l.val, by omega⟩ -
                vcvioZeta (4 + blk.val) * f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩ := by
            simpa only [h1, h2, hz] using hv
          change _ = vcvioForwardStage 2 f2 ⟨8 * (4 * m.val + off0.val) + l.val, by omega⟩
          rw [hv']; rfl
      -- Write back x3 via ntt_loop0_loop0
      obtain ⟨v1, hv1, hv1_get⟩ := avx2_ntt_loop0_loop0_spec off0 hoff_lt x3 8 0#usize v (by decide)
      have hunt1 : ∀ (blk : Fin 32), off1.val ≤ blk.val % 4 →
          v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) =
            v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt) := by
        intro blk hge
        rw [hv1_get blk]
        have hne : ¬(blk.val % 4 = off0.val ∧ (0#usize).val ≤ blk.val / 4) := by omega
        simp only [hne, ↓reduceIte]
        exact huntouched blk (by omega)
      have hdone1 : ∀ (blk : Fin 32) (l : Fin 8), blk.val % 4 < off1.val →
          -(4 * Q_INT) < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
          (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < 4 * Q_INT ∧
          vec32Coeffs v1 ⟨8 * blk.val + l.val, by omega⟩ = f3 ⟨8 * blk.val + l.val, by omega⟩ := by
        intro blk l hlt
        rw [vec32Coeffs_blk v1 blk l, hv1_get blk]
        by_cases heq : blk.val % 4 = off0.val
        · have hc : blk.val % 4 = off0.val ∧ (0#usize).val ≤ blk.val / 4 := ⟨heq, Nat.zero_le _⟩
          simp only [hc, and_self, ↓reduceIte]
          have hbd := hx3_bd ⟨blk.val / 4, by omega⟩ l
          dsimp only at hbd
          have hf3 := hx3_f3 ⟨blk.val / 4, by omega⟩ l
          dsimp only at hf3
          have hblk_eq : 4 * (blk.val / 4) + off0.val = blk.val := by omega
          simp only [hblk_eq] at hf3
          exact ⟨by omega, by omega, hf3⟩
        · have hc : ¬(blk.val % 4 = off0.val ∧ (0#usize).val ≤ blk.val / 4) := by intro h; exact heq h.1
          simp only [hc, ↓reduceIte]
          have hd := hdone blk l (by omega)
          rw [vec32Coeffs_blk v blk l] at hd
          exact hd
      obtain ⟨vf, hvf, hvf_spec⟩ := ih off1 v1 (by omega) hunt1 hdone1
      refine ⟨vf, ?_, hvf_spec⟩
      unfold ml_dsa.ntt.avx2.ntt_loop0
      apply loop_step_cont (a' := ({ start := off1, «end» := 4#usize }, v1))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop0.body
        rw [hnext, bind_ok_prod]; dsimp only
        have hfn : Aeneas.Std.Mono.array_from_fn (v, off0) = ok x := rfl
        rw [hfn, bind_ok]
        rw [hx1, bind_ok, hx2, bind_ok, hx3, bind_ok]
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


-- ============================================================================
-- Section 5B: Forward AVX2 NTT — Pair (Stages 5, 6, 7), Loop 1, and avx2.ntt
-- ============================================================================

private theorem avx2_ntt_pair_spec
    (mi mi1 : M256) (pairIdx : Usize) (hp : pairIdx.val < 16)
    (f5 : Fin 256 → MLDSA.Coeff)
    (hmi_bd : ∀ l : Fin 8, -(6 * Q_INT) < (vecLane mi l).val ∧ (vecLane mi l).val < 6 * Q_INT)
    (hmi1_bd : ∀ l : Fin 8, -(6 * Q_INT) < (vecLane mi1 l).val ∧ (vecLane mi1 l).val < 6 * Q_INT)
    (hmi_eq : ∀ l : Fin 8, ((vecLane mi l).val : MLDSA.Coeff) = f5 ⟨16 * pairIdx.val + l.val, by omega⟩)
    (hmi1_eq : ∀ l : Fin 8, ((vecLane mi1 l).val : MLDSA.Coeff) = f5 ⟨16 * pairIdx.val + 8 + l.val, by omega⟩)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ mi2 mi3 : M256,
      (∀ {γ : Type} (k : M256 → M256 → Result γ),
        (do
          let (a, b) ← ml_dsa.ntt.avx2.swap_halves mi mi1
          let l ← ml_dsa.ntt.avx2.NTT_LEN_4
          let f ← ml_dsa.ntt.avx2.Lanes.factor l pairIdx
          let (a1, b1) ← ml_dsa.ntt.avx2.butterfly a b f
          let (a2, b2) ← ml_dsa.ntt.avx2.swap_pairs a1 b1
          let l1 ← ml_dsa.ntt.avx2.NTT_LEN_2
          let f1 ← ml_dsa.ntt.avx2.Lanes.factor l1 pairIdx
          let (a3, b3) ← ml_dsa.ntt.avx2.butterfly a2 b2 f1
          let (a4, b4) ← ml_dsa.ntt.avx2.split_lanes a3 b3
          let l2 ← ml_dsa.ntt.avx2.NTT_LEN_1
          let f2 ← ml_dsa.ntt.avx2.Lanes.factor l2 pairIdx
          let (a5, b5) ← ml_dsa.ntt.avx2.butterfly a4 b4 f2
          let (a6, b6) ← ml_dsa.ntt.avx2.interleave_lanes a5 b5
          let (a7, b7) ← ml_dsa.ntt.avx2.swap_halves a6 b6
          let mi2 ← ml_dsa.ntt.avx2.reduce a7
          let mi3 ← ml_dsa.ntt.avx2.reduce b7
          k mi2 mi3) = k mi2 mi3) ∧
      (∀ l : Fin 8,
        -Q_INT < (vecLane mi2 l).val ∧ (vecLane mi2 l).val < Q_INT ∧
        -Q_INT < (vecLane mi3 l).val ∧ (vecLane mi3 l).val < Q_INT ∧
        ((vecLane mi2 l).val : MLDSA.Coeff) =
          vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5 f5)) ⟨16 * pairIdx.val + l.val, by omega⟩ ∧
        ((vecLane mi3 l).val : MLDSA.Coeff) =
          vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5 f5)) ⟨16 * pairIdx.val + 8 + l.val, by omega⟩) := by
  set f6 := vcvioForwardStage 5 f5
  set f7 := vcvioForwardStage 6 f6
  set f8 := vcvioForwardStage 7 f7
  -- 1. swap_halves
  obtain ⟨a, b, hsw0, hsw0_eq⟩ := avx2_swap_halves_spec mi mi1 havx2
  have ha_bd : ∀ l : Fin 8, -(6 * Q_INT) < (vecLane a l).val ∧ (vecLane a l).val < 6 * Q_INT :=
    fin8_elim (by rw [hsw0_eq.1]; exact hmi_bd 0) (by rw [hsw0_eq.2.1]; exact hmi_bd 1)
      (by rw [hsw0_eq.2.2.1]; exact hmi_bd 2) (by rw [hsw0_eq.2.2.2.1]; exact hmi_bd 3)
      (by rw [hsw0_eq.2.2.2.2.1]; exact hmi1_bd 0) (by rw [hsw0_eq.2.2.2.2.2.1]; exact hmi1_bd 1)
      (by rw [hsw0_eq.2.2.2.2.2.2.1]; exact hmi1_bd 2) (by rw [hsw0_eq.2.2.2.2.2.2.2.1]; exact hmi1_bd 3)
  have ha_eq : ∀ l : Fin 8, ((vecLane a l).val : MLDSA.Coeff) =
      f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ :=
    fin8_elim (by rw [hsw0_eq.1]; simpa using hmi_eq 0) (by rw [hsw0_eq.2.1]; simpa using hmi_eq 1)
      (by rw [hsw0_eq.2.2.1]; simpa using hmi_eq 2) (by rw [hsw0_eq.2.2.2.1]; simpa using hmi_eq 3)
      (by rw [hsw0_eq.2.2.2.2.1]; simpa using hmi1_eq 0) (by rw [hsw0_eq.2.2.2.2.2.1]; simpa using hmi1_eq 1)
      (by rw [hsw0_eq.2.2.2.2.2.2.1]; simpa using hmi1_eq 2) (by rw [hsw0_eq.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 3)
  have hb_eq : ∀ l : Fin 8, ((vecLane b l).val : MLDSA.Coeff) =
      f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ :=
    fin8_elim (by rw [hsw0_eq.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 4)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 5)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 6)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi_eq 7)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 4)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 5)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hmi1_eq 6)
      (by rw [hsw0_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hmi1_eq 7)
  -- 2. Stage 5 butterfly (NTT_LEN_4)
  obtain ⟨L4, hL4, hL4_spec⟩ := avx2_lanes_new_spec 32#usize 4#usize false (by decide) (by decide)
  have hL4' : ml_dsa.ntt.avx2.NTT_LEN_4 = ok L4 := by unfold ml_dsa.ntt.avx2.NTT_LEN_4; exact hL4
  obtain ⟨f, hf, hf_lanes⟩ := avx2_lanes_factor_spec L4 pairIdx hp
  have hf_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL4_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf_lanes l).1, (hf_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a1, b1, hbf1, hbf1_spec⟩ := avx2_butterfly_spec a b f (6 * Q_INT)
    (by unfold Q_INT; norm_num) ha_bd hf_cond havx havx2
  have ha1_eq : ∀ l : Fin 8, ((vecLane a1 l).val : MLDSA.Coeff) =
      f6 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ := fun l => by
    have hbf := (hbf1_spec l).2.2.2.2.1
    have hfz := (hL4_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hfz
    rw [(hf_lanes l).1, hfz, ha_eq l, hb_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_left 5 f5 (2 * pairIdx.val + l.val / 4) (by show _ < 32; omega) (l.val % 4) (by show _ < 4; omega)
    dsimp only at hv
    have h1 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4 := by
      show (2 * pairIdx.val + l.val / 4) * (2 * 4) + _ = _; omega
    have h2 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + 2 ^ (7 - (5 : Fin 8).val) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4 := by
      show (2 * pairIdx.val + l.val / 4) * (2 * 4) + 4 + _ = _; omega
    have hz : 2 ^ (5 : Fin 8).val + (2 * pairIdx.val + l.val / 4) = 32 + (pairIdx.val * 2 + l.val / 4) := by
      show 32 + _ = _; omega
    have hv' : f6 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ =
        f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ +
          vcvioZeta (32 + (pairIdx.val * 2 + l.val / 4)) * f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ := by
      simpa only [f6, h1, h2, hz] using hv
    rw [hbf, hv']; rfl
  have hb1_eq : ∀ l : Fin 8, ((vecLane b1 l).val : MLDSA.Coeff) =
      f6 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ := fun l => by
    have hbf := (hbf1_spec l).2.2.2.2.2
    have hfz := (hL4_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hfz
    rw [(hf_lanes l).1, hfz, ha_eq l, hb_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_right 5 f5 (2 * pairIdx.val + l.val / 4) (by show _ < 32; omega) (l.val % 4) (by show _ < 4; omega)
    dsimp only at hv
    have h1 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4 := by
      show (2 * pairIdx.val + l.val / 4) * (2 * 4) + _ = _; omega
    have h2 : (2 * pairIdx.val + l.val / 4) * (2 * 2 ^ (7 - (5 : Fin 8).val)) + 2 ^ (7 - (5 : Fin 8).val) + l.val % 4 =
        16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4 := by
      show (2 * pairIdx.val + l.val / 4) * (2 * 4) + 4 + _ = _; omega
    have hz : 2 ^ (5 : Fin 8).val + (2 * pairIdx.val + l.val / 4) = 32 + (pairIdx.val * 2 + l.val / 4) := by
      show 32 + _ = _; omega
    have hv' : f6 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ =
        f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + l.val % 4, by omega⟩ -
          vcvioZeta (32 + (pairIdx.val * 2 + l.val / 4)) * f5 ⟨16 * pairIdx.val + 8 * (l.val / 4) + 4 + l.val % 4, by omega⟩ := by
      simpa only [f6, h1, h2, hz] using hv
    rw [hbf, hv']; rfl
  -- 3. swap_pairs
  obtain ⟨a2, b2, hsp, hsp_eq⟩ := avx2_swap_pairs_spec a1 b1 havx2
  have hq7 : 7 * Q_INT = 6 * Q_INT + Q_INT := by ring
  have ha2_bd : ∀ l : Fin 8, -(7 * Q_INT) < (vecLane a2 l).val ∧ (vecLane a2 l).val < 7 * Q_INT :=
    fin8_elim (by rw [hq7, hsp_eq.1]; exact ⟨(hbf1_spec 0).1, (hbf1_spec 0).2.1⟩)
      (by rw [hq7, hsp_eq.2.1]; exact ⟨(hbf1_spec 1).1, (hbf1_spec 1).2.1⟩)
      (by rw [hq7, hsp_eq.2.2.1]; exact ⟨(hbf1_spec 0).2.2.1, (hbf1_spec 0).2.2.2.1⟩)
      (by rw [hq7, hsp_eq.2.2.2.1]; exact ⟨(hbf1_spec 1).2.2.1, (hbf1_spec 1).2.2.2.1⟩)
      (by rw [hq7, hsp_eq.2.2.2.2.1]; exact ⟨(hbf1_spec 4).1, (hbf1_spec 4).2.1⟩)
      (by rw [hq7, hsp_eq.2.2.2.2.2.1]; exact ⟨(hbf1_spec 5).1, (hbf1_spec 5).2.1⟩)
      (by rw [hq7, hsp_eq.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 4).2.2.1, (hbf1_spec 4).2.2.2.1⟩)
      (by rw [hq7, hsp_eq.2.2.2.2.2.2.2.1]; exact ⟨(hbf1_spec 5).2.2.1, (hbf1_spec 5).2.2.2.1⟩)
  have ha2_eq : ∀ l : Fin 8, ((vecLane a2 l).val : MLDSA.Coeff) =
      f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ :=
    fin8_elim (by rw [hsp_eq.1]; simpa using ha1_eq 0) (by rw [hsp_eq.2.1]; simpa using ha1_eq 1)
      (by rw [hsp_eq.2.2.1]; simpa using hb1_eq 0) (by rw [hsp_eq.2.2.2.1]; simpa using hb1_eq 1)
      (by rw [hsp_eq.2.2.2.2.1]; simpa using ha1_eq 4) (by rw [hsp_eq.2.2.2.2.2.1]; simpa using ha1_eq 5)
      (by rw [hsp_eq.2.2.2.2.2.2.1]; simpa using hb1_eq 4) (by rw [hsp_eq.2.2.2.2.2.2.2.1]; simpa using hb1_eq 5)
  have hb2_eq : ∀ l : Fin 8, ((vecLane b2 l).val : MLDSA.Coeff) =
      f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ :=
    fin8_elim (by rw [hsp_eq.2.2.2.2.2.2.2.2.1]; simpa using ha1_eq 2)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.1]; simpa using ha1_eq 3)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb1_eq 2)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb1_eq 3)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha1_eq 6)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha1_eq 7)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb1_eq 6)
      (by rw [hsp_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hb1_eq 7)
  -- 4. Stage 6 butterfly (NTT_LEN_2)
  obtain ⟨L2, hL2, hL2_spec⟩ := avx2_lanes_new_spec 64#usize 2#usize false (by decide) (by decide)
  have hL2' : ml_dsa.ntt.avx2.NTT_LEN_2 = ok L2 := by unfold ml_dsa.ntt.avx2.NTT_LEN_2; exact hL2
  obtain ⟨f1, hf1, hf1_lanes⟩ := avx2_lanes_factor_spec L2 pairIdx hp
  have hf1_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f1.zeta l).val ∧ (vecLane f1.zeta l).val ≤ 4190208 ∧
      (vecLane f1.zeta_qinv l).bv = (vecLane f1.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL2_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf1_lanes l).1, (hf1_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a3, b3, hbf2, hbf2_spec⟩ := avx2_butterfly_spec a2 b2 f1 (7 * Q_INT)
    (by unfold Q_INT; norm_num) ha2_bd hf1_cond havx havx2
  have ha3_eq : ∀ l : Fin 8, ((vecLane a3 l).val : MLDSA.Coeff) =
      f7 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ := fun l => by
    have hbf := (hbf2_spec l).2.2.2.2.1
    have hfz := (hL2_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hfz
    rw [(hf1_lanes l).1, hfz, ha2_eq l, hb2_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_left 6 f6 (4 * pairIdx.val + l.val / 2) (by show _ < 64; omega) (l.val % 2) (by show _ < 2; omega)
    dsimp only at hv
    have h1 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2 := by
      show (4 * pairIdx.val + l.val / 2) * (2 * 2) + _ = _; omega
    have h2 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + 2 ^ (7 - (6 : Fin 8).val) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2 := by
      show (4 * pairIdx.val + l.val / 2) * (2 * 2) + 2 + _ = _; omega
    have hz : 2 ^ (6 : Fin 8).val + (4 * pairIdx.val + l.val / 2) = 64 + (pairIdx.val * 4 + l.val / 2) := by
      show 64 + _ = _; omega
    have hv' : f7 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ =
        f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ +
          vcvioZeta (64 + (pairIdx.val * 4 + l.val / 2)) * f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ := by
      simpa only [f7, h1, h2, hz] using hv
    rw [hbf, hv']; rfl
  have hb3_eq : ∀ l : Fin 8, ((vecLane b3 l).val : MLDSA.Coeff) =
      f7 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ := fun l => by
    have hbf := (hbf2_spec l).2.2.2.2.2
    have hfz := (hL2_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hfz
    rw [(hf1_lanes l).1, hfz, ha2_eq l, hb2_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_right 6 f6 (4 * pairIdx.val + l.val / 2) (by show _ < 64; omega) (l.val % 2) (by show _ < 2; omega)
    dsimp only at hv
    have h1 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2 := by
      show (4 * pairIdx.val + l.val / 2) * (2 * 2) + _ = _; omega
    have h2 : (4 * pairIdx.val + l.val / 2) * (2 * 2 ^ (7 - (6 : Fin 8).val)) + 2 ^ (7 - (6 : Fin 8).val) + l.val % 2 =
        16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2 := by
      show (4 * pairIdx.val + l.val / 2) * (2 * 2) + 2 + _ = _; omega
    have hz : 2 ^ (6 : Fin 8).val + (4 * pairIdx.val + l.val / 2) = 64 + (pairIdx.val * 4 + l.val / 2) := by
      show 64 + _ = _; omega
    have hv' : f7 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ =
        f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + l.val % 2, by omega⟩ -
          vcvioZeta (64 + (pairIdx.val * 4 + l.val / 2)) * f6 ⟨16 * pairIdx.val + 4 * (l.val / 2) + 2 + l.val % 2, by omega⟩ := by
      simpa only [f7, h1, h2, hz] using hv
    rw [hbf, hv']; rfl
  -- 5. split_lanes
  obtain ⟨a4, b4, hsl, hsl_eq⟩ := avx2_split_lanes_spec a3 b3 havx2
  have hq8 : 8 * Q_INT = 7 * Q_INT + Q_INT := by ring
  have ha4_bd : ∀ l : Fin 8, -(8 * Q_INT) < (vecLane a4 l).val ∧ (vecLane a4 l).val < 8 * Q_INT :=
    fin8_elim (by rw [hq8, hsl_eq.1]; exact ⟨(hbf2_spec 0).1, (hbf2_spec 0).2.1⟩)
      (by rw [hq8, hsl_eq.2.1]; exact ⟨(hbf2_spec 0).2.2.1, (hbf2_spec 0).2.2.2.1⟩)
      (by rw [hq8, hsl_eq.2.2.1]; exact ⟨(hbf2_spec 2).1, (hbf2_spec 2).2.1⟩)
      (by rw [hq8, hsl_eq.2.2.2.1]; exact ⟨(hbf2_spec 2).2.2.1, (hbf2_spec 2).2.2.2.1⟩)
      (by rw [hq8, hsl_eq.2.2.2.2.1]; exact ⟨(hbf2_spec 4).1, (hbf2_spec 4).2.1⟩)
      (by rw [hq8, hsl_eq.2.2.2.2.2.1]; exact ⟨(hbf2_spec 4).2.2.1, (hbf2_spec 4).2.2.2.1⟩)
      (by rw [hq8, hsl_eq.2.2.2.2.2.2.1]; exact ⟨(hbf2_spec 6).1, (hbf2_spec 6).2.1⟩)
      (by rw [hq8, hsl_eq.2.2.2.2.2.2.2.1]; exact ⟨(hbf2_spec 6).2.2.1, (hbf2_spec 6).2.2.2.1⟩)
  have ha4_eq : ∀ l : Fin 8, ((vecLane a4 l).val : MLDSA.Coeff) =
      f7 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ :=
    fin8_elim (by rw [hsl_eq.1]; simpa using ha3_eq 0) (by rw [hsl_eq.2.1]; simpa using hb3_eq 0)
      (by rw [hsl_eq.2.2.1]; simpa using ha3_eq 2) (by rw [hsl_eq.2.2.2.1]; simpa using hb3_eq 2)
      (by rw [hsl_eq.2.2.2.2.1]; simpa using ha3_eq 4) (by rw [hsl_eq.2.2.2.2.2.1]; simpa using hb3_eq 4)
      (by rw [hsl_eq.2.2.2.2.2.2.1]; simpa using ha3_eq 6) (by rw [hsl_eq.2.2.2.2.2.2.2.1]; simpa using hb3_eq 6)
  have hb4_eq : ∀ l : Fin 8, ((vecLane b4 l).val : MLDSA.Coeff) =
      f7 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ :=
    fin8_elim (by rw [hsl_eq.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 1)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 1)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 3)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 3)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 5)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb3_eq 5)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha3_eq 7)
      (by rw [hsl_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hb3_eq 7)
  -- 6. Stage 7 butterfly (NTT_LEN_1)
  obtain ⟨L1, hL1, hL1_spec⟩ := avx2_lanes_new_spec 128#usize 1#usize false (by decide) (by decide)
  have hL1' : ml_dsa.ntt.avx2.NTT_LEN_1 = ok L1 := by unfold ml_dsa.ntt.avx2.NTT_LEN_1; exact hL1
  obtain ⟨f2, hf2, hf2_lanes⟩ := avx2_lanes_factor_spec L1 pairIdx hp
  have hf2_cond : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f2.zeta l).val ∧ (vecLane f2.zeta l).val ≤ 4190208 ∧
      (vecLane f2.zeta_qinv l).bv = (vecLane f2.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hL1_spec ⟨pairIdx.val, hp⟩ l
    rw [(hf2_lanes l).1, (hf2_lanes l).2]; exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨a5, b5, hbf3, hbf3_spec⟩ := avx2_butterfly_spec a4 b4 f2 (8 * Q_INT)
    (by unfold Q_INT; norm_num) ha4_bd hf2_cond havx havx2
  have ha5_eq : ∀ l : Fin 8, ((vecLane a5 l).val : MLDSA.Coeff) =
      f8 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ := fun l => by
    have hbf := (hbf3_spec l).2.2.2.2.1
    have hfz := (hL1_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte, show (1#usize).val = 1 from rfl,
      show (128#usize).val = 128 from rfl, Nat.div_one] at hfz
    rw [(hf2_lanes l).1, hfz, ha4_eq l, hb4_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_left 7 f7 (8 * pairIdx.val + l.val) (by show _ < 128; omega) 0 (by decide)
    dsimp only at hv
    have h1 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 0 =
        16 * pairIdx.val + 2 * l.val := by
      show (8 * pairIdx.val + l.val) * (2 * 1) + 0 = _; omega
    have h2 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 2 ^ (7 - (7 : Fin 8).val) + 0 =
        16 * pairIdx.val + 2 * l.val + 1 := by
      show (8 * pairIdx.val + l.val) * (2 * 1) + 1 + 0 = _; omega
    have hz : 2 ^ (7 : Fin 8).val + (8 * pairIdx.val + l.val) = 128 + (pairIdx.val * 8 + l.val) := by
      show 128 + _ = _; omega
    have hv' : f8 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ =
        f7 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ +
          vcvioZeta (128 + (pairIdx.val * 8 + l.val)) * f7 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ := by
      simpa only [f8, h1, h2, hz] using hv
    rw [hbf, hv']
  have hb5_eq : ∀ l : Fin 8, ((vecLane b5 l).val : MLDSA.Coeff) =
      f8 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ := fun l => by
    have hbf := (hbf3_spec l).2.2.2.2.2
    have hfz := (hL1_spec ⟨pairIdx.val, hp⟩ l).2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte, show (1#usize).val = 1 from rfl,
      show (128#usize).val = 128 from rfl, Nat.div_one] at hfz
    rw [(hf2_lanes l).1, hfz, ha4_eq l, hb4_eq l, mul_zeta_r_inv] at hbf
    have hv := vcvioForwardStage_right 7 f7 (8 * pairIdx.val + l.val) (by show _ < 128; omega) 0 (by decide)
    dsimp only at hv
    have h1 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 0 =
        16 * pairIdx.val + 2 * l.val := by
      show (8 * pairIdx.val + l.val) * (2 * 1) + 0 = _; omega
    have h2 : (8 * pairIdx.val + l.val) * (2 * 2 ^ (7 - (7 : Fin 8).val)) + 2 ^ (7 - (7 : Fin 8).val) + 0 =
        16 * pairIdx.val + 2 * l.val + 1 := by
      show (8 * pairIdx.val + l.val) * (2 * 1) + 1 + 0 = _; omega
    have hz : 2 ^ (7 : Fin 8).val + (8 * pairIdx.val + l.val) = 128 + (pairIdx.val * 8 + l.val) := by
      show 128 + _ = _; omega
    have hv' : f8 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ =
        f7 ⟨16 * pairIdx.val + 2 * l.val, by omega⟩ -
          vcvioZeta (128 + (pairIdx.val * 8 + l.val)) * f7 ⟨16 * pairIdx.val + 2 * l.val + 1, by omega⟩ := by
      simpa only [f8, h1, h2, hz] using hv
    rw [hbf, hv']
  -- 7. interleave_lanes + swap_halves
  obtain ⟨a6, b6, hil, hil_eq⟩ := avx2_interleave_lanes_spec a5 b5 havx2
  obtain ⟨a7, b7, hsw1, hsw1_eq⟩ := avx2_swap_halves_spec a6 b6 havx2
  have hq9 : 9 * Q_INT = 8 * Q_INT + Q_INT := by ring
  have ha7_bd : ∀ l : Fin 8, -(9 * Q_INT) < (vecLane a7 l).val ∧ (vecLane a7 l).val < 9 * Q_INT :=
    fin8_elim (by rw [hq9, hsw1_eq.1, hil_eq.1]; exact ⟨(hbf3_spec 0).1, (hbf3_spec 0).2.1⟩)
      (by rw [hq9, hsw1_eq.2.1, hil_eq.2.1]; exact ⟨(hbf3_spec 0).2.2.1, (hbf3_spec 0).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.1, hil_eq.2.2.1]; exact ⟨(hbf3_spec 1).1, (hbf3_spec 1).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.1, hil_eq.2.2.2.1]; exact ⟨(hbf3_spec 1).2.2.1, (hbf3_spec 1).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 2).1, (hbf3_spec 2).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 2).2.2.1, (hbf3_spec 2).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 3).1, (hbf3_spec 3).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 3).2.2.1, (hbf3_spec 3).2.2.2.1⟩)
  have hb7_bd : ∀ l : Fin 8, -(9 * Q_INT) < (vecLane b7 l).val ∧ (vecLane b7 l).val < 9 * Q_INT :=
    fin8_elim (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.1]; exact ⟨(hbf3_spec 4).1, (hbf3_spec 4).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.1]; exact ⟨(hbf3_spec 4).2.2.1, (hbf3_spec 4).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 5).1, (hbf3_spec 5).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 5).2.2.1, (hbf3_spec 5).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 6).1, (hbf3_spec 6).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 6).2.2.1, (hbf3_spec 6).2.2.2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ⟨(hbf3_spec 7).1, (hbf3_spec 7).2.1⟩)
      (by rw [hq9, hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ⟨(hbf3_spec 7).2.2.1, (hbf3_spec 7).2.2.2.1⟩)
  have ha7_eq : ∀ l : Fin 8, ((vecLane a7 l).val : MLDSA.Coeff) = f8 ⟨16 * pairIdx.val + l.val, by omega⟩ :=
    fin8_elim (by rw [hsw1_eq.1, hil_eq.1]; simpa using ha5_eq 0)
      (by rw [hsw1_eq.2.1, hil_eq.2.1]; simpa using hb5_eq 0)
      (by rw [hsw1_eq.2.2.1, hil_eq.2.2.1]; simpa using ha5_eq 1)
      (by rw [hsw1_eq.2.2.2.1, hil_eq.2.2.2.1]; simpa using hb5_eq 1)
      (by rw [hsw1_eq.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.1]; simpa using ha5_eq 2)
      (by rw [hsw1_eq.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.1]; simpa using hb5_eq 2)
      (by rw [hsw1_eq.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha5_eq 3)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb5_eq 3)
  have hb7_eq : ∀ l : Fin 8, ((vecLane b7 l).val : MLDSA.Coeff) = f8 ⟨16 * pairIdx.val + 8 + l.val, by omega⟩ :=
    fin8_elim (by rw [hsw1_eq.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.1]; simpa using ha5_eq 4)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.1]; simpa using hb5_eq 4)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.1]; simpa using ha5_eq 5)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.1]; simpa using hb5_eq 5)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha5_eq 6)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using hb5_eq 6)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using ha5_eq 7)
      (by rw [hsw1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hil_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa using hb5_eq 7)
  -- 8. reduce a7, reduce b7
  obtain ⟨mi2, hmi2, hmi2_spec⟩ := avx2_reduce_spec a7 havx havx2
    (fun l => ⟨by have := (ha7_bd l).1; unfold Q_INT at *; omega, by have := (ha7_bd l).2; unfold Q_INT at *; omega⟩)
  obtain ⟨mi3, hmi3, hmi3_spec⟩ := avx2_reduce_spec b7 havx havx2
    (fun l => ⟨by have := (hb7_bd l).1; unfold Q_INT at *; omega, by have := (hb7_bd l).2; unfold Q_INT at *; omega⟩)
  refine ⟨mi2, mi3, ?_, fun l => ?_⟩
  · intro γ k
    rw [hsw0, bind_ok_prod, hL4', bind_ok, hf, bind_ok, hbf1, bind_ok_prod,
        hsp, bind_ok_prod, hL2', bind_ok, hf1, bind_ok, hbf2, bind_ok_prod,
        hsl, bind_ok_prod, hL1', bind_ok, hf2, bind_ok, hbf3, bind_ok_prod,
        hil, bind_ok_prod, hsw1, bind_ok_prod, hmi2, bind_ok, hmi3, bind_ok]
  · refine ⟨(hmi2_spec l).1, (hmi2_spec l).2.1, (hmi3_spec l).1, (hmi3_spec l).2.1, ?_, ?_⟩
    · rw [(hmi2_spec l).2.2, ha7_eq l]
    · rw [(hmi3_spec l).2.2, hb7_eq l]


private theorem avx2_ntt_loop1_loop0_spec
    (e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256))
    (j : Usize) (hj : j.val < 4)
    (x : Array M256 8#usize)
    (f5 : Fin 256 → MLDSA.Coeff)
    (hx_bd : ∀ (m l : Fin 8),
      -(6 * Q_INT) < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < 6 * Q_INT)
    (hx_eq : ∀ (m l : Fin 8),
      ((vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
        f5 ⟨64 * j.val + 8 * m.val + l.val, by omega⟩)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∀ (rem : Nat) (p0 : Usize)
      (back : Slice M256 →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
        core.slice.iter.ChunksExactMut M256)
      (block : Slice M256),
      p0.val + rem = 4 →
      (hblen : block.val.length = 8) →
      ∃ (block_f : Slice M256)
        (back_f : Slice M256 → core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256)
        (hbf_len : block_f.val.length = 8),
        ml_dsa.ntt.avx2.ntt_loop1_loop0 { start := p0, «end» := 4#usize } back e j block x =
          ok (e.iter, e.count, block_f, back_f) ∧
        (∀ s cem, back_f s cem = back s { e with iter := cem }) ∧
        (∀ (m : Fin 8), m.val < 2 * p0.val →
          block_f.val[m.val]'(by rw [hbf_len]; exact m.isLt) = block.val[m.val]'(by rw [hblen]; exact m.isLt)) ∧
        (∀ (m : Fin 8) (l : Fin 8), 2 * p0.val ≤ m.val →
          -Q_INT < (vecLane (block_f.val[m.val]'(by rw [hbf_len]; exact m.isLt)) l).val ∧
          (vecLane (block_f.val[m.val]'(by rw [hbf_len]; exact m.isLt)) l).val < Q_INT ∧
          ((vecLane (block_f.val[m.val]'(by rw [hbf_len]; exact m.isLt)) l).val : MLDSA.Coeff) =
            vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5 f5))
              ⟨64 * j.val + 8 * m.val + l.val, by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro p0 back block hp0 hblen
    refine ⟨block, fun s cem => back s { e with iter := cem }, hblen, ?_, fun _ _ => rfl,
      fun _ _ => rfl, fun m _ hge => by omega⟩
    unfold ml_dsa.ntt.avx2.ntt_loop1_loop0
    apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop1_loop0.body
    rw [range_next_usize_ge p0 4#usize (by show 4 ≤ p0.val; omega), bind_ok_prod]
  | succ rem ih =>
    intro p0 back block hp0 hblen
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
    set mi := x.val[i2.val]'(by rw [x.property]; show i2.val < 8; omega)
    have hmi : Array.index_usize x i2 = ok mi := array8_index_ok x i2 (by omega)
    obtain ⟨i3, hi3, hi3_val⟩ := usize_add_ok i2 1#usize (by have : (1#usize).val = 1 := rfl; rw [this]; omega)
    have hi3_val' : i3.val = 2 * p0.val + 1 := by have h1 : (1#usize).val = 1 := rfl; rw [h1] at hi3_val; omega
    set mi1 := x.val[i3.val]'(by rw [x.property]; show i3.val < 8; omega)
    have hmi1 : Array.index_usize x i3 = ok mi1 := array8_index_ok x i3 (by omega)
    have hmi_bd' : ∀ l : Fin 8, -(6 * Q_INT) < (vecLane mi l).val ∧ (vecLane mi l).val < 6 * Q_INT := fun l =>
      hx_bd ⟨i2.val, by omega⟩ l
    have hmi1_bd' : ∀ l : Fin 8, -(6 * Q_INT) < (vecLane mi1 l).val ∧ (vecLane mi1 l).val < 6 * Q_INT := fun l =>
      hx_bd ⟨i3.val, by omega⟩ l
    have hmi_eq' : ∀ l : Fin 8, ((vecLane mi l).val : MLDSA.Coeff) = f5 ⟨16 * i1.val + l.val, by omega⟩ := fun l => by
      have h := hx_eq ⟨i2.val, by omega⟩ l; dsimp only at h
      have hidx : 64 * j.val + 8 * i2.val + l.val = 16 * i1.val + l.val := by omega
      simpa only [hidx] using h
    have hmi1_eq' : ∀ l : Fin 8, ((vecLane mi1 l).val : MLDSA.Coeff) = f5 ⟨16 * i1.val + 8 + l.val, by omega⟩ := fun l => by
      have h := hx_eq ⟨i3.val, by omega⟩ l; dsimp only at h
      have hidx : 64 * j.val + 8 * i3.val + l.val = 16 * i1.val + 8 + l.val := by omega
      simpa only [hidx] using h
    obtain ⟨mi2, mi3, hpair, hpair_spec⟩ := avx2_ntt_pair_spec mi mi1 i1 (by omega) f5
      hmi_bd' hmi1_bd' hmi_eq' hmi1_eq' havx havx2
    obtain ⟨_, b0_back, hb0_idx, hb0_back⟩ := slice8_index_mut_ok block i2 hblen (by omega)
    set block1 := b0_back mi2
    have hb1_len : block1.val.length = 8 := by rw [hb0_back]; simp [hblen]
    obtain ⟨_, b1_back, hb1_idx, hb1_back⟩ := slice8_index_mut_ok block1 i3 hb1_len (by omega)
    set block2 := b1_back mi3
    have hb2_len : block2.val.length = 8 := by rw [hb1_back]; simp [hb1_len]
    set back' : Slice M256 →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
        core.slice.iter.ChunksExactMut M256 :=
      fun s e1 => let ⟨cem, _⟩ := e1; back s { e with iter := cem }
    set it1 : core.ops.range.Range Usize := { start := p1, «end» := 4#usize }
    obtain ⟨block_f, back_f, hbf_len, hrec, hbf_back, hbf_lt, hbf_ge⟩ :=
      ih p1 back' block2 (by omega) hb2_len
    refine ⟨block_f, back_f, hbf_len, ?_, fun s cem => by rw [hbf_back], ?_, ?_⟩
    · unfold ml_dsa.ntt.avx2.ntt_loop1_loop0
      apply loop_step_cont (a' := (it1, back', block2))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop1_loop0.body
        rw [hnext, bind_ok_prod]; dsimp only
        rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hmi, bind_ok, hi3, bind_ok, hmi1, bind_ok]
        rw [hpair]
        rw [hb0_idx, bind_ok_prod, bind_ok, hb1_idx, bind_ok_prod]
      · exact hrec
    · intro m hm
      rw [hbf_lt m (by omega)]
      have hne1 : i3.val ≠ m.val := by omega
      have hne0 : i2.val ≠ m.val := by omega
      simp only [block2, hb1_back, block1, hb0_back, List.getElem_set_ne hne1, List.getElem_set_ne hne0]
    · intro m l hge
      by_cases hm2 : 2 * p1.val ≤ m.val
      · exact hbf_ge m l hm2
      · rw [hbf_lt m (by omega)]
        by_cases heq1 : m.val = i3.val
        · have hget : block2.val[m.val]'(by omega) = mi3 := by
            simp only [block2, hb1_back, heq1, List.getElem_set_self]
          rw [hget]
          have h := hpair_spec l
          have hidx : 16 * i1.val + 8 + l.val = 64 * j.val + 8 * m.val + l.val := by omega
          exact ⟨h.2.2.1, h.2.2.2.1, by simpa only [hidx] using h.2.2.2.2.2⟩
        · have heq0 : m.val = i2.val := by omega
          have hne1 : i3.val ≠ m.val := Ne.symm heq1
          have hget : block2.val[m.val]'(by omega) = mi2 := by
            have h1 : block2.val = block1.val.set i3.val mi3 := hb1_back mi3
            have h0 : block1.val = block.val.set i2.val mi2 := hb0_back mi2
            simp only [h1, h0]
            rw [List.getElem_set_ne hne1]
            simp only [heq0, List.getElem_set_self]
          rw [hget]
          have h := hpair_spec l
          have hidx : 16 * i1.val + l.val = 64 * j.val + 8 * m.val + l.val := by omega
          exact ⟨h.1, h.2.1, by simpa only [hidx] using h.2.2.2.2.1⟩

private theorem avx2_ntt_loop1_spec
    (v1 : Array M256 32#usize)
    (f3 : Fin 256 → MLDSA.Coeff)
    (hv1_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -(4 * Q_INT) < (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val ∧
      (vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l).val < 4 * Q_INT)
    (hv1_eq : ∀ i : Fin 256, vec32Coeffs v1 i = f3 i)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ (e2 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256))
      (back : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
        core.slice.iter.ChunksExactMut M256)
      (hblen_f : (back e2).slice.val.length = 32),
      ml_dsa.ntt.avx2.ntt_loop1
        { start := 0#usize, «end» := 4#usize } (fun cem1 => cem1)
        { slice := Slice.from v1.val (by rw [v1.property]; scalar_tac), chunk_size := 8, i := 0 } 0#usize =
        ok (e2, back) ∧
      (∀ (blk : Fin 32) (l : Fin 8),
        -Q_INT < (vecLane ((back e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val ∧
        (vecLane ((back e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val < Q_INT ∧
        ((vecLane ((back e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val : MLDSA.Coeff) =
          vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5
            (vcvioForwardStage 4 (vcvioForwardStage 3 f3)))) ⟨8 * blk.val + l.val, by omega⟩) := by
  set f4 := vcvioForwardStage 3 f3
  set f5 := vcvioForwardStage 4 f4
  set f8 := vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5 f5))
  set s0 : Slice M256 := Slice.from v1.val (by rw [v1.property]; scalar_tac)
  have hs0_len : s0.val.length = 32 := by simp [s0, v1.property]
  have hloop : ∀ (rem : Nat) (j0 : Usize)
      (back : core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256),
      j0.val + rem = 4 →
      (∀ (cem : core.slice.iter.ChunksExactMut M256) (hclen : cem.slice.val.length = 32),
        (∀ (blk : Fin 32) (l : Fin 8), 8 * j0.val ≤ blk.val →
          -Q_INT < (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val ∧
          (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val < Q_INT ∧
          ((vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val : MLDSA.Coeff) = f8 ⟨8 * blk.val + l.val, by omega⟩) →
        ∃ (hbl : (back cem).slice.val.length = 32),
          ∀ (blk : Fin 32) (l : Fin 8),
            -Q_INT < (vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val ∧
            (vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val < Q_INT ∧
            ((vecLane ((back cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val : MLDSA.Coeff) = f8 ⟨8 * blk.val + l.val, by omega⟩) →
      ∃ (e2 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256))
        (back_f : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut M256) →
          core.slice.iter.ChunksExactMut M256)
        (hblen_f : (back_f e2).slice.val.length = 32),
        ml_dsa.ntt.avx2.ntt_loop1 { start := 0#usize, «end» := 4#usize } back
          { slice := s0, chunk_size := 8, i := 8 * j0.val } j0 = ok (e2, back_f) ∧
        (∀ (blk : Fin 32) (l : Fin 8),
          -Q_INT < (vecLane ((back_f e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val ∧
          (vecLane ((back_f e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val < Q_INT ∧
          ((vecLane ((back_f e2).slice.val[blk.val]'(by rw [hblen_f]; exact blk.isLt)) l).val : MLDSA.Coeff) = f8 ⟨8 * blk.val + l.val, by omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro j0 back hj0 hback
      have hge : ¬(8 * j0.val + 8 ≤ s0.val.length) := by rw [hs0_len]; omega
      set cem0 : core.slice.iter.ChunksExactMut M256 := { slice := s0, chunk_size := 8, i := 8 * j0.val }
      obtain ⟨hbl, hres⟩ := hback cem0 hs0_len (fun blk _ h => by omega)
      refine ⟨{ iter := cem0, count := j0 }, fun e1 => back e1.iter, hbl, ?_, hres⟩
      unfold ml_dsa.ntt.avx2.ntt_loop1
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop1.body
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
      set x : Array M256 8#usize := Array.from ((List.range 8).map (fun m => block.val.getD m ⟨0#256⟩)) (by simp)
      have hx_get : ∀ m : Fin 8,
          x.val[m.val]'(by rw [x.property]; exact m.isLt) =
            v1.val[8 * j0.val + m.val]'(by rw [v1.property]; show 8 * j0.val + m.val < 32; omega) := fun m => by
        have hbv : block.val = (s0.val.drop (8 * j0.val)).take 8 := Slice.from_val _ _
        have hsv : s0.val = v1.val := Slice.from_val _ _
        simp only [x, Array.from_val, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, hbv, hsv]
        rw [List.getElem?_eq_getElem (by simp [v1.property]; omega)]
        simp only [Option.getD_some, List.getElem_take, List.getElem_drop]
      have hx_bd : ∀ (m l : Fin 8),
          -(4 * Q_INT) < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
          (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < 4 * Q_INT := fun m l => by
        rw [hx_get m]; exact hv1_bd ⟨8 * j0.val + m.val, by omega⟩ l
      have hnb := pow2_numBits_gt_1000
      -- Stage 3: ntt_layer_1 x 8 (2*j0)
      obtain ⟨i1, hi1, hi1_val⟩ := usize_mul_ok 2#usize j0 (by show 2 * j0.val < _; omega)
      have hi1_val' : i1.val = 2 * j0.val := hi1_val
      obtain ⟨x1, hx1, hx1_bd, hx1_eq⟩ := avx2_ntt_layer_1_spec x 8#usize i1 (4 * Q_INT)
        (by show 8 + i1.val + 1 < 256; omega) (by unfold Q_INT; norm_num) hx_bd havx havx2
      have hx1_f4 : ∀ (m l : Fin 8),
          ((vecLane (x1.val[m.val]'(by rw [x1.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            f4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l => by
        set blk : Fin 2 := ⟨m.val / 4, by omega⟩
        by_cases hrem : m.val % 4 < 2
        · have hm_eq : 4 * blk.val + m.val % 4 = m.val := by simp [blk]; omega
          have h := (hx1_eq blk ⟨m.val % 4, hrem⟩ l).1
          dsimp only at h; simp only [hm_eq] at h
          rw [h, hx_get m, hx_get ⟨m.val + 2, by omega⟩]
          have hv := vcvioForwardStage_left 3 f3 (2 * j0.val + blk.val) (by show _ < 8; omega) (8 * (m.val % 4) + l.val) (by show _ < 16; omega)
          dsimp only at hv
          have h1 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + (8 * (m.val % 4) + l.val) =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 16) + _ = _; simp [blk]; omega
          have h2 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + 2 ^ (7 - (3 : Fin 8).val) + (8 * (m.val % 4) + l.val) =
              64 * j0.val + 8 * (m.val + 2) + l.val := by show _ * (2 * 16) + 16 + _ = _; simp [blk]; omega
          have hz : 2 ^ (3 : Fin 8).val + (2 * j0.val + blk.val) = (8#usize).val + i1.val + blk.val := by
            have h8 : (8#usize).val = 8 := rfl; rw [h8]; show 8 + _ = _; omega
          have hv' : f4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              f3 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ +
                vcvioZeta ((8#usize).val + i1.val + blk.val) * f3 ⟨64 * j0.val + 8 * (m.val + 2) + l.val, by omega⟩ := by
            simpa only [f4, h1, h2, hz] using hv
          rw [hv', ← hv1_eq ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩,
              ← hv1_eq ⟨64 * j0.val + 8 * (m.val + 2) + l.val, by omega⟩]
          have hb1 : 64 * j0.val + 8 * m.val + l.val = 8 * (8 * j0.val + m.val) + l.val := by omega
          have hb2 : 64 * j0.val + 8 * (m.val + 2) + l.val = 8 * (8 * j0.val + (m.val + 2)) + l.val := by omega
          simp only [hb1, hb2, vec32Coeffs_blk v1 ⟨8 * j0.val + m.val, by omega⟩ l,
            vec32Coeffs_blk v1 ⟨8 * j0.val + (m.val + 2), by omega⟩ l]
        · have hm_eq : 4 * blk.val + (m.val % 4 - 2) + 2 = m.val := by simp [blk]; omega
          have hm_lo : 4 * blk.val + (m.val % 4 - 2) = m.val - 2 := by simp [blk]; omega
          have h := (hx1_eq blk ⟨m.val % 4 - 2, by omega⟩ l).2
          dsimp only at h; simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx_get ⟨m.val - 2, by omega⟩, hx_get m]
          have hv := vcvioForwardStage_right 3 f3 (2 * j0.val + blk.val) (by show _ < 8; omega) (8 * (m.val % 4 - 2) + l.val) (by show _ < 16; omega)
          dsimp only at hv
          have h1 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + (8 * (m.val % 4 - 2) + l.val) =
              64 * j0.val + 8 * (m.val - 2) + l.val := by show _ * (2 * 16) + _ = _; simp [blk]; omega
          have h2 : (2 * j0.val + blk.val) * (2 * 2 ^ (7 - (3 : Fin 8).val)) + 2 ^ (7 - (3 : Fin 8).val) + (8 * (m.val % 4 - 2) + l.val) =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 16) + 16 + _ = _; simp [blk]; omega
          have hz : 2 ^ (3 : Fin 8).val + (2 * j0.val + blk.val) = (8#usize).val + i1.val + blk.val := by
            have h8 : (8#usize).val = 8 := rfl; rw [h8]; show 8 + _ = _; omega
          have hv' : f4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              f3 ⟨64 * j0.val + 8 * (m.val - 2) + l.val, by omega⟩ -
                vcvioZeta ((8#usize).val + i1.val + blk.val) * f3 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := by
            simpa only [f4, h1, h2, hz] using hv
          rw [hv', ← hv1_eq ⟨64 * j0.val + 8 * (m.val - 2) + l.val, by omega⟩,
              ← hv1_eq ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩]
          have hb1 : 64 * j0.val + 8 * (m.val - 2) + l.val = 8 * (8 * j0.val + (m.val - 2)) + l.val := by omega
          have hb2 : 64 * j0.val + 8 * m.val + l.val = 8 * (8 * j0.val + m.val) + l.val := by omega
          simp only [hb1, hb2, vec32Coeffs_blk v1 ⟨8 * j0.val + (m.val - 2), by omega⟩ l,
            vec32Coeffs_blk v1 ⟨8 * j0.val + m.val, by omega⟩ l]
      -- Stage 4: ntt_layer_2 x1 16 (4*j0)
      obtain ⟨i2, hi2, hi2_val⟩ := usize_mul_ok 4#usize j0 (by show 4 * j0.val < _; omega)
      have hi2_val' : i2.val = 4 * j0.val := hi2_val
      obtain ⟨x2, hx2, hx2_bd, hx2_eq⟩ := avx2_ntt_layer_2_spec x1 16#usize i2 (4 * Q_INT + Q_INT)
        (by show 16 + i2.val + 3 < 256; omega) (by unfold Q_INT; norm_num) hx1_bd havx havx2
      have hx2_bd6 : ∀ (m l : Fin 8),
          -(6 * Q_INT) < (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val ∧
          (vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val < 6 * Q_INT := fun m l => by
        have h := hx2_bd m l; exact ⟨by omega, by omega⟩
      have hx2_f5 : ∀ (m l : Fin 8),
          ((vecLane (x2.val[m.val]'(by rw [x2.property]; exact m.isLt)) l).val : MLDSA.Coeff) =
            f5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := fun m l => by
        set blk : Fin 4 := ⟨m.val / 2, by omega⟩
        by_cases hev : m.val % 2 = 0
        · have hm_eq : 2 * blk.val = m.val := by simp [blk]; omega
          have h := (hx2_eq blk l).1
          simp only [hm_eq] at h
          rw [h, hx1_f4 m l, hx1_f4 ⟨m.val + 1, by omega⟩ l]
          have hv := vcvioForwardStage_left 4 f4 (4 * j0.val + blk.val) (by show _ < 16; omega) l.val (by show _ < 8; omega)
          dsimp only at hv
          have h1 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + l.val =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 8) + _ = _; simp [blk]; omega
          have h2 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + 2 ^ (7 - (4 : Fin 8).val) + l.val =
              64 * j0.val + 8 * (m.val + 1) + l.val := by show _ * (2 * 8) + 8 + _ = _; simp [blk]; omega
          have hz : 2 ^ (4 : Fin 8).val + (4 * j0.val + blk.val) = (16#usize).val + i2.val + blk.val := by
            have h16 : (16#usize).val = 16 := rfl; rw [h16]; show 16 + _ = _; omega
          have hv' : f5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              f4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ +
                vcvioZeta ((16#usize).val + i2.val + blk.val) * f4 ⟨64 * j0.val + 8 * (m.val + 1) + l.val, by omega⟩ := by
            simpa only [f5, h1, h2, hz] using hv
          rw [hv']
        · have hm_eq : 2 * blk.val + 1 = m.val := by simp [blk]; omega
          have hm_lo : 2 * blk.val = m.val - 1 := by simp [blk]; omega
          have h := (hx2_eq blk l).2
          simp only [hm_eq] at h; simp only [hm_lo] at h
          rw [h, hx1_f4 ⟨m.val - 1, by omega⟩ l, hx1_f4 m l]
          have hv := vcvioForwardStage_right 4 f4 (4 * j0.val + blk.val) (by show _ < 16; omega) l.val (by show _ < 8; omega)
          dsimp only at hv
          have h1 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + l.val =
              64 * j0.val + 8 * (m.val - 1) + l.val := by show _ * (2 * 8) + _ = _; simp [blk]; omega
          have h2 : (4 * j0.val + blk.val) * (2 * 2 ^ (7 - (4 : Fin 8).val)) + 2 ^ (7 - (4 : Fin 8).val) + l.val =
              64 * j0.val + 8 * m.val + l.val := by show _ * (2 * 8) + 8 + _ = _; simp [blk]; omega
          have hz : 2 ^ (4 : Fin 8).val + (4 * j0.val + blk.val) = (16#usize).val + i2.val + blk.val := by
            have h16 : (16#usize).val = 16 := rfl; rw [h16]; show 16 + _ = _; omega
          have hv' : f5 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ =
              f4 ⟨64 * j0.val + 8 * (m.val - 1) + l.val, by omega⟩ -
                vcvioZeta ((16#usize).val + i2.val + blk.val) * f4 ⟨64 * j0.val + 8 * m.val + l.val, by omega⟩ := by
            simpa only [f5, h1, h2, hz] using hv
          rw [hv']
      -- Stages 5, 6, 7 + reduce via ntt_loop1_loop0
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
      obtain ⟨block1, back1, hb1_len, hinner, hback1_eq, _, hb1_spec⟩ :=
        avx2_ntt_loop1_loop0_spec e1 j0 hj0_lt x2 f5 hx2_bd6 hx2_f5 havx havx2
          4 0#usize (fun s e' => (next_back e' (some (j0, s))).iter) block (by decide) hblen
      set back_next : core.slice.iter.ChunksExactMut M256 → core.slice.iter.ChunksExactMut M256 :=
        fun cem2 => back (back1 block1 cem2)
      have hback_next : ∀ (cem : core.slice.iter.ChunksExactMut M256) (hclen : cem.slice.val.length = 32),
          (∀ (blk : Fin 32) (l : Fin 8), 8 * j1.val ≤ blk.val →
            -Q_INT < (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val ∧
            (vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val < Q_INT ∧
            ((vecLane (cem.slice.val[blk.val]'(by rw [hclen]; exact blk.isLt)) l).val : MLDSA.Coeff) = f8 ⟨8 * blk.val + l.val, by omega⟩) →
          ∃ (hbl : (back_next cem).slice.val.length = 32),
            ∀ (blk : Fin 32) (l : Fin 8),
              -Q_INT < (vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val ∧
              (vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val < Q_INT ∧
              ((vecLane ((back_next cem).slice.val[blk.val]'(by rw [hbl]; exact blk.isLt)) l).val : MLDSA.Coeff) = f8 ⟨8 * blk.val + l.val, by omega⟩ := by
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
          simp only [h_elt]
          have h := hb1_spec ⟨blk.val - 8 * j0.val, by omega⟩ l (Nat.zero_le _)
          dsimp only at h
          have hidx : 64 * j0.val + 8 * (blk.val - 8 * j0.val) + l.val = 8 * blk.val + l.val := by omega
          exact ⟨h.1, h.2.1, by simpa only [hidx] using h.2.2⟩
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
      obtain ⟨e2, back_f, hr_len, hrec, hr_spec⟩ := ih j1 back_next (by omega) hback_next
      refine ⟨e2, back_f, hr_len, ?_, hr_spec⟩
      unfold ml_dsa.ntt.avx2.ntt_loop1
      apply loop_step_cont (a' := (back_next, cem1, j1))
      · dsimp only; unfold ml_dsa.ntt.avx2.ntt_loop1.body
        have hnext : core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
            { iter := cem0, count := j0 } = ok (some (j0, block), e1, next_back) := by
          unfold core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
          dsimp only [cem0, block, e1, cem1, j1, next_back]
          rw [if_pos hle]; congr 1; congr 1; congr 1
          funext e' o; cases o with | none => rfl | some p => cases p; rfl
        rw [hnext, bind_ok_prod3]; dsimp only
        change (do let x_1 ← Aeneas.Std.Mono.array_from_fn block
                   let i1_1 ← 2#usize * j0
                   let x1_1 ← ml_dsa.ntt.avx2.ntt_layer_1 x_1 8#usize i1_1
                   let i2_1 ← 4#usize * j0
                   let x2_1 ← ml_dsa.ntt.avx2.ntt_layer_2 x1_1 16#usize i2_1
                   let (cem1_1, i3_1, block1_1, back1_1) ← ml_dsa.ntt.avx2.ntt_loop1_loop0
                     { start := 0#usize, «end» := 4#usize }
                     (fun s e' => (next_back e' (some (j0, s))).iter) e1 j0 block x2_1
                   ok (cont (fun cem2 => back (back1_1 block1_1 cem2), cem1_1, i3_1))) = _
        have hfn : Aeneas.Std.Mono.array_from_fn block = ok x := rfl
        simp only [hfn, hi1, hx1, hi2, hx2, hinner, bind_tc_ok, bind_ok_prod4]; rfl
      · rw [hcem1_eq]; exact hrec
  exact hloop 4 0#usize (fun cem1 => cem1) (by decide) (fun cem hclen hc => ⟨hclen, fun blk l => hc blk l (Nat.zero_le _)⟩)

theorem avx2_ntt_spec
    (input : Array module_lattice.algebra.Elem 256#usize)
    (hcan : elemArrayCanonical input)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ out : Array module_lattice.algebra.Elem 256#usize,
      ml_dsa.ntt.avx2.ntt input = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256, elemArrayToCoeffs out i =
        (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs input))).coeffs.get i := by
  unfold ml_dsa.ntt.avx2.ntt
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
  obtain ⟨v1, hv1, hv1_bd, hv1_eq⟩ := avx2_ntt_loop0_spec v0 hv0_bd havx havx2
  set f3 := vcvioForwardStage 2 (vcvioForwardStage 1 (vcvioForwardStage 0 (vec32Coeffs v0)))
  obtain ⟨e2, back, hback_len, hloop1, hback_spec⟩ :=
    avx2_ntt_loop1_spec v1 f3 hv1_bd hv1_eq havx havx2
  set v2 : Array M256 32#usize := Array.from (back e2).slice.val hback_len
  have hv2_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT ≤ (vecLane (v2.val[blk.val]'(by rw [v2.property]; exact blk.isLt)) l).val ∧
      (vecLane (v2.val[blk.val]'(by rw [v2.property]; exact blk.isLt)) l).val < Q_INT := fun blk l => by
    simp only [v2, Array.from_val]
    have h := hback_spec blk l; exact ⟨by omega, h.2.1⟩
  obtain ⟨out, hout, hout_can, hout_eq⟩ := avx2_store_spec v2 havx havx2 hv2_bd
  refine ⟨out, ?_, hout_can, ?_⟩
  · rw [hv0, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter
    rw [bind_ok, hv1, bind_ok]
    unfold Array.to_slice_mut lift core.slice.Slice.chunks_exact_mut
      Aeneas.Std.Mono.iter_enumerate_mut
      core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    rw [bind_ok_prod]
    simp only [show (8#usize).val > 0 by decide, ↓reduceIte]
    rw [bind_ok_prod, bind_ok_prod, bind_ok_prod]
    have hs_eq : v1.to_slice = Slice.from v1.val (by rw [v1.property]; scalar_tac) := rfl
    have h8_eq : (8#usize).val = 8 := rfl
    simp only [hs_eq, h8_eq]
    rw [hloop1, bind_ok_prod]
    have hv2_eq : v1.from_slice (back e2).slice = v2 := by
      unfold Array.from_slice
      simp only [hback_len, show (32#usize).val = 32 from rfl, ↓reduceDIte, v2, Array.from]
    rw [hv2_eq]
    exact hout
  · intro i
    set blk : Fin 32 := ⟨i.val / 8, by omega⟩
    set l : Fin 8 := ⟨i.val % 8, by omega⟩
    have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
    rw [hi_eq, hout_eq blk l]
    have h := (hback_spec blk l).2.2
    simp only [v2, Array.from_val]
    have hntt := vcvioNtt_eq_stages (Vector.ofFn (elemArrayToCoeffs input)) ⟨8 * blk.val + l.val, by omega⟩
    rw [h, hntt]
    dsimp only [f3]
    have heq : elemArrayToCoeffs input = (fun j : Fin 256 => (Vector.ofFn (elemArrayToCoeffs input)).get j) :=
      funext (fun j => (Vector.get_ofFn _ j).symm)
    rw [hv0_coeffs]; (conv_lhs => rw [heq]); rfl

end MlDsaExtracted.NttAvx2TopSpec
