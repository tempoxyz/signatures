import Avx2.Funs
import Platform.Compress

open Aeneas Aeneas.Std Result
open core.core_arch.x86.avx core.core_arch.x86.avx2
namespace slhdsa.Avx2
open Spec.SHA256

abbrev Reg := core.core_arch.x86.__m256i

export ProofCommon.Sha256LaneGeneric (laneState laneState_make Ring Trace setSame setOther)

private theorem constants : ∀ i : Fin 64,
    (Avx2Rust.sha256.K.val[i.val]!).bv = Spec.SHA256.K[i.val]! := by
  unfold Avx2Rust.sha256.K Spec.SHA256.K
  decide

theorem step_spec (t : Usize) (state : Array Reg 8#usize) (w : Array Reg 16#usize)
    (W : Fin 8 → List Word) (initial : Fin 8 → State) (ht : t.val < 64)
    (hr : Ring w W t.val) (hs : Trace state W initial t.val)
    (rec : ∀ k, 16 ≤ k → k < 64 → ∀ j, (W j)[k]! = ssig1 (W j)[k-2]! + (W j)[k-7]! +
      ssig0 (W j)[k-15]! + (W j)[k-16]!) :
    Avx2Rust.sha256.x86.avx2.compression_step t state w ⦃ s r =>
      Trace s W initial (t.val+1) ∧ Ring r W (t.val+1) ⦄ := by
  unfold Avx2Rust.sha256.x86.avx2.compression_step
  simp (disch := first | decide | exact ht) only [ProofCommon.Sha256LaneGeneric.readSlotOk, bind_ok]
  step as ⟨kword, hkword⟩
  step as ⟨slot, hslot⟩
  apply WP.spec_bind (Pₘ := fun r => Ring r W (t.val+1) ∧ ∀ j, r.val[t.val%16]! j = (W j)[t.val]!)
  · split
    · rename_i hi
      have ht16 : 16 ≤ t.val := by scalar_tac
      simp only [_mm256_srli_epi32, _mm256_slli_epi32, _mm256_or_si256, _mm256_xor_si256, _mm256_add_epi32, bind_ok]
      step*
      have hx := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := x) (k := t.val - 15)
        (by rw [getElem!_pos w.val i2.val (by scalar_tac)]; exact x_post) (by omega) (by omega) (by omega)
      have hy := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := y) (k := t.val - 2)
        (by rw [getElem!_pos w.val i4.val (by scalar_tac)]; exact y_post) (by omega) (by omega) (by omega)
      have h16 := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := mi17) (k := t.val - 16)
        (by rw [getElem!_pos w.val slot.val (by scalar_tac)]; exact mi17_post) (by omega) (by omega) (by omega)
      have h7 := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := mi18) (k := t.val - 7)
        (by rw [getElem!_pos w.val i6.val (by scalar_tac)]; exact mi18_post) (by omega) (by omega) (by omega)
      refine ProofCommon.Sha256LaneGeneric.Ring.step_ge16 hr ht16 hslot r_post (fun j => ?_)
      rw [rec _ ht16 ht]
      simp only [hx, hy, h16, h7]
      exact ProofCommon.Sha256LaneGeneric.schedule_add_rearrange (ssig0 (W j)[t.val - 15]!) (ssig1 (W j)[t.val - 2]!) _ _
    · rename_i hi
      have ht16 : t.val < 16 := by scalar_tac
      simp only [step_simps]
      exact ProofCommon.Sha256LaneGeneric.Ring.step_lt16 hr ht16
  · rintro r ⟨hnext, hget⟩
    have hslot_lt : slot.val < (16#usize).val := by change slot.val < 16; omega
    simp only [_mm256_srli_epi32, _mm256_slli_epi32, _mm256_or_si256, _mm256_xor_si256,
      _mm256_and_si256, _mm256_andnot_si256, _mm256_set1_epi32, _mm256_add_epi32, lift, bind_ok]
    simp (disch := first | decide | exact hslot_lt) only [ProofCommon.Sha256LaneGeneric.readSlotOk, bind_ok, step_simps]
    refine ⟨ProofCommon.Sha256LaneGeneric.Trace.step hs (fun j => ?_), hnext⟩
    have hk := constants ⟨t.val, ht⟩
    have hw := hget j
    rw [ProofCommon.Sha256LaneGeneric.laneState_make]
    have kc : I32.bv (UScalar.hcast .I32 kword) = K[t.val]! := by
      change kword.bv = _
      change (Avx2Rust.sha256.K.val[t.val]!).bv = _ at hk
      rw [getElem!_pos _ _ (by scalar_tac)] at hk
      rw [hkword]
      exact hk
    simp only [ProofCommon.Sha256LaneGeneric.laneState, round,
      show (0#usize).val = 0 by rfl, show (1#usize).val = 1 by rfl,
      show (2#usize).val = 2 by rfl, show (3#usize).val = 3 by rfl,
      show (4#usize).val = 4 by rfl, show (5#usize).val = 5 by rfl,
      show (6#usize).val = 6 by rfl, show (7#usize).val = 7 by rfl,
      ProofCommon.Sha256LaneGeneric.majority_xor_and, hslot, hw, kc,
      ProofCommon.Sha256LaneGeneric.t1_add_rearrange]
    rfl

#print axioms step_spec

theorem compress_spec (iv : Array Reg 8#usize) (w : Array Reg 16#usize)
    (W : Fin 8 → List Word) (hr : Ring w W 0)
    (rec : ∀ k, 16 ≤ k → k < 64 → ∀ j, (W j)[k]! = ssig1 (W j)[k-2]! + (W j)[k-7]! +
      ssig0 (W j)[k-15]! + (W j)[k-16]!) :
    Avx2Rust.sha256.x86.avx2.compress_words iv w ⦃ out => ∀ j,
      laneState out j = slhdsa.X86.feedForward (laneState iv j)
        ((List.range 64).foldl (round (W j)) (laneState iv j)) ⦄ := by
  unfold Avx2Rust.sha256.x86.avx2.compress_words
  apply WP.spec_bind (Pₘ := fun state => Trace state W (laneState iv) 64)
  · unfold Avx2Rust.sha256.x86.avx2.compress_words_loop
    apply loop.spec_decr_nat
      (measure := fun (p : Array Reg 16#usize × Array Reg 8#usize × Usize) => 64 - p.2.2.val)
      (inv := fun p => p.2.2.val ≤ 64 ∧ Ring p.1 W p.2.2.val ∧ Trace p.2.1 W (laneState iv) p.2.2.val)
    · rintro ⟨w, s, i⟩ ⟨hi, hr, hs⟩
      simp only [Avx2Rust.sha256.x86.avx2.compress_words_loop.body]
      simp only at hi hr hs
      split
      · have ht : i.val < 64 := by scalar_tac
        step with step_spec i s w W (laneState iv) ht hr hs rec as ⟨s', w', hs', hr'⟩
        step*
      · have he : i.val = 64 := by scalar_tac
        simpa [step_simps, he] using hs
    · exact ⟨by change 0 ≤ 64; decide, hr, ProofCommon.Sha256LaneGeneric.Trace.init iv W⟩
  · intro s hs
    simp (disch := decide) only [ProofCommon.Sha256LaneGeneric.readSlotOk, _mm256_add_epi32, bind_ok, step_simps]
    intro j
    rw [laneState_make, ← hs j]
    rfl

#print axioms compress_spec
end slhdsa.Avx2
