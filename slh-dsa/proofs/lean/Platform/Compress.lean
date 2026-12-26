import Platform.Rounds

open Aeneas Aeneas.Std Result
open core.core_arch.x86.avx512f
namespace slhdsa.X86
open Spec.SHA256
open ProofCommon.Sha256LaneGeneric (StepState)

export ProofCommon.Sha256LaneGeneric (Ring Trace feedForward)

private theorem constants : ∀ i : Fin 64,
    (PlatformRust.sha256.K.val[i.val]!).bv = Spec.SHA256.K[i.val]! := by
  unfold PlatformRust.sha256.K Spec.SHA256.K
  decide

theorem step_spec (t : Usize) (state : Array Reg 8#usize) (w : Array Reg 16#usize)
    (W : Fin 16 → List Word) (initial : Fin 16 → State) (ht : t.val < 64)
    (hr : Ring w W t.val) (hs : Trace state W initial t.val)
    (rec : ∀ k, 16 ≤ k → k < 64 → ∀ j, (W j)[k]! = ssig1 (W j)[k-2]! + (W j)[k-7]! +
      ssig0 (W j)[k-15]! + (W j)[k-16]!) :
    PlatformRust.sha256.x86.avx512.compression_step t state w ⦃ s r =>
      Trace s W initial (t.val+1) ∧ Ring r W (t.val+1) ⦄ := by
  unfold PlatformRust.sha256.x86.avx512.compression_step
  apply WP.spec_bind (Pₘ := fun r => Ring r W (t.val+1) ∧ ∀ j, r.val[t.val%16]! j = (W j)[t.val]!)
  · split
    · rename_i hi
      have ht16 : 16 ≤ t.val := by scalar_tac
      simp only [_mm512_ror_epi32, _mm512_srli_epi32, _mm512_ternarylogic_epi32,
        _mm512_add_epi32, bind_ok]
      step*
      have hx := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := x) (k := t.val - 15)
        (by rw [getElem!_pos w.val i1.val (by scalar_tac)]; exact x_post) (by omega) (by omega) (by omega)
      have hy := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := y) (k := t.val - 2)
        (by rw [getElem!_pos w.val i3.val (by scalar_tac)]; exact y_post) (by omega) (by omega) (by omega)
      have h16 := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := mi6) (k := t.val - 16)
        (by rw [getElem!_pos w.val i4.val (by scalar_tac)]; exact mi6_post) (by omega) (by omega) (by omega)
      have h7 := ProofCommon.Sha256LaneGeneric.Ring.read hr (v := mi7) (k := t.val - 7)
        (by rw [getElem!_pos w.val i6.val (by scalar_tac)]; exact mi7_post) (by omega) (by omega) (by omega)
      refine ProofCommon.Sha256LaneGeneric.Ring.step_ge16 hr ht16 i4_post r_post (fun j => ?_)
      rw [rec _ ht16 ht]
      simp only [show (150#i32).bv.toNat % 256 = 150 by decide,
        show (7#i32).bv.toNat % 32 = 7 by decide,
        show (18#i32).bv.toNat % 32 = 18 by decide,
        show (17#i32).bv.toNat % 32 = 17 by decide,
        show (19#i32).bv.toNat % 32 = 19 by decide,
        show (3#u32).bv.toNat % 256 = 3 by decide,
        show (10#u32).bv.toNat % 256 = 10 by decide, xor3, hx, hy, h16, h7, ssig0, ssig1]
      ac_rfl
    · rename_i hi
      have ht16 : t.val < 16 := by scalar_tac
      simp only [step_simps]
      exact ProofCommon.Sha256LaneGeneric.Ring.step_lt16 hr ht16
  · rintro r ⟨hnext, hget⟩
    step*
    have hk := constants ⟨t.val, ht⟩
    change (PlatformRust.sha256.K.val[t.val]!).bv = _ at hk
    have hk' : i1.bv = K[t.val]! := by
      rw [getElem!_pos _ _ (by scalar_tac)] at hk
      simpa only [i1_post] using hk
    have hw : ∀ j, mi j = (W j)[t.val]! := by
      intro j
      have hv : mi = r.val[i.val]! := by rw [getElem!_pos _ _ (by scalar_tac)]; exact mi_post
      rw [hv, i_post]; exact hget j
    let* ⟨s, H⟩ ← round_spec state mi i1 W t.val hk' hw
    exact ⟨ProofCommon.Sha256LaneGeneric.Trace.step hs H, hnext⟩

private theorem step_state_spec (t : Usize) (state : Array Reg 8#usize) (w : Array Reg 16#usize)
    (W : Fin 16 → List Word) (initial : Fin 16 → State) (ht : t.val < 64)
    (hst : StepState state w W initial t.val)
    (rec : ProofCommon.Sha256LaneGeneric.ScheduleRec W) :
    PlatformRust.sha256.x86.avx512.compression_step t state w ⦃ s r =>
      StepState s r W initial (t.val + 1) ⦄ :=
  WP.spec_mono (step_spec t state w W initial ht hst.ring hst.trace rec)
    (fun ⟨_, _⟩ ⟨hs, hr⟩ => StepState.mk hs hr)

private theorem chainStep {t : Usize} {t' : Nat} (ht : t.val < 64) (heq : t.val + 1 = t')
    {state : Array Reg 8#usize} {w : Array Reg 16#usize}
    {W : Fin 16 → List Word} {initial : Fin 16 → State}
    (rec : ProofCommon.Sha256LaneGeneric.ScheduleRec W)
    (hst : StepState state w W initial t.val)
    {k : Array Reg 8#usize × Array Reg 16#usize → Result (Array Reg 8#usize)}
    {P : Array Reg 8#usize → Prop}
    (hk : ∀ s r, StepState s r W initial t' → k (s, r) ⦃ P ⦄) :
    (PlatformRust.sha256.x86.avx512.compression_step t state w >>= k) ⦃ P ⦄ :=
  StepState.bind (heq ▸ step_state_spec t state w W initial ht hst rec) hk

theorem compress_spec (iv state : Array Reg 8#usize) (w : Array Reg 16#usize)
    (W : Fin 16 → List Word) (hr : Ring w W 4)
    (hs : Trace state W (laneState iv) 4)
    (rec : ∀ k, 16 ≤ k → k < 64 → ∀ j, (W j)[k]! = ssig1 (W j)[k-2]! + (W j)[k-7]! +
      ssig0 (W j)[k-15]! + (W j)[k-16]!) :
    PlatformRust.sha256.x86.avx512.compress iv state w ⦃ out => ∀ j,
      laneState out j = feedForward (laneState iv j)
        ((List.range 64).foldl (round (W j)) (laneState iv j)) ⦄ := by
  have hst : StepState state w W (laneState iv) 4 := StepState.mk hs hr
  clear hs hr
  unfold PlatformRust.sha256.x86.avx512.compress
  iterate 60
    refine chainStep (by decide) rfl rec hst fun _ _ _ => ?_
    clear state w hst
    rename_i state w hst
  simp (disch := decide) only [read_lane, _mm512_add_epi32, bind_ok, step_simps]
  intro j
  have done := hst.trace j
  simp only [show (63#usize).val + 1 = 64 by rfl] at done
  rw [laneState_make, ← done]
  rfl

#print axioms compress_spec
end slhdsa.X86
