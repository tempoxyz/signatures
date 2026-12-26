import MlDsaExtracted.Funs
import MlDsaExtracted.DecodeSpec
import LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# ML-DSA-65 Hint Decoding Agreement Against VCVio (FIPS 204)

Proves exact equivalence between Aeneas-extracted `ml_dsa.hint.Hint_1MlDsa65.bit_unpack`
and VCVio's `MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65`:
  `∃ o, ml_dsa.hint.Hint_1MlDsa65.bit_unpack y = ok o ∧
    o.map toVcvioHint = MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65 (arrayToByteArray y)`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/

namespace MlDsaExtracted.HintDecodeSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MLDSA MLDSA.Concrete
open MlDsaExtracted.DecodeSpec

/-! ## Pure characterization of valid FIPS 204 ML-DSA-65 hint bytes -/

private theorem y_lt_len (y : Array Std.U8 61#usize) {j : Nat} (hj : j < 61) : j < y.val.length := by
  rw [y.property]; exact hj

/-- The `i`-th cut boundary in a 61-byte ML-DSA-65 hint encoding:
    `cutAt y 0 = 0`, `cutAt y (i+1) = y[55 + i]` for `i < 6`. -/
def cutAt (y : Array Std.U8 61#usize) : Nat → Nat
  | 0 => 0
  | i + 1 => if h : 55 + i < 61 then (y.val[55 + i]'(y_lt_len y h)).val else 0

/-- Cuts are non-decreasing and bounded by `ω = 55`. -/
def cutsValid (y : Array Std.U8 61#usize) : Prop :=
  ∀ i, i < 6 → cutAt y i ≤ cutAt y (i + 1) ∧ cutAt y (i + 1) ≤ 55

/-- Every index byte in `[cutAt y 6, 55)` is zero. -/
def tailZero (y : Array Std.U8 61#usize) : Prop :=
  ∀ j, (hj : j < 55) → cutAt y 6 ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0

/-- Indices within polynomial `i`'s segment `[cutAt y i, cutAt y (i+1))` are strictly increasing. -/
def polyIndicesIncreasing (y : Array Std.U8 61#usize) (i : Nat) : Prop :=
  ∀ j, (hj : j < 55) → cutAt y i < j → j < cutAt y (i + 1) →
    (y.val[j - 1]'(y_lt_len y (by omega))).val < (y.val[j]'(y_lt_len y (by omega))).val

/-- Complete validity predicate for a 61-byte ML-DSA-65 hint encoding. -/
def validHintBytes (y : Array Std.U8 61#usize) : Prop :=
  cutsValid y ∧ tailZero y ∧ (∀ i, i < 6 → polyIndicesIncreasing y i)

/-- Expected decoded hint vector for a 61-byte ML-DSA-65 hint encoding. -/
noncomputable def expectedHint (y : Array Std.U8 61#usize) : Vector Hint MLDSA.mldsa65.k :=
  Vector.ofFn fun i : Fin MLDSA.mldsa65.k =>
    Vector.ofFn fun k : Fin ringDegree =>
      @decide (∃ j : Nat, ∃ hj : j < 55, cutAt y i.val ≤ j ∧ j < cutAt y (i.val + 1) ∧
        (y.val[j]'(y_lt_len y (by omega))).val = k.val) (Classical.propDecidable _)

/-! ## Local scalar & bind helpers -/

private theorem bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (bind_ok a f).trans hf

private theorem usize_add1_ok (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ r : Std.Usize, a + 1#usize = ok r ∧ r.val = a.val + 1 := by
  change ∃ r, UScalar.add a 1#usize = ok r ∧ r.val = a.val + 1
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  have h1 : (1#usize).val = 1 := rfl
  have hcb : UScalar.check_bounds UScalarTy.Usize (a.val + (1#usize).val) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq, h1]
    scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq, h1]⟩

private theorem usize_sub1_ok (a : Std.Usize) (h : 1 ≤ a.val) :
    ∃ r : Std.Usize, a - 1#usize = ok r ∧ r.val = a.val - 1 := by
  change ∃ r, UScalar.sub a 1#usize = ok r ∧ r.val = a.val - 1
  unfold UScalar.sub
  have h1 : (1#usize).val = 1 := rfl
  split_ifs with hlt
  · exfalso; rw [h1] at hlt; omega
  · refine ⟨_, rfl, ?_⟩
    simp only [UScalar.val, BitVec.toNat_ofNat]
    have hlt' : a.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
      have : a.val < 2 ^ UScalarTy.Usize.numBits := a.bv.isLt; omega
    have h1bv : (1#usize).bv.toNat = 1 := rfl
    rw [h1bv]
    exact Nat.mod_eq_of_lt hlt'

private theorem from_usize_u8_val (b : Std.U8) :
    (core.convert.num.FromUsizeU8.from b).val = b.val := by
  unfold core.convert.num.FromUsizeU8.from
  simp only [UScalar.val, BitVec.toNat_setWidth]
  have hb : b.val < 256 := by scalar_tac
  have hpow : 256 ≤ 2 ^ System.Platform.numBits := by scalar_tac
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb hpow)

private theorem decide_eq_of_iff {P Q : Prop} {d1 : Decidable P} {d2 : Decidable Q} (h : P ↔ Q) :
    @decide P d1 = @decide Q d2 := by
  by_cases hp : P
  · rw [@decide_eq_true P d1 hp, @decide_eq_true Q d2 (h.mp hp)]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    rw [@decide_eq_false P d1 hp, @decide_eq_false Q d2 hq]

/-! ## Part 1: Extracted Rust `Hint_1MlDsa65.bit_unpack` -/

private theorem check_hint_cuts_loop_spec (cuts : Slice Std.U8) (omega : Std.Usize)
    (i prev_cut : Std.Usize) (hi : i.val ≤ cuts.val.length) :
    ∃ o : Option Std.Usize,
      ml_dsa.hint.check_hint_cuts_loop cuts omega prev_cut i = ok o ∧
      (∀ res, o = some res ↔
        (∀ j, (hj : j < cuts.val.length) → i.val ≤ j →
          (if j = i.val then prev_cut.val
           else (cuts.val[j - 1]'(by omega)).val) ≤ (cuts.val[j]'hj).val ∧
          (cuts.val[j]'hj).val ≤ omega.val) ∧
        res.val = if h : i.val < cuts.val.length then
          (cuts.val[cuts.val.length - 1]'(by omega)).val else prev_cut.val) := by
  suffices ∀ (rem : Nat) (i prev_cut : Std.Usize) (hrem : rem = cuts.val.length - i.val)
      (hi : i.val ≤ cuts.val.length),
      ∃ o : Option Std.Usize,
        ml_dsa.hint.check_hint_cuts_loop cuts omega prev_cut i = ok o ∧
        (∀ res, o = some res ↔
          (∀ j, (hj : j < cuts.val.length) → i.val ≤ j →
            (if j = i.val then prev_cut.val
             else (cuts.val[j - 1]'(by omega)).val) ≤ (cuts.val[j]'hj).val ∧
            (cuts.val[j]'hj).val ≤ omega.val) ∧
          res.val = if h : i.val < cuts.val.length then
            (cuts.val[cuts.val.length - 1]'(by omega)).val else prev_cut.val) by
    exact this (cuts.val.length - i.val) i prev_cut rfl hi
  intro rem
  induction rem with
  | zero =>
    intro i prev_cut hrem hi
    have hge : ¬ i.val < cuts.val.length := by omega
    refine ⟨some prev_cut, ?_, ?_⟩
    · unfold ml_dsa.hint.check_hint_cuts_loop
      rw [loop]
      unfold ml_dsa.hint.check_hint_cuts_loop.body
      have hlt : ¬ i < cuts.len := by
        change ¬ i.val < cuts.val.length; exact hge
      simp [hlt]
    · intro res
      simp only [Option.some.injEq, hge, ↓reduceDIte]
      constructor
      · intro h; subst h; exact ⟨fun j hj hij => by omega, rfl⟩
      · rintro ⟨_, hval⟩; exact UScalar.eq_of_val_eq hval.symm
  | succ r ih =>
    intro i prev_cut hrem hi
    have hlt_val : i.val < cuts.val.length := by omega
    have hlt : i < cuts.len := by change i.val < cuts.val.length; exact hlt_val
    have hidx : Slice.index_usize cuts i = ok (cuts.val[i.val]'hlt_val) := by
      unfold Slice.index_usize
      simp [List.getElem?_eq_getElem hlt_val]
    let cut := core.convert.num.FromUsizeU8.from (cuts.val[i.val]'hlt_val)
    have hcut_val : cut.val = (cuts.val[i.val]'hlt_val).val := from_usize_u8_val _
    by_cases h1 : cut < prev_cut
    · refine ⟨none, ?_, ?_⟩
      · have hstep : ml_dsa.hint.check_hint_cuts_loop.body cuts omega prev_cut i = ok (done none) := by
          unfold ml_dsa.hint.check_hint_cuts_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hidx
          apply bind_step (show lift cut = ok cut from rfl)
          simp [h1]
        unfold ml_dsa.hint.check_hint_cuts_loop
        rw [loop]; dsimp only; rw [hstep, bind_ok]
      · intro res; simp only [reduceCtorEq, false_iff, not_and]
        intro hall _
        have hbad := (hall i.val hlt_val (le_refl _)).1
        simp only [↓reduceIte] at hbad
        have : cut.val < prev_cut.val := h1
        omega
    · by_cases h2 : cut > omega
      · refine ⟨none, ?_, ?_⟩
        · have hstep : ml_dsa.hint.check_hint_cuts_loop.body cuts omega prev_cut i = ok (done none) := by
            unfold ml_dsa.hint.check_hint_cuts_loop.body
            simp only [hlt, ↓reduceIte]
            apply bind_step hidx
            apply bind_step (show lift cut = ok cut from rfl)
            simp [h1, h2]
          unfold ml_dsa.hint.check_hint_cuts_loop
          rw [loop]; dsimp only; rw [hstep, bind_ok]
        · intro res; simp only [reduceCtorEq, false_iff, not_and]
          intro hall _
          have hbad := (hall i.val hlt_val (le_refl _)).2
          have : omega.val < cut.val := h2
          omega
      · obtain ⟨i1, hi1_ok, hi1_val⟩ := usize_add1_ok i (by
          have := cuts.property; scalar_tac)
        obtain ⟨o, hloop, ho_iff⟩ := ih i1 cut (by omega) (by omega)
        refine ⟨o, ?_, ?_⟩
        · have hstep : ml_dsa.hint.check_hint_cuts_loop.body cuts omega prev_cut i = ok (cont (cut, i1)) := by
            unfold ml_dsa.hint.check_hint_cuts_loop.body
            simp only [hlt, ↓reduceIte]
            apply bind_step hidx
            apply bind_step (show lift cut = ok cut from rfl)
            simp only [h1, h2, ↓reduceIte]
            apply bind_step hi1_ok
            rfl
          unfold ml_dsa.hint.check_hint_cuts_loop
          rw [loop]
          dsimp only
          rw [hstep, bind_ok]
          exact hloop
        · intro res
          rw [ho_iff res]
          have hge1 : prev_cut.val ≤ (cuts.val[i.val]'hlt_val).val := by
            have : ¬ cut.val < prev_cut.val := h1; omega
          have hle2 : (cuts.val[i.val]'hlt_val).val ≤ omega.val := by
            have : ¬ omega.val < cut.val := h2; omega
          simp only [hlt_val, ↓reduceDIte]
          constructor
          · rintro ⟨hall, hres⟩
            refine ⟨?_, ?_⟩
            · intro j hj hij
              by_cases hjeq : j = i.val
              · subst hjeq; simp only [↓reduceIte]; exact ⟨hge1, hle2⟩
              · have hj1 : i1.val ≤ j := by omega
                have hjj := hall j hj hj1
                simp only [hjeq, ↓reduceIte]
                by_cases hjeq1 : j = i1.val
                · subst hjeq1
                  simp only [↓reduceIte] at hjj
                  have : i1.val - 1 = i.val := by omega
                  simpa [hcut_val, this] using hjj
                · simp only [hjeq1, ↓reduceIte] at hjj; exact hjj
            · split_ifs at hres with hlt1
              · exact hres
              · have hlast : cuts.val.length - 1 = i.val := by omega
                simp [hres, hcut_val, hlast]
          · rintro ⟨hall, hres⟩
            refine ⟨?_, ?_⟩
            · intro j hj hj1
              have hij : i.val ≤ j := by omega
              have hjj := hall j hj hij
              have hjne : j ≠ i.val := by omega
              simp only [hjne, ↓reduceIte] at hjj
              by_cases hjeq1 : j = i1.val
              · subst hjeq1
                simp only [↓reduceIte]
                have : i1.val - 1 = i.val := by omega
                simpa [hcut_val, this] using hjj
              · simp only [hjeq1, ↓reduceIte]; exact hjj
            · split_ifs with hlt1
              · exact hres
              · have hlast : cuts.val.length - 1 = i.val := by omega
                simp [hres, hcut_val, hlast]

private theorem check_hint_zero_tail_loop_spec (indices : Slice Std.U8) (j : Std.Usize)
    (hj : j.val ≤ indices.val.length) :
    ∃ b : Bool,
      ml_dsa.hint.check_hint_zero_tail_loop indices j = ok b ∧
      (b = true ↔ ∀ k, (hk : k < indices.val.length) → j.val ≤ k → (indices.val[k]'hk).val = 0) := by
  suffices ∀ (rem : Nat) (j : Std.Usize) (hrem : rem = indices.val.length - j.val)
      (hj : j.val ≤ indices.val.length),
      ∃ b : Bool,
        ml_dsa.hint.check_hint_zero_tail_loop indices j = ok b ∧
        (b = true ↔ ∀ k, (hk : k < indices.val.length) → j.val ≤ k → (indices.val[k]'hk).val = 0) by
    exact this (indices.val.length - j.val) j rfl hj
  intro rem
  induction rem with
  | zero =>
    intro j hrem hj
    have hge : ¬ j.val < indices.val.length := by omega
    refine ⟨true, ?_, by simp only [true_iff]; intro k hk hjk; omega⟩
    unfold ml_dsa.hint.check_hint_zero_tail_loop
    rw [loop]
    unfold ml_dsa.hint.check_hint_zero_tail_loop.body
    have hlt : ¬ j < indices.len := by change ¬ j.val < indices.val.length; exact hge
    simp [hlt]
  | succ r ih =>
    intro j hrem hj
    have hlt_val : j.val < indices.val.length := by omega
    have hlt : j < indices.len := by change j.val < indices.val.length; exact hlt_val
    have hidx : Slice.index_usize indices j = ok (indices.val[j.val]'hlt_val) := by
      unfold Slice.index_usize
      simp [List.getElem?_eq_getElem hlt_val]
    by_cases hnz : (indices.val[j.val]'hlt_val != 0#u8) = true
    · refine ⟨false, ?_, ?_⟩
      · have hstep : ml_dsa.hint.check_hint_zero_tail_loop.body indices j = ok (done false) := by
          unfold ml_dsa.hint.check_hint_zero_tail_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hidx
          simp [hnz]
        unfold ml_dsa.hint.check_hint_zero_tail_loop
        rw [loop]; rw [hstep, bind_ok]
      · simp only [Bool.false_eq_true, false_iff, not_forall]
        refine ⟨j.val, hlt_val, le_refl _, ?_⟩
        intro hz
        have heq : indices.val[j.val]'hlt_val = 0#u8 := UScalar.eq_of_val_eq hz
        simp [heq] at hnz
    · have hz : (indices.val[j.val]'hlt_val).val = 0 := by
        simpa using hnz
      obtain ⟨j1, hj1_ok, hj1_val⟩ := usize_add1_ok j (by
        have := indices.property; scalar_tac)
      obtain ⟨b, hloop, hb_iff⟩ := ih j1 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · have hstep : ml_dsa.hint.check_hint_zero_tail_loop.body indices j = ok (cont j1) := by
          unfold ml_dsa.hint.check_hint_zero_tail_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hidx
          rw [if_neg hnz]
          apply bind_step hj1_ok
          rfl
        unfold ml_dsa.hint.check_hint_zero_tail_loop
        rw [loop]; rw [hstep, bind_ok]; exact hloop
      · rw [hb_iff]
        constructor
        · intro hall k hk hjk
          by_cases hkeq : k = j.val
          · subst hkeq; exact hz
          · exact hall k hk (by omega)
        · intro hall k hk hjk
          exact hall k hk (by omega)

private theorem unpack_poly_hints_loop_spec (indices : Slice Std.U8) (out : Array Bool 256#usize)
    (pos : Std.Usize) (hpos : pos.val ≤ indices.val.length) :
    ∃ (b : Bool) (res : Array Bool 256#usize),
      ml_dsa.hint.unpack_poly_hints_loop indices out pos = ok (b, res) ∧
      (b = true ↔ ∀ p, (hp : p < indices.val.length) → pos.val ≤ p → 0 < p →
        (indices.val[p - 1]'(by omega)).val < (indices.val[p]'hp).val) ∧
      (b = true → ∀ k, (hk : k < 256) →
        res.val[k]'(by rw [res.property]; exact hk) =
          (out.val[k]'(by rw [out.property]; exact hk) ||
           @decide (∃ p, ∃ hp : p < indices.val.length, pos.val ≤ p ∧ (indices.val[p]'hp).val = k)
             (Classical.propDecidable _))) := by
  suffices ∀ (rem : Nat) (pos : Std.Usize) (out : Array Bool 256#usize)
      (hrem : rem = indices.val.length - pos.val) (hpos : pos.val ≤ indices.val.length),
      ∃ (b : Bool) (res : Array Bool 256#usize),
        ml_dsa.hint.unpack_poly_hints_loop indices out pos = ok (b, res) ∧
        (b = true ↔ ∀ p, (hp : p < indices.val.length) → pos.val ≤ p → 0 < p →
          (indices.val[p - 1]'(by omega)).val < (indices.val[p]'hp).val) ∧
        (b = true → ∀ k, (hk : k < 256) →
          res.val[k]'(by rw [res.property]; exact hk) =
            (out.val[k]'(by rw [out.property]; exact hk) ||
             @decide (∃ p, ∃ hp : p < indices.val.length, pos.val ≤ p ∧ (indices.val[p]'hp).val = k)
               (Classical.propDecidable _))) by
    exact this (indices.val.length - pos.val) pos out rfl hpos
  intro rem
  induction rem with
  | zero =>
    intro pos out hrem hpos
    have hge : ¬ pos.val < indices.val.length := by omega
    refine ⟨true, out, ?_, by simp only [true_iff]; intro p hp hpp _; omega, ?_⟩
    · unfold ml_dsa.hint.unpack_poly_hints_loop
      rw [loop]
      unfold ml_dsa.hint.unpack_poly_hints_loop.body
      have hlt : ¬ pos < indices.len := by change ¬ pos.val < indices.val.length; exact hge
      simp [hlt]
    · intro _ k hk
      have hno : ¬ ∃ p, ∃ hp : p < indices.val.length, pos.val ≤ p ∧ (indices.val[p]'hp).val = k := by
        rintro ⟨p, hp, hpp, _⟩; omega
      rw [@decide_eq_false _ (Classical.propDecidable _) hno, Bool.or_false]
  | succ r ih =>
    intro pos out hrem hpos
    have hlt_val : pos.val < indices.val.length := by omega
    have hlt : pos < indices.len := by change pos.val < indices.val.length; exact hlt_val
    have hidx_cur : Slice.index_usize indices pos = ok (indices.val[pos.val]'hlt_val) := by
      unfold Slice.index_usize; simp [List.getElem?_eq_getElem hlt_val]
    let idx := core.convert.num.FromUsizeU8.from (indices.val[pos.val]'hlt_val)
    have hidx_val : idx.val = (indices.val[pos.val]'hlt_val).val := from_usize_u8_val _
    have hidx_lt : idx.val < out.val.length := by
      rw [out.property]; rw [hidx_val]; change (indices.val[pos.val]'hlt_val).val < 256; scalar_tac
    let out1 : Array Bool 256#usize :=
      Array.from (out.val.set idx.val true) (by rw [List.length_set]; exact out.property)
    have hmut_out : Aeneas.Std.Mono.ha_index_mut_usize out idx =
        ok (out.val[idx.val]'hidx_lt, fun v => Array.from (out.val.set idx.val v) (by rw [List.length_set]; exact out.property)) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      have hget' : out[idx]? = some (out.val[idx.val]'hidx_lt) := by
        change out.val[idx.val]? = _; exact List.getElem?_eq_getElem hidx_lt
      rw [hget']
      exact (bind_ok _ _).trans (by
        apply congrArg ok; apply Prod.ext rfl
        funext v; apply (Array.eq_iff _ _).mpr; simp [Array.set, Array.from_val])
    obtain ⟨pos1, hpos1_ok, hpos1_val⟩ := usize_add1_ok pos (by
      have := indices.property; scalar_tac)
    by_cases hgt0 : pos > 0#usize
    · have hpos_gt0 : 0 < pos.val := hgt0
      obtain ⟨pm1, hpm1_ok, hpm1_val⟩ := usize_sub1_ok pos (by omega)
      have hpm1_lt : pm1.val < indices.val.length := by omega
      have hidx_prev : Slice.index_usize indices pm1 = ok (indices.val[pm1.val]'hpm1_lt) := by
        unfold Slice.index_usize; simp [List.getElem?_eq_getElem hpm1_lt]
      let prev := core.convert.num.FromUsizeU8.from (indices.val[pm1.val]'hpm1_lt)
      have hprev_val : prev.val = (indices.val[pos.val - 1]'(by omega)).val := by
        rw [from_usize_u8_val]; simp [hpm1_val]
      by_cases hbad : idx ≤ prev
      · refine ⟨false, out, ?_, ?_, fun hf => absurd hf (by decide)⟩
        · have hstep : ml_dsa.hint.unpack_poly_hints_loop.body indices out pos = ok (done (false, out)) := by
            unfold ml_dsa.hint.unpack_poly_hints_loop.body
            simp only [hlt, ↓reduceIte]
            apply bind_step hidx_cur
            apply bind_step (show lift idx = ok idx from rfl)
            simp only [hgt0, ↓reduceIte]
            apply bind_step hpm1_ok
            apply bind_step hidx_prev
            apply bind_step (show lift prev = ok prev from rfl)
            simp [hbad]
          unfold ml_dsa.hint.unpack_poly_hints_loop
          rw [loop]; dsimp only; rw [hstep, bind_ok]
        · simp only [Bool.false_eq_true, false_iff, not_forall]
          refine ⟨pos.val, hlt_val, le_refl _, hpos_gt0, ?_⟩
          have : idx.val ≤ prev.val := hbad
          omega
      · obtain ⟨b, res, hloop, hb_iff, hres_eq⟩ := ih pos1 out1 (by omega) (by omega)
        refine ⟨b, res, ?_, ?_, ?_⟩
        · have hstep : ml_dsa.hint.unpack_poly_hints_loop.body indices out pos = ok (cont (out1, pos1)) := by
            unfold ml_dsa.hint.unpack_poly_hints_loop.body
            simp only [hlt, ↓reduceIte]
            apply bind_step hidx_cur
            apply bind_step (show lift idx = ok idx from rfl)
            simp only [hgt0, ↓reduceIte]
            apply bind_step hpm1_ok
            apply bind_step hidx_prev
            apply bind_step (show lift prev = ok prev from rfl)
            simp only [hbad, ↓reduceIte]
            apply bind_step hmut_out
            apply bind_step hpos1_ok
            rfl
          unfold ml_dsa.hint.unpack_poly_hints_loop
          rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hloop
        · rw [hb_iff]
          have hstrict : (indices.val[pos.val - 1]'(by omega)).val < (indices.val[pos.val]'hlt_val).val := by
            have : ¬ idx.val ≤ prev.val := hbad; omega
          constructor
          · intro hall p hp hpp hp0
            by_cases hpeq : p = pos.val
            · subst hpeq; exact hstrict
            · exact hall p hp (by omega) hp0
          · intro hall p hp hpp hp0
            exact hall p hp (by omega) hp0
        · intro hb k hk
          rw [hres_eq hb k hk]
          by_cases hkeq : k = idx.val
          · have hset : out1.val[k]'(by rw [out1.property]; exact hk) = true := by
              simp [out1, hkeq, List.getElem_set_self]
            have hex : ∃ p, ∃ hp : p < indices.val.length, pos.val ≤ p ∧ (indices.val[p]'hp).val = k :=
              ⟨pos.val, hlt_val, le_refl _, by rw [hkeq, hidx_val]⟩
            rw [hset, Bool.true_or, @decide_eq_true _ (Classical.propDecidable _) hex, Bool.or_true]
          · have hne : idx.val ≠ k := Ne.symm hkeq
            have hset : out1.val[k]'(by rw [out1.property]; exact hk) = out.val[k]'(by rw [out.property]; exact hk) := by
              simp [out1, List.getElem_set_ne hne]
            rw [hset]
            apply congrArg (out.val[k]'(by rw [out.property]; exact hk) || ·)
            apply decide_eq_of_iff
            constructor
            · rintro ⟨p, hp, hpp, hval⟩; exact ⟨p, hp, by omega, hval⟩
            · rintro ⟨p, hp, hpp, hval⟩
              by_cases hpeq : p = pos.val
              · subst hpeq; exact absurd (by rw [← hval, hidx_val]) hkeq
              · exact ⟨p, hp, by omega, hval⟩
    · have hpos0 : pos.val = 0 := by
        have : ¬ 0 < pos.val := hgt0; omega
      obtain ⟨b, res, hloop, hb_iff, hres_eq⟩ := ih pos1 out1 (by omega) (by omega)
      refine ⟨b, res, ?_, ?_, ?_⟩
      · have hstep : ml_dsa.hint.unpack_poly_hints_loop.body indices out pos = ok (cont (out1, pos1)) := by
          unfold ml_dsa.hint.unpack_poly_hints_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hidx_cur
          apply bind_step (show lift idx = ok idx from rfl)
          simp only [hgt0, ↓reduceIte]
          apply bind_step hmut_out
          apply bind_step hpos1_ok
          rfl
        unfold ml_dsa.hint.unpack_poly_hints_loop
        rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hloop
      · rw [hb_iff]
        constructor
        · intro hall p hp hpp hp0; exact hall p hp (by omega) hp0
        · intro hall p hp hpp hp0; exact hall p hp (by omega) hp0
      · intro hb k hk
        rw [hres_eq hb k hk]
        by_cases hkeq : k = idx.val
        · have hset : out1.val[k]'(by rw [out1.property]; exact hk) = true := by
            simp [out1, hkeq, List.getElem_set_self]
          have hex : ∃ p, ∃ hp : p < indices.val.length, pos.val ≤ p ∧ (indices.val[p]'hp).val = k :=
            ⟨pos.val, hlt_val, le_refl _, by rw [hkeq, hidx_val]⟩
          rw [hset, Bool.true_or, @decide_eq_true _ (Classical.propDecidable _) hex, Bool.or_true]
        · have hne : idx.val ≠ k := Ne.symm hkeq
          have hset : out1.val[k]'(by rw [out1.property]; exact hk) = out.val[k]'(by rw [out.property]; exact hk) := by
            simp [out1, List.getElem_set_ne hne]
          rw [hset]
          apply congrArg (out.val[k]'(by rw [out.property]; exact hk) || ·)
          apply decide_eq_of_iff
          constructor
          · rintro ⟨p, hp, hpp, hval⟩; exact ⟨p, hp, by omega, hval⟩
          · rintro ⟨p, hp, hpp, hval⟩
            by_cases hpeq : p = pos.val
            · subst hpeq; exact absurd (by rw [← hval, hidx_val]) hkeq
            · exact ⟨p, hp, by omega, hval⟩

private theorem hint_bit_unpack_loop_spec (y : Array Std.U8 61#usize)
    (indices : Array Std.U8 55#usize) (cuts : Array Std.U8 6#usize)
    (hidx_eq : indices.val = y.val.take 55) (hcuts_eq : cuts.val = y.val.drop 55)
    (hcuts_valid : cutsValid y)
    (i start : Std.Usize) (hi : i.val ≤ 6) (hstart : start.val = cutAt y i.val)
    (h : ml_dsa.hint.Hint_1)
    (hzero : ∀ m, (hm : m < 6) → i.val ≤ m → ∀ k, (hk : k < 256) →
      (h.inner.val[m]'(by rw [h.inner.property]; exact hm)).val[k]'(by rw [(h.inner.val[m]'(by rw [h.inner.property]; exact hm)).property]; exact hk) = false) :
    ∃ o : Option ml_dsa.hint.Hint_1,
      ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop indices cuts 6#usize h start i = ok o ∧
      (o.isSome ↔ ∀ m, m < 6 → i.val ≤ m → polyIndicesIncreasing y m) ∧
      (∀ h', o = some h' → ∀ m, (hm : m < 6) → ∀ k, (hk : k < 256) →
        (h'.inner.val[m]'(by rw [h'.inner.property]; exact hm)).val[k]'(by rw [(h'.inner.val[m]'(by rw [h'.inner.property]; exact hm)).property]; exact hk) =
          if i.val ≤ m then
            @decide (∃ j : Nat, ∃ hj : j < 55, cutAt y m ≤ j ∧ j < cutAt y (m + 1) ∧
              (y.val[j]'(y_lt_len y (by omega))).val = k) (Classical.propDecidable _)
          else
            (h.inner.val[m]'(by rw [h.inner.property]; exact hm)).val[k]'(by rw [(h.inner.val[m]'(by rw [h.inner.property]; exact hm)).property]; exact hk)) := by
  suffices ∀ (rem : Nat) (i start : Std.Usize) (h : ml_dsa.hint.Hint_1)
      (hrem : rem = 6 - i.val) (hi : i.val ≤ 6) (hstart : start.val = cutAt y i.val)
      (hzero : ∀ m, (hm : m < 6) → i.val ≤ m → ∀ k, (hk : k < 256) →
        (h.inner.val[m]'(by rw [h.inner.property]; exact hm)).val[k]'(by rw [(h.inner.val[m]'(by rw [h.inner.property]; exact hm)).property]; exact hk) = false),
      ∃ o : Option ml_dsa.hint.Hint_1,
        ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop indices cuts 6#usize h start i = ok o ∧
        (o.isSome ↔ ∀ m, m < 6 → i.val ≤ m → polyIndicesIncreasing y m) ∧
        (∀ h', o = some h' → ∀ m, (hm : m < 6) → ∀ k, (hk : k < 256) →
          (h'.inner.val[m]'(by rw [h'.inner.property]; exact hm)).val[k]'(by rw [(h'.inner.val[m]'(by rw [h'.inner.property]; exact hm)).property]; exact hk) =
            if i.val ≤ m then
              @decide (∃ j : Nat, ∃ hj : j < 55, cutAt y m ≤ j ∧ j < cutAt y (m + 1) ∧
                (y.val[j]'(y_lt_len y (by omega))).val = k) (Classical.propDecidable _)
            else
              (h.inner.val[m]'(by rw [h.inner.property]; exact hm)).val[k]'(by rw [(h.inner.val[m]'(by rw [h.inner.property]; exact hm)).property]; exact hk)) by
    exact this (6 - i.val) i start h rfl hi hstart hzero
  intro rem
  induction rem with
  | zero =>
    intro i start h hrem hi hstart hzero
    have hge : ¬ i.val < (6#usize).val := by change ¬ i.val < 6; omega
    refine ⟨some h, ?_, by simp only [Option.isSome_some, true_iff]; intro m hm him; omega, ?_⟩
    · unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop
      rw [loop]
      unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop.body
      have hlt : ¬ i < 6#usize := hge
      simp [hlt]
    · intro h' hh m hm k hk
      cases hh
      have : ¬ i.val ≤ m := by omega
      simp [this]
  | succ r ih =>
    intro i start h hrem hi hstart hzero
    have hlt_val : i.val < 6 := by omega
    have hlt : i < 6#usize := hlt_val
    have hi_cuts : i.val < cuts.val.length := by rw [cuts.property]; exact hlt_val
    have hcut_get : Aeneas.Std.Mono.ha_index_usize cuts i = ok (cuts.val[i.val]'hi_cuts) := by
      unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
      simp [List.getElem?_eq_getElem hi_cuts]
    let end_u := core.convert.num.FromUsizeU8.from (cuts.val[i.val]'hi_cuts)
    have hend_val : end_u.val = cutAt y (i.val + 1) := by
      rw [from_usize_u8_val]
      simp only [cutAt, show 55 + i.val < 61 from by omega, ↓reduceDIte]
      have hget_c : cuts.val[i.val]'hi_cuts = y.val[55 + i.val]'(y_lt_len y (by omega)) := by
        simp [hcuts_eq, List.getElem_drop]
      rw [hget_c]
    have hcut_pair := hcuts_valid i.val hlt_val
    have hle_se : start.val ≤ end_u.val := by rw [hstart, hend_val]; exact hcut_pair.1
    have hle_e55 : end_u.val ≤ (55#usize).val := by rw [hend_val]; exact hcut_pair.2
    have hslice_ok : ∃ s : Slice Std.U8,
        Aeneas.Std.Mono.array_index_range indices { start := start, «end» := end_u } = ok s ∧
        s.val = (indices.val.drop start.val).take (end_u.val - start.val) := by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
        core.slice.index.SliceIndexRangeUsizeSlice.index
      have hle' : start ≤ end_u := hle_se
      have hhi' : end_u.val ≤ indices.to_slice.length := by
        simp [Array.to_slice, Slice.length, Slice.from_val, indices.property]; exact hle_e55
      simp only [hle', hhi', and_self, ↓reduceIte]
      exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice]⟩
    obtain ⟨s, hs_ok, hs_val⟩ := hslice_ok
    have hs_len : s.val.length = end_u.val - start.val := by
      rw [hs_val, List.length_take, List.length_drop, indices.property]
      change min (end_u.val - start.val) (55 - start.val) = end_u.val - start.val
      have : end_u.val ≤ 55 := hle_e55; omega
    have hs_get : ∀ p, (hp : p < s.val.length) →
        s.val[p]'hp = y.val[start.val + p]'(y_lt_len y (by have : end_u.val ≤ 55 := hle_e55; omega)) := by
      intro p hp
      simp [hs_val, hidx_eq, List.getElem_take, List.getElem_drop]
    have hdm : module_lattice.maybe_box.MaybeBox_16.Insts.CoreOpsDerefDerefMut.deref_mut h =
        ok (h.inner, fun a => { inner := a }) := rfl
    have hi_h : i.val < h.inner.val.length := by rw [h.inner.property]; exact hlt_val
    have hmut_h : Aeneas.Std.Mono.ha_index_mut_usize h.inner i =
        ok (h.inner.val[i.val]'hi_h, fun v => Array.from (h.inner.val.set i.val v) (by rw [List.length_set]; exact h.inner.property)) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      have hget' : h.inner[i]? = some (h.inner.val[i.val]'hi_h) := by
        change h.inner.val[i.val]? = _; exact List.getElem?_eq_getElem hi_h
      rw [hget']
      exact (bind_ok _ _).trans (by
        apply congrArg ok; apply Prod.ext rfl
        funext v; apply (Array.eq_iff _ _).mpr; simp [Array.set, Array.from_val])
    obtain ⟨b, a2, hunpack_ok, hb_iff, ha2_eq⟩ :=
      unpack_poly_hints_loop_spec s (h.inner.val[i.val]'hi_h) 0#usize (by simp)
    have hb_poly_iff : b = true ↔ polyIndicesIncreasing y i.val := by
      rw [hb_iff]
      unfold polyIndicesIncreasing
      constructor
      · intro hall j hj hlo hhi
        have hp_lt : j - start.val < s.val.length := by omega
        have hp_gt0 : 0 < j - start.val := by omega
        have hstep := hall (j - start.val) hp_lt (by simp) hp_gt0
        rw [hs_get (j - start.val - 1) (by omega), hs_get (j - start.val) hp_lt] at hstep
        have h1 : start.val + (j - start.val - 1) = j - 1 := by omega
        have h2 : start.val + (j - start.val) = j := by omega
        simpa [h1, h2] using hstep
      · intro hall p hp _ hp0
        have hj_lt : start.val + p < 55 := by have : end_u.val ≤ 55 := hle_e55; omega
        have hstep := hall (start.val + p) hj_lt (by omega) (by omega)
        rw [hs_get (p - 1) (by omega), hs_get p hp]
        have h1 : start.val + p - 1 = start.val + (p - 1) := by omega
        simpa [h1] using hstep
    cases b with
    | false =>
      have hnot_inc : ¬ polyIndicesIncreasing y i.val := by
        intro hinc; exact absurd (hb_poly_iff.mpr hinc) (by decide)
      refine ⟨none, ?_, ?_, fun _ hh => by cases hh⟩
      · have hstep : ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop.body indices cuts 6#usize h start i = ok (done none) := by
          unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hcut_get
          apply bind_step (show lift end_u = ok end_u from rfl)
          apply bind_step hs_ok
          apply bind_step hdm
          apply bind_step hmut_h
          apply bind_step (show ml_dsa.hint.unpack_poly_hints s (h.inner.val[i.val]'hi_h) = ok (false, a2) from hunpack_ok)
          rfl
        unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop
        rw [loop]; dsimp only; rw [hstep, bind_ok]
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨i.val, hlt_val, le_refl _, hnot_inc⟩
    | true =>
      have hinc_i : polyIndicesIncreasing y i.val := hb_poly_iff.mp rfl
      obtain ⟨i1, hi1_ok, hi1_val⟩ := usize_add1_ok i (by scalar_tac)
      let h1 : ml_dsa.hint.Hint_1 :=
        { inner := Array.from (h.inner.val.set i.val a2) (by rw [List.length_set]; exact h.inner.property) }
      have hzero1 : ∀ m, (hm : m < 6) → i1.val ≤ m → ∀ k, (hk : k < 256) →
          (h1.inner.val[m]'(by rw [h1.inner.property]; exact hm)).val[k]'(by rw [(h1.inner.val[m]'(by rw [h1.inner.property]; exact hm)).property]; exact hk) = false := by
        intro m hm him k hk
        have hne : i.val ≠ m := by omega
        have hget_m : h1.inner.val[m]'(by rw [h1.inner.property]; exact hm) = h.inner.val[m]'(by rw [h.inner.property]; exact hm) := by
          simp [h1, List.getElem_set_ne hne]
        simp [hget_m, hzero m hm (by omega) k hk]
      obtain ⟨o, hloop, ho_some, ho_eq⟩ := ih i1 end_u h1 (by omega) (by omega) (by rw [hi1_val]; exact hend_val) hzero1
      refine ⟨o, ?_, ?_, ?_⟩
      · have hstep : ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop.body indices cuts 6#usize h start i =
            ok (cont (h1, end_u, i1)) := by
          unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop.body
          simp only [hlt, ↓reduceIte]
          apply bind_step hcut_get
          apply bind_step (show lift end_u = ok end_u from rfl)
          apply bind_step hs_ok
          apply bind_step hdm
          apply bind_step hmut_h
          apply bind_step (show ml_dsa.hint.unpack_poly_hints s (h.inner.val[i.val]'hi_h) = ok (true, a2) from hunpack_ok)
          simp only [↓reduceIte]
          apply bind_step hi1_ok
          rfl
        unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack_loop
        rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hloop
      · rw [ho_some]
        constructor
        · intro hall m hm him
          by_cases hmeq : m = i.val
          · subst hmeq; exact hinc_i
          · exact hall m hm (by omega)
        · intro hall m hm him
          exact hall m hm (by omega)
      · intro h' hh m hm k hk
        have heq_m := ho_eq h' hh m hm k hk
        rw [heq_m]
        split_ifs with h1_m h2_m h3_m
        · rfl
        · omega
        · have hmeq : m = i.val := by omega
          subst hmeq
          have hget_m : h1.inner.val[i.val]'(by rw [h1.inner.property]; exact hm) = a2 := by
            simp [h1, List.getElem_set_self]
          simp only [hget_m]
          rw [ha2_eq rfl k hk, hzero i.val hm (le_refl _) k hk, Bool.false_or]
          apply decide_eq_of_iff
          constructor
          · rintro ⟨p, hp, _, hval⟩
            refine ⟨start.val + p, by have : end_u.val ≤ 55 := hle_e55; omega, by omega, by omega, ?_⟩
            rw [← hs_get p hp]; exact hval
          · rintro ⟨j, hj, hlo, hhi, hval⟩
            refine ⟨j - start.val, by omega, by simp, ?_⟩
            rw [hs_get (j - start.val) (by omega)]
            have : start.val + (j - start.val) = j := by omega
            simpa [this] using hval
        · have hne : i.val ≠ m := by omega
          have hget_m : h1.inner.val[m]'(by rw [h1.inner.property]; exact hm) =
              h.inner.val[m]'(by rw [h.inner.property]; exact hm) := by
            simp [h1, List.getElem_set_ne hne]
          simp [hget_m]

/-- Complete specification of extracted `Hint_1MlDsa65.bit_unpack`. -/
theorem rust_hint_bit_unpack_spec (y : Array Std.U8 61#usize) :
    ∃ o : Option ml_dsa.hint.Hint_1,
      ml_dsa.hint.Hint_1MlDsa65.bit_unpack y = ok o ∧
      (o.isSome ↔ validHintBytes y) ∧
      (∀ h, o = some h → toVcvioHint h = expectedHint y) := by
  let indices : Array Std.U8 55#usize := Array.from (y.val.take 55) (by rw [List.length_take, y.property]; decide)
  let cuts : Array Std.U8 6#usize := Array.from (y.val.drop 55) (by rw [List.length_drop, y.property]; decide)
  have hsplit : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_hint y = ok (indices, cuts) := by
    unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_hint
      hybrid_array.Array_25U8UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref
      haSplitRef
    rfl
  have h55 : typenum.uint.UInt_107.Insts.TypenumMarker_traitsUnsigned.USIZE = 55#usize := by
    unfold typenum.uint.UInt_107.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  obtain ⟨oc, hc_ok, hc_iff⟩ := check_hint_cuts_loop_spec cuts.to_slice 55#usize 0#usize 0#usize (by simp)
  have hc_cuts_iff : ∀ res, oc = some res ↔ cutsValid y ∧ res.val = cutAt y 6 := by
    intro res
    rw [hc_iff res]
    have hclen : cuts.to_slice.val.length = 6 := by simp [Array.to_slice, Slice.from_val, cuts.property]
    have hcget : ∀ j, (hj : j < cuts.to_slice.val.length) →
        cuts.to_slice.val[j]'hj = y.val[55 + j]'(y_lt_len y (by omega)) := by
      intro j hj; simp [Array.to_slice, Slice.from_val, cuts, Array.from_val, List.getElem_drop]
    have h0lt : (0#usize).val < cuts.to_slice.val.length := by rw [hclen]; decide
    simp only [h0lt, ↓reduceDIte]
    have hlast : (cuts.to_slice.val[cuts.to_slice.val.length - 1]'(by omega)).val = cutAt y 6 := by
      rw [hcget _ (by omega)]
      simp only [cutAt, hclen, show 55 + 5 < 61 from by decide, ↓reduceDIte]
    rw [hlast]
    have h0v : (0#usize).val = 0 := rfl
    have h55v : (55#usize).val = 55 := rfl
    constructor
    · rintro ⟨hall, hres⟩
      refine ⟨fun i hi => ?_, hres⟩
      have hji := hall i (by omega) (by rw [h0v]; omega)
      rw [hcget i (by omega), h0v, h55v] at hji
      cases i with
      | zero =>
        simp only [↓reduceIte] at hji
        simpa [cutAt] using hji
      | succ i' =>
        have hne : i' + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hji
        rw [hcget (i' + 1 - 1) (by omega)] at hji
        simpa [cutAt, show 55 + i' < 61 from by omega, show 55 + (i' + 1) < 61 from by omega] using hji
    · rintro ⟨hcv, hres⟩
      refine ⟨fun j hj _ => ?_, hres⟩
      have hj6 : j < 6 := by omega
      have hcvj := hcv j hj6
      rw [hcget j hj, h0v, h55v]
      cases j with
      | zero =>
        simp only [↓reduceIte]
        simpa [cutAt] using hcvj
      | succ j' =>
        have hne : j' + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        rw [hcget (j' + 1 - 1) (by omega)]
        simpa [cutAt, show 55 + j' < 61 from by omega, show 55 + (j' + 1) < 61 from by omega] using hcvj
  cases hoc : oc with
  | none =>
    have hnot_cv : ¬ cutsValid y := by
      intro hcv
      have hlt55 : cutAt y 6 ≤ 55 := (hcv 5 (by decide)).2
      let mc : Std.Usize := UScalar.ofNatCore (cutAt y 6) (by scalar_tac)
      have hsome := (hc_cuts_iff mc).mpr ⟨hcv, by simp [mc]⟩
      rw [hoc] at hsome; cases hsome
    refine ⟨none, ?_, ?_, fun _ hh => by cases hh⟩
    · unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack
      rw [h55]
      apply bind_step hsplit
      apply bind_step (show Aeneas.Std.Mono.ha_as_slice cuts = ok cuts.to_slice from rfl)
      apply bind_step (show ml_dsa.hint.check_hint_cuts cuts.to_slice 55#usize = ok none from by
        unfold ml_dsa.hint.check_hint_cuts; rw [← hoc]; exact hc_ok)
      rfl
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hv; exact hnot_cv hv.1
  | some max_cut =>
    obtain ⟨hcv, hmc_val⟩ := (hc_cuts_iff max_cut).mp hoc
    have hmc_le : max_cut.val ≤ indices.to_slice.val.length := by
      simp only [Array.to_slice, Slice.from_val, indices.property]
      rw [hmc_val]; exact (hcv 5 (by decide)).2
    obtain ⟨bz, hbz_ok, hbz_iff⟩ := check_hint_zero_tail_loop_spec indices.to_slice max_cut hmc_le
    have hbz_tail_iff : bz = true ↔ tailZero y := by
      rw [hbz_iff]
      unfold tailZero
      have hilen : indices.to_slice.val.length = 55 := by simp [Array.to_slice, Slice.from_val, indices.property]
      have higet : ∀ k, (hk : k < indices.to_slice.val.length) →
          indices.to_slice.val[k]'hk = y.val[k]'(y_lt_len y (by omega)) := by
        intro k hk; simp [Array.to_slice, Slice.from_val, indices, Array.from_val, List.getElem_take]
      constructor
      · intro hall j hj hlo
        have h1 := hall j (by omega) (by omega)
        rwa [higet j (by omega)] at h1
      · intro hall k hk hlo
        rw [higet k hk]; exact hall k (by omega) (by omega)
    cases bz with
    | false =>
      have hnot_tz : ¬ tailZero y := by
        intro htz; exact absurd (hbz_tail_iff.mpr htz) (by decide)
      refine ⟨none, ?_, ?_, fun _ hh => by cases hh⟩
      · unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack
        rw [h55]
        apply bind_step hsplit
        apply bind_step (show Aeneas.Std.Mono.ha_as_slice cuts = ok cuts.to_slice from rfl)
        apply bind_step (show ml_dsa.hint.check_hint_cuts cuts.to_slice 55#usize = ok (some max_cut) from by
          unfold ml_dsa.hint.check_hint_cuts; rw [← hoc]; exact hc_ok)
        apply bind_step (show Aeneas.Std.Mono.ha_as_slice indices = ok indices.to_slice from rfl)
        apply bind_step (show ml_dsa.hint.check_hint_zero_tail indices.to_slice max_cut = ok false from hbz_ok)
        rfl
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hv; exact hnot_tz hv.2.1
    | true =>
      have htz : tailZero y := hbz_tail_iff.mp rfl
      let h0 : ml_dsa.hint.Hint_1 := { inner := Array.repeat 6#usize (Array.repeat 256#usize false) }
      have hh0_ok : ml_dsa.hint.Hint_1.Insts.CoreDefaultDefault.default = ok h0 := by
        unfold ml_dsa.hint.Hint_1.Insts.CoreDefaultDefault.default
          module_lattice.maybe_box.MaybeBox_16ArrayArrayBool2566.new
        simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, h0, bind_ok]
      have hrep_get : ∀ {α : Type} {n : Usize} (a : α) (i : ℕ) (hi : i < n.val),
          (Array.repeat n a).val[i]'(by rw [(Array.repeat n a).property]; exact hi) = a := by
        intro α n a i hi
        simp only [Array.repeat, Array.from_val, List.getElem_replicate]
      have hzero0 : ∀ m, (hm : m < 6) → (0#usize).val ≤ m → ∀ k, (hk : k < 256) →
          (h0.inner.val[m]'(by rw [h0.inner.property]; exact hm)).val[k]'(by rw [(h0.inner.val[m]'(by rw [h0.inner.property]; exact hm)).property]; exact hk) = false := by
        intro m hm _ k hk
        have hm_eq : h0.inner.val[m]'(by rw [h0.inner.property]; exact hm) = Array.repeat 256#usize false :=
          hrep_get (n := 6#usize) (Array.repeat 256#usize false) m hm
        generalize h0.inner.val[m]'(by rw [h0.inner.property]; exact hm) = row at hm_eq ⊢
        subst hm_eq
        exact hrep_get (n := 256#usize) false k hk
      obtain ⟨o, hloop, ho_some, ho_eq⟩ :=
        hint_bit_unpack_loop_spec y indices cuts (Array.from_val _ _) (Array.from_val _ _) hcv
          0#usize 0#usize (by decide) rfl h0 hzero0
      refine ⟨o, ?_, ?_, ?_⟩
      · unfold ml_dsa.hint.Hint_1MlDsa65.bit_unpack
        rw [h55, h6]
        apply bind_step hsplit
        apply bind_step (show Aeneas.Std.Mono.ha_as_slice cuts = ok cuts.to_slice from rfl)
        apply bind_step (show ml_dsa.hint.check_hint_cuts cuts.to_slice 55#usize = ok (some max_cut) from by
          unfold ml_dsa.hint.check_hint_cuts; rw [← hoc]; exact hc_ok)
        apply bind_step (show Aeneas.Std.Mono.ha_as_slice indices = ok indices.to_slice from rfl)
        apply bind_step (show ml_dsa.hint.check_hint_zero_tail indices.to_slice max_cut = ok true from hbz_ok)
        simp only [↓reduceIte]
        apply bind_step hh0_ok
        exact hloop
      · rw [ho_some]
        unfold validHintBytes
        constructor
        · intro hall; exact ⟨hcv, htz, fun m hm => hall m hm (by simp)⟩
        · rintro ⟨_, _, hall⟩ m hm _; exact hall m hm
      · intro h' hh
        apply Vector.ext; intro m hm
        apply Vector.ext; intro k hk
        change ((toVcvioHint h').get ⟨m, hm⟩).get ⟨k, hk⟩ = ((expectedHint y).get ⟨m, hm⟩).get ⟨k, hk⟩
        have hm6 : m < 6 := hm
        have hk256 : k < 256 := hk
        have hlhs : ((toVcvioHint h').get ⟨m, hm⟩).get ⟨k, hk⟩ =
            (h'.inner.val[m]'(by rw [h'.inner.property]; exact hm6)).val[k]'(by rw [(h'.inner.val[m]'(by rw [h'.inner.property]; exact hm6)).property]; exact hk256) := by
          have hrow : (toVcvioHint h').get ⟨m, hm⟩ =
              Vector.ofFn (fun j : Fin 256 =>
                (h'.inner.val[m]'(by rw [h'.inner.property]; exact hm6)).val[j.val]'(by rw [(h'.inner.val[m]'(by rw [h'.inner.property]; exact hm6)).property]; exact j.isLt)) := by
            unfold toVcvioHint; exact Vector.get_ofFn _ ⟨m, hm6⟩
          rw [hrow]; exact Vector.get_ofFn _ ⟨k, hk256⟩
        rw [hlhs, ho_eq h' hh m hm6 k hk256]
        unfold expectedHint; rw [Vector.get_ofFn, Vector.get_ofFn]
        have h0le : (0#usize).val ≤ m := Nat.zero_le m
        simp only [h0le, ↓reduceIte]

/-! ## Part 2: VCVio `MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65` -/

private theorem getByteD_y (y : Array Std.U8 61#usize) (j : Nat) (hj : j < 61) :
    (getByteD (arrayToByteArray y) j).toNat = (y.val[j]'(y_lt_len y hj)).val := by
  unfold getByteD arrayToByteArray
  have hsz : j < (y.val.map u8ToByte).toArray.size := by simp [y.property]; exact hj
  have hget : (ByteArray.mk (y.val.map u8ToByte).toArray)[j]? =
      some (u8ToByte (y.val[j]'(y_lt_len y hj))) := by
    change (ByteArray.mk (y.val.map u8ToByte).toArray).data[j]? = _
    rw [_root_.Array.getElem?_eq_getElem hsz]
    simp
  rw [hget]
  simp only [Option.getD_some, u8ToByte, UInt8.toNat_ofBitVec, UScalar.val]

private theorem range_forIn_eq_list {β : Type} (a b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    ForIn.forIn (m := Id) [a:b] init f = ForIn.forIn (m := Id) (List.range' a (b - a)) init f := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             Nat.add_sub_cancel, Nat.div_one]

private theorem vcvio_hint_inner_list (y : Array Std.U8 61#usize) (cursor endCursor : Nat)
    (he55 : endCursor ≤ 55) :
    ∀ (rem lo : Nat) (_hrem : rem = endCursor - lo) (_hlo_ge : cursor ≤ lo) (_hlo_le : lo ≤ endCursor)
      (coeffs : _root_.Array Bool) (_hsz : coeffs.size = ringDegree)
      (prev : Nat) (_hprev : lo > cursor → prev = (y.val[lo - 1]'(y_lt_len y (by omega))).val),
      let body : Nat → Option (Option (Vector Hint MLDSA.mldsa65.k)) × _root_.Array Bool × Nat →
          Id (ForInStep (Option (Option (Vector Hint MLDSA.mldsa65.k)) × _root_.Array Bool × Nat)) :=
        fun j r =>
          let idx := (getByteD (arrayToByteArray y) j).toNat
          if idx ≥ ringDegree then pure (ForInStep.done (some none, r.2))
          else if j > cursor && idx ≤ r.2.2 then pure (ForInStep.done (some none, r.2))
          else pure (ForInStep.yield (none, r.2.1.set! idx true, idx))
      (∃ c : _root_.Array Bool × Nat,
        ForIn.forIn (m := Id) (List.range' lo rem) (none, coeffs, prev) body = (none, c.1, c.2) ∧
        (∀ j, (hj : j < 55) → lo ≤ j → cursor < j → j < endCursor →
          (y.val[j - 1]'(y_lt_len y (by omega))).val < (y.val[j]'(y_lt_len y (by omega))).val) ∧
        c.1.size = ringDegree ∧
        (∀ k, (hk : k < ringDegree) → c.1.getD k false =
          (coeffs.getD k false ||
            @decide (∃ j, ∃ hj : j < 55, lo ≤ j ∧ j < endCursor ∧
              (y.val[j]'(y_lt_len y (by omega))).val = k) (Classical.propDecidable _)))) ∨
      (∃ s : _root_.Array Bool × Nat,
        ForIn.forIn (m := Id) (List.range' lo rem) (none, coeffs, prev) body = (some none, s) ∧
        ¬ (∀ j, (hj : j < 55) → lo ≤ j → cursor < j → j < endCursor →
          (y.val[j - 1]'(y_lt_len y (by omega))).val < (y.val[j]'(y_lt_len y (by omega))).val)) := by
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo_ge hlo_le coeffs hsz prev hprev body
    left
    refine ⟨(coeffs, prev), rfl, fun j _ _ _ _ => by omega, hsz, ?_⟩
    intro k hk
    have hno : ¬ ∃ j, ∃ hj : j < 55, lo ≤ j ∧ j < endCursor ∧
        (y.val[j]'(y_lt_len y (by omega))).val = k := by
      rintro ⟨j, _, _, _, _⟩; omega
    rw [@decide_eq_false _ (Classical.propDecidable _) hno, Bool.or_false]
  | succ r ih =>
    intro lo hrem hlo_ge hlo_le coeffs hsz prev hprev body
    have hlt : lo < endCursor := by omega
    rw [List.range'_succ, List.forIn_cons]
    dsimp only [body]
    have hbyte : (getByteD (arrayToByteArray y) lo).toNat = (y.val[lo]'(y_lt_len y (by omega))).val :=
      getByteD_y y lo (by omega)
    rw [hbyte]
    have hlt256 : ¬ (y.val[lo]'(y_lt_len y (by omega))).val ≥ ringDegree := by
      change ¬ (y.val[lo]'(y_lt_len y (by omega))).val ≥ 256; scalar_tac
    simp only [hlt256, ↓reduceIte]
    by_cases hbad : (decide (lo > cursor) && decide ((y.val[lo]'(y_lt_len y (by omega))).val ≤ prev)) = true
    · right
      simp only [hbad, ↓reduceIte]
      refine ⟨(coeffs, prev), rfl, ?_⟩
      intro hall
      have hgt : lo > cursor := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).1
      have hle_p : (y.val[lo]'(y_lt_len y (by omega))).val ≤ prev :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
      have := hall lo (by omega) (le_refl _) hgt hlt
      rw [hprev hgt] at hle_p
      omega
    · simp only [hbad, ↓reduceIte]
      let idx := (y.val[lo]'(y_lt_len y (by omega))).val
      have hidx_lt : idx < ringDegree := by change idx < 256; scalar_tac
      have hsz1 : (coeffs.set! idx true).size = ringDegree := by simp [hsz]
      have hok_lo : cursor < lo → (y.val[lo - 1]'(y_lt_len y (by omega))).val < idx := by
        intro hgt
        by_contra hle'
        apply hbad
        rw [Bool.and_eq_true, decide_eq_true hgt, decide_eq_true (by rw [hprev hgt]; omega)]
        exact ⟨rfl, rfl⟩
      rcases ih (lo + 1) (by omega) (by omega) (by omega) (coeffs.set! idx true) hsz1 idx (fun _ => rfl) with
        ⟨c, hfor, hall, hcsz, hcget⟩ | ⟨s, hfor, hnot⟩
      · left
        refine ⟨c, hfor, ?_, hcsz, ?_⟩
        · intro j hj h1 h2 h3
          by_cases hjeq : j = lo
          · subst hjeq; exact hok_lo h2
          · exact hall j hj (by omega) h2 h3
        · intro k hk
          rw [hcget k hk]
          by_cases hkeq : k = idx
          · have hset : (coeffs.set! idx true).getD k false = true := by
              have hk_lt' : k < (coeffs.set! idx true).size := by simp [_root_.Array.set!, hsz]; exact hk
              rw [_root_.Array.getD, dite_eq_left hk_lt']
              simp [hkeq, _root_.Array.set!]
            have hex : ∃ j, ∃ hj : j < 55, lo ≤ j ∧ j < endCursor ∧
                (y.val[j]'(y_lt_len y (by omega))).val = k :=
              ⟨lo, by omega, le_refl _, hlt, hkeq.symm⟩
            rw [hset, Bool.true_or, @decide_eq_true _ (Classical.propDecidable _) hex, Bool.or_true]
          · have hset : (coeffs.set! idx true).getD k false = coeffs.getD k false := by
              have hk_lt : k < coeffs.size := by rw [hsz]; exact hk
              have hk_lt' : k < (coeffs.setIfInBounds idx true).size := by rw [_root_.Array.size_setIfInBounds]; exact hk_lt
              simp only [_root_.Array.getD, _root_.Array.set!, hk_lt, hk_lt', ↓reduceDIte]
              change (coeffs.setIfInBounds idx true)[k]'hk_lt' = coeffs[k]'hk_lt
              rw [_root_.Array.getElem_setIfInBounds]
              · simp [Ne.symm hkeq]
              · exact hk_lt
            rw [hset]
            apply congrArg (coeffs.getD k false || ·)
            apply decide_eq_of_iff
            constructor
            · rintro ⟨j, hj, h1, h2, hv⟩; exact ⟨j, hj, by omega, h2, hv⟩
            · rintro ⟨j, hj, h1, h2, hv⟩
              by_cases hjeq : j = lo
              · subst hjeq; exact absurd hv.symm hkeq
              · exact ⟨j, hj, by omega, h2, hv⟩
      · right
        refine ⟨s, hfor, fun hall' => hnot (fun j hj h1 h2 h3 => hall' j hj (by omega) h2 h3)⟩

private theorem vcvio_hint_tail_list (y : Array Std.U8 61#usize) :
    ∀ (rem lo : Nat), rem = 55 - lo → lo ≤ 55 →
      let body : Nat → Option (Option (Vector Hint MLDSA.mldsa65.k)) × Unit →
          Id (ForInStep (Option (Option (Vector Hint MLDSA.mldsa65.k)) × Unit)) :=
        fun j _ =>
          if getByteD (arrayToByteArray y) j != 0 then pure (ForInStep.done (some none, ()))
          else pure (ForInStep.yield (none, ()))
      ForIn.forIn (m := Id) (List.range' lo rem) (none, ()) body =
        if @decide (∀ j, (hj : j < 55) → lo ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0)
            (Classical.propDecidable _) then
          (none, ())
        else (some none, ()) := by
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo body
    have htriv : ∀ j, (hj : j < 55) → lo ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0 := by
      intro j _ _; omega
    rw [List.range'_zero, List.forIn_nil, @decide_eq_true _ (Classical.propDecidable _) htriv]; rfl
  | succ r ih =>
    intro lo hrem hlo body
    have hlt : lo < 55 := by omega
    rw [List.range'_succ, List.forIn_cons]
    dsimp only [body]
    have hbyte := getByteD_y y lo (by omega)
    by_cases hnz : (getByteD (arrayToByteArray y) lo != 0) = true
    · simp only [hnz, ↓reduceIte]
      have hnot0 : ¬ ∀ j, (hj : j < 55) → lo ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0 := by
        intro hall
        have hz := hall lo hlt (le_refl _)
        have h0 : getByteD (arrayToByteArray y) lo = 0 := by
          rw [← UInt8.ofNat_toNat (x := getByteD (arrayToByteArray y) lo), hbyte, hz]; rfl
        simp [h0] at hnz
      rw [@decide_eq_false _ (Classical.propDecidable _) hnot0]; rfl
    · simp only [hnz, ↓reduceIte]
      have hz_lo : (y.val[lo]'(y_lt_len y (by omega))).val = 0 := by
        have h0 : getByteD (arrayToByteArray y) lo = 0 := by simpa using hnz
        rw [← hbyte, h0]; rfl
      change ForIn.forIn (m := Id) (List.range' (lo + 1) r) (none, ()) body = _
      rw [ih (lo + 1) (by omega) (by omega)]
      have hiff : (∀ j, (hj : j < 55) → lo + 1 ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0) ↔
          (∀ j, (hj : j < 55) → lo ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0) := by
        constructor
        · intro hall j hj h1
          by_cases hjeq : j = lo
          · subst hjeq; exact hz_lo
          · exact hall j hj (by omega)
        · intro hall j hj h1; exact hall j hj (by omega)
      rw [decide_eq_of_iff hiff]

private theorem vcvio_hint_outer_list (y : Array Std.U8 61#usize) :
    ∀ (rem i : Nat) (_hrem : rem = 6 - i) (_hi : i ≤ 6)
      (hints : _root_.Array Hint) (_hsz : hints.size = i)
      (_hhints : ∀ m, (hm : m < i) → hints[m]'(by omega) = (expectedHint y).get ⟨m, by change m < 6; omega⟩),
      let outerBody : Nat → Option (Option (Vector Hint MLDSA.mldsa65.k)) × _root_.Array Hint × Nat →
          Id (ForInStep (Option (Option (Vector Hint MLDSA.mldsa65.k)) × _root_.Array Hint × Nat)) :=
        fun idx acc =>
          if (decide ((getByteD (arrayToByteArray y) (MLDSA.mldsa65.omega + idx)).toNat < acc.2.2) ||
              decide ((getByteD (arrayToByteArray y) (MLDSA.mldsa65.omega + idx)).toNat > MLDSA.mldsa65.omega)) = true then
            pure (ForInStep.done (some none, acc.2.1, acc.2.2))
          else do
            let r ← ForIn.forIn (m := Id) [acc.2.2:(getByteD (arrayToByteArray y) (MLDSA.mldsa65.omega + idx)).toNat]
              (none, _root_.Array.replicate ringDegree false, 0)
              (fun j r =>
                if (getByteD (arrayToByteArray y) j).toNat ≥ ringDegree then pure (ForInStep.done (some none, r.2.1, r.2.2))
                else if (decide (j > acc.2.2) && decide ((getByteD (arrayToByteArray y) j).toNat ≤ r.2.2)) = true then
                  pure (ForInStep.done (some none, r.2.1, r.2.2))
                else pure (ForInStep.yield (none, r.2.1.set! (getByteD (arrayToByteArray y) j).toNat true,
                  (getByteD (arrayToByteArray y) j).toNat)))
            match r.1 with
            | some ret => pure (ForInStep.done (some ret, acc.2.1, acc.2.2))
            | none => pure (ForInStep.yield (none, acc.2.1.push (Vector.ofFn fun k => r.2.1.getD k.val false),
                (getByteD (arrayToByteArray y) (MLDSA.mldsa65.omega + idx)).toNat))
      (∃ hints' : _root_.Array Hint,
        ForIn.forIn (m := Id) (List.range' i rem) (none, hints, cutAt y i) outerBody =
          (none, hints', cutAt y 6) ∧
        (∀ m, m < 6 → i ≤ m → cutAt y m ≤ cutAt y (m + 1) ∧ cutAt y (m + 1) ≤ 55) ∧
        (∀ m, m < 6 → i ≤ m → polyIndicesIncreasing y m) ∧
        ∃ hsz' : hints'.size = 6,
        (∀ m, (hm : m < 6) → hints'[m]'(by omega) = (expectedHint y).get ⟨m, hm⟩)) ∨
      (∃ s : _root_.Array Hint × Nat,
        ForIn.forIn (m := Id) (List.range' i rem) (none, hints, cutAt y i) outerBody = (some none, s) ∧
        ¬ ((∀ m, m < 6 → i ≤ m → cutAt y m ≤ cutAt y (m + 1) ∧ cutAt y (m + 1) ≤ 55) ∧
           (∀ m, m < 6 → i ≤ m → polyIndicesIncreasing y m))) := by
  intro rem
  induction rem with
  | zero =>
    intro i hrem hi hints hsz hhints outerBody
    have hi6 : i = 6 := by omega
    subst hi6
    left
    exact ⟨hints, rfl, fun _ _ _ => by omega, fun _ _ _ => by omega, hsz, hhints⟩
  | succ r ih =>
    intro i hrem hi hints hsz hhints outerBody
    have hlt6 : i < 6 := by omega
    rw [List.range'_succ, List.forIn_cons]
    dsimp only [outerBody]
    have hend : (getByteD (arrayToByteArray y) (MLDSA.mldsa65.omega + i)).toNat = cutAt y (i + 1) := by
      change (getByteD (arrayToByteArray y) (55 + i)).toNat = cutAt y (i + 1)
      rw [getByteD_y y (55 + i) (by omega)]
      simp only [cutAt, show 55 + i < 61 from by omega, ↓reduceDIte]
    rw [hend]
    by_cases hbad_cut : (decide (cutAt y (i + 1) < cutAt y i) || decide (cutAt y (i + 1) > MLDSA.mldsa65.omega)) = true
    · right
      rw [if_pos hbad_cut]
      refine ⟨(hints, cutAt y i), rfl, ?_⟩
      rintro ⟨hcv, _⟩
      have hc := hcv i hlt6 (le_refl _)
      rcases (Bool.or_eq_true _ _).mp hbad_cut with h1 | h2
      · have := of_decide_eq_true h1; omega
      · have : cutAt y (i + 1) > 55 := of_decide_eq_true h2; omega
    · have hle_ci : cutAt y i ≤ cutAt y (i + 1) := by
        by_contra hlt; apply hbad_cut; simp [Nat.lt_of_not_le hlt]
      have hle_55 : cutAt y (i + 1) ≤ 55 := by
        by_contra hgt; apply hbad_cut
        have : cutAt y (i + 1) > MLDSA.mldsa65.omega := by change cutAt y (i + 1) > 55; omega
        simp [this]
      rw [if_neg hbad_cut]
      rw [range_forIn_eq_list]
      rcases vcvio_hint_inner_list y (cutAt y i) (cutAt y (i + 1)) hle_55
          (cutAt y (i + 1) - cutAt y i) (cutAt y i) rfl (le_refl _) hle_ci
          (_root_.Array.replicate ringDegree false) (by simp) 0 (fun h => absurd h (by omega)) with
        ⟨c, hinner, hinc_i, hcsz, hcget⟩ | ⟨s, hinner, hnot_inc⟩
      · rw [hinner]
        let row : Hint := Vector.ofFn fun k => c.1.getD k.val false
        have hrow_eq : row = (expectedHint y).get ⟨i, hlt6⟩ := by
          apply Vector.ext; intro k hk
          change row.get ⟨k, hk⟩ = ((expectedHint y).get ⟨i, hlt6⟩).get ⟨k, hk⟩
          unfold row expectedHint
          rw [Vector.get_ofFn, Vector.get_ofFn, Vector.get_ofFn, hcget k hk]
          have hrep : (_root_.Array.replicate ringDegree false).getD k false = false := by
            rw [_root_.Array.getD, dite_eq_left (by simp; exact hk)]; simp
          rw [hrep, Bool.false_or]
        have hhints1 : ∀ m, (hm : m < i + 1) → (hints.push row)[m]'(by simp [hsz]; omega) = (expectedHint y).get ⟨m, by change m < 6; omega⟩ := by
          intro m hm
          by_cases hmeq : m = i
          · subst hmeq
            rw [← hrow_eq]
            have : (hints.push row)[hints.size]'(by simp) = row := _root_.Array.getElem_push_eq
            simpa [hsz] using this
          · rw [_root_.Array.getElem_push_lt (by omega)]
            exact hhints m (by omega)
        rcases ih (i + 1) (by omega) (by omega) (hints.push row) (by simp [hsz]) hhints1 with
          ⟨hints', hrec, hcv', hinc', hsz', hget'⟩ | ⟨s, hrec, hnot'⟩
        · left
          refine ⟨hints', hrec, ?_, ?_, hsz', hget'⟩
          · intro m hm him
            by_cases hmeq : m = i
            · subst hmeq; exact ⟨hle_ci, hle_55⟩
            · exact hcv' m hm (by omega)
          · intro m hm him
            by_cases hmeq : m = i
            · subst hmeq; exact fun j hj h1 h2 => hinc_i j hj (by omega) h1 h2
            · exact hinc' m hm (by omega)
        · right
          refine ⟨s, hrec, fun ⟨hcv', hinc'⟩ => hnot' ⟨fun m hm him => hcv' m hm (by omega),
            fun m hm him => hinc' m hm (by omega)⟩⟩
      · rw [hinner]
        right
        refine ⟨(hints, cutAt y i), rfl, ?_⟩
        rintro ⟨_, hinc⟩
        exact hnot_inc (fun j hj _ h1 h2 => hinc i hlt6 (le_refl _) j hj h1 h2)

/-- Exact characterization of VCVio's `MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65`. -/
theorem vcvio_hint_bit_unpack_spec (y : Array Std.U8 61#usize) :
    MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65 (arrayToByteArray y) =
      if @decide (validHintBytes y) (Classical.propDecidable _) then
        some (expectedHint y)
      else none := by
  have houter := vcvio_hint_outer_list y 6 0 rfl (by omega) (_root_.Array.mkEmpty 6) (by simp) (fun m hm => by omega)
  generalize hb : arrayToByteArray y = b at houter ⊢
  unfold MLDSA.Concrete.hintBitUnpack
  dsimp only
  rw [range_forIn_eq_list]
  have hrun_bind : ∀ {α β : Type} {x x' : Id α} (f : α → Id β), x = x' →
      Id.run (Bind.bind x f) = Id.run (Bind.bind x' f) := by
    intro _ _ _ _ _ h; rw [h]
  have hfor_congr : ∀ {x' : Id (Option (Option (Vector Hint MLDSA.mldsa65.k)) × _root_.Array Hint × ℕ)},
      (ForIn.forIn (m := Id) (List.range' 0 6) ((none : Option (Option (Vector Hint MLDSA.mldsa65.k))), _root_.Array.mkEmpty 6, cutAt y 0)
        (fun idx acc =>
          let endCursor := (getByteD b (MLDSA.mldsa65.omega + idx)).toNat
          if endCursor < acc.2.2 || endCursor > MLDSA.mldsa65.omega then
            pure (ForInStep.done (some none, acc.2))
          else do
            let r ← ForIn.forIn (m := Id) [acc.2.2:endCursor] ((none : Option (Option (Vector Hint MLDSA.mldsa65.k))), _root_.Array.replicate ringDegree false, 0)
              (fun j r =>
                let idx := (getByteD b j).toNat
                if idx ≥ ringDegree then pure (ForInStep.done (some none, r.2))
                else if j > acc.2.2 && idx ≤ r.2.2 then pure (ForInStep.done (some none, r.2))
                else pure (ForInStep.yield (none, r.2.1.set! idx true, idx)))
            match r.1 with
            | some ret => pure (ForInStep.done (some ret, acc.2))
            | none => pure (ForInStep.yield (none, acc.2.1.push (Vector.ofFn fun k => r.2.1.getD k.val false), endCursor)))) = x' →
      (ForIn.forIn (m := Id) (List.range' 0 (MLDSA.mldsa65.k - 0)) ((none : Option (Option (Vector Hint MLDSA.mldsa65.k))), _root_.Array.mkEmpty MLDSA.mldsa65.k, 0)
        (fun i __s =>
          if (decide ((getByteD b (MLDSA.mldsa65.omega + i)).toNat < __s.2.2) ||
              decide ((getByteD b (MLDSA.mldsa65.omega + i)).toNat > MLDSA.mldsa65.omega)) = true then
            pure (ForInStep.done (some none, __s.2.1, __s.2.2))
          else do
            let __s_1 ← ForIn.forIn (m := Id) [__s.2.2:(getByteD b (MLDSA.mldsa65.omega + i)).toNat]
              ((none : Option (Option (Vector Hint MLDSA.mldsa65.k))), _root_.Array.replicate ringDegree false, 0)
              (fun j __s_1 =>
                if (getByteD b j).toNat ≥ ringDegree then pure (ForInStep.done (some none, __s_1.2.1, __s_1.2.2))
                else if (decide (j > __s.2.2) && decide ((getByteD b j).toNat ≤ __s_1.2.2)) = true then
                  pure (ForInStep.done (some none, __s_1.2.1, __s_1.2.2))
                else pure (ForInStep.yield (none, __s_1.2.1.set! (getByteD b j).toNat true, (getByteD b j).toNat)))
            match __s_1.1 with
            | some r => pure (ForInStep.done (some r, __s.2.1, __s.2.2))
            | none => pure (ForInStep.yield (none, __s.2.1.push (Vector.ofFn fun j => __s_1.2.1.getD j.val false), (getByteD b (MLDSA.mldsa65.omega + i)).toNat)))) = x' := by
    intro x' h; exact h
  rcases houter with ⟨hints', hfor, hcv, hinc, hsz, hget⟩ | ⟨s, hfor, hnot⟩
  · refine Eq.trans (hrun_bind (x' := (none, hints', cutAt y 6)) _ ?_) ?_
    · refine Eq.trans ?_ (hfor_congr hfor)
      congr! 10
      funext motive x h1 h2; cases x <;> rfl
    · dsimp only [Id.run, Bind.bind, Pure.pure]
      rw [range_forIn_eq_list]
      have hc55 : cutAt y 6 ≤ 55 := (hcv 5 (by decide) (by decide)).2
      have htail_eq := vcvio_hint_tail_list y (55 - cutAt y 6) (cutAt y 6) rfl hc55
      rw [hb] at htail_eq
      have htail_eq' : ForIn.forIn (m := Id) (List.range' (cutAt y 6) (MLDSA.mldsa65.omega - cutAt y 6))
          ((none : Option (Option (Vector Hint MLDSA.mldsa65.k))), ())
          (fun j __s => if (getByteD b j != 0) = true then ForInStep.done (some none, ()) else ForInStep.yield (none, ())) =
          (if @decide (tailZero y) (Classical.propDecidable _) then none else some none, ()) := by
        refine htail_eq.trans ?_
        by_cases htz : tailZero y
        · have htz' : ∀ (j : ℕ) (hj : j < 55), cutAt y 6 ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0 := htz
          rw [@decide_eq_true _ (Classical.propDecidable _) htz',
              @decide_eq_true _ (Classical.propDecidable _) htz]; rfl
        · have htz' : ¬ (∀ (j : ℕ) (hj : j < 55), cutAt y 6 ≤ j → (y.val[j]'(y_lt_len y (by omega))).val = 0) := htz
          rw [@decide_eq_false _ (Classical.propDecidable _) htz',
              @decide_eq_false _ (Classical.propDecidable _) htz]; rfl
      rw [htail_eq']
      by_cases htz : tailZero y
      · have hv : validHintBytes y :=
          ⟨fun m hm => hcv m hm (Nat.zero_le _), htz, fun m hm => hinc m hm (Nat.zero_le _)⟩
        rw [@decide_eq_true _ (Classical.propDecidable _) htz,
            @decide_eq_true _ (Classical.propDecidable _) hv]
        dsimp only
        apply congrArg some
        apply Vector.ext; intro m hm
        change (Vector.ofFn fun i : Fin MLDSA.mldsa65.k => hints'.getD i.val (Vector.ofFn fun _ => false)).get ⟨m, hm⟩ =
          (expectedHint y).get ⟨m, hm⟩
        rw [Vector.get_ofFn, _root_.Array.getD, dite_eq_left (by rw [hsz]; exact hm)]
        exact hget m hm
      · have hnv : ¬ validHintBytes y := fun hv => htz hv.2.1
        rw [@decide_eq_false _ (Classical.propDecidable _) htz,
            @decide_eq_false _ (Classical.propDecidable _) hnv]
        rfl
  · refine Eq.trans (hrun_bind (x' := (some none, s)) _ ?_) ?_
    · refine Eq.trans ?_ (hfor_congr hfor)
      congr! 10
      funext motive x h1 h2; cases x <;> rfl
    · dsimp only [Id.run, Bind.bind, Pure.pure]
      have hnv : ¬ validHintBytes y := fun hv =>
        hnot ⟨fun m hm _ => hv.1 m hm, fun m hm _ => hv.2.2 m hm⟩
      rw [@decide_eq_false _ (Classical.propDecidable _) hnv]
      rfl

/-- Main Step 3b hint theorem: Aeneas-extracted `Hint_1MlDsa65.bit_unpack` agrees identically
    with VCVio's `MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65` on all 61-byte inputs, and never panics. -/
theorem hint_bit_unpack_refines_vcvio (y : Array Std.U8 61#usize) :
    ∃ o : Option ml_dsa.hint.Hint_1,
      ml_dsa.hint.Hint_1MlDsa65.bit_unpack y = ok o ∧
      o.map toVcvioHint = MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65 (arrayToByteArray y) := by
  obtain ⟨o, hok, hsome, hval⟩ := rust_hint_bit_unpack_spec y
  refine ⟨o, hok, ?_⟩
  rw [vcvio_hint_bit_unpack_spec y]
  cases o with
  | none =>
    have hnot : ¬ validHintBytes y := by
      intro hv; exact absurd (hsome.mpr hv) (by simp)
    rw [@decide_eq_false _ (Classical.propDecidable _) hnot]; rfl
  | some h =>
    have hv : validHintBytes y := hsome.mp rfl
    rw [@decide_eq_true _ (Classical.propDecidable _) hv]
    simp only [↓reduceIte, Option.map_some, hval h rfl]

end MlDsaExtracted.HintDecodeSpec

