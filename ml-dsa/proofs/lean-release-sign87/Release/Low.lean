import Release.Carry
import Release.Products

open Spec.Fips204 Spec.Ntt Spec.Rounding
open MlDsaGateB.PolyAlg MlDsaGateB.SignCorrect MlDsaGateB.RoundingLemmas
namespace MlRelease87.Carry
open KeyMath Split
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

abbrev V := Array Poly

def ValidAt (n : Nat) (v : V) :=
  v.size = n ∧ ∀ i, i < n → v[i]!.size = 256 ∧ ∀ j, j < 256 → (v[i]!)[j]! < Spec.Ntt.q

abbrev Valid := ValidAt 8

theorem valid_view (v : Vec) (hc : CanonicalVec v) : Valid (vectorView v) := by
  refine ⟨by simp [vectorView],?_⟩
  intro i hi
  rw [view_at _ _ hi]
  refine ⟨by simp [residues],?_⟩
  intro j hj
  rw [Wide.residue_at _ _ hj]
  exact hc _ (List.getElem_mem _) _ (List.getElem_mem _)

def Small (s : V) := ∀ i, i < 8 → ∀ j, j < 256 → (centered (s[i]!)[j]!).natAbs ≤ 120

private theorem low_at (w s : V) (hw : Valid w) (hs : Valid s) (small : Small s)
    (i j : Nat) (hi : i < 8) (hj : j < 256) :
    let r := diff w s
    let d := diff (lowView w) s
    let a := (r[i]!)[j]!
    let b := (d[i]!)[j]!
    ((centered b).natAbs < 261768 ↔ (lowBits a 261888).natAbs < 261768) ∧
      ((lowBits a 261888).natAbs < 261768 →
        b = toModQ (lowBits a 261888) ∧ highBits (w[i]!)[j]! 261888 = highBits a 261888) := by
  let x := (w[i]!)[j]!
  let y := (s[i]!)[j]!
  have hx : x < Spec.Rounding.q := (hw.2 i hi).2 j hj
  have hy : y < Spec.Rounding.q := (hs.2 i hi).2 j hj
  have hsmall : (centered y).natAbs ≤ 120 := small i hi j hj
  have eq : intToModQ (lowBits x 261888) = toModQ (lowBits x 261888) := by
    simp [intToModQ,toModQ,Spec.Ntt.q,Spec.Rounding.q]
  have hl := lowBits_bound 261888 (.inr rfl) x hx
  have hc : centered (toModQ (lowBits x 261888)) = lowBits x 261888 :=
    centered_toModQ _ (by rw [MlDsaGateB.RoundingLemmas.q_eq];omega) (by rw [MlDsaGateB.RoundingLemmas.q_eq];omega)
  have hh := centered_sub (toModQ (lowBits x 261888)) y hy
    (by rw [hc,MlDsaGateB.RoundingLemmas.q_eq];omega) (by rw [hc,MlDsaGateB.RoundingLemmas.q_eq];omega)
  rw [hc] at hh
  have check := lowBits_check 261888 (.inr rfl) 120 (by decide) x y hx hy hsmall
  have r : ((diff w s)[i]!)[j]! = (x + Spec.Rounding.q - y) % Spec.Rounding.q := by
    rw [diff,getElem!_ofFn mlDsa87.k _ i hi,polySub_get _ _ j hj,
      Nat.mod_eq_of_lt ((hw.2 i hi).2 j hj),Nat.mod_eq_of_lt ((hs.2 i hi).2 j hj)]
    rfl
  have e : ((lowView w)[i]!)[j]! = toModQ (lowBits x 261888) := by
    rw [lowView,getElem!_map _ _ i (by simp [lowBitsVec,hw.1,hi]),
      lowBitsVec,getElem!_map _ _ i (by rw [hw.1];exact hi),
      getElem!_map _ _ j (by simp [(hw.2 i hi).1,hj]),
      getElem!_map _ _ j (by rw [(hw.2 i hi).1];exact hj)]
    exact eq
  have d : ((diff (lowView w) s)[i]!)[j]! =
      (toModQ (lowBits x 261888) + Spec.Rounding.q - y) % Spec.Rounding.q := by
    rw [diff,getElem!_ofFn mlDsa87.k _ i hi,polySub_get _ _ j hj,e,
      Nat.mod_eq_of_lt (show toModQ _ < Spec.Ntt.q from toModQ_lt _),
      Nat.mod_eq_of_lt ((hs.2 i hi).2 j hj)];rfl
  dsimp only
  rw [d,r,hh]
  refine ⟨check,?_⟩
  intro h
  obtain ⟨el,eh⟩ := lowBits_eq 261888 (.inr rfl) 120 (by decide) x y hx hy hsmall (check.mpr h)
  rw [el,toModQ_sub,toModQ_centered _ hy]
  exact ⟨rfl,eh.symm⟩

private theorem all_iff {α : Type} [Inhabited α] (v : Array (Array α)) (f : α → Bool)
    (sz : v.size = 8) (len : ∀ i, i < 8 → v[i]!.size = 256) :
    (v.all fun a => a.all f) = true ↔ ∀ i, i < 8 → ∀ j, j < 256 → f (v[i]!)[j]! = true := by
  rw [Array.all_eq_true]
  constructor
  · intro h i hi j hj
    have h' := h i (by omega)
    rw [Array.all_eq_true] at h'
    have ein : j < v[i]!.size := by rw [len i hi];exact hj
    rw [getElem!_pos v i (by omega)] at ein ⊢
    rw [getElem!_pos _ j ein];exact h' j ein
  · intro h i hi
    rw [Array.all_eq_true]
    intro j hj
    have he := len i (by omega)
    rw [getElem!_pos v i hi] at he
    have u := h i (by omega) j (by omega)
    rw [getElem!_pos v i hi,getElem!_pos _ j hj] at u
    exact u

theorem low_check (w s : V) (hw : Valid w) (hs : Valid s) (small : Small s) :
    normLt (diff (lowView w) s) 261768 = intNormLt (lowBitsVec mlDsa87 (diff w s)) 261768 := by
  have len (v : V) (i : Nat) (hi : i < 8) : (diff v s)[i]!.size = 256 := by
    rw [diff,getElem!_ofFn mlDsa87.k _ i hi,polySub_size]
  have sz (v : V) : (diff v s).size = 8 := by simp [diff];rfl
  rw [Bool.eq_iff_iff,normLt,intNormLt,all_iff _ _ (sz _) (len _),
    all_iff _ _ (by simp [lowBitsVec,sz]) (by
      intro i hi
      rw [lowBitsVec,getElem!_map _ _ _ (by rw [sz];exact hi),Array.size_map,len _ _ hi])]
  apply forall_congr';intro i;apply forall_congr';intro hi
  apply forall_congr';intro j;apply forall_congr';intro hj
  rw [lowBitsVec,getElem!_map _ _ i (by rw [sz];exact hi),
    getElem!_map _ _ j (by rw [len _ _ hi];exact hj),decide_eq_true_eq,decide_eq_true_eq]
  exact (low_at w s hw hs small i j hi hj).1

theorem hint_eq (w s t : V) (hw : Valid w) (hs : Valid s) (ht : Valid t) (small : Small s)
    (hl : intNormLt (lowBitsVec mlDsa87 (diff w s)) 261768 = true)
    (hc : normLt t 261888 = true) :
    flags (sum (diff (lowView w) s) t) (highBitsVec mlDsa87 w) =
      makeHintVec mlDsa87 (t.map fun p => p.map negModQ) (sum (diff w s) t) := by
  unfold flags makeHintVec
  change Array.ofFn (n := 8) _ = Array.ofFn (n := 8) _
  apply congrArg Array.ofFn
  funext i
  unfold makeHintPoly
  apply congrArg Array.ofFn
  funext j
  have hi : i.val < 8 := i.isLt
  have hj : j.val < 256 := j.isLt
  have sz : (diff w s).size = 8 := by simp [diff];rfl
  have ds : (diff w s)[i.val]!.size = 256 := by rw [diff,getElem!_ofFn mlDsa87.k _ _ hi,polySub_size]
  have hr := intNormLt_spec _ _ hl i.val (by simp [lowBitsVec,sz]) j.val (by
    rw [lowBitsVec,getElem!_map _ _ _ (by rw [sz];exact hi),Array.size_map,ds];exact hj)
  rw [lowBitsVec,getElem!_map _ _ _ (by rw [sz];exact hi),
    getElem!_map _ _ _ (by rw [ds];exact hj)] at hr
  have hc' := normLt_spec _ _ hc i.val (by rw [ht.1];exact hi) j.val (by rw [(ht.2 _ hi).1];exact hj)
  obtain ⟨eb,eh⟩ := (low_at w s hw hs small i.val j.val hi hj).2 hr
  have ra : ((diff w s)[i.val]!)[j.val]! < Spec.Rounding.q := by
    rw [diff,getElem!_ofFn mlDsa87.k _ _ hi,polySub_get _ _ _ hj]; exact Nat.mod_lt _ (by decide)
  have hb := (ht.2 _ hi).2 _ hj
  have hm := lowBitsCarry_eq_makeHint 261888 (.inr rfl) 120 (by decide) _ _ ra hb hr hc'
  rw [toModQ_add,toModQ_centered _ hb] at hm
  rw [sum,getElem!_ofFn mlDsa87.k _ _ hi,polyAdd_get _ _ _ hj,eb,
    highBitsVec,getElem!_map _ _ _ (by rw [hw.1];exact hi),
    getElem!_map _ _ _ (by rw [(hw.2 _ hi).1];exact hj),
    getElem!_map _ _ _ (by rw [ht.1];exact hi),
    getElem!_map _ _ _ (by rw [(ht.2 _ hi).1];exact hj),
    sum,getElem!_ofFn mlDsa87.k _ _ hi,polyAdd_get _ _ _ hj,negModQ,Nat.mod_eq_of_lt hb]
  rw [show mlDsa87.gamma2 = 261888 by rfl,eh]
  exact hm

end MlRelease87.Carry
