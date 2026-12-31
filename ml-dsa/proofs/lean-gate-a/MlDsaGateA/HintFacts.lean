import Spec.Fips204
/-! Canonicality of the shared FIPS 204 hint specification. These lemmas
characterize the segments of an accepted encoding without defining a second decoder. -/
namespace MlDsaGateA.HintFacts
theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      simp [UInt8.ofNat, UInt8.toNat, BitVec.ofNat, Fin.ofNat, Nat.mod_eq_of_lt f.isLt]

/-- Two strictly increasing lists with identical membership are identical. -/
theorem pairwise_lt_eq_of_mem_iff {l1 l2 : List Nat}
    (h1 : List.Pairwise (· < ·) l1) (h2 : List.Pairwise (· < ·) l2)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l2 with
    | nil =>
      have : a ∈ ([] : List Nat) := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with h | h
        · exact h
        · rcases hb_in with h' | h'
          · exact h'.symm
          · have hlt1 : b < a := h2.1 a h
            have hlt2 : a < b := h1.1 b h'
            omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hax : a < x := h1.1 x hx
        have hx_in : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx_in
        rcases hx_in with rfl | hx'
        · omega
        · exact hx'
      · intro hx
        have hax : a < x := h2.1 x hx
        have hx_in : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx_in
        rcases hx_in with rfl | hx'
        · omega
        · exact hx'

/-- Index segment for polynomial i given indices and cuts. -/
def hintSegment (indices cuts : List Nat) (i : Nat) : List Nat :=
  let start := if i = 0 then 0 else cuts.getD (i - 1) 0
  let stop := cuts.getD i 0
  (indices.drop start).take (stop - start)

/-- Canonical acceptance specification for Hint byte encodings. -/
def HintCanonical (omega k : Nat) (bytes : List UInt8) : Prop :=
  0 < k ∧
  bytes.length = omega + k ∧
  let indices := (bytes.take omega).map UInt8.toNat
  let cuts := (bytes.drop omega).map UInt8.toNat
  List.Pairwise (· ≤ ·) cuts ∧
  cuts.getD (k - 1) 0 ≤ omega ∧
  (∀ t, cuts.getD (k - 1) 0 ≤ t → t < omega → indices.getD t 0 = 0) ∧
  (∀ i, i < k → List.Pairwise (· < ·) (hintSegment indices cuts i))

theorem pairwise_le_getD_mono {xs : List Nat} (hpw : List.Pairwise (· ≤ ·) xs)
    {i j : Nat} (hij : i ≤ j) (hj : j < xs.length) :
    xs.getD i 0 ≤ xs.getD j 0 := by
  have hi : i < xs.length := Nat.lt_of_le_of_lt hij hj
  simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt

theorem list_take_slice_append {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : xs.drop b = (xs.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1]
  have h2 : (xs.drop a).take (b - a) ++ ((xs.drop a).drop (b - a)).take (c - b) =
            (xs.drop a).take ((b - a) + (c - b)) := by
    rw [List.take_add]
  rw [h2]
  congr 1
  omega

theorem flatMap_hintSegment_eq_take (indices cuts : List Nat)
    (hpw : List.Pairwise (· ≤ ·) cuts) (m : Nat) (hm : m ≤ cuts.length) :
    ((List.range m).flatMap (fun i => hintSegment indices cuts i)) =
    indices.take (if m = 0 then 0 else cuts.getD (m - 1) 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_succ_le hm)]
    cases m with
    | zero =>
      simp [hintSegment]
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      unfold hintSegment
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hle : cuts.getD m' 0 ≤ cuts.getD (m' + 1) 0 :=
        pairwise_le_getD_mono hpw (Nat.le_succ m') hm
      have hzero : indices.take (cuts.getD m' 0) = (indices.drop 0).take (cuts.getD m' 0 - 0) := by
        simp
      rw [hzero, list_take_slice_append indices (Nat.zero_le _) hle]
      simp

theorem list_eq_of_map_toNat_eq {b1 b2 : List UInt8}
    (h : b1.map UInt8.toNat = b2.map UInt8.toNat) : b1 = b2 := by
  induction b1 generalizing b2 with
  | nil =>
    cases b2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hxy : x = y := by
        rw [← uint8_ofNat_toNat_eq x, ← uint8_ofNat_toNat_eq y, h.1]
      rw [hxy, ih h.2]

theorem list_eq_replicate_zero_of_all_zero (xs : List Nat)
    (hz : ∀ t, t < xs.length → xs.getD t 0 = 0) :
    xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := by
      have := hz 0 (by simp)
      simpa [List.getD] using this
    subst ha
    simp only [List.length_cons, List.replicate_succ]
    congr 1
    apply ih
    intro t ht
    have := hz (t + 1) (by simp; omega)
    simpa [List.getD] using this

/-- Inner step of Spec.Fips204.hintBitUnpack (one hint index). -/
def specHintInnerStep : Option (Array Bool × Option Nat) → Nat → Option (Array Bool × Option Nat)
  | none, _ => none
  | some (poly, prevOpt), pos =>
    match prevOpt with
    | some prev => if pos ≤ prev then none else some (poly.set! pos true, some pos)
    | none => some (poly.set! pos true, some pos)

/-- Outer step of Spec.Fips204.hintBitUnpack (one hint polynomial). -/
def specHintOuterStep (arr : Array UInt8) (omega : Nat) :
    Option (Array (Array Bool) × Nat) → Nat → Option (Array (Array Bool) × Nat)
  | none, _ => none
  | some (polys, idx), i =>
    let cut := arr[omega + i]!.toNat
    if cut < idx || cut > omega then none
    else
      match (List.range (cut - idx)).foldl
          (fun st offset => specHintInnerStep st (arr[idx + offset]!.toNat))
          (some (Array.replicate 256 false, (none : Option Nat))) with
      | none => none
      | some (poly, _) => some (polys.push poly, cut)

/-- Restatement of Spec.Fips204.hintBitUnpack with named step functions. -/
def specHintBitUnpack (p : Spec.Fips204.Params) (y : List UInt8) : Option (Array (Array Bool)) :=
  if y.length ≠ p.omega + p.k then none
  else
    match (List.range p.k).foldl (specHintOuterStep y.toArray p.omega) (some (#[], 0)) with
    | none => none
    | some (polys, totalHints) =>
      if (List.range (p.omega - totalHints)).all (fun offset => y.toArray[totalHints + offset]! == 0)
      then some polys else none

theorem hintBitUnpack_eq_specHintBitUnpack (p : Spec.Fips204.Params) (y : List UInt8) :
    Spec.Fips204.hintBitUnpack p y = specHintBitUnpack p y := by
  unfold Spec.Fips204.hintBitUnpack specHintBitUnpack
  simp only []
  split
  · rfl
  · congr 1
    congr 1
    funext x i
    rcases x with _ | ⟨polys, idx⟩
    · rfl
    · simp only [specHintOuterStep]
      split
      · rfl
      · congr 1
        congr 1
        funext st offset
        rcases st with _ | ⟨poly, _ | prev⟩ <;> rfl

theorem specHintInner_foldl_none (l : List Nat) : l.foldl specHintInnerStep none = none := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact ih

theorem array_set_true_getElem! (a : Array Bool) (x j : Nat) (hj : j < a.size) :
    (a.set! x true)[j]! = (decide (x = j) || a[j]!) := by
  simp [hj, Array.getElem_setIfInBounds]

theorem specHintInner_foldl (l : List Nat) (poly : Array Bool) (hp : poly.size = 256)
    (prevOpt : Option Nat) :
    ((l.foldl specHintInnerStep (some (poly, prevOpt))).isSome = true ↔
      ((∀ q, prevOpt = some q → ∀ x ∈ l, q < x) ∧ l.Pairwise (· < ·))) ∧
    ∀ poly' po, l.foldl specHintInnerStep (some (poly, prevOpt)) = some (poly', po) →
      poly'.size = 256 ∧ ∀ j, j < 256 → poly'[j]! = (poly[j]! || l.contains j) := by
  induction l generalizing poly prevOpt with
  | nil =>
    refine ⟨by simp, ?_⟩
    intro poly' po h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp, fun j _ => by simp⟩
  | cons x xs ih =>
    have hset : (poly.set! x true).size = 256 := by simp [hp]
    have key := ih (poly.set! x true) hset (some x)
    have hvals : ∀ poly' po, xs.foldl specHintInnerStep (some (poly.set! x true, some x)) = some (poly', po) →
        poly'.size = 256 ∧ ∀ j, j < 256 → poly'[j]! = (poly[j]! || (x :: xs).contains j) := by
      intro poly' po h
      obtain ⟨hs, hv⟩ := key.2 poly' po h
      refine ⟨hs, fun j hj => ?_⟩
      rw [hv j hj, array_set_true_getElem! poly x j (by omega)]
      by_cases hxj : x = j
      · subst hxj; simp
      · have hjx : ¬ j = x := fun h => hxj h.symm
        simp [hxj, hjx]
    cases prevOpt with
    | none =>
      have hstep : (x :: xs).foldl specHintInnerStep (some (poly, none)) =
          xs.foldl specHintInnerStep (some (poly.set! x true, some x)) := rfl
      rw [hstep]
      refine ⟨?_, hvals⟩
      rw [key.1]
      simp [List.pairwise_cons]
    | some q =>
      by_cases hxq : x ≤ q
      · have hstep : (x :: xs).foldl specHintInnerStep (some (poly, some q)) = none := by
          show xs.foldl specHintInnerStep (if x ≤ q then none else _) = none
          simp only [hxq, ↓reduceIte]
          exact specHintInner_foldl_none xs
        rw [hstep]
        refine ⟨?_, by intro _ _ h; cases h⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro hq _
        have := hq q rfl x (List.mem_cons_self ..)
        omega
      · have hstep : (x :: xs).foldl specHintInnerStep (some (poly, some q)) =
            xs.foldl specHintInnerStep (some (poly.set! x true, some x)) := by
          show xs.foldl specHintInnerStep (if x ≤ q then none else _) = _
          simp only [hxq, ↓reduceIte]
        rw [hstep]
        refine ⟨?_, hvals⟩
        rw [key.1]
        simp only [Option.some.injEq, forall_eq', List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by omega, fun z hz => Nat.lt_trans (by omega) (h1 z hz)⟩, h1, h2⟩
        · rintro ⟨_, h1, h2⟩
          exact ⟨h1, h2⟩

/-- Start offset of hint polynomial i (the previous cut, or 0). -/
def hintPrevCut (C : List Nat) (i : Nat) : Nat := if i = 0 then 0 else C.getD (i - 1) 0

theorem hintSegment_eq (I C : List Nat) (i : Nat) :
    hintSegment I C i = (I.drop (hintPrevCut C i)).take (C.getD i 0 - hintPrevCut C i) := rfl

theorem toArray_getElem!_toNat (y : List UInt8) (n : Nat) (hn : n < y.length) :
    (y.toArray[n]!).toNat = (y[n]'hn).toNat := by
  simp [hn]

theorem specHint_segment (y : List UInt8) (omega c cut : Nat) (hc : c ≤ cut) (hcut : cut ≤ omega)
    (hlen : omega ≤ y.length) :
    (List.range (cut - c)).map (fun o => (y.toArray[c + o]!).toNat) =
      (((y.take omega).map UInt8.toNat).drop c).take (cut - c) := by
  apply List.ext_getElem
  · simp; omega
  · intro o h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [toArray_getElem!_toNat y (c + o) (by omega)]

theorem hintIndices_lt_256 (y : List UInt8) (omega : Nat) :
    ∀ x ∈ (y.take omega).map UInt8.toNat, x < 256 := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact b.toNat_lt

theorem specHintOuter_foldl (y : List UInt8) (omega k : Nat) (hlen : y.length = omega + k)
    (I C : List Nat) (hI : I = (y.take omega).map UInt8.toNat)
    (hC : C = (y.drop omega).map UInt8.toNat) (n : Nat) (hn : n ≤ k) :
    (((List.range n).foldl (specHintOuterStep y.toArray omega) (some (#[], 0))).isSome = true ↔
      ∀ i, i < n → hintPrevCut C i ≤ C.getD i 0 ∧ C.getD i 0 ≤ omega ∧
        List.Pairwise (· < ·) (hintSegment I C i)) ∧
    ∀ polys c, (List.range n).foldl (specHintOuterStep y.toArray omega) (some (#[], 0)) =
        some (polys, c) →
      c = hintPrevCut C n ∧ polys.size = n ∧
      ∀ i, i < n → ∀ j, j < 256 → (polys[i]!)[j]! = (hintSegment I C i).contains j := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro polys c h
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hintPrevCut]
  | succ n ih =>
    have ih := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit : ∀ (G : Nat → Prop), (∀ i, i < n + 1 → G i) ↔ ((∀ i, i < n → G i) ∧ G n) := by
      intro G
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h1 i hi
        · exact h2
    rw [hsplit]
    generalize hF : (List.range n).foldl (specHintOuterStep y.toArray omega) (some (#[], 0)) = F at ih ⊢
    rcases F with _ | ⟨polys, c⟩
    · refine ⟨?_, ?_⟩
      · simp only [specHintOuterStep, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro hg
        have := ih.1.mpr hg
        simp at this
      · intro polys c h
        simp [specHintOuterStep] at h
    · obtain ⟨hc, hsize, hent⟩ := ih.2 polys c rfl
      have hgood := ih.1.mp rfl
      have hCn : (y.toArray[omega + n]!).toNat = C.getD n 0 := by
        have hlt : omega + n < y.length := by omega
        rw [toArray_getElem!_toNat y (omega + n) hlt, hC]
        simp only [List.getD, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hlt]
        rfl
      simp only [specHintOuterStep, hCn]
      by_cases hbad : C.getD n 0 < c ∨ C.getD n 0 > omega
      · have hb : (decide (C.getD n 0 < c) || decide (C.getD n 0 > omega)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        simp only [hb, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
        refine ⟨fun ⟨_, h1, h2, _⟩ => ?_, fun _ _ h => by cases h⟩
        rw [← hc] at h1
        omega
      · have hb : (decide (C.getD n 0 < c) || decide (C.getD n 0 > omega)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hseg : hintSegment I C n =
            (List.range (C.getD n 0 - c)).map (fun o => (y.toArray[c + o]!).toNat) := by
          rw [specHint_segment y omega c (C.getD n 0) (by omega) (by omega) (by omega),
            hintSegment_eq, ← hc, hI]
        have hinner : (List.range (C.getD n 0 - c)).foldl
            (fun st offset => specHintInnerStep st (y.toArray[c + offset]!.toNat))
            (some (Array.replicate 256 false, (none : Option Nat))) =
            (hintSegment I C n).foldl specHintInnerStep
              (some (Array.replicate 256 false, (none : Option Nat))) := by
          rw [hseg, List.foldl_map]
        rw [hinner]
        have hlt : ∀ x ∈ hintSegment I C n, x < 256 := by
          intro x hx
          rw [hintSegment_eq] at hx
          exact hintIndices_lt_256 y omega x (hI ▸ List.mem_of_mem_drop (List.mem_of_mem_take hx))
        have hin := specHintInner_foldl (hintSegment I C n) (Array.replicate 256 false) (by simp) none
        generalize hR : (hintSegment I C n).foldl specHintInnerStep
            (some (Array.replicate 256 false, (none : Option Nat))) = R at hin ⊢
        rcases R with _ | ⟨poly, po⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          refine ⟨fun ⟨_, _, _, h⟩ => ?_, fun _ _ h => by cases h⟩
          have := hin.1.mpr ⟨by simp, h⟩
          simp at this
        · obtain ⟨hps, hpv⟩ := hin.2 poly po rfl
          refine ⟨?_, ?_⟩
          · simp only [Option.isSome_some, true_iff]
            refine ⟨hgood, hc ▸ (by omega), by omega, (hin.1.mp rfl).2⟩
          · intro polys' c' h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simp [hintPrevCut], by simp [hsize], ?_⟩
            intro i hi j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · have : (polys.push poly)[i]! = polys[i]! := by
                rw [getElem!_pos (polys.push poly) i (by simp; omega),
                  getElem!_pos polys i (by omega), Array.getElem_push_lt]
              rw [this]
              exact hent i hi j hj
            · have : (polys.push poly)[polys.size]! = poly := by
                rw [getElem!_pos (polys.push poly) polys.size (by simp), Array.getElem_push_eq]
              rw [← hsize, this, hpv j hj]
              simp [hj, hsize]

theorem specHint_pad_iff (y : List UInt8) (omega c : Nat) (hlen : omega ≤ y.length) :
    (List.range (omega - c)).all (fun offset => y.toArray[c + offset]! == 0) = true ↔
    ∀ t, c ≤ t → t < omega → ((y.take omega).map UInt8.toNat).getD t 0 = 0 := by
  have hget : ∀ t, t < omega → ((y.take omega).map UInt8.toNat).getD t 0 = (y.toArray[t]!).toNat := by
    intro t ht
    have hlt : t < y.length := by omega
    rw [toArray_getElem!_toNat y t hlt]
    simp only [List.getD, List.getElem?_map, List.getElem?_take, ht, ↓reduceIte,
      List.getElem?_eq_getElem hlt]
    rfl
  have hbeq : ∀ b : UInt8, (b == 0) = true ↔ b.toNat = 0 := by
    intro b
    rw [beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h t hct hto
    have := h (t - c) (by omega)
    rw [show c + (t - c) = t by omega, hbeq] at this
    rw [hget t hto]
    exact this
  · intro h off hoff
    rw [hbeq, ← hget (c + off) (by omega)]
    exact h (c + off) (by omega) (by omega)

theorem hintCanonical_iff_good (omega k : Nat) (bytes : List UInt8) (hk : 0 < k)
    (hlen : bytes.length = omega + k) (I C : List Nat)
    (hI : I = (bytes.take omega).map UInt8.toNat) (hC : C = (bytes.drop omega).map UInt8.toNat) :
    HintCanonical omega k bytes ↔
      ((∀ i, i < k → hintPrevCut C i ≤ C.getD i 0 ∧ C.getD i 0 ≤ omega ∧
          List.Pairwise (· < ·) (hintSegment I C i)) ∧
        ∀ t, C.getD (k - 1) 0 ≤ t → t < omega → I.getD t 0 = 0) := by
  have hclen : C.length = k := by rw [hC]; simp [hlen]
  unfold HintCanonical
  rw [← hI, ← hC]
  constructor
  · rintro ⟨_, _, hpw, hle, hpad, hseg⟩
    refine ⟨fun i hi => ⟨?_, ?_, hseg i hi⟩, hpad⟩
    · unfold hintPrevCut
      split
      · exact Nat.zero_le _
      · exact pairwise_le_getD_mono hpw (by omega) (by omega)
    · exact Nat.le_trans (pairwise_le_getD_mono hpw (by omega : i ≤ k - 1) (by omega)) hle
  · rintro ⟨hg, hpad⟩
    refine ⟨hk, hlen, ?_, (hg (k - 1) (by omega)).2.1, hpad, fun i hi => (hg i hi).2.2⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have mono : ∀ d, i + d < k → C.getD i 0 ≤ C.getD (i + d) 0 := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ihd =>
        intro hd
        have h1 := ihd (by omega)
        have h2 := (hg (i + d + 1) hd).1
        unfold hintPrevCut at h2
        rw [ite_eq_right (by omega), show i + d + 1 - 1 = i + d by omega] at h2
        rw [show i + (d + 1) = i + d + 1 by omega]
        exact Nat.le_trans h1 h2
    have := mono (j - i) (by omega)
    rw [show i + (j - i) = j by omega] at this
    simpa [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this


theorem spec_accepted (sp : Spec.Fips204.Params) (hk : 0 < sp.k)
    (b : List UInt8) (h : Array (Array Bool)) (ha : Spec.Fips204.hintBitUnpack sp b = some h) :
    HintCanonical sp.omega sp.k b ∧
    ∀ (i : Fin sp.k) (j : Fin 256), (hintSegment ((b.take sp.omega).map UInt8.toNat)
      ((b.drop sp.omega).map UInt8.toNat) i.val).contains j.val = h[i.val]![j.val]! := by
  rw [hintBitUnpack_eq_specHintBitUnpack] at ha
  unfold specHintBitUnpack at ha
  split at ha
  · cases ha
  next hlen =>
    have len : b.length = sp.omega + sp.k := by omega
    have hout := specHintOuter_foldl b sp.omega sp.k len _ _ rfl rfl sp.k (Nat.le_refl _)
    cases he : (List.range sp.k).foldl (specHintOuterStep b.toArray sp.omega) (some (#[], 0)) with
    | none => simp [he] at ha
    | some pr =>
      rcases pr with ⟨polys, c⟩
      simp only [he] at ha
      split at ha
      next pad =>
        cases ha
        obtain ⟨hc, _, hm⟩ := hout.2 _ _ he
        refine ⟨(hintCanonical_iff_good _ _ _ hk len _ _ rfl rfl).mpr ⟨hout.1.mp (by simp [he]), ?_⟩,
          fun i j => (hm _ i.isLt _ j.isLt).symm⟩
        simp only [hintPrevCut, Nat.ne_of_gt hk, ↓reduceIte] at hc
        rw [← hc]
        exact (specHint_pad_iff b sp.omega c (by omega)).mp pad
      · cases ha

theorem spec_strict (sp : Spec.Fips204.Params) (hk : 0 < sp.k)
    (b1 b2 : List UInt8) (out : Array (Array Bool))
    (h1 : Spec.Fips204.hintBitUnpack sp b1 = some out)
    (h2 : Spec.Fips204.hintBitUnpack sp b2 = some out) : b1 = b2 := by
  obtain ⟨hc1, hval1⟩ := spec_accepted sp hk _ _ h1
  obtain ⟨hc2, hval2⟩ := spec_accepted sp hk _ _ h2
  let omega := sp.omega
  let k := sp.k
  let h : Fin k → Fin 256 → Bool := fun i j => out[i.val]![j.val]!
  rcases hc1 with ⟨hkpos, hlen1, hpw1, hle1, hpad1, hseg1⟩
  rcases hc2 with ⟨_, hlen2, hpw2, hle2, hpad2, hseg2⟩
  let idx1 := (b1.take omega).map UInt8.toNat
  let cuts1 := (b1.drop omega).map UInt8.toNat
  let idx2 := (b2.take omega).map UInt8.toNat
  let cuts2 := (b2.drop omega).map UInt8.toNat
  have hilen1 : idx1.length = omega := by simp [omega, idx1, hlen1]
  have hilen2 : idx2.length = omega := by simp [omega, idx2, hlen2]
  have hclen1 : cuts1.length = k := by simp [omega, k, cuts1, hlen1]
  have hclen2 : cuts2.length = k := by simp [omega, k, cuts2, hlen2]
  change ∀ (i : Fin k) (j : Fin 256), (hintSegment idx1 cuts1 i.val).contains j.val = h i j at hval1
  change ∀ (i : Fin k) (j : Fin 256), (hintSegment idx2 cuts2 i.val).contains j.val = h i j at hval2
  have hlt1 : ∀ x ∈ idx1, x < 256 := by
    intro x hx
    simp only [idx1, List.mem_map] at hx
    rcases hx with ⟨u, _, rfl⟩
    exact u.toBitVec.isLt
  have hlt2 : ∀ x ∈ idx2, x < 256 := by
    intro x hx
    simp only [idx2, List.mem_map] at hx
    rcases hx with ⟨u, _, rfl⟩
    exact u.toBitVec.isLt
  have hsegEq : ∀ i, i < k → hintSegment idx1 cuts1 i = hintSegment idx2 cuts2 i := by
    intro i hi
    apply pairwise_lt_eq_of_mem_iff (hseg1 i hi) (hseg2 i hi)
    intro x
    have hxlt1 : x ∈ hintSegment idx1 cuts1 i → x < 256 := fun hx =>
      hlt1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hxlt2 : x ∈ hintSegment idx2 cuts2 i → x < 256 := fun hx =>
      hlt2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    constructor
    · intro hx
      have hlt := hxlt1 hx
      have hc : (hintSegment idx1 cuts1 i).contains x = true := List.contains_iff_mem.mpr hx
      have hc' : (hintSegment idx2 cuts2 i).contains x = true := by
        rw [hval2 ⟨i, hi⟩ ⟨x, hlt⟩, ← hval1 ⟨i, hi⟩ ⟨x, hlt⟩]
        exact hc
      exact List.contains_iff_mem.mp hc'
    · intro hx
      have hlt := hxlt2 hx
      have hc : (hintSegment idx2 cuts2 i).contains x = true := List.contains_iff_mem.mpr hx
      have hc' : (hintSegment idx1 cuts1 i).contains x = true := by
        rw [hval1 ⟨i, hi⟩ ⟨x, hlt⟩, ← hval2 ⟨i, hi⟩ ⟨x, hlt⟩]
        exact hc
      exact List.contains_iff_mem.mp hc'
  have hsegLen1 : ∀ i, i < k →
      (hintSegment idx1 cuts1 i).length =
      cuts1.getD i 0 - (if i = 0 then 0 else cuts1.getD (i - 1) 0) := by
    intro i hi
    unfold hintSegment
    have hstop : cuts1.getD i 0 ≤ omega :=
      Nat.le_trans (pairwise_le_getD_mono hpw1 (Nat.le_sub_one_of_lt hi) (by rw [hclen1]; omega)) hle1
    simp only [List.length_take, List.length_drop, hilen1]
    omega
  have hsegLen2 : ∀ i, i < k →
      (hintSegment idx2 cuts2 i).length =
      cuts2.getD i 0 - (if i = 0 then 0 else cuts2.getD (i - 1) 0) := by
    intro i hi
    unfold hintSegment
    have hstop : cuts2.getD i 0 ≤ omega :=
      Nat.le_trans (pairwise_le_getD_mono hpw2 (Nat.le_sub_one_of_lt hi) (by rw [hclen2]; omega)) hle2
    simp only [List.length_take, List.length_drop, hilen2]
    omega
  have hcutsGetD : ∀ i, i < k → cuts1.getD i 0 = cuts2.getD i 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hlenEq := congrArg List.length (hsegEq 0 hi)
      rw [hsegLen1 0 hi, hsegLen2 0 hi] at hlenEq
      simpa using hlenEq
    | succ i ih =>
      intro hi
      have hi' : i < k := Nat.lt_of_succ_lt hi
      have hprev := ih hi'
      have hlenEq := congrArg List.length (hsegEq (i + 1) hi)
      rw [hsegLen1 (i + 1) hi, hsegLen2 (i + 1) hi] at hlenEq
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlenEq
      have hmono1 : cuts1.getD i 0 ≤ cuts1.getD (i + 1) 0 :=
        pairwise_le_getD_mono hpw1 (Nat.le_succ i) (by rw [hclen1]; exact hi)
      have hmono2 : cuts2.getD i 0 ≤ cuts2.getD (i + 1) 0 :=
        pairwise_le_getD_mono hpw2 (Nat.le_succ i) (by rw [hclen2]; exact hi)
      omega
  have hcutsEq : cuts1 = cuts2 := by
    apply List.ext_getElem (by rw [hclen1, hclen2])
    intro i h1' h2'
    have hi : i < k := by rw [hclen1] at h1'; exact h1'
    have hgd := hcutsGetD i hi
    simpa [List.getD, h1', h2'] using hgd
  have hlastEq : cuts1.getD (k - 1) 0 = cuts2.getD (k - 1) 0 := by rw [hcutsEq]
  have hflatEq : (List.range k).flatMap (fun i => hintSegment idx1 cuts1 i) =
                 (List.range k).flatMap (fun i => hintSegment idx2 cuts2 i) := by
    have hcongr : ∀ {α β : Type} (l : List α) (f g : α → List β),
        (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
      intro α β l f g hfg
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, hfg a (List.mem_cons_self ..),
          ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
    apply hcongr
    intro i hi
    exact hsegEq i (List.mem_range.mp hi)
  have htakeEq : idx1.take (cuts1.getD (k - 1) 0) = idx2.take (cuts1.getD (k - 1) 0) := by
    have hf1 := flatMap_hintSegment_eq_take idx1 cuts1 hpw1 k (by rw [hclen1]; exact Nat.le_refl k)
    have hf2 := flatMap_hintSegment_eq_take idx2 cuts2 hpw2 k (by rw [hclen2]; exact Nat.le_refl k)
    have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
    simp only [hk0, ↓reduceIte] at hf1 hf2
    rw [← hf1, hflatEq, hf2, ← hlastEq]
  have hdrop1 : idx1.drop (cuts1.getD (k - 1) 0) =
      List.replicate (omega - cuts1.getD (k - 1) 0) 0 := by
    have hlen : (idx1.drop (cuts1.getD (k - 1) 0)).length = omega - cuts1.getD (k - 1) 0 := by
      simp [hilen1]
    rw [← hlen]
    apply list_eq_replicate_zero_of_all_zero
    intro t ht
    have ht' : t < omega - cuts1.getD (k - 1) 0 := by rwa [hlen] at ht
    have hlt : cuts1.getD (k - 1) 0 + t < omega := by omega
    have hz := hpad1 (cuts1.getD (k - 1) 0 + t) (Nat.le_add_right _ _) hlt
    rw [List.getD, List.getElem?_drop]
    exact hz
  have hdrop2 : idx2.drop (cuts1.getD (k - 1) 0) =
      List.replicate (omega - cuts1.getD (k - 1) 0) 0 := by
    rw [hlastEq]
    have hlen : (idx2.drop (cuts2.getD (k - 1) 0)).length = omega - cuts2.getD (k - 1) 0 := by
      simp [hilen2]
    rw [← hlen]
    apply list_eq_replicate_zero_of_all_zero
    intro t ht
    have ht' : t < omega - cuts2.getD (k - 1) 0 := by rwa [hlen] at ht
    have hlt : cuts2.getD (k - 1) 0 + t < omega := by omega
    have hz := hpad2 (cuts2.getD (k - 1) 0 + t) (Nat.le_add_right _ _) hlt
    rw [List.getD, List.getElem?_drop]
    exact hz
  have hidxEq : idx1 = idx2 := by
    rw [← List.take_append_drop (cuts1.getD (k - 1) 0) idx1,
        ← List.take_append_drop (cuts1.getD (k - 1) 0) idx2,
        htakeEq, hdrop1, hdrop2]
  have htakeB : b1.take omega = b2.take omega := list_eq_of_map_toNat_eq hidxEq
  have hdropB : b1.drop omega = b2.drop omega := list_eq_of_map_toNat_eq hcutsEq
  rw [← List.take_append_drop omega b1, ← List.take_append_drop omega b2, htakeB, hdropB]

end MlDsaGateA.HintFacts
