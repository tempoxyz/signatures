import Spec.Fips204
import Spec.Rounding
import MlDsaGateA.Params
import MlDsaGateA.DecodeStrict
import MlDsaGateA.BatchEqSingle
import MlDsaGateA.DispatchAgrees

/-!
# ML-DSA Gate A — Shared `proofs/Spec` Link

Connects `MlDsaGateA` parameter sets, rounding constants, strict public-key decoding,
and dispatched single/batch verification directly to the shared zero-dependency
`Spec.Fips204` and `Spec.Rounding` package.
-/

namespace MlDsaGateA.SpecLink

/-- Exact field-for-field agreement between `MlDsaGateA.ParamSet` and `Spec.Fips204.Params`. -/
structure ParamSetMatchesSpec (p : ParamSet) (sp : Spec.Fips204.Params) : Prop where
  k_eq : p.k = sp.k
  l_eq : p.l = sp.l
  eta_eq : p.eta = sp.eta
  tau_eq : p.tau = sp.tau
  gamma1_eq : p.gamma1 = sp.gamma1
  gamma2_eq : p.gamma2 = sp.gamma2
  omega_eq : p.omega = sp.omega
  lambdaBytes_eq : p.lambdaBytes = sp.lambdaBytes
  beta_eq : p.beta = sp.beta
  zBits_eq : p.zBits = sp.zBits
  zPolyBytes_eq : p.zPolyBytes = sp.zPolyBytes
  pkBytes_eq : p.pkBytes = sp.pkBytes
  sigBytes_eq : p.sigBytes = sp.sigBytes

theorem constants_and_params_match_spec :
    Q = Spec.Rounding.q ∧
    Q = Spec.Ntt.q ∧
    D = Spec.Rounding.d ∧
    N = Spec.Ntt.n ∧
    ParamSetMatchesSpec mlDsa44 Spec.Fips204.mlDsa44 ∧
    ParamSetMatchesSpec mlDsa65 Spec.Fips204.mlDsa65 ∧
    ParamSetMatchesSpec mlDsa87 Spec.Fips204.mlDsa87 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem rounding_useHint_matches_spec (h : Bool) (x : Nat) (hx : x < Q) :
    Spec.Rounding.useHint h x mlDsa44.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa44.gamma2 ∧
    Spec.Rounding.useHint h x mlDsa65.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa65.gamma2 ∧
    Spec.Rounding.useHint h x mlDsa87.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa87.gamma2 := by
  have hx' : x < Spec.Rounding.q := hx
  exact ⟨Spec.Rounding.useHint_eq_useHintNat h x _ hx',
         Spec.Rounding.useHint_eq_useHintNat h x _ hx',
         Spec.Rounding.useHint_eq_useHintNat h x _ hx'⟩

theorem decodePk_accepts_eq_spec_fips204 (p : ParamSet) (sp : Spec.Fips204.Params)
    (hm : ParamSetMatchesSpec p sp) (bytes : List UInt8) :
    (DecodeStrict.decodePk p bytes).isSome = (Spec.Fips204.decodePk sp bytes).isSome ∧
    (∀ pk spk,
      DecodeStrict.decodePk p bytes = some pk →
      Spec.Fips204.decodePk sp bytes = some spk →
      pk.rho = spk.rho) := by
  constructor
  · have h1 : (DecodeStrict.decodePk p bytes).isSome = true ↔ bytes.length = p.pkBytes :=
      DecodeStrict.decodePk_accepts_iff p bytes
    unfold Spec.Fips204.decodePk
    by_cases hlen : bytes.length = p.pkBytes
    · have hlen' : ¬ (bytes.length ≠ sp.pkBytes) := fun hne => hne (hlen.trans hm.pkBytes_eq)
      rw [ite_eq_right hlen', Option.isSome_some]
      exact h1.mpr hlen
    · have hlen' : bytes.length ≠ sp.pkBytes := fun heq => hlen (heq.trans hm.pkBytes_eq.symm)
      rw [ite_eq_left hlen', Option.isSome_none]
      cases hdec : (DecodeStrict.decodePk p bytes).isSome with
      | false => rfl
      | true => exact absurd (h1.mp hdec) hlen
  · intro pk spk hpk hspk
    unfold DecodeStrict.decodePk at hpk
    unfold Spec.Fips204.decodePk at hspk
    by_cases hlen : bytes.length = p.pkBytes
    · have hlen' : ¬ (bytes.length ≠ sp.pkBytes) := fun hne => hne (hlen.trans hm.pkBytes_eq)
      simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at hpk
      rw [ite_eq_right hlen'] at hspk
      injection hspk with hspk
      cases ht1 : DecodeStrict.decodeT1 p.k (bytes.drop RHO_BYTES) with
      | none => simp [ht1] at hpk
      | some t1 =>
        simp only [ht1, Option.some.injEq] at hpk
        subst hpk
        subst hspk
        rfl
    · simp [hlen] at hpk

theorem verify_agrees_spec_fips204
    (sp : Spec.Fips204.Params)
    (suite : DispatchAgrees.BackendSuite Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes)
    (hRef : suite.Refines (Spec.Fips204.verify sp))
    (p1 p2 : DispatchAgrees.CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid) :
    DispatchAgrees.dispatchVerify suite p1 = DispatchAgrees.dispatchVerify suite p2 ∧
    DispatchAgrees.dispatchVerify suite p1 = Spec.Fips204.verify sp ∧
    DispatchAgrees.dispatchNoUD p1 ∧
    DispatchAgrees.dispatchNoUD p2 :=
  DispatchAgrees.verify_agrees suite (Spec.Fips204.verify sp) hRef p1 p2 hp1 hp2

theorem dispatch_batch_agrees_spec_fips204
    {T1 Z H C ZHat CHat ARow St : Type}
    (sp : Spec.Fips204.Params)
    (prims : BatchEqSingle.BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (suite : DispatchAgrees.BackendSuite Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes)
    (hSingleSpec : ∀ pk msg ctx sig,
      prims.verifyEncodedSingle { pkBytes := pk, msg := msg, sigBytes := sig } ctx =
      Spec.Fips204.verify sp pk msg ctx sig)
    (hRef : suite.Refines (Spec.Fips204.verify sp))
    (p1 p2 : DispatchAgrees.CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid)
    (W : Nat) (hW : 0 < W)
    (items : List BatchEqSingle.BatchItem) (ctx : Spec.Fips204.Bytes)
    (i : Nat) (hi : i < items.length) :
    (prims.verifyEncodedBatch W hW items ctx)[i]'(by
      rw [BatchEqSingle.BatchPrimitives.verifyEncodedBatch_length]; exact hi) =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchVerify suite p1 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchVerify suite p2 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchNoUD p1 ∧
    DispatchAgrees.dispatchNoUD p2 := by
  have hbatch := BatchEqSingle.BatchPrimitives.batch_eq_single prims W hW items ctx i hi
  have hag := verify_agrees_spec_fips204 sp suite hRef p1 p2 hp1 hp2
  rcases hag with ⟨h12, h1f, hud1, hud2⟩
  refine ⟨?_, ?_, ?_, hud1, hud2⟩
  · rw [hbatch, hSingleSpec]
  · rw [h1f]
  · rw [← h12, h1f]

/-! ## Hint decoding agrees with FIPS 204 HintBitUnpack -/
section HintSpecLink
open DecodeStrict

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

theorem decodeHint_some_apply (omega k : Nat) (bytes : List UInt8) (h : Hint k)
    (hd : decodeHint omega k bytes = some h) (i : Fin k) (j : Fin 256) :
    h i j = (hintSegment ((bytes.take omega).map UInt8.toNat)
      ((bytes.drop omega).map UInt8.toNat) i.val).contains j.val := by
  unfold decodeHint at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  simp only [] at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  cases hd
  rfl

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

theorem decodeHint_spec_core (sp : Spec.Fips204.Params) (omega k : Nat)
    (ho : sp.omega = omega) (hkk : sp.k = k) (hk : 0 < k) (bytes : List UInt8) :
    (decodeHint omega k bytes).isSome = (Spec.Fips204.hintBitUnpack sp bytes).isSome ∧
    (∀ h H, decodeHint omega k bytes = some h →
      Spec.Fips204.hintBitUnpack sp bytes = some H →
      H.size = k ∧ ∀ (i : Fin k) (j : Fin 256), (H[i.val]!)[j.val]! = h i j) := by
  rw [hintBitUnpack_eq_specHintBitUnpack]
  unfold specHintBitUnpack
  rw [ho, hkk]
  by_cases hlen : bytes.length = omega + k
  · obtain ⟨I, hI⟩ : ∃ I, I = (bytes.take omega).map UInt8.toNat := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = (bytes.drop omega).map UInt8.toNat := ⟨_, rfl⟩
    have hout := specHintOuter_foldl bytes omega k hlen I C hI hC k (Nat.le_refl k)
    have hacc := decode_hint_accepts_iff omega k bytes
    have hcan := hintCanonical_iff_good omega k bytes hk hlen I C hI hC
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
    generalize hF : (List.range k).foldl (specHintOuterStep bytes.toArray omega) (some (#[], 0)) = F
      at hout ⊢
    rcases F with _ | ⟨polys, c⟩
    · refine ⟨?_, fun _ _ _ h => by cases h⟩
      cases hd : (decodeHint omega k bytes).isSome with
      | false => rfl
      | true =>
        have := hout.1.mpr (hcan.mp (hacc.mp hd)).1
        cases this
    · obtain ⟨hc, hsize, hent⟩ := hout.2 polys c rfl
      have hgood := hout.1.mp rfl
      have hc' : c = C.getD (k - 1) 0 := by
        rw [hc]; unfold hintPrevCut; rw [ite_eq_right (by omega)]
      have hpad := specHint_pad_iff bytes omega c (by omega)
      rw [← hI] at hpad
      by_cases hp : (List.range (omega - c)).all (fun offset => bytes.toArray[c + offset]! == 0) = true
      · simp only [hp, ↓reduceIte]
        have hdsome : (decodeHint omega k bytes).isSome = true :=
          hacc.mpr (hcan.mpr ⟨hgood, hc' ▸ hpad.mp hp⟩)
        refine ⟨by rw [hdsome]; rfl, ?_⟩
        intro h H hh hH
        cases hH
        refine ⟨hsize, fun i j => ?_⟩
        rw [hent i.val i.isLt j.val j.isLt, decodeHint_some_apply omega k bytes h hh i j, hI, hC]
      · have hpf : (List.range (omega - c)).all (fun offset => bytes.toArray[c + offset]! == 0) = false := by
          cases hc2 : (List.range (omega - c)).all (fun offset => bytes.toArray[c + offset]! == 0) with
          | false => rfl
          | true => exact absurd hc2 hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun _ _ _ h => by cases h⟩
        cases hd : (decodeHint omega k bytes).isSome with
        | false => rfl
        | true =>
          have := (hcan.mp (hacc.mp hd)).2
          rw [← hc'] at this
          exact absurd (hpad.mpr this) hp
  · have hd : decodeHint omega k bytes = none := by
      unfold decodeHint
      have hk0 : (k == 0) = false := by simp; omega
      have hl : (bytes.length != omega + k) = true := by simp [hlen]
      simp only [hk0, hl, Bool.false_eq_true, ↓reduceIte]
    simp only [hd, hlen, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun _ _ h => by cases h⟩

end HintSpecLink

/-- Gate A hint decoding (Hint::bit_unpack model) and the shared-spec FIPS 204
    Algorithm 21 HintBitUnpack accept exactly the same byte strings and decode
    the same hint vector (for any parameter set with k > 0). -/
theorem decodeHint_eq_spec_hintBitUnpack (p : ParamSet) (sp : Spec.Fips204.Params)
    (hm : ParamSetMatchesSpec p sp) (hk : 0 < p.k) (bytes : List UInt8) :
    (DecodeStrict.decodeHint p.omega p.k bytes).isSome = (Spec.Fips204.hintBitUnpack sp bytes).isSome ∧
    (∀ h H, DecodeStrict.decodeHint p.omega p.k bytes = some h →
      Spec.Fips204.hintBitUnpack sp bytes = some H →
      H.size = p.k ∧ ∀ (i : Fin p.k) (j : Fin 256), (H[i.val]!)[j.val]! = h i j) :=
  decodeHint_spec_core sp p.omega p.k hm.omega_eq.symm hm.k_eq.symm hk bytes

/-- Sanity corollary: for all three FIPS 204 parameter sets, Gate A hint decoding
    accepts exactly the byte strings the shared-spec HintBitUnpack accepts. -/
theorem decodeHint_accepts_eq_spec_hintBitUnpack_all (bytes : List UInt8) :
    (DecodeStrict.decodeHint mlDsa44.omega mlDsa44.k bytes).isSome =
      (Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa44 bytes).isSome ∧
    (DecodeStrict.decodeHint mlDsa65.omega mlDsa65.k bytes).isSome =
      (Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa65 bytes).isSome ∧
    (DecodeStrict.decodeHint mlDsa87.omega mlDsa87.k bytes).isSome =
      (Spec.Fips204.hintBitUnpack Spec.Fips204.mlDsa87 bytes).isSome := by
  obtain ⟨_, _, _, _, h44, h65, h87⟩ := constants_and_params_match_spec
  exact ⟨(decodeHint_eq_spec_hintBitUnpack _ _ h44 (by decide) bytes).1,
    (decodeHint_eq_spec_hintBitUnpack _ _ h65 (by decide) bytes).1,
    (decodeHint_eq_spec_hintBitUnpack _ _ h87 (by decide) bytes).1⟩

end MlDsaGateA.SpecLink
