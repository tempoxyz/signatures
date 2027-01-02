import Release.Wire

namespace MlRelease.HintFacts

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

end MlRelease.HintFacts
