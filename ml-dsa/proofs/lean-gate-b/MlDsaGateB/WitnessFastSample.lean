import MlDsaGateB.WitnessFastSponge

/-!
# Samplers on numbers and lists
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace MlDsaGateB.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section

/-! ### List helpers -/

theorem revF_eq {α : Type} (xs a : List α) : revF xs a = xs.reverse ++ a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => show revF xs (x :: a) = _; rw [ih]; simp

theorem tl_eq {α : Type} (xs : List α) : tl xs = xs.drop 1 := by cases xs <;> rfl

theorem dropF_eq {α : Type} (n : Nat) (xs : List α) : dropF n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => show dropF n (tl xs) = _; rw [ih, tl_eq, List.drop_drop, Nat.add_comm]

theorem getF_eq {α : Type} (d : α) (n : Nat) (xs : List α) : getF d n xs = xs.getD n d := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => show getF d n (tl xs) = _; rw [ih]; cases xs <;> rfl

theorem setF_eq {α : Type} (n : Nat) (xs : List α) (v : α) : setF n xs v = xs.set n v := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => show x :: setF n xs v = _; rw [ih]; rfl

theorem mapF_eq {α β : Type} (f : α → β) (xs : List α) : mapF f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show f x :: mapF f xs = _; rw [ih]; rfl

theorem tabF_eq {α : Type} (g : Nat → α) (n i : Nat) : tabF g n i = (List.range' i n).map g := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => show g i :: tabF g n (i + 1) = _; rw [ih, List.range'_succ, List.map_cons]

theorem tabF_length {α : Type} (g : Nat → α) (n i : Nat) : (tabF g n i).length = n := by
  simp [tabF_eq]

theorem optFold_none {β : Type} (f : Nat → Option β) (l : List Nat) :
    l.foldl (fun (acc : Option (Array β)) i => match acc with
      | none => none
      | some xs => match f i with
        | none => none
        | some x => some (xs.push x)) none = none := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem optCollect_aux {α β : Type} (f : Nat → Option β) (g : Nat → Option α) (h : α → β) (n i : Nat)
    (acc : List α) (hf : ∀ j, i ≤ j → j < i + n → f j = (g j).map h) :
    (List.range' i n).foldl (fun (acc : Option (Array β)) i => match acc with
      | none => none
      | some xs => match f i with
        | none => none
        | some x => some (xs.push x)) (some (acc.reverse.map h).toArray)
      = (optTabF g n i acc).map fun l => (l.map h).toArray := by
  induction n generalizing i acc with
  | zero => show _ = Option.map _ (some (revF acc [])); simp [revF_eq]
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    simp only
    rw [hf i (Nat.le_refl _) (by omega)]
    show _ = Option.map _ (Option.rec none (fun x => optTabF g n (i + 1) (x :: acc)) (g i) : Option (List α))
    cases hg : g i with
    | none => simp only [Option.map_none]; exact optFold_none f _
    | some x =>
      simp only [Option.map_some]
      rw [← ih (i + 1) (x :: acc) (fun j h1 h2 => hf j (by omega) (by omega))]
      simp

theorem optCollect_eq {α β : Type} (f : Nat → Option β) (g : Nat → Option α) (h : α → β) (n : Nat)
    (hf : ∀ j, j < n → f j = (g j).map h) :
    optCollect n f = (optTabF g n 0 []).map fun l => (l.map h).toArray := by
  rw [optCollect, List.range_eq_range']
  exact optCollect_aux f g h n 0 [] (fun j _ h2 => hf j (by omega))

theorem optTab_length {α : Type} (g : Nat → Option α) (n i : Nat) (acc l : List α)
    (h : optTabF g n i acc = some l) : l.length = acc.length + n := by
  induction n generalizing i acc with
  | zero =>
    have h' : some (revF acc []) = some l := h
    rw [Option.some.injEq] at h'; subst h'; simp [revF_eq]
  | succ n ih =>
    change (Option.rec none (fun x => optTabF g n (i + 1) (x :: acc)) (g i) : Option (List α)) = _ at h
    cases hg : g i with
    | none => rw [hg] at h; cases h
    | some x => rw [hg] at h; have := ih _ _ h; rw [this, List.length_cons]; omega

/-! ### XOF streams -/

def xS (x : XofState) : Nat := stN x.state
def xB (x : XofState) : Nat := stN x.state / 256 ^ x.pos
def xAdv (x : XofState) (k : Nat) : XofState := { x with pos := x.pos + k }
def xRef (x : XofState) : XofState := { x with state := keccakF1600 x.state, pos := 0 }

theorem xS_adv (x : XofState) (k : Nat) : xS (xAdv x k) = xS x := rfl
theorem xB_adv (x : XofState) (k : Nat) : xB (xAdv x k) = xB x / 256 ^ k := by
  rw [xB, xB, Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl
theorem xS_ref (x : XofState) : xS (xRef x) = kF (xS x) := (kF_eq _).symm
theorem xB_ref (x : XofState) : xB (xRef x) = kF (xS x) := by
  rw [← xS_ref, xB]; exact Nat.div_one _

attribute [local irreducible] keccakF1600 kF

theorem nextByte_lt (x : XofState) (h : x.pos < x.rate) :
    x.nextByte = (UInt8.ofNat (xB x % 256), xAdv x 1) := by
  rw [XofState.nextByte, ite_eq_right (by omega)]
  simp only [extractByte_eq]
  rfl

theorem nextByte_wrap (x : XofState) (h : x.pos = x.rate) (h0 : 0 < x.rate) :
    x.nextByte = (xRef x).nextByte := by
  have h1 : (xRef x).pos < (xRef x).rate := h0
  rw [nextByte_lt _ h1, XofState.nextByte, ite_eq_left h]
  simp only [extractByte_eq]
  rfl

theorem three_bytes (B : Nat) :
    coeffFromThreeBytes (UInt8.ofNat (B % 256)) (UInt8.ofNat (B / 256 % 256)) (UInt8.ofNat (B / 256 / 256 % 256))
      = if B % 8388608 ≤ 8380416 then some (B % 8388608) else none := by
  have e : ∀ m, (UInt8.ofNat (m % 256)).toNat = m % 256 := by intro m; simp
  unfold coeffFromThreeBytes
  simp only [e]
  have h : B / 256 / 256 % 256 % 128 * 65536 + B / 256 % 256 * 256 + B % 256 = B % 8388608 := by omega
  rw [h]
  by_cases h1 : B % 8388608 ≤ 8380416
  · rw [ite_eq_left h1, ite_eq_left (by rw [Spec.Ntt.q]; omega)]
  · rw [ite_eq_right h1, ite_eq_right (by rw [Spec.Ntt.q]; omega)]

theorem rejLoop_gen (f : Nat) (x x1 x2 x3 : XofState) (b0 b1 b2 : UInt8) (acc : Array Nat)
    (h1 : x.nextByte = (b0, x1)) (h2 : x1.nextByte = (b1, x2)) (h3 : x2.nextByte = (b2, x3))
    (hs : acc.size ≠ 256) :
    rejNTTPolyLoop (f + 1) x acc = match coeffFromThreeBytes b0 b1 b2 with
      | some c => rejNTTPolyLoop f x3 (acc.push c)
      | none => rejNTTPolyLoop f x3 acc := by
  rw [rejNTTPolyLoop, ite_eq_right hs]
  generalize XofState.nextByte = N at h1 h2 h3 ⊢
  generalize coeffFromThreeBytes = C
  simp only [h1, h2, h3]
  cases C b0 b1 b2 <;> rfl

theorem nextByte_adv (x : XofState) (k : Nat) (h : x.pos + k < x.rate) :
    (xAdv x k).nextByte = (UInt8.ofNat (xB x / 256 ^ k % 256), xAdv x (k + 1)) := by
  rw [nextByte_lt _ h, xB_adv]; rfl

theorem rejLoop_step (f : Nat) (x : XofState) (acc : Array Nat) (h : x.pos + 3 ≤ x.rate) (hs : acc.size ≠ 256) :
    rejNTTPolyLoop (f + 1) x acc
      = if xB x % 8388608 ≤ 8380416 then rejNTTPolyLoop f (xAdv x 3) (acc.push (xB x % 8388608))
        else rejNTTPolyLoop f (xAdv x 3) acc := by
  rw [rejLoop_gen f x _ _ _ _ _ _ acc (nextByte_lt x (by omega)) (nextByte_adv x 1 (by omega))
    (nextByte_adv x 2 (by omega)) hs]
  have h2 : xB x / 256 ^ 2 = xB x / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  rw [h2, Nat.pow_one, three_bytes]
  by_cases h1 : xB x % 8388608 ≤ 8380416
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem rejLoop_wrap (f : Nat) (x : XofState) (acc : Array Nat) (h : x.pos = x.rate) (h0 : 0 < x.rate)
    (hs : acc.size ≠ 256) :
    rejNTTPolyLoop (f + 1) x acc = rejNTTPolyLoop (f + 1) (xRef x) acc := by
  rw [rejNTTPolyLoop, rejNTTPolyLoop, ite_eq_right hs, ite_eq_right hs, nextByte_wrap x h h0]

theorem rejF_need0 (f r S B : Nat) (acc : List Nat) : rejF f 0 r S B acc = some acc.reverse := by
  cases f <;> (show some (revF acc []) = _; simp [revF_eq])

theorem rejF_wrap (f m S B : Nat) (acc : List Nat) :
    rejF (f + 1) (m + 1) 0 S B acc = rejF (f + 1) (m + 1) 56 (kF S) (kF S) acc := by
  unfold rejF
  dsimp only
  rw [force_eq]
  rfl

theorem rejF_step (f m r S B : Nat) (acc : List Nat) :
    rejF (f + 1) (m + 1) (r + 1) S B acc
      = if B % 8388608 ≤ 8380416 then rejF f m r S (B / 16777216) (B % 8388608 :: acc)
        else rejF f (m + 1) r S (B / 16777216) acc := bc_ble _ _ _ _

theorem rejLoop_full (f : Nat) (x : XofState) (acc : Array Nat) (h : acc.size = 256) :
    rejNTTPolyLoop f x acc = some acc := by
  cases f <;> rw [rejNTTPolyLoop, ite_eq_left h]

theorem rejF_eq (f need r : Nat) (x : XofState) (acc : List Nat) (hr : x.rate = 168)
    (hp : x.pos + 3 * r = 168) (hn : acc.length + need = 256) :
    rejNTTPolyLoop f x acc.reverse.toArray = (rejF f need r (xS x) (xB x) acc).map List.toArray := by
  induction f generalizing need r x acc with
  | zero =>
    cases need with
    | zero => rw [rejF_need0, rejLoop_full _ _ _ (by simp; omega)]; rfl
    | succ m =>
      rw [rejNTTPolyLoop, ite_eq_right (by simp; omega)]; rfl
  | succ f ih =>
    cases need with
    | zero => rw [rejF_need0, rejLoop_full _ _ _ (by simp; omega)]; rfl
    | succ m =>
      have key : ∀ (r : Nat) (x : XofState), x.rate = 168 → x.pos + 3 * (r + 1) = 168 →
          rejNTTPolyLoop (f + 1) x acc.reverse.toArray
            = (rejF (f + 1) (m + 1) (r + 1) (xS x) (xB x) acc).map List.toArray := by
        intro r x hr hp
        rw [rejLoop_step _ _ _ (by omega) (by simp; omega), rejF_step]
        have hB : xB x / 16777216 = xB (xAdv x 3) := by rw [xB_adv]
        rw [hB, ← xS_adv x 3]
        have e1 := ih m r (xAdv x 3) (xB x % 8388608 :: acc) hr (by show x.pos + 3 + 3 * r = 168; omega)
          (by rw [List.length_cons]; omega)
        have e2 := ih (m + 1) r (xAdv x 3) acc hr (by show x.pos + 3 + 3 * r = 168; omega) hn
        split
        · rw [← e1]; simp
        · exact e2
      cases r with
      | zero =>
        rw [rejF_wrap, ← xS_ref]
        have e : xS (xRef x) = xB (xRef x) := by rw [xS_ref, xB_ref]
        conv => rhs; arg 2; arg 5; rw [e]
        rw [rejLoop_wrap _ _ _ (by omega) (by omega) (by simp; omega)]
        exact key 55 (xRef x) hr rfl
      | succ r => exact key r x hr hp

theorem two_bytes (a b : Nat) (ha : a < 256) :
    [UInt8.ofNat a, UInt8.ofNat b] = natToBytesLE (a + b * 256) 2 := by
  have h1 : (a + b * 256) % 256 = a := by omega
  have h2 : (a + b * 256) / 256 = b := by omega
  simp only [natToBytesLE]
  rw [h1, h2]
  congr 2
  apply UInt8.toNat_inj.1; simp

theorem init_xS (V n : Nat) : xS (XofState.initShake128 (natToBytesLE V n)) = initF 168 V n :=
  (initF_eq 168 (by decide) (by decide) V n).symm
theorem init_xB (V n : Nat) : xB (XofState.initShake128 (natToBytesLE V n)) = initF 168 V n := by
  rw [← init_xS]; exact Nat.div_one _
theorem init_xS' (V n : Nat) : xS (XofState.initShake256 (natToBytesLE V n)) = initF 136 V n :=
  (initF_eq 136 (by decide) (by decide) V n).symm
theorem init_xB' (V n : Nat) : xB (XofState.initShake256 (natToBytesLE V n)) = initF 136 V n := by
  rw [← init_xS']; exact Nat.div_one _

theorem rejNTTF_eq (rho r s : Nat) (h : rho < 256 ^ 32) (hs : s < 256) :
    rejNTTPoly (natToBytesLE rho 32) r s = (rejNTTF rho r s).map List.toArray := by
  have e : natToBytesLE rho 32 ++ [UInt8.ofNat s, UInt8.ofNat r]
      = natToBytesLE (Nat.add rho (Nat.add (Nat.mul s (Nat.pow 256 32)) (Nat.mul r (Nat.pow 256 33)))) 34 := by
    rw [two_bytes _ _ hs, nb_append _ _ _ _ h]
    congr 1
    simp only [nadd, nmul, npow]; omega
  rw [rejNTTPoly, e, rejNTTF, force_eq]
  have := rejF_eq defaultSampleFuel 256 56 (XofState.initShake128 (natToBytesLE (Nat.add rho (Nat.add (Nat.mul s (Nat.pow 256 32)) (Nat.mul r (Nat.pow 256 33)))) 34)) [] rfl rfl rfl
  rw [init_xS, init_xB] at this
  exact this

/-- Nested list to nested array. -/
def toA {α : Type} (x : List (List α)) : Array (Array α) := (x.map List.toArray).toArray

theorem expandA_eq (p : Params) (rho : Nat) (h : rho < 256 ^ 32) (hl : p.l ≤ 256) :
    expandA p (natToBytesLE rho 32) = (expandAF p.k p.l rho).map fun x => (x.map toA).toArray := by
  have e : ∀ F : Nat → Nat → Option (Array Nat), (List.range p.k).foldl (fun rowsOpt r =>
      match rowsOpt with
      | none => none
      | some rows =>
        let rowOpt := (List.range p.l).foldl (fun colsOpt s =>
          match colsOpt with
          | none => none
          | some cols =>
            match F r s with
            | none => none
            | some poly => some (cols.push poly)) (some (#[] : Array (Array Nat)))
        match rowOpt with
        | none => none
        | some row => some (rows.push row)) (some (#[] : Array (Array (Array Nat))))
      = optCollect p.k fun r => optCollect p.l fun s => F r s := by
    intro F
    unfold optCollect
    congr 1; funext a r; cases a
    · rfl
    · simp only
      generalize hA : List.foldl _ (some #[]) (List.range p.l) = A
      generalize hB : List.foldl _ (some #[]) (List.range p.l) = B
      have hAB : A = B := by
        rw [← hA, ← hB]
        congr 1; funext a s
        cases a
        · rfl
        · cases F r s <;> simp only
      subst hAB
      cases A <;> rfl
  refine (e fun r s => rejNTTPoly (natToBytesLE rho 32) r s).trans ?_
  rw [expandAF]
  apply optCollect_eq
  intro r _
  apply optCollect_eq
  intro s hs
  exact rejNTTF_eq rho r s h (by omega)

/-! ### ExpandS -/

theorem optTab_all {α : Type} (Q : α → Prop) (g : Nat → Option α) (hg : ∀ i x, g i = some x → Q x) (n i : Nat)
    (acc l : List α) (ha : ∀ x ∈ acc, Q x) (h : optTabF g n i acc = some l) : ∀ x ∈ l, Q x := by
  induction n generalizing i acc with
  | zero =>
    have h' : some (revF acc []) = some l := h
    rw [Option.some.injEq] at h'; subst h'; simpa [revF_eq] using ha
  | succ n ih =>
    change (Option.rec none (fun x => optTabF g n (i + 1) (x :: acc)) (g i) : Option (List α)) = _ at h
    cases hgi : g i with
    | none => rw [hgi] at h; cases h
    | some x =>
      rw [hgi] at h
      refine ih (i + 1) (x :: acc) ?_ h
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hg _ _ hgi
      · exact ha y hy

theorem half_eq (eta b : Nat) (hb : b < 16) (he : eta = 2 ∨ eta = 4) :
    (coeffFromHalfByte b eta).map intToModQ = if halfOk eta b = true then some (halfVal eta b) else none := by
  rcases he with rfl | rfl
  · revert b; decide
  · revert b; decide

/-- One byte of RejBoundedPoly. -/
def halfAcc (eta z : Nat) (acc : Array Nat) : Array Nat :=
  let acc1 := match coeffFromHalfByte (z % 16) eta with
    | some c => acc.push (intToModQ c)
    | none => acc
  if acc1.size < 256 then
    match coeffFromHalfByte (z / 16) eta with
    | some c => acc1.push (intToModQ c)
    | none => acc1
  else acc1

theorem halfStep_eq (eta z m : Nat) (acc : List Nat) (hz : z < 256) (he : eta = 2 ∨ eta = 4)
    (hn : acc.length + (m + 1) = 256) :
    ∃ need' acc', (∀ k, halfStep eta z (m + 1) acc k = k need' acc') ∧ acc'.length + need' = 256 ∧
      acc'.reverse.toArray = halfAcc eta z acc.reverse.toArray := by
  have h1 := half_eq eta (z % 16) (by omega) he
  have h2 := half_eq eta (z / 16) (by omega) he
  unfold halfAcc halfStep
  simp only [nmod, ndiv, npred, bc_eq]
  generalize coeffFromHalfByte (z % 16) eta = o1 at *
  generalize coeffFromHalfByte (z / 16) eta = o2 at *
  generalize halfVal eta (z % 16) = v1 at *
  generalize halfVal eta (z / 16) = v2 at *
  generalize halfOk eta (z % 16) = b1 at *
  generalize halfOk eta (z / 16) = b2 at *
  cases b1 <;> cases b2 <;> cases o1 <;> cases o2 <;> simp at h1 h2 <;> (try subst h1) <;> (try subst h2)
  · exact ⟨m + 1, acc, fun k => by simp, hn, by simp⟩
  · refine ⟨m, _ :: acc, fun k => by simp; rfl, by simp; omega, ?_⟩
    have : acc.length < 256 := by omega
    simp [this]
  · refine ⟨m, _ :: acc, fun k => by simp; rfl, by simp; omega, by simp⟩
  · by_cases hm : m = 0
    · subst hm
      refine ⟨0, _ :: acc, fun k => by simp; rfl, by simp; omega, ?_⟩
      have : ¬ acc.length + 1 < 256 := by omega
      simp [this]
    · refine ⟨m - 1, _ :: _ :: acc, fun k => by simp [hm]; rfl, by simp; omega, ?_⟩
      have : acc.length + 1 < 256 := by omega
      simp [this]

theorem rejB_full (eta f : Nat) (x : XofState) (acc : Array Nat) (h : acc.size = 256) :
    rejBoundedPolyLoop eta f x acc = some acc := by
  cases f <;> rw [rejBoundedPolyLoop, ite_eq_left h]

theorem rejB_gen (eta f : Nat) (x x1 : XofState) (b : UInt8) (acc : Array Nat)
    (h1 : x.nextByte = (b, x1)) (hs : acc.size ≠ 256) :
    rejBoundedPolyLoop eta (f + 1) x acc = rejBoundedPolyLoop eta f x1 (halfAcc eta b.toNat acc) := by
  rw [rejBoundedPolyLoop, ite_eq_right hs]
  generalize XofState.nextByte = N at h1 ⊢
  simp only [h1]
  unfold halfAcc
  cases coeffFromHalfByte (b.toNat % 16) eta <;> cases coeffFromHalfByte (b.toNat / 16) eta <;> rfl

theorem rejB_wrap (eta f : Nat) (x : XofState) (acc : Array Nat) (h : x.pos = x.rate) (h0 : 0 < x.rate)
    (hs : acc.size ≠ 256) :
    rejBoundedPolyLoop eta (f + 1) x acc = rejBoundedPolyLoop eta (f + 1) (xRef x) acc := by
  rw [rejBoundedPolyLoop, rejBoundedPolyLoop, ite_eq_right hs, ite_eq_right hs, nextByte_wrap x h h0]

theorem rejBF_need0 (eta f r S B : Nat) (acc : List Nat) : rejBF eta f 0 r S B acc = some acc.reverse := by
  cases f <;> (show some (revF acc []) = _; simp [revF_eq])

theorem rejBF_wrap (eta f m S B : Nat) (acc : List Nat) :
    rejBF eta (f + 1) (m + 1) 0 S B acc = rejBF eta (f + 1) (m + 1) 136 (kF S) (kF S) acc := by
  unfold rejBF
  dsimp only
  rw [force_eq]
  rfl

theorem rejBF_step (eta f m r S B : Nat) (acc : List Nat) :
    rejBF eta (f + 1) (m + 1) (r + 1) S B acc
      = halfStep eta (B % 256) (m + 1) acc fun need acc => rejBF eta f need r S (B / 256) acc := rfl

theorem rejBF_eq (eta : Nat) (he : eta = 2 ∨ eta = 4) (f need r : Nat) (x : XofState) (acc : List Nat)
    (hr : x.rate = 136) (hp : x.pos + r = 136) (hn : acc.length + need = 256) :
    rejBoundedPolyLoop eta f x acc.reverse.toArray = (rejBF eta f need r (xS x) (xB x) acc).map List.toArray := by
  induction f generalizing need r x acc with
  | zero =>
    cases need with
    | zero => rw [rejBF_need0, rejB_full _ _ _ _ (by simp; omega)]; rfl
    | succ m => rw [rejBoundedPolyLoop, ite_eq_right (by simp; omega)]; rfl
  | succ f ih =>
    cases need with
    | zero => rw [rejBF_need0, rejB_full _ _ _ _ (by simp; omega)]; rfl
    | succ m =>
      have key : ∀ (r : Nat) (x : XofState), x.rate = 136 → x.pos + (r + 1) = 136 →
          rejBoundedPolyLoop eta (f + 1) x acc.reverse.toArray
            = (rejBF eta (f + 1) (m + 1) (r + 1) (xS x) (xB x) acc).map List.toArray := by
        intro r x hr hp
        have hb : (UInt8.ofNat (xB x % 256)).toNat = xB x % 256 := by simp
        obtain ⟨need', acc', h1, h2, h3⟩ := halfStep_eq eta (xB x % 256) m acc (Nat.mod_lt _ (by decide)) he hn
        have hB : xB x / 256 = xB (xAdv x 1) := by rw [xB_adv, Nat.pow_one]
        rw [rejB_gen _ _ _ _ _ _ (nextByte_lt x (by omega)) (by simp; omega), rejBF_step, h1, hb, ← h3, hB,
          ← xS_adv x 1]
        exact ih need' r (xAdv x 1) acc' hr (by show x.pos + 1 + r = 136; omega) h2
      cases r with
      | zero =>
        rw [rejBF_wrap, ← xS_ref]
        have e : xS (xRef x) = xB (xRef x) := by rw [xS_ref, xB_ref]
        conv => rhs; arg 2; arg 6; rw [e]
        rw [rejB_wrap _ _ _ _ (by omega) (by omega) (by simp; omega)]
        exact key 135 (xRef x) hr rfl
      | succ r => exact key r x hr hp

theorem twoBytesLE_eq (r : Nat) : twoBytesLE r = natToBytesLE (r % 65536) 2 := by
  have h1 : r % 65536 % 256 = r % 256 := by omega
  have h2 : r % 65536 / 256 % 256 = r / 256 % 256 := by omega
  simp only [twoBytesLE, natToBytesLE, h1, h2]

theorem rejBoundedF_eq (eta rho' r : Nat) (he : eta = 2 ∨ eta = 4) (h : rho' < 256 ^ 64) :
    rejBoundedPoly (natToBytesLE rho' 64 ++ twoBytesLE r) eta = (rejBoundedF eta rho' r).map List.toArray := by
  have e : natToBytesLE rho' 64 ++ twoBytesLE r
      = natToBytesLE (Nat.add rho' (Nat.mul (Nat.mod r 65536) (Nat.pow 256 64))) 66 := by
    rw [twoBytesLE_eq, nb_append _ _ _ _ h, Nat.mul_comm (256 ^ 64)]; rfl
  rw [rejBoundedPoly, e, rejBoundedF, force_eq]
  have := rejBF_eq eta he defaultSampleFuel 256 136 (XofState.initShake256 (natToBytesLE (Nat.add rho' (Nat.mul (Nat.mod r 65536) (Nat.pow 256 64))) 66)) [] rfl rfl rfl
  rw [init_xS', init_xB'] at this
  exact this

theorem expandS_eq (p : Params) (rho' : Nat) (he : p.eta = 2 ∨ p.eta = 4) (h : rho' < 256 ^ 64) :
    expandS p (natToBytesLE rho' 64) =
      match optTabF (fun r => rejBoundedF p.eta rho' r) p.l 0 [],
        optTabF (fun r => rejBoundedF p.eta rho' (Nat.add r p.l)) p.k 0 [] with
      | some s1, some s2 => some (toA s1, toA s2)
      | _, _ => none := by
  unfold expandS
  rw [optCollect_eq _ (fun r => rejBoundedF p.eta rho' r) List.toArray p.l (fun r _ => rejBoundedF_eq _ _ _ he h),
    optCollect_eq (fun r => rejBoundedPoly (natToBytesLE rho' 64 ++ twoBytesLE (r + p.l)) p.eta)
      (fun r => rejBoundedF p.eta rho' (Nat.add r p.l)) List.toArray p.k
      (fun r _ => rejBoundedF_eq _ _ _ he h)]
  cases optTabF (fun r => rejBoundedF p.eta rho' r) p.l 0 [] <;>
    cases optTabF (fun r => rejBoundedF p.eta rho' (Nat.add r p.l)) p.k 0 [] <;> rfl

/-! ### SampleInBall -/

theorem draw_gen (f i : Nat) (x x1 : XofState) (b : UInt8) (h : x.nextByte = (b, x1)) :
    sampleInBallDraw (f + 1) x i = if b.toNat ≤ i then some (b.toNat, x1) else sampleInBallDraw f x1 i := by
  rw [sampleInBallDraw]
  generalize XofState.nextByte = N at h ⊢
  simp only [h]

theorem drawF_wrap {α : Type} (f S B i : Nat) (k : Nat → Nat → Nat → Nat → Option α) :
    drawF (f + 1) 0 S B i k = drawF (f + 1) 136 (kF S) (kF S) i k := by
  unfold drawF
  dsimp only
  rw [force_eq]
  rfl

theorem drawF_step {α : Type} (f r S B i : Nat) (k : Nat → Nat → Nat → Nat → Option α) :
    drawF (f + 1) (r + 1) S B i k
      = if B % 256 ≤ i then k (B % 256) r S (B / 256) else drawF f r S (B / 256) i k := bc_ble _ _ _ _

theorem drawF_eq {α : Type} (f r i : Nat) (x : XofState) (k : Nat → Nat → Nat → Nat → Option α)
    (hr : x.rate = 136) (hp : x.pos + r = 136) :
    (∃ j x' r', sampleInBallDraw f x i = some (j, x') ∧ x'.rate = 136 ∧ x'.pos + r' = 136 ∧
      drawF f r (xS x) (xB x) i k = k j r' (xS x') (xB x')) ∨
    (sampleInBallDraw f x i = none ∧ drawF f r (xS x) (xB x) i k = none) := by
  induction f generalizing r x with
  | zero => right; exact ⟨by rw [sampleInBallDraw], rfl⟩
  | succ f ih =>
    have key : ∀ (r : Nat) (x : XofState), x.rate = 136 → x.pos + (r + 1) = 136 →
        (∃ j x' r', sampleInBallDraw (f + 1) x i = some (j, x') ∧ x'.rate = 136 ∧ x'.pos + r' = 136 ∧
          drawF (f + 1) (r + 1) (xS x) (xB x) i k = k j r' (xS x') (xB x')) ∨
        (sampleInBallDraw (f + 1) x i = none ∧ drawF (f + 1) (r + 1) (xS x) (xB x) i k = none) := by
      intro r x hr hp
      have hb : (UInt8.ofNat (xB x % 256)).toNat = xB x % 256 := by simp
      have hB : xB x / 256 = xB (xAdv x 1) := by rw [xB_adv, Nat.pow_one]
      rw [draw_gen _ _ _ _ _ (nextByte_lt x (by omega)), hb, drawF_step, hB, ← xS_adv x 1]
      have hp' : (xAdv x 1).pos + r = 136 := by show x.pos + 1 + r = 136; omega
      by_cases h : xB x % 256 ≤ i
      · rw [ite_eq_left h, ite_eq_left h]
        left; exact ⟨_, _, r, rfl, hr, hp', rfl⟩
      · rw [ite_eq_right h, ite_eq_right h]
        exact ih r (xAdv x 1) hr hp'
    cases r with
    | zero =>
      have e : xS (xRef x) = xB (xRef x) := by rw [xS_ref, xB_ref]
      have e2 : drawF (f + 1) 0 (xS x) (xB x) i k = drawF (f + 1) 136 (xS (xRef x)) (xB (xRef x)) i k := by
        rw [drawF_wrap, ← xS_ref, ← e]
      have h0 : (xRef x).pos < (xRef x).rate := by show 0 < x.rate; omega
      have e3 : sampleInBallDraw (f + 1) x i = sampleInBallDraw (f + 1) (xRef x) i := by
        rw [draw_gen _ _ _ _ _ (nextByte_lt (xRef x) h0),
          draw_gen _ _ _ _ _ ((nextByte_wrap x (by omega) (by omega)).trans (nextByte_lt (xRef x) h0))]
      rw [e2, e3]
      exact key 135 (xRef x) hr rfl
    | succ r => exact key r x hr hp

theorem takeBytes_eq (x : XofState) (n : Nat) (h : x.pos + n ≤ x.rate) :
    x.takeBytes n = (natToBytesLE (xB x) n, xAdv x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h1 := nextByte_lt x (by omega)
    have h2 := ih (xAdv x 1) (by show x.pos + 1 + n ≤ x.rate; omega)
    have e : xAdv (xAdv x 1) n = xAdv x (n + 1) := by
      show ({ x with pos := x.pos + 1 + n } : XofState) = { x with pos := x.pos + (n + 1) }
      rw [Nat.add_assoc, Nat.add_comm 1]
    rw [XofState.takeBytes]
    generalize XofState.nextByte = N at h1 ⊢
    simp only [h1, h2]
    rw [e, xB_adv, Nat.pow_one, natToBytesLE]

theorem signs_eq (V m n : Nat) (h : n ≤ m) :
    (List.range n).foldl (fun acc k => acc + ((natToBytesLE V m)[k]!.toNat) * (2 ^ (8 * k))) 0 = V % 256 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have e : ((natToBytesLE V m)[n]!).toNat = V / 256 ^ n % 256 := by
      rw [List.getElem!_eq_getElem?_getD, nb_get _ _ _ (by omega)]; simp
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, e, Nat.pow_succ,
      Nat.mod_mul, two56, Nat.mul_comm (2 ^ (8 * n))]

/-- The step function of SampleInBall. -/
def ballStep (tau : Nat) : Option (Spec.Ntt.Poly × Nat × XofState) → Nat → Option (Spec.Ntt.Poly × Nat × XofState)
  | none, _ => none
  | some (c, signs, xof), offset =>
    match sampleInBallDraw defaultSampleFuel xof (256 - tau + offset) with
    | none => none
    | some (j, xof') =>
      some ((c.set! (256 - tau + offset) c[j]!).set! j (if signs % 2 = 1 then Spec.Ntt.q - 1 else 1),
        signs / 2, xof')

theorem ballStep_none (tau : Nat) (l : List Nat) : l.foldl (ballStep tau) none = none := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem ballF_step (n i signs r S B : Nat) (c : List Nat) :
    ballF (n + 1) i signs c r S B = drawF 65536 r S B i fun j r' S' B' =>
      ballF n (i + 1) (signs / 2)
        (setF j (setF i c (getF 0 j c)) (bc (Nat.beq (Nat.mod signs 2) 1) 8380416 1)) r' S' B' := rfl

theorem ballF_eq (tau n o signs r : Nat) (c : List Nat) (x : XofState) (hr : x.rate = 136) (hp : x.pos + r = 136) :
    ((List.range' o n).foldl (ballStep tau) (some (c.toArray, signs, x))).map (·.1)
      = (ballF n (256 - tau + o) signs c r (xS x) (xB x)).map List.toArray := by
  induction n generalizing o signs r c x with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ballF_step, ballStep]
    rcases drawF_eq 65536 r (256 - tau + o) x (fun j r' S' B' =>
      ballF n (256 - tau + o + 1) (signs / 2)
        (setF j (setF (256 - tau + o) c (getF 0 j c)) (bc (Nat.beq (Nat.mod signs 2) 1) 8380416 1)) r' S' B') hr hp
      with ⟨j, x', r', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · rw [h4]
      have h1' : sampleInBallDraw defaultSampleFuel x (256 - tau + o) = some (j, x') := h1
      rw [h1']
      simp only
      rw [Nat.add_assoc, ← ih (o + 1) (signs / 2) r' _ x' h2 h3]
      congr 4
      rw [setF_eq, setF_eq, getF_eq, bc_beq]
      simp [Spec.Ntt.q, nmod]
    · rw [h2]
      have h1' : sampleInBallDraw defaultSampleFuel x (256 - tau + o) = none := h1
      rw [h1']
      simp only
      rw [ballStep_none]; rfl

theorem zero_eq : Spec.Ntt.zeroPoly = zeroF.toArray := by
  rw [zeroF, tabF_eq, Spec.Ntt.zeroPoly, Spec.Ntt.n, List.map_const', List.length_range', List.toArray_replicate]

theorem sampleBallF_eq (ct n tau : Nat) :
    sampleInBall (natToBytesLE ct n) tau = (sampleBallF ct n tau).map List.toArray := by
  have h := ballF_eq tau tau 0 (initF 136 ct n % 256 ^ 8) 128 zeroF
    (xAdv (XofState.initShake256 (natToBytesLE ct n)) 8) rfl rfl
  rw [xS_adv, xB_adv, init_xS', init_xB'] at h
  rw [sampleBallF, force_eq]
  refine Eq.trans ?_ h
  have ht : (XofState.initShake256 (natToBytesLE ct n)).takeBytes 8 = _ :=
    takeBytes_eq _ 8 (by show 0 + 8 ≤ 136; decide)
  unfold sampleInBall
  dsimp only
  rw [ht]
  dsimp only
  rw [signs_eq _ 8 8 (Nat.le_refl 8), init_xB', List.range_eq_range', zero_eq]
  generalize xAdv (XofState.initShake256 (natToBytesLE ct n)) 8 = x0
  generalize initF 136 ct n % 256 ^ 8 = sg
  have hm : ∀ r : Option (Spec.Ntt.Poly × Nat × XofState), (match r with
      | none => none
      | some (c, _, _) => some c) = r.map (·.1) := by
    intro r; rcases r with _ | ⟨_, _, _⟩ <;> rfl
  refine (hm _).trans ?_
  congr 2

end

end MlDsaGateB.WitnessFast
