import Spec.MlDsa.WitnessFastPoly

/-!
# The fast key generation and signing checks agree with the specification
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace Spec.MlDsa.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section

set_option exponentiation.threshold 500

/-! ### Parameter side conditions -/

/-- Facts about a parameter set used by the fast algorithms. -/
structure Good (p : Params) : Prop where
  eta : p.eta = 2 ∨ p.eta = 4
  k : p.k < 256
  l : p.l < 256
  g2 : 0 < p.gamma2
  zb : 2 ^ p.zBits ≤ 8380417 + p.gamma1

theorem w1Bits_or (p : Params) : p.w1Bits = 6 ∨ p.w1Bits = 4 := by
  unfold Params.w1Bits; split <;> simp

theorem etaBits_le (p : Params) : 2 ^ p.etaBits ≤ 8380417 + p.eta := by
  unfold Params.etaBits; split <;> omega

/-! ### Vector helpers -/

theorem getF_map {α β : Type} (f : α → β) (x : List (List α)) (i : Nat) :
    getF [] i (mapF (mapF f) x) = mapF f (getF [] i x) := by
  rw [getF_eq, getF_eq, mapF_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

theorem mapF_comp {α β γ : Type} (f : α → β) (g : β → γ) (x : List α) :
    mapF g (mapF f x) = mapF (fun a => g (f a)) x := by
  rw [mapF_eq, mapF_eq, mapF_eq, List.map_map]; rfl

theorem mapmap_toA {α β : Type} (x : List (List α)) (f : α → β) :
    ((toA x).map fun poly => poly.map f) = toA (mapF (mapF f) x) :=
  map_toA x _ _ fun l _ => map_poly l f

theorem ofFn_add (n : Nat) (a b : List (List Nat)) :
    Array.ofFn (n := n) (fun i => Spec.Ntt.polyAdd (toA a)[i.val]! (toA b)[i.val]!)
      = toA (tabF (fun i => addF (getF [] i a) (getF [] i b)) n 0) :=
  ofFn_toA n (fun i => Spec.Ntt.polyAdd (toA a)[i]! (toA b)[i]!) _ fun i _ => by rw [getA, getA, polyAdd_eq]

theorem ofFn_sub (n : Nat) (a b : List (List Nat)) :
    Array.ofFn (n := n) (fun i => Spec.Ntt.polySub (toA a)[i.val]! (toA b)[i.val]!)
      = toA (tabF (fun i => subF (getF [] i a) (getF [] i b)) n 0) :=
  ofFn_toA n (fun i => Spec.Ntt.polySub (toA a)[i]! (toA b)[i]!) _ fun i _ => by rw [getA, getA, polySub_eq]

/-! ### Encoders -/

theorem encodePk_eq (p : Params) (rho : Nat) (h : rho < 256 ^ 32) (t : List (List Nat)) :
    encodePk p (natToBytesLE rho 32) (toA (mapF (mapF p2hi) t)) = natToBytesLE (pkF p rho t) p.pkBytes := by
  unfold encodePk
  rw [flatMap_nb 320 _ (fun i => packF (2 ^ 10) (mapF p2hi (getF [] i t))) p.k
    (fun j _ => by rw [getA, getF_map, List.toList_toArray, packPoly_eq]), nb_append _ _ _ _ h, Nat.mul_comm p.k]
  rfl

theorem etaPack_eq (p : Params) (s : List (List Nat)) (n : Nat) :
    ((List.range n).flatMap fun i => bitPackEtaPoly p (toA s)[i]!)
      = natToBytesLE (etaPackF p s n) (n * (32 * p.etaBits)) := by
  apply flatMap_nb
  intro j _
  rw [getA, bitPackEtaPoly, List.toList_toArray, packPoly_eq, mapF_eq]
  congr 3; funext c; exact cenSub_eq p.eta c

theorem t0Pack_eq (p : Params) (t : List (List Nat)) :
    ((List.range p.k).flatMap fun i => bitPackT0Poly (toA (mapF (mapF p2lo) t))[i]!)
      = natToBytesLE (catF (256 ^ 416) (fun i => packF (2 ^ 13) (mapF (fun c => cenSub 4096 (p2lo c)) (getF [] i t))) p.k 0)
        (p.k * 416) := by
  apply flatMap_nb
  intro j _
  rw [getA, getF_map, bitPackT0Poly, List.toList_toArray, packPoly_eq, ← mapF_comp p2lo (cenSub 4096),
    mapF_eq (cenSub 4096)]
  congr 3; funext c; exact cenSub_eq 4096 c

theorem etaPack_lt (p : Params) (s : List (List Nat)) (n : Nat) : etaPackF p s n < 256 ^ (n * (32 * p.etaBits)) := by
  rw [Nat.mul_comm n, Nat.pow_mul]
  exact catF_lt _ (Nat.pow_pos (by decide)) _ _ _

theorem skBytes_eq (p : Params) :
    32 + (32 + (64 + (p.l * (32 * p.etaBits) + (p.k * (32 * p.etaBits) + p.k * 416)))) = p.skBytes := by
  unfold Params.skBytes
  have : 32 * (p.l + p.k) * p.etaBits = p.l * (32 * p.etaBits) + p.k * (32 * p.etaBits) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm 32 p.l, Nat.mul_comm 32 p.k, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem encodeSk_eq (p : Params) (rho key tr : Nat) (h1 : rho < 256 ^ 32) (h2 : key < 256 ^ 32) (h3 : tr < 256 ^ 64)
    (s1 s2 t : List (List Nat)) :
    encodeSk p (natToBytesLE rho 32) (natToBytesLE key 32) (natToBytesLE tr 64) (toA s1) (toA s2)
      (toA (mapF (mapF p2lo) t)) = natToBytesLE (skF p rho key tr s1 s2 t) p.skBytes := by
  unfold encodeSk
  rw [etaPack_eq, etaPack_eq, t0Pack_eq]
  simp only [List.append_assoc]
  rw [nb_append _ _ _ _ (etaPack_lt p s2 p.k), nb_append _ _ _ _ (etaPack_lt p s1 p.l), nb_append _ _ _ _ h3,
    nb_append _ _ _ _ h2, nb_append _ _ _ _ h1, skBytes_eq]
  rfl

/-! ### Key generation -/

theorem tF_eq (p : Params) (a : List (List (List Nat))) (s1 s2 : List (List Nat)) :
    Array.ofFn (n := p.k) (fun i => Spec.Ntt.polyAdd
      (matVecInv p (a.map toA).toArray ((toA s1).map Spec.Ntt.ntt))[i.val]! (toA s2)[i.val]!) = toA (tF p a s1 s2) := by
  rw [mapNtt_eq, matVecInv_eq]; exact ofFn_add p.k _ s2

theorem power2_eq (t : List (List Nat)) :
    power2RoundVec (toA t) = (toA (mapF (mapF p2hi) t), toA (mapF (mapF p2lo) t)) := by
  unfold power2RoundVec
  simp only [p2hi_eq, p2lo_eq, mapmap_toA]

theorem keyGen_eq (p : Params) (hp : Good p) (xi : Nat) (hx : xi < 256 ^ 32) :
    keyGenInternal p (natToBytesLE xi 32)
      = (keyGenF p xi).map fun r => (natToBytesLE r.1 p.pkBytes, natToBytesLE r.2 p.skBytes) := by
  have hm : natToBytesLE xi 32 ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]
      = natToBytesLE (Nat.add xi (Nat.mul (Nat.pow 256 32) (Nat.add p.k (Nat.mul p.l 256)))) 34 := by
    rw [two_bytes _ _ hp.k, nb_append _ _ _ _ hx]; rfl
  unfold keyGenInternal
  dsimp only
  rw [hm, shF_eq, nb_slice _ _ _ _ (by decide), nb_slice _ _ _ _ (by decide), nb_slice _ _ _ _ (by decide)]
  unfold keyGenF
  simp only [force_eq]
  have hs := shF_lt (Nat.add xi (Nat.mul (Nat.pow 256 32) (Nat.add p.k (Nat.mul p.l 256)))) 34 128
  generalize shF (Nat.add xi (Nat.mul (Nat.pow 256 32) (Nat.add p.k (Nat.mul p.l 256)))) 34 128 = seeds at hs ⊢
  rw [Nat.pow_zero, Nat.div_one, ← nb_mod seeds 32, ← nb_mod (seeds / 256 ^ 32) 64]
  have hr : seeds % 256 ^ 32 < 256 ^ 32 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hr' : seeds / 256 ^ 32 % 256 ^ 64 < 256 ^ 64 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hk : seeds / 256 ^ 96 < 256 ^ 32 := by
    apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hs
  simp only [nmod, ndiv, npow]
  generalize seeds % 256 ^ 32 = rho at *
  generalize seeds / 256 ^ 32 % 256 ^ 64 = rho' at *
  generalize seeds / 256 ^ 96 = key at *
  rw [expandA_eq p rho hr (Nat.le_of_lt hp.l), expandS_eq p rho' hp.eta hr']
  cases expandAF p.k p.l rho with
  | none => rfl
  | some a =>
    cases optTabF (fun r => rejBoundedF p.eta rho' r) p.l 0 [] with
    | none => rfl
    | some s1 =>
      cases optTabF (fun r => rejBoundedF p.eta rho' (Nat.add r p.l)) p.k 0 [] with
      | none => rfl
      | some s2 =>
        simp only [Option.map_some]
        rw [tF_eq, power2_eq]
        simp only
        rw [encodePk_eq p rho hr, shF_eq, encodeSk_eq p rho key _ hr hk (shF_lt _ _ _)]

/-! ### Signing -/

theorem dec_eq (p : Params) (w g SK off n i : Nat) (hg : 2 ^ w ≤ 8380417 + g) (hn : i < n)
    (hl : off + n * (32 * w) ≤ p.skBytes) :
    ((unpackPoly w (slice (natToBytesLE SK p.skBytes) (off + 32 * w * i) (32 * w))).map fun (c : Nat) =>
        intToModQ ((g : Int) - (c : Int))).toArray = (resF w g (SK / 256 ^ (off + 32 * w * i))).toArray := by
  have h1 : 32 * w * (i + 1) ≤ 32 * w * n := Nat.mul_le_mul_left _ hn
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ n] at h1
  rw [nb_slice _ _ _ _ (by omega), resF_eq _ _ _ hg]

theorem decodeSk_eq (p : Params) (SK : Nat) :
    decodeSk p (natToBytesLE SK p.skBytes) = some (natToBytesLE (SK % 256 ^ 32) 32,
      natToBytesLE (SK / 256 ^ 32 % 256 ^ 32) 32, natToBytesLE (SK / 256 ^ 64 % 256 ^ 64) 64,
      toA (decF p.etaBits p.eta SK 128 p.l), toA (decF p.etaBits p.eta SK (128 + 32 * p.etaBits * p.l) p.k),
      toA (decF 13 4096 SK (128 + 32 * p.etaBits * (p.l + p.k)) p.k)) := by
  have hsk := skBytes_eq p
  have hc1 : p.l * (32 * p.etaBits) = 32 * p.etaBits * p.l := Nat.mul_comm _ _
  have hc2 : p.k * (32 * p.etaBits) = 32 * p.etaBits * p.k := Nat.mul_comm _ _
  have hc3 : 32 * p.etaBits * (p.l + p.k) = 32 * p.etaBits * p.l + 32 * p.etaBits * p.k := Nat.mul_add _ _ _
  unfold decodeSk
  rw [ite_eq_right (by rw [nb_length]; simp)]
  dsimp only
  rw [nb_slice _ _ _ _ (by omega), nb_slice _ _ _ _ (by omega), nb_slice _ _ _ _ (by omega), nb_mod, nb_mod, nb_mod,
    Nat.pow_zero, Nat.div_one]
  congr 5
  · exact ofFn_toA p.l (fun i => ((unpackPoly p.etaBits (slice (natToBytesLE SK p.skBytes)
      (128 + 32 * p.etaBits * i) (32 * p.etaBits))).map fun (c : Nat) => intToModQ ((p.eta : Int) - (c : Int))).toArray) _
      fun i hi => dec_eq p _ _ _ _ p.l i (etaBits_le p) hi (by omega)
  · congr 1
    · exact ofFn_toA p.k (fun i => ((unpackPoly p.etaBits (slice (natToBytesLE SK p.skBytes)
        (128 + 32 * p.etaBits * p.l + 32 * p.etaBits * i) (32 * p.etaBits))).map fun (c : Nat) =>
        intToModQ ((p.eta : Int) - (c : Int))).toArray) _
        fun i hi => dec_eq p _ _ _ _ p.k i (etaBits_le p) hi (by omega)
    · exact ofFn_toA p.k (fun i => ((unpackPoly 13 (slice (natToBytesLE SK p.skBytes)
        (128 + 32 * p.etaBits * (p.l + p.k) + 416 * i) 416)).map fun (c : Nat) =>
        intToModQ ((4096 : Int) - (c : Int))).toArray) _
        fun i hi => dec_eq p 13 4096 SK _ p.k i (by decide) hi (by omega)

theorem mask_eq (p : Params) (hp : Good p) (R : Nat) (h : R < 256 ^ 64) :
    expandMask p (natToBytesLE R 64) 0 = toA (maskF p R) := by
  unfold expandMask
  refine ofFn_toA p.l (fun r => ((unpackPoly p.zBits (shake256 (natToBytesLE R 64 ++ twoBytesLE (0 + r))
    (32 * p.zBits))).map fun (c : Nat) => intToModQ ((p.gamma1 : Int) - (c : Int))).toArray) _ fun r hr => ?_
  have hl := hp.l
  rw [twoBytesLE_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega), nb_append _ _ _ _ h, shF_eq, resF_eq _ _ _ hp.zb]
  rfl

theorem highBits_eq (p : Params) (w : List (List Nat)) :
    highBitsVec p (toA w) = toA (mapF (mapF (hbF p.gamma2)) w) := by
  unfold highBitsVec
  simp only [hbF_eq, mapmap_toA]

theorem cHash_eq (p : Params) (mu : Nat) (h : mu < 256 ^ 64) (w1 : List (List Nat)) :
    shake256 (natToBytesLE mu 64 ++ w1Encode p (toA w1)) p.lambdaBytes
      = natToBytesLE (cHashF p mu w1) p.lambdaBytes := by
  unfold w1Encode
  rw [flatMap_nb (32 * p.w1Bits) _ (fun i => w1F p.w1Bits (getF [] i w1)) p.k
    (fun j _ => by rw [getA, w1F_eq _ _ (w1Bits_or p)]), nb_append _ _ _ _ h, shF_eq]
  rfl

theorem hcF_eq (g n : Nat) (zs rs : List Nat) (acc : Nat) :
    hcF g n zs rs acc = acc + (((List.range n).map fun j => hintBit g (zs.getD j 0) (rs.getD j 0)).filter id).length := by
  induction n generalizing zs rs acc with
  | zero => rfl
  | succ n ih =>
    show hcF g n (tl zs) (tl rs) (bc (hintBit g (hd zs) (hd rs)) (acc + 1) acc) = _
    have e : ∀ i, hintBit g ((tl zs).getD i 0) ((tl rs).getD i 0) = hintBit g (zs.getD (i + 1) 0) (rs.getD (i + 1) 0) := by
      intro i
      simp only [tl_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1]
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [e, hd_eq, Function.comp_def, Nat.succ_eq_add_one]
    cases hintBit g (zs.getD 0 0) (rs.getD 0 0)
    · simp [bc_eq]
    · simp [bc_eq]; omega

theorem sumF_eq {α : Type} (f : Nat → Nat → Nat) (g : Nat → α) (c : Nat → α → Nat) (n i acc : Nat)
    (h : ∀ j a, f j a = c a (g j)) : ((List.range' i n).map g).foldl c acc = sumF f n i acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldl_cons, ih, ← h]; rfl

theorem weight_eq (p : Params) (z r : List (List Nat)) :
    hintWeight (makeHintVec p (toA z) (toA r))
      = sumF (fun i => hcF p.gamma2 256 (getF [] i z) (getF [] i r)) p.k 0 0 := by
  unfold makeHintVec hintWeight
  rw [ofFn_toA p.k (fun i => makeHintPoly p (toA z)[i]! (toA r)[i]!)
    (fun i => (List.range 256).map fun j => hintBit p.gamma2 ((getF [] i z).getD j 0) ((getF [] i r).getD j 0))
    (fun i _ => by
      unfold makeHintPoly
      rw [ofFn_range _ (fun j => Spec.Rounding.makeHint (toA z)[i]![j]! (toA r)[i]![j]! p.gamma2)]
      simp only [getA, get_toArray, hintBit_eq]
      rfl)]
  rw [toA, tabF_eq, List.map_map, List.foldl_toArray']
  · apply sumF_eq
    intro j a
    rw [hcF_eq]; rfl
  · rfl

theorem finish_eq (p : Params) (hp : Good p) (z wcs2 ct0 : List (List Nat)) (ct : Bytes) :
    ((if !(normLt (toA z) (p.gamma1 - p.beta)) || !(intNormLt (lowBitsVec p (toA wcs2)) (p.gamma2 - p.beta)) then none
      else
        if !(normLt (toA ct0) p.gamma2) || decide (hintWeight (makeHintVec p ((toA ct0).map fun poly => poly.map negModQ)
            (Array.ofFn (n := p.k) fun i => Spec.Ntt.polyAdd (toA wcs2)[i.val]! (toA ct0)[i.val]!)) > p.omega) then none
        else some ct) : Option Bytes).isSome = finishF p z wcs2 ct0 := by
  have h1 : ∀ v bd, normLt (toA v) bd = allF (allF (nmOk bd)) v := by
    intro v bd; unfold normLt; simp only [nmOk_eq]; exact all_toA v _
  have h2 : ∀ v bd, intNormLt (lowBitsVec p (toA v)) bd = allF (allF (lbOk p.gamma2 bd)) v := by
    intro v bd
    unfold intNormLt lowBitsVec
    rw [Array.all_map]
    simp only [Function.comp_def, Array.all_map, lbOk_eq _ _ _ hp.g2]
    exact all_toA v _
  have h3 : ((toA ct0).map fun poly => poly.map negModQ) = toA (mapF (mapF negF) ct0) := mapmap_toA ct0 negModQ
  rw [h1, h1, h2, h3, ofFn_add, weight_eq]
  have h4 : sumF (fun i => hcF p.gamma2 256 (getF [] i (mapF (mapF negF) ct0))
      (getF [] i (tabF (fun i => addF (getF [] i wcs2) (getF [] i ct0)) p.k 0))) p.k 0 0
      = sumF (fun i => hcF p.gamma2 256 (mapF negF (getF [] i ct0)) (addF (getF [] i wcs2) (getF [] i ct0))) p.k 0 0 := by
    have : ∀ (f g : Nat → Nat → Nat) (n i acc : Nat), (∀ j, i ≤ j → j < i + n → f j = g j) → sumF f n i acc = sumF g n i acc := by
      intro f g n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro i acc h
        show sumF f n (i + 1) (f i acc) = sumF g n (i + 1) (g i acc)
        rw [h i (Nat.le_refl _) (by omega)]
        exact ih _ _ fun j a b => h j (by omega) (by omega)
    apply this
    intro j _ hj
    rw [getF_map, getF_eq [] j (tabF _ _ _), tabF_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' (by omega)]
    simp
  rw [h4]
  unfold finishF
  simp only [nsub]
  generalize allF (allF (nmOk (p.gamma1 - p.beta))) z = b1
  generalize allF (allF (lbOk p.gamma2 (p.gamma2 - p.beta))) wcs2 = b2
  generalize allF (allF (nmOk p.gamma2)) ct0 = b3
  generalize sumF _ p.k 0 0 = N
  by_cases hN : N ≤ p.omega
  · have h5 : ¬ N > p.omega := by omega
    cases b1 <;> cases b2 <;> cases b3 <;> simp [bc_eq, hN, h5]
  · have h5 : N > p.omega := by omega
    have h6 : Nat.ble N p.omega = false := by rw [Bool.eq_false_iff]; simpa using hN
    cases b1 <;> cases b2 <;> cases b3 <;> simp [bc_eq, h5, h6]

theorem attempt_eq (p : Params) (hp : Good p) (a : List (List (List Nat))) (s1h s2h t0h : List (List Nat))
    (mu R : Nat) (hmu : mu < 256 ^ 64) (hR : R < 256 ^ 64) :
    (signAttempt p (a.map toA).toArray (toA s1h) (toA s2h) (toA t0h) (natToBytesLE mu 64) (natToBytesLE R 64) 0).isSome
      = respondF p s1h s2h t0h (maskF p R) (matF p a (mapF nttF (maskF p R)))
          (cHashF p mu (mapF (mapF (hbF p.gamma2)) (matF p a (mapF nttF (maskF p R))))) := by
  unfold signAttempt
  dsimp only
  rw [mask_eq p hp R hR, mapNtt_eq, matVecInv_eq, highBits_eq, cHash_eq p mu hmu, sampleBallF_eq]
  generalize maskF p R = y
  generalize matF p a (mapF nttF y) = w
  generalize cHashF p mu (mapF (mapF (hbF p.gamma2)) w) = ct
  unfold respondF
  cases sampleBallF ct p.lambdaBytes p.tau with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    rw [ntt_eq, scalarVecInv_eq, scalarVecInv_eq, scalarVecInv_eq, ofFn_add, ofFn_sub]
    exact finish_eq p hp _ _ _ _

theorem signOk_eq (p : Params) (hp : Good p) (SK m mlen rnd : Nat) (hr : rnd < 256 ^ 32) :
    (signInternal p (natToBytesLE SK p.skBytes) (natToBytesLE m mlen) (natToBytesLE rnd 32) 1).isSome
      = signOkF p SK m mlen rnd := by
  have hlt : ∀ x n : Nat, x % 256 ^ n < 256 ^ n := fun x n => Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold signInternal
  rw [decodeSk_eq]
  dsimp only
  rw [expandA_eq p _ (hlt _ _) (Nat.le_of_lt hp.l)]
  unfold signOkF
  simp only [force_eq, nmod, ndiv, npow]
  cases expandAF p.k p.l (SK % 256 ^ 32) with
  | none => rfl
  | some a =>
    simp only [Option.map_some]
    rw [nb_append _ _ _ _ (hlt _ _), shF_eq, List.append_assoc, nb_append _ _ _ _ hr, nb_append _ _ _ _ (hlt _ _), shF_eq,
      mapNtt_eq, mapNtt_eq, mapNtt_eq]
    rw [signLoop]
    have h := attempt_eq p hp a (mapF nttF (decF p.etaBits p.eta SK 128 p.l))
      (mapF nttF (decF p.etaBits p.eta SK (128 + 32 * p.etaBits * p.l) p.k))
      (mapF nttF (decF 13 4096 SK (128 + 32 * p.etaBits * (p.l + p.k)) p.k))
      _ _ (shF_lt (SK / 256 ^ 64 % 256 ^ 64 + 256 ^ 64 * m) (64 + mlen) 64)
      (shF_lt (SK / 256 ^ 32 % 256 ^ 32 + 256 ^ 32 * (rnd + 256 ^ 32 *
        shF (SK / 256 ^ 64 % 256 ^ 64 + 256 ^ 64 * m) (64 + mlen) 64)) (32 + (32 + 64)) 64)
    refine Eq.trans ?_ h
    generalize signAttempt p _ _ _ _ _ _ 0 = o
    cases o <;> rfl

/-- The combined check yields a key pair and a signature of the specification. -/
theorem check_sound (p : Params) (hp : Good p) (m : Nat) (hm : m < 256) (h : checkF p m = true) :
    ∃ pk sk sig : Bytes, keyGenInternal p (List.replicate 32 0) = some (pk, sk) ∧
      signInternal p sk [0, 0, UInt8.ofNat m] (List.replicate 32 0) 1 = some sig := by
  have hz : List.replicate 32 (0 : UInt8) = natToBytesLE 0 32 := by decide
  have h1 := keyGen_eq p hp 0 (Nat.pow_pos (by decide))
  unfold checkF at h
  rw [← hz] at h1
  cases hk : keyGenF p 0 with
  | none => rw [hk] at h; cases h
  | some r =>
    rw [hk] at h h1
    have h2 := signOk_eq p hp r.2 (65536 * m) 3 0 (Nat.pow_pos (by decide))
    have h' : force r.2 (fun SK => signOkF p SK (65536 * m) 3 0) = true := h
    rw [force_eq] at h'
    have hb : natToBytesLE (65536 * m) 3 = [0, 0, UInt8.ofNat m] := by
      simp only [natToBytesLE]
      rw [show 65536 * m % 256 = 0 by omega, show 65536 * m / 256 % 256 = 0 by omega,
        show 65536 * m / 256 / 256 % 256 = m by omega]
      rfl
    rw [h', hb, ← hz] at h2
    obtain ⟨sig, hs⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨_, _, sig, h1, hs⟩

end

end Spec.MlDsa.WitnessFast
