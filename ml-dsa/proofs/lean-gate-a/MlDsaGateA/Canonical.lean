import MlDsaGateA.Signature
import MlDsaGateA.ZBits

namespace MlDsaGateA.DecodeStrict

theorem zFold_unique (p : Spec.Fips204.Params) (a b : List UInt8)
    (k : Nat) (z : Array (Array Int)) (ha : zFold p a k = some z) (hb : zFold p b k = some z) :
    ∀ i, i < k*p.zPolyBytes → a.toArray[p.lambdaBytes + i]! = b.toArray[p.lambdaBytes + i]! := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    unfold zFold at ha hb
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ha hb
    split at ha
    · cases ha
    next za hza =>
      split at ha
      · cases ha
      next xa hxa =>
        split at hb
        · cases hb
        next zb hzb =>
          split at hb
          · cases hb
          next xb hxb =>
            obtain ⟨rfl, rfl⟩ := Array.push_eq_push.mp ((Option.some.inj ha).trans (Option.some.inj hb).symm)
            intro i hi
            rw [Nat.succ_mul] at hi
            by_cases h : i < k * p.zPolyBytes
            · exact ih _ hza hzb i h
            · have he := zpoly_unique p _ _ _ _ hxa hxb (i - k*p.zPolyBytes) (by omega)
              rw [show p.lambdaBytes + k * p.zPolyBytes + (i - k*p.zPolyBytes) =
                p.lambdaBytes + i by omega] at he
              exact he

theorem accepted_parts (p : Spec.Fips204.Params) (a : List UInt8) (s : Spec.Fips204.Signature)
    (ha : checked p a = some s) :
    a.length = p.sigBytes ∧ a.take p.lambdaBytes = s.cTilde ∧
    zFold p a p.l = some s.z ∧
    Spec.Fips204.hintBitUnpack p (a.drop (p.lambdaBytes + p.l*p.zPolyBytes)) = some s.h := by
  unfold checked at ha
  have hd := (Option.filter_eq_some_iff.mp ha).1
  unfold Spec.Fips204.decodeSig at hd
  split at hd
  · cases hd
  next hlen =>
    dsimp only at hd
    split at hd
    · cases hd
    next z hz =>
      split at hd
      · cases hd
      next h hh =>
        cases hd
        exact ⟨by omega, rfl, hz, hh⟩

theorem checked_strict (p : Spec.Fips204.Params) (hk : 0 < p.k)
    (a b : List UInt8) (s : Spec.Fips204.Signature)
    (ha : checked p a = some s) (hb : checked p b = some s) : a = b := by
  obtain ⟨hla,hca,hza,hha⟩ := accepted_parts p a s ha
  obtain ⟨hlb,hcb,hzb,hhb⟩ := accepted_parts p b s hb
  have hh := HintFacts.spec_strict p hk _ _ _ hha hhb
  have hc := hca.trans hcb.symm
  apply List.ext_getElem (hla.trans hlb.symm)
  intro i hia hib
  by_cases h : i < p.lambdaBytes
  · have he := congrArg (fun l => l[i]?) hc
    simpa [h, hia, hib] using he
  by_cases h' : i < p.lambdaBytes + p.l*p.zPolyBytes
  · have he := zFold_unique p a b _ _ hza hzb (i - p.lambdaBytes) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at he
    rw [getElem!_pos _ _ (by simpa using hia), getElem!_pos _ _ (by simpa using hib)] at he
    exact he
  · have he := congrArg (fun l => l[i - (p.lambdaBytes + p.l * p.zPolyBytes)]?) hh
    simp only [List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_lt h'),
      List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib, Option.some.injEq] at he
    exact he

end MlDsaGateA.DecodeStrict
