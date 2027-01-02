import Release.PublicKey
import Release.ExpandS

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204 MlDsaGateB.WitnessFast
open module_lattice.algebra ReleaseAdapters
namespace MlRelease.Codec
open Wire DecodeStrict Power KeyMath
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

def packed (w b : Nat) (p : Spec.Ntt.Poly) :=
  packPoly w (p.toList.map fun v => ((b : Int) - centeredModQ v).toNat)

def inRange (a b : Nat) (v : U32) :=
  v.val < 8380417 ∧ -(a : Int) ≤ centeredModQ v.val ∧ centeredModQ v.val ≤ (b : Int)

private theorem word_eq (w a b : Nat) (h : a+b < 2^w) (xs : List Int)
    (range : ∀ z ∈ xs, -(a : Int) ≤ z ∧ z ≤ (b : Int)) :
    xs.foldr (fun z acc => ((b : Int) - z).toNat + acc * 2^w) 0 =
      packNat w (xs.map fun z => ((b : Int) - z).toNat) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have hz := range z (by simp)
    rw [List.foldr_cons,List.map_cons,packNat,Nat.mod_eq_of_lt (by omega),
      ih (fun y hy => range y (by simp [hy])),Nat.mul_comm]

private theorem byte_list (v n : Nat) :
    ((List.range n).map (fun i => (⟨BitVec.ofNat 8 (v / 256^i)⟩ : U8))).map byte =
      natToBytesLE v n := by
  apply List.ext_getElem (by simp [nb_length])
  intro i hi hj
  have h := nb_get v n i (by simpa [nb_length] using hj)
  rw [List.getElem?_eq_getElem hj] at h
  rw [List.getElem_map,List.getElem_map,List.getElem_range,Option.some.inj h]
  apply UInt8.toNat_inj.mp
  change (BitVec.ofNat 8 (v / 256^i)).toNat = _
  rw [BitVec.toNat_ofNat];exact (Nat.mod_mod _ 256).symm

private theorem single (w a b : Nat) (n : Usize) (h : a+b < 2^w) (l : n.val = 32*w)
    (p : Polynomial) (hp : ∀ x ∈ p.val, inRange a b x) :
    ∃ out, packRow w a b n p = ok out ∧ wire out = packed w b (residues p) := by
  have e : p.val.map center = (residues p).toList.map centeredModQ := by
    rw [residues,List.toList_toArray,List.map_map]
    apply List.map_congr_left
    intro x hx
    have lt := (hp _ hx).1
    simp only [Function.comp_def,center,centeredModQ,Spec.Ntt.q,Nat.mod_eq_of_lt lt];rfl
  have range : ∀ z ∈ p.val.map center, -(a : Int) ≤ z ∧ z ≤ (b : Int) := by
    rw [e,residues,List.toList_toArray]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (hp x hx).2
  have test := (List.all_eq_true (p := fun z : Int => decide (-(a : Int) ≤ z ∧ z ≤ (b : Int)))).mpr
    (fun z hz => decide_eq_true (range z hz))
  unfold packRow
  dsimp only
  unfold center at test
  rw [ite_eq_left test]
  refine ⟨_,rfl,?_⟩
  rw [wire,Array.from_val,byte_list]
  have ew := word_eq w a b h _ range
  unfold center at ew
  rw [ew,l,packed,packPoly]
  unfold center at e
  rw [e,List.map_map];rfl

private theorem many (w a b : Nat) (n : Usize) (h : a+b < 2^w) (l : n.val = 32*w)
    (ps : List Polynomial) (hp : ∀ p ∈ ps, ∀ x ∈ p.val, inRange a b x) :
    ∃ rows, ps.mapM (packRow w a b n) = ok rows ∧ rows.length = ps.length ∧
      rows.map wire = ps.map fun p => packed w b (residues p) := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,hr,er⟩ := single w a b n h l x (hp _ (by simp))
    obtain ⟨rs,hs,ls,es⟩ := ih (fun p hp' => hp p (by simp [hp']))
    refine ⟨r::rs,?_,by simp [ls],by simp [er,es]⟩
    rw [List.mapM_cons,hr,bind_tc_ok,hs,bind_tc_ok];rfl

private theorem by_index {r : Usize} (x : Array Polynomial r) :
    (List.range r.val).map (fun j => (vectorView x)[j]!) = x.val.map residues := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have il : i < r.val := by simpa using hi
  rw [List.getElem_map,List.getElem_range,getElem!_pos _ i (by simp [vectorView,il])]
  simp only [vectorView,List.getElem_toArray,List.getElem_map]

theorem collect_refines {r : Usize} (w a b : Nat) (n m : Usize) (h : a+b < 2^w)
    (l : n.val = 32*w) (lm : m.val = r.val*n.val) (x : Array Polynomial r) (hx : All (inRange a b) x) :
    ∃ rows out, collectRows w a b n r ⟨x.to_slice,0⟩ = ok rows ∧
      Mono.ha_flatten rows = ok (out : Array U8 m) ∧
      wire out = (List.range r.val).flatMap fun j => packed w b (vectorView x)[j]! := by
  obtain ⟨rs,hr,lr,er⟩ := many w a b n h l x.val hx
  have len : rs.length = r.val := lr.trans x.property
  let rows := Array.from rs len
  have sz : (rows.val.map Array.val).flatten.length = m.val := by
    rw [List.length_flatten,List.map_map]
    have e : rows.val.map (List.length ∘ Array.val) = List.replicate rows.val.length n.val :=
      List.map_eq_replicate_iff.mpr (fun r _ => r.property)
    rw [e,List.sum_replicate,smul_eq_mul,rows.property,lm]
  refine ⟨rows,Array.from _ sz,?_,?_,?_⟩
  · simp only [collectRows,Array.val_to_slice,List.drop_zero,hr,bind_ok,dite_eq_left len];rfl
  · simp only [Mono.ha_flatten,dite_eq_left sz]
  · rw [wire,Array.from_val,List.map_flatten,List.map_map]
    change (rows.val.map wire).flatten = _
    rw [show rows.val = rs from Array.from_val _ _,er,List.flatMap_def]
    have e := congrArg (List.map (packed w b)) (by_index x)
    simp only [List.map_map,Function.comp_def] at e
    exact congrArg List.flatten e.symm

end MlRelease.Codec
