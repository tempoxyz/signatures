import Release.WideDot
import Release.Vector

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
namespace MlRelease65.Norm
open Wire DecodeStrict Wide
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def within (bound : Std.U32) (x : Elem) : Bool :=
  decide (- (bound.val : Int) < center x ∧ center x < (bound.val : Int))

def goodPoly (bound : Std.U32) (p : Polynomial) : Bool := p.val.all (within bound)
theorem sub_bit (x y : Std.U32) (hx : x.val < 2^31) (hy : y.val < 2^31) :
    (core.num.U32.wrapping_sub x y).val.testBit 31 = decide (x.val < y.val) := by
  have he : (core.num.U32.wrapping_sub x y).val = (2^32 - y.val + x.val) % 2^32 := by
    change (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  rw [he, Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by omega)

theorem sign_bit (x : Elem) (acc low high bound : Std.U32) (hx : x.val < 8380417)
    (hl : low.val + 1 = bound.val) (hh : high.val + bound.val = 8380418)
    (hb : bound.val ≤ 524288) :
    (acc ||| (core.num.U32.wrapping_sub low x &&& core.num.U32.wrapping_sub x high) : Std.U32).val.testBit 31 =
      (acc.val.testBit 31 || !within bound x) := by
  have hor (a b : Std.U32) : (a ||| b : Std.U32).val = a.val ||| b.val := BitVec.toNat_or a.bv b.bv
  have hand (a b : Std.U32) : (a &&& b : Std.U32).val = a.val &&& b.val := BitVec.toNat_and a.bv b.bv
  rw [hor, hand, Nat.testBit_or, Nat.testBit_and,
    sub_bit _ _ (by omega) (by omega), sub_bit _ _ (by omega) (by omega)]
  congr 1
  unfold within center
  split <;> rw [Bool.eq_iff_iff] <;> simp <;> omega


private def mask (low high x : U32) :=
  core.num.U32.wrapping_sub low x &&& core.num.U32.wrapping_sub x high

private theorem masks (p : Polynomial) (b upper : U32) :
    ∃ out, norm_reaches_array_inline_loop ⟨0#usize,256#usize⟩ p b upper
      (Array.repeat 256#usize 0#u32) = ok out ∧
      out.val = p.val.map (mask (U32.wrapping_sub b 1#u32) upper) := by
  let f := mask (U32.wrapping_sub b 1#u32) upper
  have aux : ∃ out, norm_reaches_array_inline_loop ⟨0#usize,256#usize⟩ p b upper
      (Array.repeat 256#usize 0#u32) = ok out ∧
      ∀ j hj, get out j hj = f (get p j hj) := by
    apply walk _ (fun i a => norm_reaches_array_inline_loop ⟨i,256#usize⟩ p b upper a)
      (fun j hj v => v = f (get p j hj))
    · intro i ei a
      unfold norm_reaches_array_inline_loop
      rw [loop.eq_1];simp [norm_reaches_array_inline_loop.body,range_next_ge i 256#usize (by simp [ei])]
    · intro i k hi a hn _
      refine ⟨_,?_,rfl⟩
      have step : norm_reaches_array_inline_loop.body p b upper ⟨i,256#usize⟩ a =
          ok (.cont (⟨k,256#usize⟩,a.set i (f (get p i.val hi)))) := by
        rw [norm_reaches_array_inline_loop.body,hn,Sponge.bind_pair]
        simp only [array_index_ok p i hi,lift,array_index_mut_ok a i hi,bind_ok];rfl
      unfold norm_reaches_array_inline_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,he,eg⟩ := aux
  refine ⟨out,he,?_⟩
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_map]
  exact eg j (by simpa using hj)

private theorem fold (xs : List Elem) (hc : ∀ x ∈ xs, x.val < 8380417)
    (acc low high bound : U32)
    (hl : low.val + 1 = bound.val) (hh : high.val + bound.val = 8380418)
    (hb : bound.val ≤ 524288) :
    ((xs.map (mask low high)).foldl (fun a b => a ||| b) acc).val.testBit 31 =
      (acc.val.testBit 31 || !(xs.all (within bound))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih (fun y hy => hc y (by simp [hy])),mask,
      sign_bit x acc low high bound (hc x (by simp)) hl hh hb]
    simp [Bool.or_assoc]

theorem poly_norm (p : Polynomial) (b : U32) (hb : 0 < b.val) (hu : b.val ≤ 524288)
    (hc : canonicalPoly p) :
    ∃ r, norm_reaches_array p b = ok r ∧ r.val.testBit 31 = !goodPoly b p := by
  let q := U32.wrapping_sub 8380417#u32 b
  let hi := U32.wrapping_add q 1#u32
  let lo := U32.wrapping_sub b 1#u32
  have eq : q.val = 8380417-b.val := wrapping_sub_val _ _ (by scalar_tac)
  have el : lo.val = b.val-1 := wrapping_sub_val _ _ hb
  have eh : hi.val = q.val+1 := by
    rw [show hi = _ from rfl,U32.wrapping_add_val_eq,UScalar.size_def,
      Nat.mod_eq_of_lt (by change q.val+1 < 2^32;omega)];rfl
  obtain ⟨out,he,ev⟩ := masks p b hi
  refine ⟨out.val.foldl (fun a x => a ||| x) 0#u32,?_,?_⟩
  · simp only [norm_reaches_array,has_avx512,has_avx2,bind_ok,Bool.false_eq_true,↓reduceIte,
      norm_reaches_array_inline,lift,BaseField.Insts.Module_latticeAlgebraField.Q,
      Mono.range_into_iter]
    apply bind_step he
    simp [Mono.identity_mut,core.slice.Slice.iter,core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.fold]
  · rw [ev,fold _ hc _ lo hi b (by omega) (by omega) hu,show (0#u32).val.testBit 31 = false by decide]
    rfl

private theorem norm_loop (xs : List Polynomial) (s : Slice Polynomial) (i : Nat)
    (hs : s.val.drop i = xs) (hc : ∀ x ∈ xs, canonicalPoly x) (b acc : U32)
    (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    ∃ r, norm_reaches_loop ⟨s,i⟩ b acc = ok r ∧
      r.val.testBit 31 = (acc.val.testBit 31 || !(xs.all (goodPoly b))) := by
  induction xs generalizing i acc with
  | nil =>
    refine ⟨acc,?_,by simp⟩
    unfold norm_reaches_loop
    rw [loop.eq_1];simp [norm_reaches_loop.body,iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn,hx⟩ := iter_cons s i x xs hs
    obtain ⟨v,hv,ev⟩ := poly_norm x b hb hu (hc x (by simp))
    have step : norm_reaches_loop.body b ⟨s,i⟩ acc =
        ok (cont (⟨s,i+1⟩,acc ||| v)) := by
      simp [norm_reaches_loop.body,hn,Mono.identity,hv,lift]
    obtain ⟨r,hr,er⟩ := ih (i+1) hx (fun y hy => hc y (by simp [hy])) (acc ||| v)
    refine ⟨r,?_,?_⟩
    · unfold norm_reaches_loop at hr ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hr
    · rw [er,show (acc ||| v : U32).val = acc.val ||| v.val from BitVec.toNat_or _ _,
        Nat.testBit_or,ev]
      simp [Bool.or_assoc]

theorem norm_refines (v : module_lattice.algebra.Vector) (b : U32)
    (hc : CanonicalVec v) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches v b = ok (!normLt (vectorView v) b.val) := by
  obtain ⟨r,he,ev⟩ := norm_loop v.val v.to_slice 0 (by simp) hc b 0#u32 hb hu
  obtain ⟨x,hx,ex⟩ := u32_shr_ok r (IScalar.hcast .U32 31#i32) (by decide)
  change x.val = r.val / 2^31 at ex
  have ht : decide (x = 1#u32) = r.val.testBit 31 := by
    have hr : r.val < 2^32 := by scalar_tac
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_decide.mpr
    constructor
    · intro h; have : x.val = 1 := by rw [h];rfl
      omega
    · intro h; apply UScalar.eq_of_val_eq; change x.val = 1;omega
  have hz : (0#u32).val.testBit 31 = false := by decide
  have eq : normLt (vectorView v) b.val = v.val.all (goodPoly b) := by
    simp only [normLt,vectorView,List.all_toArray,List.all_map,Function.comp_def,residues]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr';intro p
    apply forall_congr';intro hp
    unfold goodPoly
    rw [List.all_eq_true,List.all_eq_true]
    apply forall_congr';intro y
    apply forall_congr';intro hy
    have lt := hc p hp y hy
    simp only [centeredModQ,Spec.Ntt.q,Nat.mod_eq_of_lt lt,within,center]
    split <;> simp only [decide_eq_true_eq] <;> omega
  simp only [norm_reaches,Mono.ha_iter,core.slice.Slice.iter,Mono.identity,bind_ok,
    he,lift,hx,ht,ev,hz,Bool.false_or,eq]

private theorem norm_loopK (xs : List Polynomial) (s : Slice Polynomial) (i : Nat)
    (hs : s.val.drop i = xs) (hc : ∀ x ∈ xs, canonicalPoly x) (b acc : U32)
    (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    ∃ r, norm_reaches_1_loop ⟨s,i⟩ b acc = ok r ∧
      r.val.testBit 31 = (acc.val.testBit 31 || !(xs.all (goodPoly b))) := by
  induction xs generalizing i acc with
  | nil =>
    refine ⟨acc,?_,by simp⟩
    unfold norm_reaches_1_loop
    rw [loop.eq_1];simp [norm_reaches_1_loop.body,iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn,hx⟩ := iter_cons s i x xs hs
    obtain ⟨v,hv,ev⟩ := poly_norm x b hb hu (hc x (by simp))
    have step : norm_reaches_1_loop.body b ⟨s,i⟩ acc =
        ok (cont (⟨s,i+1⟩,acc ||| v)) := by
      simp [norm_reaches_1_loop.body,hn,Mono.identity,hv,lift]
    obtain ⟨r,hr,er⟩ := ih (i+1) hx (fun y hy => hc y (by simp [hy])) (acc ||| v)
    refine ⟨r,?_,?_⟩
    · unfold norm_reaches_1_loop at hr ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hr
    · rw [er,show (acc ||| v : U32).val = acc.val ||| v.val from BitVec.toNat_or _ _,
        Nat.testBit_or,ev]
      simp [Bool.or_assoc]

theorem norm_refinesK (v : module_lattice.algebra.Vector_1) (b : U32)
    (hc : CanonicalVec v) (hb : 0 < b.val) (hu : b.val ≤ 524288) :
    norm_reaches_1 v b = ok (!normLt (vectorView v) b.val) := by
  obtain ⟨r,he,ev⟩ := norm_loopK v.val v.to_slice 0 (by simp) hc b 0#u32 hb hu
  obtain ⟨x,hx,ex⟩ := u32_shr_ok r (IScalar.hcast .U32 31#i32) (by decide)
  change x.val = r.val / 2^31 at ex
  have ht : decide (x = 1#u32) = r.val.testBit 31 := by
    have hr : r.val < 2^32 := by scalar_tac
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_decide.mpr
    constructor
    · intro h; have : x.val = 1 := by rw [h];rfl
      omega
    · intro h; apply UScalar.eq_of_val_eq; change x.val = 1;omega
  have hz : (0#u32).val.testBit 31 = false := by decide
  have eq : normLt (vectorView v) b.val = v.val.all (goodPoly b) := by
    simp only [normLt,vectorView,List.all_toArray,List.all_map,Function.comp_def,residues]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr';intro p
    apply forall_congr';intro hp
    unfold goodPoly
    rw [List.all_eq_true,List.all_eq_true]
    apply forall_congr';intro y
    apply forall_congr';intro hy
    have lt := hc p hp y hy
    simp only [centeredModQ,Spec.Ntt.q,Nat.mod_eq_of_lt lt,within,center]
    split <;> simp only [decide_eq_true_eq] <;> omega
  simp only [norm_reaches_1,Mono.ha_iter,core.slice.Slice.iter,Mono.identity,bind_ok,
    he,lift,hx,ht,ev,hz,Bool.false_or,eq]

end MlRelease65.Norm
