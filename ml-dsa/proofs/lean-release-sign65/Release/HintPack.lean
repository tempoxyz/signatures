import Release.Arithmetic
import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.hint HintMlDsa65
namespace MlRelease65.HintPack
open DecodeStrict Wire Sponge
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev Buf := Array U8 61#usize
def view (h : Hint) := (h.inner.val.map fun r => r.val.toArray).toArray
def columns (h : Hint) (i n : Nat) := (List.range n).filter fun j => ((view h)[i]!)[j]!
def positions (h : Hint) (i : Nat) := (List.range i).flatMap fun r => columns h r 256
def cuts (h : Hint) (i : Nat) := (List.range i).map fun r => (positions h (r+1)).length

private def pad (n : Nat) (xs : List Nat) : Bytes :=
  xs.map UInt8.ofNat ++ List.replicate (n-xs.length) 0

private theorem pad_length {n : Nat} {xs : List Nat} (h : xs.length ≤ n) :
    (pad n xs).length = n := by simp [pad,h]

private theorem put {n : Nat} {xs : List Nat} (h : xs.length < n) (k : Nat) :
    (pad n xs).set xs.length (UInt8.ofNat k) = pad n (xs ++ [k]) := by
  unfold pad
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self,
    show n-xs.length = n-(xs.length+1)+1 by omega,List.replicate_succ]
  simp

private theorem trunc (j : Usize) :
    ∃ b, U8.Insts.Module_latticeTruncateTruncateUsize.truncate j = ok b ∧
      byte b = UInt8.ofNat j.val := by
  unfold U8.Insts.Module_latticeTruncateTruncateUsize.truncate
  simp only [lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  apply UInt8.toNat_inj.mp
  change ((j.bv &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).bv).setWidth 8).toNat =
    j.val % 256
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,UScalar.bv_toNat,UScalar.bv_toNat,
    core.convert.num.FromUsizeU8.from_val_eq, show core.num.U8.MAX.val = 2^8-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]

private theorem range_prefix {i n : Nat} (h : i ≤ n) : List.range i <+: List.range n :=
  ⟨_, by rw [← List.range_add,Nat.add_sub_of_le h]⟩

private theorem step_pos (h : Hint) (i : Nat) :
    positions h (i+1) = positions h i ++ columns h i 256 := by
  simp [positions,List.range_succ]

private theorem bound (h : Hint) (i j : Nat) (hi : i < 6) (hj : j ≤ 256)
    (hw : (positions h 6).length ≤ 55) :
    (positions h i ++ columns h i j).length ≤ 55 := by
  have h1 : (positions h (i+1)).length ≤ (positions h 6).length :=
    ((range_prefix hi).flatMap _).length_le
  have h2 : (columns h i j).length ≤ (columns h i 256).length :=
    (List.IsPrefix.filter _ (range_prefix hj)).length_le
  rw [step_pos,List.length_append] at h1
  rw [List.length_append]; omega

private theorem lookup (h : Hint) (i j : Usize) (hi : i.val < 6) (hj : j.val < 256) :
    ((view h)[i.val]!)[j.val]! =
      ((h.inner.val[i.val]'(by simp;omega)).val[j.val]'(by simp;omega)) := by
  rw [getElem!_pos (view h) _ (by simp [view,hi])]
  simp only [view,List.getElem_toArray,List.getElem_map]
  rw [getElem!_pos _ _ (by simp;omega),List.getElem_toArray]

private theorem inner (h : Hint) (hw : (positions h 6).length ≤ 55)
    (i : Usize) (hi : i.val < 6) (rem : Nat) (j : Usize) (hj : j.val+rem = 256)
    (y : Buf) (idx : Usize)
    (hy : wire y = pad 55 (positions h i.val ++ columns h i.val j.val) ++ pad 6 (cuts h i.val))
    (he : idx.val = (positions h i.val ++ columns h i.val j.val).length) :
    ∃ z k, bit_pack_loop0_loop0 ⟨j,256#usize⟩ h y idx i = ok (h,z,k) ∧
      wire z = pad 55 (positions h (i.val+1)) ++ pad 6 (cuts h i.val) ∧
      k.val = (positions h (i.val+1)).length := by
  induction rem generalizing j y idx with
  | zero =>
    have endj : j.val = 256 := by omega
    rw [step_pos]
    rw [endj] at hy he
    refine ⟨y,idx,?_,hy,he⟩
    unfold bit_pack_loop0_loop0
    rw [loop.eq_1]; simp [bit_pack_loop0_loop0.body,range_next_ge j 256#usize (by simp [endj])]
  | succ rem ih =>
    have jl : j.val < 256 := by omega
    obtain ⟨j',hn,en⟩ := range_next_lt j 256#usize jl
    let ps := positions h i.val ++ columns h i.val j.val
    have step : positions h i.val ++ columns h i.val j'.val =
        if ((view h)[i.val]!)[j.val]! then ps ++ [j.val] else ps := by
      rw [en]
      simp only [columns,List.range_succ,List.filter_append,List.append_assoc,ps]
      by_cases e : ((view h)[i.val]!)[j.val]! = true <;> simp [e]
    have advance : ∃ y' idx',
        bit_pack_loop0_loop0.body i ⟨j,256#usize⟩ h y idx = ok (.cont (⟨j',256#usize⟩,h,y',idx')) ∧
        wire y' = pad 55 (positions h i.val ++ columns h i.val j'.val) ++ pad 6 (cuts h i.val) ∧
        idx'.val = (positions h i.val ++ columns h i.val j'.val).length := by
      have lim := bound h i.val j'.val hi (by omega) hw
      rw [step] at lim ⊢
      rw [bit_pack_loop0_loop0.body,hn,bind_pair]
      simp only [module_lattice.maybe_box.MaybeBox_2.Insts.CoreOpsDerefDeref.deref,bind_ok,
        ha_index_ok h.inner i hi,ha_index_ok (h.inner.val[i.val]'(by simp;omega)) j jl,← lookup h i j hi jl]
      cases e : ((view h)[i.val]!)[j.val]! with
      | false => exact ⟨y,idx,rfl,hy,he⟩
      | true =>
        simp [e] at lim
        simp only [↓reduceIte]
        have hl : ps.length < 55 := by omega
        have eq : idx.val = ps.length := he
        obtain ⟨b,hb,eb⟩ := trunc j
        obtain ⟨k,hk,ek⟩ := wrapping_add_ok idx 1#usize (by scalar_tac)
        refine ⟨y.set idx b,k,?_,?_,?_⟩
        · rw [hb,bind_ok,ha_index_mut_ok _ _ (by change idx.val < 61;omega),bind_ok]
          simp only [lift,bind_ok,hk]
          rfl
        · change wire (y.set idx b) = pad 55 (ps ++ [j.val]) ++ _
          rw [wire,Array.set_val_eq,List.map_set,← wire,hy,eq,eb]
          rw [List.set_append_left _ _ (by rw [pad_length hl.le]; exact hl),put hl]
        · simp [ek,eq]
    obtain ⟨y',idx',hs,hy',he'⟩ := advance
    obtain ⟨z,k,hr,hz,hk⟩ := ih j' (by omega) y' idx' hy' he'
    refine ⟨z,k,?_,hz,hk⟩
    unfold bit_pack_loop0_loop0 at hr ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hr

private theorem outer (h : Hint) (hw : (positions h 6).length ≤ 55)
    (rem : Nat) (i : U8) (hi : i.val+rem = 6) (y : Buf) (idx : Usize)
    (hy : wire y = pad 55 (positions h i.val) ++ pad 6 (cuts h i.val))
    (he : idx.val = (positions h i.val).length) :
    ∃ z, bit_pack_loop0 ⟨i,6#u8⟩ h y idx 55#usize = ok z ∧
      wire z = pad 55 (positions h 6) ++ pad 6 (cuts h 6) := by
  induction rem generalizing i y idx with
  | zero =>
    have ei : i.val = 6 := by omega
    rw [ei] at hy
    refine ⟨y,?_,hy⟩
    unfold bit_pack_loop0
    rw [loop.eq_1]
    simp [bit_pack_loop0.body,Mono.range_next_u8,show ¬ i < 6#u8 by change ¬ i.val < 6;omega]
  | succ rem ih =>
    have il : i.val < 6 := by omega
    obtain ⟨j,hj,ej⟩ : ∃ j : U8, Mono.range_next_u8 ⟨i,6#u8⟩ =
        ok (some i,⟨j,6#u8⟩) ∧ j.val = i.val+1 := by
      have h := UScalar.tryMkOpt_eq .U8 (i.val+1)
      cases e : UScalar.tryMkOpt .U8 (i.val+1) with
      | none => rw [e] at h;exfalso;apply h;unfold UScalar.inBounds;scalar_tac
      | some j =>
        rw [e] at h
        have ha : (i + 1#u8 : Result U8) = ok j := by
          change UScalar.tryMk .U8 (i.val+1) = _
          rw [UScalar.tryMk,e];rfl
        refine ⟨j,?_,h.1⟩
        simp [Mono.range_next_u8,show i < 6#u8 from il,ha]
    let a := core.convert.num.FromUsizeU8.from i
    have ea : a.val = i.val := cast_byte i
    obtain ⟨z,k,hz,ez,ek⟩ := inner h hw a (by omega) 256 0#usize rfl y idx
      (by simpa [columns,ea] using hy) (by simpa [columns,ea] using he)
    rw [ea] at ez ek
    obtain ⟨b,hb,eb⟩ := trunc k
    obtain ⟨o,ho,eo⟩ := wrapping_add_ok 55#usize a (by scalar_tac)
    change o.val = 55+a.val at eo
    have step : bit_pack_loop0.body 55#usize ⟨i,6#u8⟩ h y idx =
        ok (.cont (⟨j,6#u8⟩,h,z.set o b,k)) := by
      have into : Mono.into i = ok a := rfl
      rw [bit_pack_loop0.body,hj,bind_pair]
      simp only [into,bind_ok,Mono.range_into_iter,hz,lift,ho]
      apply bind_step hb
      apply bind_step (ha_index_mut_ok z o (by change o.val < 61;omega));rfl
    have epos : (positions h (i.val+1)).length ≤ 55 :=
      le_trans ((range_prefix il).flatMap _).length_le hw
    have ec : (cuts h i.val).length = i.val := by simp [cuts]
    have hy' : wire (z.set o b) = pad 55 (positions h j.val) ++ pad 6 (cuts h j.val) := by
      have cs : cuts h j.val = cuts h i.val ++ [k.val] := by
        rw [ej,ek];simp [cuts,List.range_succ]
      rw [wire,Array.set_val_eq,List.map_set,← wire,ez,eb,cs,ej,
        List.set_append_right _ _ (by rw [pad_length epos];omega),pad_length epos,
        show o.val - 55 = (cuts h i.val).length by omega,put (by omega)]
    obtain ⟨out,hr,er⟩ := ih j (by omega) (z.set o b) k hy' (by rw [ej];exact ek)
    refine ⟨out,?_,er⟩
    unfold bit_pack_loop0 at hr ⊢
    rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hr

theorem bit_pack_refines (h : Hint) (hw : (positions h 6).length ≤ 55) :
    ∃ out, bit_pack h = ok out ∧ wire out = hintBitPack mlDsa65 (view h) := by
  let y := Array.repeat 61#usize 0#u8
  have init : (Mono.ha_default : Result Buf) = ok y := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 61#usize x)) = _
    rw [bind_ok]
  have z : wire y = pad 55 (positions h 0) ++ pad 6 (cuts h 0) := by
    simp only [y,wire,Array.repeat_val,List.map_replicate]
    exact List.replicate_add 55 6 (0 : UInt8)
  obtain ⟨out,ho,eo⟩ := outer h hw 6 0#u8 rfl y 0#usize z rfl
  refine ⟨out,?_,?_⟩
  · rw [bit_pack,init,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U8,
      typenum.uint.UInt_88.Insts.TypenumMarker_traitsUnsigned.USIZE]
    exact ho
  · rw [eo]
    have ec : (cuts h 6).length = 6 := by simp [cuts]
    rw [pad,pad,ec,Nat.sub_self,List.replicate_zero,List.append_nil]
    rfl

end MlRelease65.HintPack
