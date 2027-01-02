import Release.Auth

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.fors.ForsParams.fors_sign
namespace SlhSignRelease.Fors
open Direct Sponge
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def encoded (t : Row) := Split.bytes t.sk ++ t.auth.val.flatMap Split.bytes

theorem flat {α : Type} {n : Usize} (a : Array α n) (f : α → Bytes) (g : Nat → Bytes)
    (h : ∀ i, ∀ hi : i < n.val, f (get a i hi) = g i) :
    a.val.flatMap f = (List.range n.val).flatMap g := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  exact h i (by simpa using hi)

def target (sk : Node) (pk : Bytes) (a : Tree) (i d : Nat) :=
  forsSkGen shake_128s (Split.bytes sk) pk (Address.tree a) (i*4096+d) ++
    forsAuth shake_128s (Split.bytes sk) i d pk (Address.tree a)

theorem step_row (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (ds : Indices) (i : U32) (hi : i.val < 14)
    (hd : (get ds i.val hi).val < 4096) (fs : Forest) :
    ∃ (j : U32) (out : Forest), default_loop0.body s sk a ds ⟨i,14#u32⟩ fs =
      ok (.cont (⟨j,14#u32⟩,out)) ∧ j.val = i.val+1 ∧
      (∀ k, ∀ hk : k < 14, k ≠ i.val → get out k hk = get fs k hk) ∧
      encoded (get out i.val hi) = target sk pk a i.val (get ds i.val hi).val := by
  obtain ⟨j,hj,ej,_⟩ := range32 i 14#u32 hi
  let d := get ds i.val hi
  let v := U32.wrapping_shl i 12#u32
  let u := core.convert.num.FromU32U16.from d
  have ev : v.val = i.val * 4096 := by
    change (i.bv <<< 12).toNat = _
    rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by change i.val * 4096 < 2^32;omega)]
  have eu : u.val = d.val := core.convert.num.FromU32U16.from_val_eq _
  have en : (U32.wrapping_add v u).val = i.val*4096 + d.val := by
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac),ev,eu]
  obtain ⟨x,hx,ex⟩ := fors_sk_gen_refines s sk pk hs a ha (U32.wrapping_add v u)
  rw [en] at ex
  let t := get fs i.val hi
  let fs' := fs.set (UScalar.cast .Usize i) {t with sk := x}
  obtain ⟨out,ho,keep,secret,path⟩ := auth s sk pk hs a ha ds i hi hd fs'
  refine ⟨j,out,?_,ej,?_,?_⟩
  · rw [default_loop0.body,hj,bind_pair]
    unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
    simp only [lift,bind_ok,read ds i hi]
    erw [hx,bind_ok,edit fs i hi,bind_pair,Mono.range_into_iter,bind_ok,ho,bind_ok]
  · intro k hk hne
    rw [keep k hk hne,get_set,ite_eq_right hne]
  · unfold fs' at secret
    rw [get_set,ite_eq_left rfl] at secret
    unfold encoded target
    rw [secret]
    apply congrArg₂ List.append
    · exact ex
    · exact flat _ _ (expected sk pk a i.val d.val) (fun k hk => path k hk hk)

theorem sign_rows (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (ds : Indices)
    (hd : ∀ i, ∀ hi : i < 14, (get ds i hi).val < 4096) (fs : Forest) :
    ∃ out, default_loop0 ⟨0#u32,14#u32⟩ s sk a fs ds = ok out ∧
      ∀ i, ∀ hi : i < 14, encoded (get out i hi) = target sk pk a i (get ds i hi).val := by
  let inv (n : Nat) (v : Forest) := ∀ i, ∀ hi : i < 14, i < n →
    encoded (get v i hi) = target sk pk a i (get ds i hi).val
  have go (n : Nat) (i : U32) (v : Forest) (hi : i.val+n = 14) (hv : inv i.val v) :
      ∃ out, default_loop0 ⟨i,14#u32⟩ s sk a v ds = ok out ∧ inv 14 out := by
    induction n generalizing i v with
    | zero =>
      refine ⟨v,?_,by rw [Nat.add_zero] at hi; rw [← hi]; exact hv⟩
      unfold default_loop0
      rw [loop.eq_1]; dsimp only
      rw [default_loop0.body,Mono.range_next_u32,
        ite_eq_right (show ¬i < 14#u32 by change ¬i.val < 14;omega),bind_pair,bind_ok]
    | succ n ih =>
      obtain ⟨j,w,hw,ej,keep,eq⟩ := step_row s sk pk hs a ha ds i (by omega) (hd _ _) v
      have ew : inv j.val w := by
        intro k hk hlt
        by_cases h : k = i.val
        · subst k; exact eq
        · rw [keep k hk h]; exact hv k hk (by omega)
      obtain ⟨out,ho,eo⟩ := ih j w (by omega) ew
      refine ⟨out,?_,eo⟩
      unfold default_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [hw,bind_ok]; exact ho
  obtain ⟨out,ho,eo⟩ := go 14 0#u32 fs rfl (fun _ _ h => by simp at h)
  exact ⟨out,ho,fun i hi => eo i hi hi⟩

end SlhSignRelease.Fors

namespace SlhSignRelease
open Direct Fors
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem fors_sign_refines_fips205 (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (md : Array U8 21#usize) :
    ∃ fs, slh_dsa.fors.ForsParams.fors_sign.default s md sk a = ok fs ∧
      forsBytes fs = forsSign shake_128s (Split.bytes md) (Split.bytes sk) pk (Address.tree a) := by
  obtain ⟨ds,hds,eds⟩ := Digits.fors_digits md.to_slice (by simp)
  let digs := base2b (Split.bytes md) 12 14
  simp only [Wire.bytes,Array.val_to_slice] at eds
  change ds.val.map UScalar.val = digs at eds
  have eq (i : Nat) (hi : i < 14) : digs[i]! = (get ds i hi).val := by
    rw [← eds,List.getElem!_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem (by simp;omega : i < ds.val.length)]; rfl
  have hd (i : Nat) (hi : i < 14) : (get ds i hi).val < 4096 := by
    apply base2b_lt (Split.bytes md) 12 14
    change _ ∈ digs
    rw [← eds]
    exact List.mem_map_of_mem (List.getElem_mem _)
  let blank : Row := ⟨Array.repeat 16#usize 0#u8,Array.repeat 12#usize (Array.repeat 16#usize 0#u8)⟩
  let fs := Array.repeat 14#usize blank
  have init : slh_dsa.fors.ForsSignature.Insts.CoreDefaultDefault.default = ok fs := by
    simp [slh_dsa.fors.ForsSignature.Insts.CoreDefaultDefault.default,
      slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,fs,blank]
  obtain ⟨out,ho,eo⟩ := sign_rows s sk pk hs a ha ds hd fs
  refine ⟨out,?_,?_⟩
  · rw [slh_dsa.fors.ForsParams.fors_sign.default,init,bind_ok,Mono.ha_as_slice,bind_ok,
      hds,bind_ok,Mono.range_into_iter,bind_ok]
    unfold typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U32
    exact ho
  · apply flat out encoded (fun i => target sk pk a i digs[i]!)
    intro i hi
    rw [eq i hi]; exact eo i hi

end SlhSignRelease
