import Release.ForsNode
import Release.Indices
import Release.Base
import Release.Inputs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.fors.ForsParams.fors_sign
namespace SlhSignRelease.Fors
open Direct Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Forest := slh_dsa.fors.ForsSignature
abbrev Row := slh_dsa.fors.ForsMTSig
abbrev Indices := Array U16 14#usize
abbrev Tree := slh_dsa.address.ForsTree

theorem range32 (i n : U32) (h : i.val < n.val) :
    ∃ j : U32, Mono.range_next_u32 ⟨i,n⟩ = ok (some i,⟨j,n⟩) ∧
      j.val = i.val + 1 ∧ U32.wrapping_add i 1#u32 = j := by
  obtain ⟨j,hj,ej⟩ := success (r := i + 1#u32) (p := fun j : U32 => j.val = i.val+1)
    (by step; omega)
  refine ⟨j,?_,ej,?_⟩
  · rw [Mono.range_next_u32,ite_eq_left (show i < n from h),hj,bind_ok]
  · apply UScalar.eq_of_val_eq
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac),ej]; rfl

def get {α : Type} {n : Usize} (a : Array α n) (i : Nat) (hi : i < n.val) :=
  a.val[i]'(by rw [a.property]; exact hi)

theorem read {α : Type} {n : Usize} (a : Array α n) (i : U32) (hi : i.val < n.val) :
    Mono.ha_index_usize a (UScalar.cast .Usize i) = ok (get a i.val hi) := by
  rw [Mono.ha_index_usize,read_element _ _ (by rwa [index_cast])]
  simp only [get, index_cast]

theorem edit {α : Type} {n : Usize} (a : Array α n) (i : U32) (hi : i.val < n.val) :
    Mono.ha_index_mut_usize a (UScalar.cast .Usize i) =
      ok (get a i.val hi, a.set (UScalar.cast .Usize i)) := by
  rw [Mono.ha_index_mut_usize, Array.index_mut_usize]
  have h := read a i hi
  unfold Mono.ha_index_usize at h
  rw [h,bind_tc_ok]

theorem get_set {α : Type} {n : Usize} (a : Array α n) (i : U32) (x : α)
    (j : Nat) (hj : j < n.val) :
    get (a.set (UScalar.cast .Usize i) x) j hj = if j = i.val then x else get a j hj := by
  simp only [get,Array.set_val_eq,index_cast]
  split
  · subst j; rw [List.getElem_set_self]
  · rw [List.getElem_set_ne (by omega)]

def expected (sk : Node) (pk : Bytes) (a : Tree) (i idx j : Nat) :=
  forsNode shake_128s (Split.bytes sk) (i*2^(12-j) + sibling (idx / 2^j)) j pk (Address.tree a)

def pathOK (sk : Node) (pk : Bytes) (a : Tree) (i idx n : Nat) (r : Row) : Prop :=
  ∀ j, j < n → ∀ hj : j < 12, Split.bytes (get r.auth j hj) = expected sk pk a i idx j

theorem auth (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (ds : Indices) (i : U32) (hi : i.val < 14)
    (hd : (get ds i.val hi).val < 4096) (fs : Forest) :
    ∃ out, default_loop0_loop0 ⟨0#u32,12#u32⟩ s sk a fs ds i = ok out ∧
      (∀ k, ∀ hk : k < 14, k ≠ i.val → get out k hk = get fs k hk) ∧
      (get out i.val hi).sk = (get fs i.val hi).sk ∧
      pathOK sk pk a i.val (get ds i.val hi).val 12 (get out i.val hi) := by
  let d := get ds i.val hi
  let inv (n : Nat) (v : Forest) := (∀ k, ∀ hk : k < 14, k ≠ i.val → get v k hk = get fs k hk) ∧
    (get v i.val hi).sk = (get fs i.val hi).sk ∧ pathOK sk pk a i.val d.val n (get v i.val hi)
  have go (n : Nat) (j : U32) (v : Forest) (hj : j.val+n = 12) (hv : inv j.val v) :
      ∃ out, default_loop0_loop0 ⟨j,12#u32⟩ s sk a v ds i = ok out ∧ inv 12 out := by
    induction n generalizing j v with
    | zero =>
      refine ⟨v,?_,by rw [Nat.add_zero] at hj; rw [← hj]; exact hv⟩
      unfold default_loop0_loop0
      rw [loop.eq_1]; dsimp only
      rw [default_loop0_loop0.body, Mono.range_next_u32,
        ite_eq_right (show ¬j < 12#u32 by change ¬j.val < 12;omega), bind_pair, bind_ok]
    | succ n ih =>
      have lt : j.val < 12 := by omega
      obtain ⟨k,hk,ek,_⟩ := range32 j 12#u32 lt
      let q := U16.wrapping_shr d j ^^^ 1#u16
      let node := U32.wrapping_add (U32.wrapping_shl i (U32.wrapping_sub 12#u32 j))
        (core.convert.num.FromU32U16.from q)
      have en : node.val = i.val * 2^(12-j.val) + sibling (d.val / 2^j.val) :=
        (parent_index i hi d hd j lt).1
      obtain ⟨x,hx,ex⟩ := fors_node_refines_fips205 s sk pk hs a ha node j (by omega)
        (parent_index i hi d hd j lt).2
      rw [en] at ex
      let t := get v i.val hi
      let w := v.set (UScalar.cast .Usize i) {t with auth := t.auth.set (UScalar.cast .Usize j) x}
      have hw : inv k.val w := by
        unfold inv w
        rw [get_set,ite_eq_left rfl]
        refine ⟨?_,hv.2.1,?_⟩
        · intro u hu hne
          rw [get_set,ite_eq_right hne]; exact hv.1 u hu hne
        · intro u hu hu'
          dsimp only
          rw [get_set]
          split
          · subst u; exact ex
          · exact hv.2.2 u (by omega) hu'
      obtain ⟨out,ho,eo⟩ := ih k w (by omega) hw
      refine ⟨out,?_,eo⟩
      have body : default_loop0_loop0.body s sk a ds i ⟨j,12#u32⟩ v = ok (.cont (⟨k,12#u32⟩,w)) := by
        rw [default_loop0_loop0.body,hk,bind_pair]
        unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
        simp only [lift,bind_ok,read ds i hi]
        erw [hx,bind_ok,edit v i hi,bind_pair,edit t.auth j lt,bind_ok]
        rfl
      unfold default_loop0_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go 12 0#u32 fs rfl ⟨fun _ _ _ => rfl,rfl,fun j hj => by simp at hj⟩

end SlhSignRelease.Fors
