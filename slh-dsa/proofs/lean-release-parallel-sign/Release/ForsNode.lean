import Release.Leaf
import Release.Prf

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.fors.ForsParams
namespace SlhSignRelease
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem clone_fors (a : slh_dsa.address.ForsTree) :
    slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone
  simp only [zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

theorem fors_sk_gen_refines (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed)
    (a : slh_dsa.address.ForsTree) (ha : a.layer_adrs.val = 0#u32) (i : U32) :
    ∃ x, fors_sk_gen.default s sk a i = ok x ∧
      x.val.map Wire.byte = forsSkGen shake_128s (sk.val.map Wire.byte) seed (Address.tree a) i.val := by
  let b : slh_dsa.address.ForsPrf :=
    ⟨⟨0#u32⟩,a.tree_adrs_high,a.tree_adrs_low,⟨6#u32⟩,a.key_pair_adrs,⟨0#u32⟩,⟨i⟩⟩
  obtain ⟨x,hx,ex⟩ := prf_sk_refines s b sk seed hs
  refine ⟨x,?_,?_⟩
  · simp only [fors_sk_gen.default, slh_dsa.address.ForsTree.prf_adrs,
      slh_dsa.address.ForsPrf.Insts.Slh_dsaAddressAddress.TYPE_CONST,
      U32.Insts.CoreConvertIntoU32BigEndian.into, zerocopy.byteorder.U32BigEndian.set, bind_ok]
    exact hx
  · rw [ex]
    simp only [b, Address.prf, forsSkGen, Address.tree, Adrs.setTypeAndClear, ha]
    rfl

theorem fors_leaf_refines (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed)
    (a : slh_dsa.address.ForsTree) (ha : a.layer_adrs.val = 0#u32) (i : U32) :
    ∃ x, fors_leaf.default s sk i a = ok x ∧
      x.val.map Wire.byte = forsNode shake_128s (sk.val.map Wire.byte) i.val 0 seed (Address.tree a) := by
  obtain ⟨k,hk,ek⟩ := fors_sk_gen_refines s sk seed hs a ha i
  obtain ⟨x,hx,ex⟩ := f_refines s { a with tree_height := ⟨0#u32⟩, tree_index := ⟨i⟩ } k seed hs
  refine ⟨x,?_,?_⟩
  · simp only [fors_leaf.default, hk, clone_fors, zerocopy.byteorder.U32BigEndian.set, bind_ok]
    exact hx
  · rw [ex,ek,forsNode]; rfl

/-- The one-lane backend recurses for both sides of the batching cutoff. -/
theorem fors_node_refines_fips205 (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed)
    (a : slh_dsa.address.ForsTree) (ha : a.layer_adrs.val = 0#u32) (i z : U32)
    (hz : z.val ≤ 12) (hi : i.val < 14 * 2 ^ (12 - z.val)) :
    ∃ x, fors_node.default s sk i z a = ok x ∧
      x.val.map Wire.byte = forsNode shake_128s (sk.val.map Wire.byte) i.val z.val seed (Address.tree a) := by
  generalize he : z.val = n at *
  induction n generalizing z i with
  | zero =>
    have h : z = 0#u32 := UScalar.eq_of_val_eq he
    rw [h, fors_node.default.eq_1, ite_eq_left rfl]
    exact fors_leaf_refines s sk seed hs a ha i
  | succ n ih =>
    have hn : z ≠ 0#u32 := by intro eq; rw [eq] at he; simp at he
    have hb : i.val < 14 * 4096 :=
      lt_of_lt_of_le hi (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_right (by decide)
        (show 12 - (n+1) ≤ 12 by omega)))
    have hi' : 2 * i.val + 1 < 14 * 2 ^ (12 - n) := by
      rw [show 12 - n = 12 - (n+1) + 1 by omega, Nat.pow_succ]
      omega
    let l := U32.wrapping_mul 2#u32 i
    let r := U32.wrapping_add l 1#u32
    let p := U32.wrapping_sub z 1#u32
    have el : l.val = 2 * i.val := by
      simp only [l, U32.wrapping_mul_val_eq, UScalar.size_def]
      change (2 * i.val) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    have er : r.val = 2 * i.val + 1 := by
      simp only [r, U32.wrapping_add_val_eq, UScalar.size_def, el]
      change (2 * i.val + 1) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    have ep : p.val = n := by
      simp [p, UScalar.size_def, he]
      omega
    obtain ⟨x,hx,ex⟩ := ih l p ep (by omega) (by omega)
    obtain ⟨y,hy,ey⟩ := ih r p ep (by omega) (by omega)
    obtain ⟨out,ho,eo⟩ := h_refines s { a with tree_height := ⟨z⟩, tree_index := ⟨i⟩ } x y seed hs
    refine ⟨out,?_,?_⟩
    · rw [fors_node.default.eq_1, ite_eq_right hn]
      simp only [single_lane, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, hx, hy, clone_fors,
        zerocopy.byteorder.U32BigEndian.set, ho, l, p, r, ite_self]
    · rw [eo, ex, ey, el, er, forsNode]
      simp only [Address.tree, he]

end SlhSignRelease
