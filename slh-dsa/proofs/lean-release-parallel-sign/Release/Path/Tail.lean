import Release.Path.Subtree

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhSignRelease.Path
open Direct Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Auth := Array Node 9#usize
def siblingIndex (i j : U32) := i.wrapping_shr j ^^^ 1#u32

theorem sibling_index (i j : U32) (hi : i.val < 512) (hj : j.val < 9) :
    (siblingIndex i j).val = sibling (i.val / 2^j.val) ∧
    (siblingIndex i j).val < 2^(9-j.val) := by
  have e : (siblingIndex i j).val = i.val / 2^j.val ^^^ 1 := by
    change ((i.bv >>> (j.val % 32)) ^^^ 1#32).toNat = _
    rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow,UScalar.bv_toNat]
    rfl
  rw [e]
  refine ⟨Fors.xor_one _,Nat.xor_lt_two_pow ?_ ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact hi
  · exact Nat.one_lt_pow (by omega) (by decide)

variable (p : Site)

def expected (sk : Node) (pk : Bytes) (j : Nat) :=
  xmssNode shake_128s (Split.bytes sk) (sibling (p.leaf.val / 2^j)) j pk p.top

def correct (sk : Node) (pk : Bytes) (n : Nat) (v : Auth) :=
  ∀ j, j < n → ∀ hj : j < 9, Split.bytes (Fors.get v j hj) = expected p sk pk j

theorem upper_node (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (hi : p.leaf.val < 512) (j : U32) (lo : 3 ≤ j.val) (hj : j.val < 9) :
    ∃ x, xmss_node.default s sk (siblingIndex p.leaf j) j p.base = ok x ∧
      Split.bytes x = expected p sk pk j.val := by
  obtain ⟨e,b⟩ := sibling_index p.leaf j hi hj
  have leaves := Consecutive.leaves p s pk hs sk
  rw [xmss_node.default,Xmss.batch_height,bind_ok]
  unfold expected
  rw [← e]
  by_cases h : j.val = 3
  · have eq : j = 3#u32 := UScalar.eq_of_val_eq h
    subst j
    rw [ite_eq_left (by decide)]
    exact Xmss.subtree p s sk pk hs leaves _ b
  · rw [ite_eq_right (show ¬j ≤ 3#u32 by change ¬j.val ≤ 3;omega)]
    exact Xmss.bottom_up p s sk pk hs leaves _ _ (by omega) (by omega) b

theorem finish (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (hi : p.leaf.val < 512) (v : Auth) (hv : correct p sk pk 3 v) :
    ∃ out, xmss_auth_path.default_loop ⟨3#u32,9#u32⟩ s sk p.leaf p.base v = ok out ∧
      out.val.flatMap Split.bytes = xmssAuth shake_128s (Split.bytes sk) p.leaf.val pk p.top := by
  have go (n : Nat) (j : U32) (a : Auth) (hj : j.val+n = 9) (hl : 3 ≤ j.val)
      (ha : correct p sk pk j.val a) :
      ∃ out, xmss_auth_path.default_loop ⟨j,9#u32⟩ s sk p.leaf p.base a = ok out ∧
        correct p sk pk 9 out := by
    induction n generalizing j a with
    | zero =>
      refine ⟨a,?_,by rw [Nat.add_zero] at hj;rw [← hj];exact ha⟩
      unfold xmss_auth_path.default_loop
      rw [loop.eq_1];dsimp only
      rw [xmss_auth_path.default_loop.body,Mono.range_next_u32,
        ite_eq_right (show ¬j < 9#u32 by change ¬j.val < 9;omega),bind_pair,bind_ok]
    | succ n ih =>
      have lt : j.val < 9 := by omega
      obtain ⟨k,hk,ek,_⟩ := Fors.range32 j 9#u32 lt
      obtain ⟨x,hx,ex⟩ := upper_node p s sk pk hs hi j hl lt
      let w := a.set (UScalar.cast .Usize j) x
      have hw : correct p sk pk k.val w := by
        intro m hm hm'
        unfold w
        rw [Fors.get_set]
        split
        · subst m;exact ex
        · exact ha m (by omega) hm'
      obtain ⟨out,ho,eo⟩ := ih k w (by omega) (by omega) hw
      refine ⟨out,?_,eo⟩
      unfold xmss_auth_path.default_loop at ho ⊢
      rw [loop.eq_1];dsimp only
      rw [xmss_auth_path.default_loop.body,hk,bind_pair]
      dsimp only
      erw [lift,bind_ok,lift,bind_ok,hx,bind_ok,lift,bind_ok,Fors.edit a j lt,bind_pair,bind_ok]
      exact ho
  obtain ⟨out,ho,eo⟩ := go 6 3#u32 v rfl (by decide) hv
  exact ⟨out,ho,Fors.flat out Split.bytes (expected p sk pk) (fun i h => eo i h h)⟩

end SlhSignRelease.Path
