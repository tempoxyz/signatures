import SlhDsaGateB.RefinesFips

/-! The portable backend has one lane. Its extracted FORS node evaluator
uses the recursive branch at every height, including above the batch cutoff. -/
namespace SlhDsaGateB
open Aeneas Aeneas.Std Result
open slh_dsa_gate_b slh_dsa.fors.ForsParams
open slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
open Spec.Fips205

set_option maxHeartbeats 1500000

structure ForsHashCorrect (c : Calls) (ht : slh_dsa.hashes.shake.Shake) (sk pk : Block) : Prop where
  prf : ∀ b, ∃ x, c.prf_sk ht sk b = ok x ∧
    bytes x = PRF shake_128s (bytes pk) (bytes sk) (forsPrfAddress b)
  leaf : ∀ b m, ∃ x, c.f ht b m = ok x ∧
    bytes x = F shake_128s (bytes pk) (forsAddress b) (bytes m)
  parent : ∀ b l r, ∃ x, c.h ht b l r = ok x ∧
    bytes x = H shake_128s (bytes pk) (forsAddress b) (bytes l ++ bytes r)

private theorem single_lane (ht : slh_dsa.hashes.shake.Shake) :
    batch_fors_subtrees ht = ok false := by
  unfold batch_fors_subtrees keccak.Keccak.with_backend
    slh_dsa.hashes.shake.batch_fors_subtrees.IsParallel.Insts.KeccakBackendsBackendClosure.call_once
    typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp

private theorem clone_fors_addr (a : slh_dsa.address.ForsTree) :
    slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone
  simp only [zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

private theorem node_bound (height node : U32) (hh : height.val ≤ 12)
    (hn : node.val < 14 * 2 ^ (12 - height.val)) :
    ∃ a b : U32, (12#u32 - height : Result U32) = ok a ∧
      (14#u32 <<< a : Result U32) = ok b ∧ node < b := by
  obtain ⟨a, ha, hva⟩ := of_wp (e := 12#u32 - height) (P := fun a => a.val = 12 - height.val) (by step; omega)
  have hp : 2 ^ a.val ≤ 4096 := Nat.pow_le_pow_right (by decide) (show a.val ≤ 12 by omega)
  obtain ⟨b, hb, hvb⟩ := of_wp (e := 14#u32 <<< a) (P := fun b => b.val = 14 * 2 ^ a.val) (by
    step as ⟨b, hb, _⟩
    rw [hb]
    simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega)
  exact ⟨a, b, ha, hb, show node.val < b.val from by rw [hvb, hva]; exact hn⟩

theorem fors_node_refines_fips (c : Calls) (ht : slh_dsa.hashes.shake.Shake)
    (sk pk : Block) (a : slh_dsa.address.ForsTree) (h : a.layer_adrs.val = 0#u32)
    (hc : ForsHashCorrect c ht sk pk) (node height : U32) (hh : height.val ≤ 12)
    (hn : node.val < 14 * 2 ^ (12 - height.val)) :
    ∃ root, fors_node.default c ht sk node height a = ok root ∧
      bytes root = forsNode shake_128s (bytes sk) node.val height.val (bytes pk) (forsAddress a) := by
  generalize he : height.val = z at *
  induction z generalizing node height with
  | zero =>
    have heq : height = 0#u32 := UScalar.eq_of_val_eq he
    subst height
    obtain ⟨u, v, hu, hv, hlt⟩ := node_bound 0#u32 node hh hn
    obtain ⟨key, hk, bk⟩ := fors_sk_gen_refines_fips c ht sk pk a node h hc.prf
    obtain ⟨out, ho, bo⟩ := hc.leaf { a with tree_height := ⟨0#u32⟩, tree_index := ⟨node⟩ } key
    refine ⟨out, ?_, ?_⟩
    · rw [fors_node.default.eq_1]
      unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
        typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U32
      simp only [massert, show (0#u32) ≤ 12#u32 by decide, hlt, decide_true, ↓reduceIte,
        bind_ok, hu, hv, fors_leaf.default, hk, clone_fors_addr, zerocopy.byteorder.U32BigEndian.set]
      exact ho
    · rw [bo, bk, forsNode]; rfl
  | succ z ih =>
    have hn' : node.val < 14 * 4096 :=
      lt_of_lt_of_le hn (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_right (by decide) (show 12 - (z + 1) ≤ 12 by omega)))
    have hchild : 2 * node.val + 1 < 14 * 2 ^ (12 - z) := by
      rw [show 12 - z = 12 - (z + 1) + 1 by omega, Nat.pow_succ]
      omega
    obtain ⟨u, v, hu, hv, hlt⟩ := node_bound height node (by omega) (by rw [he]; exact hn)
    obtain ⟨l, hl, hvl⟩ := of_wp (e := 2#u32 * node)
      (P := fun l => l.val = 2 * node.val) (by step; omega)
    obtain ⟨r, hr, hvr⟩ := of_wp (e := l + 1#u32)
      (P := fun r => r.val = 2 * node.val + 1) (by step; omega)
    obtain ⟨z', hz, hvz⟩ := of_wp (e := height - 1#u32)
      (P := fun u => u.val = z) (by step; omega)
    obtain ⟨left, hleft, bl⟩ := ih l z' hvz (by omega) (by omega)
    obtain ⟨right, hright, br⟩ := ih r z' hvz (by omega) (by omega)
    obtain ⟨root, ho, bo⟩ := hc.parent { a with tree_height := ⟨height⟩, tree_index := ⟨node⟩ } left right
    refine ⟨root, ?_, ?_⟩
    · rw [fors_node.default.eq_1]
      unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
        typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U32
      have ht0 : height ≤ 12#u32 := by scalar_tac
      have ht1 : height ≠ 0#u32 := by scalar_tac
      simp only [massert, ht0, hlt, decide_true, ↓reduceIte, bind_ok, hu, hv, ht1,
        single_lane, Bool.false_eq_true, hl, hz, hleft, hr, hright, clone_fors_addr,
        zerocopy.byteorder.U32BigEndian.set, ite_self]
      exact ho
    · rw [bo, bl, br, hvl, hvr, forsNode]
      simp only [forsAddress, he]

end SlhDsaGateB
