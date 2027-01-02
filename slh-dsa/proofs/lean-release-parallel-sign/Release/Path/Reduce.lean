import Release.Path.Level

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhSignRelease.Path.Xmss
open Direct SlhSignRelease.Path.Batch Sponge
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

variable (p : Site)

theorem lower_levels (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (node : U32) (hn : node.val < 64)
    (a0 : Array Node 8#usize) (b0 : Array Node 4#usize)
    (r0 : row p sk pk (8*node.val) 0 8 a0) :
    ∃ out, xmss_subtree.default_loop ⟨1#u32,3#u32,false⟩ s node 3#u32 8#usize a0 b0 (treeAddr p 0#u32) =
      ok out ∧ row p sk pk node.val 3 1 out := by
  have e1 : (node.wrapping_shl 2#u32).val = 4*node.val := by
    change (node.bv <<< (2:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a1,b1,h1,r1⟩ := lower_step p s sk pk hs node a0 b0 0#u32 1#u32 _ _
    (more 1#u32 2#u32 3#u32 (by decide) rfl) 0 rfl 4#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 2#u32) rfl (by omega)
    (by rw [e1,show 2 * (4 * node.val) = 8 * node.val by omega]; exact r0)
  rw [e1] at r1
  have e2 : (node.wrapping_shl 1#u32).val = 2*node.val := by
    change (node.bv <<< (1:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a2,b2,h2,r2⟩ := lower_step p s sk pk hs node a1 b1 1#u32 2#u32 _ _
    (more 2#u32 3#u32 3#u32 (by decide) rfl) 1 rfl 2#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 1#u32) rfl (by omega)
    (by rw [e2,show 2 * (2 * node.val) = 4 * node.val by omega]; exact r1)
  rw [e2] at r2
  have e3 : (node.wrapping_shl 0#u32).val = 1*node.val := by
    change (node.bv <<< (0:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a3,b3,h3,r3⟩ := lower_step p s sk pk hs node a2 b2 2#u32 3#u32 _ _
    (last 3#u32) 2 rfl 1#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 0#u32) rfl (by omega)
    (by rw [e3,show 2 * (1 * node.val) = 2 * node.val by omega]; exact r2)
  rw [e3] at r3
  have done : xmss_subtree.default_loop.body s node 3#u32 8#usize ⟨3#u32,3#u32,true⟩ a3 b3 (treeAddr p 3#u32) =
      ok (.done a3) := by
    have hd := stop 3#u32
    unfold advance at hd
    rw [xmss_subtree.default_loop.body,hd,bind_ok]; rfl
  refine ⟨a3,?_,by rw [one_mul] at r3; exact r3⟩
  unfold xmss_subtree.default_loop
  rw [loop.eq_1]; dsimp only; rw [h1,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h2,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h3,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [done,bind_ok]


theorem shift_index (node d : U32) (hd : d.val ≤ 8) (hn : 2^d.val * node.val ≤ 512) :
    (node.wrapping_shl d).val = 2^d.val * node.val := by
  change (node.bv <<< (d.val % 32)).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (show d.val < 32 by omega),Nat.shiftLeft_eq,
    UScalar.bv_toNat,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)]

/-- After the first three levels, a row with 2^d entries starts at
    2^d times the requested node. Each pass halves both quantities. -/
theorem upper_levels (s : Suite) (sk pk : Bytes) (hs : Prepared s pk)
    (node height : U32) (hh : height.val ≤ 8)
    (d z : Nat) (hz : z + d = height.val) (hd : d ≤ 5)
    (hn : 2^d * node.val + 2^d ≤ 64)
    (a : Array Node 64#usize) (b : Array Node 32#usize)
    (prev : Usize) (hp : prev.val = 2^d)
    (it : Levels) (hit : if d = 0 then it = ⟨height,height,true⟩ else
      ∃ l : U32, l.val = z+1 ∧ it = ⟨l,height,false⟩)
    (prevLevel : U32) (hr : row p sk pk (2^d * node.val) z (2^d) a) :
    ∃ out, xmss_node_bottom_up.default_loop1 it s node height a b (treeAddr p prevLevel) prev =
      ok out ∧ row p sk pk node.val height.val 1 out := by
  induction d generalizing a b z it prev prevLevel with
  | zero =>
    simp only [↓reduceIte] at hit
    subst it
    refine ⟨a,?_,by simpa [← hz] using hr⟩
    have hd := stop height
    unfold advance at hd
    unfold xmss_node_bottom_up.default_loop1
    rw [loop.eq_1]; dsimp only
    rw [xmss_node_bottom_up.default_loop1.body,hd,bind_pair,bind_ok]
  | succ d ih =>
    rw [ite_eq_right (by omega)] at hit
    obtain ⟨l,hl,rfl⟩ := hit
    have cont : ∃ it', advance ⟨l,height,false⟩ = ok (some l,it') ∧
        (if d = 0 then it' = ⟨height,height,true⟩ else
          ∃ k : U32, k.val = z+1+1 ∧ it' = ⟨k,height,false⟩) := by
      by_cases h : d = 0
      · have e : l = height := UScalar.eq_of_val_eq (by omega)
        rw [e]
        exact ⟨_,last height,by simp [h]⟩
      · obtain ⟨k,_,ek,_⟩ := Fors.range32 l height (by omega)
        exact ⟨_,more l k height (by omega) ek,by rw [ite_eq_right h];exact ⟨k,by omega,rfl⟩⟩
    obtain ⟨it',ha,hi⟩ := cont
    have eh : (height.wrapping_sub l).val = d := by simp [UScalar.size_def];omega
    let first := node.wrapping_shl (height.wrapping_sub l)
    rw [pow_succ',Nat.mul_assoc] at hn hr
    rw [pow_succ'] at hp
    have ef : first.val = 2^d * node.val := by
      unfold first
      rw [shift_index _ _ (by omega) (by rw [eh];omega),eh]
    obtain ⟨n,hc,en⟩ := success (r := prev / 2#usize) (p := fun n : Usize => n.val = 2^d)
      (by step;omega)
    obtain ⟨a',b',body,hr'⟩ := upper_step p s sk pk hs node height prev a b prevLevel l _ _
      ha z hl n hc (by omega) first rfl (by omega) (by rw [ef,en];exact hr)
    rw [ef,en] at hr'
    obtain ⟨out,ho,eo⟩ := ih (z+1) (by omega) (by omega) (by omega) a' b' n en it' hi l hr'
    refine ⟨out,?_,eo⟩
    unfold xmss_node_bottom_up.default_loop1 at ho ⊢
    rw [loop.eq_1];dsimp only;rw [body,bind_ok];exact ho

end SlhSignRelease.Path.Xmss
