import Release.Level

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhKeygenRelease.Xmss
open Direct Batch Sponge
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

theorem lower_levels (s : Suite) (sk pk : Bytes) (hs : Prepared s pk) (node : U32) (hn : node.val < 64)
    (a0 : Array Node 8#usize) (b0 : Array Node 4#usize)
    (r0 : row sk pk (8*node.val) 0 8 a0) :
    ∃ out, xmss_subtree.default_loop ⟨1#u32,3#u32,false⟩ s node 3#u32 8#usize a0 b0 (treeAddr 0#u32) =
      ok out ∧ row sk pk node.val 3 1 out := by
  have e1 : (node.wrapping_shl 2#u32).val = 4*node.val := by
    change (node.bv <<< (2:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a1,b1,h1,r1⟩ := lower_step s sk pk hs node a0 b0 0#u32 1#u32 _ _
    (more 1#u32 2#u32 3#u32 (by decide) rfl) 0 rfl 4#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 2#u32) rfl (by omega)
    (by rw [e1,show 2 * (4 * node.val) = 8 * node.val by omega]; exact r0)
  rw [e1] at r1
  have e2 : (node.wrapping_shl 1#u32).val = 2*node.val := by
    change (node.bv <<< (1:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a2,b2,h2,r2⟩ := lower_step s sk pk hs node a1 b1 1#u32 2#u32 _ _
    (more 2#u32 3#u32 3#u32 (by decide) rfl) 1 rfl 2#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 1#u32) rfl (by omega)
    (by rw [e2,show 2 * (2 * node.val) = 4 * node.val by omega]; exact r1)
  rw [e2] at r2
  have e3 : (node.wrapping_shl 0#u32).val = 1*node.val := by
    change (node.bv <<< (0:Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a3,b3,h3,r3⟩ := lower_step s sk pk hs node a2 b2 2#u32 3#u32 _ _
    (last 3#u32) 2 rfl 1#usize (count_shift _ _ _ (by decide) rfl) (by decide)
    (node.wrapping_shl 0#u32) rfl (by omega)
    (by rw [e3,show 2 * (1 * node.val) = 2 * node.val by omega]; exact r2)
  rw [e3] at r3
  have done : xmss_subtree.default_loop.body s node 3#u32 8#usize ⟨3#u32,3#u32,true⟩ a3 b3 (treeAddr 3#u32) =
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

theorem upper_levels (s : Suite) (sk pk : Bytes) (hs : Prepared s pk)
    (a3 : Array Node 64#usize) (b3 : Array Node 32#usize)
    (r3 : row sk pk 0 3 64 a3) :
    ∃ out, xmss_node_bottom_up.default_loop1 ⟨4#u32,9#u32,false⟩ s 0#u32 9#u32 a3 b3 (treeAddr 0#u32) 64#usize =
      ok out ∧ row sk pk 0 9 1 out := by
  obtain ⟨a4,b4,h4,r4⟩ := upper_step s sk pk hs 64#usize a3 b3 0#u32 4#u32 _ _
    (more 4#u32 5#u32 9#u32 (by decide) rfl) 3 rfl 32#usize rfl (by decide)
    0#u32 rfl (by decide)
    r3
  obtain ⟨a5,b5,h5,r5⟩ := upper_step s sk pk hs 32#usize a4 b4 4#u32 5#u32 _ _
    (more 5#u32 6#u32 9#u32 (by decide) rfl) 4 rfl 16#usize rfl (by decide)
    0#u32 rfl (by decide)
    r4
  obtain ⟨a6,b6,h6,r6⟩ := upper_step s sk pk hs 16#usize a5 b5 5#u32 6#u32 _ _
    (more 6#u32 7#u32 9#u32 (by decide) rfl) 5 rfl 8#usize rfl (by decide)
    0#u32 rfl (by decide)
    r5
  obtain ⟨a7,b7,h7,r7⟩ := upper_step s sk pk hs 8#usize a6 b6 6#u32 7#u32 _ _
    (more 7#u32 8#u32 9#u32 (by decide) rfl) 6 rfl 4#usize rfl (by decide)
    0#u32 rfl (by decide)
    r6
  obtain ⟨a8,b8,h8,r8⟩ := upper_step s sk pk hs 4#usize a7 b7 7#u32 8#u32 _ _
    (more 8#u32 9#u32 9#u32 (by decide) rfl) 7 rfl 2#usize rfl (by decide)
    0#u32 rfl (by decide)
    r7
  obtain ⟨a9,b9,h9,r9⟩ := upper_step s sk pk hs 2#usize a8 b8 8#u32 9#u32 _ _
    (last 9#u32) 8 rfl 1#usize rfl (by decide)
    0#u32 rfl (by decide)
    r8
  have done : xmss_node_bottom_up.default_loop1.body s 0#u32 9#u32 ⟨9#u32,9#u32,true⟩ a9 b9 (treeAddr 9#u32) 1#usize =
      ok (.done a9) := by
    have hd := stop 9#u32
    unfold advance at hd
    rw [xmss_node_bottom_up.default_loop1.body,hd,bind_ok]; rfl
  refine ⟨a9,?_,r9⟩
  unfold xmss_node_bottom_up.default_loop1
  rw [loop.eq_1]; dsimp only; rw [h4,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h5,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h6,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h7,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h8,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [h9,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [done,bind_ok]

end SlhKeygenRelease.Xmss
