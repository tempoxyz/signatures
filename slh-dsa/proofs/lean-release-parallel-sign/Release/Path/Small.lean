import Release.Path.Tail
import Release.Path.Triple
import Release.Path.IndexedLeaves

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
open slh_dsa_gate_b.slh_dsa.wots.WotsParams
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease.Path
open Direct Sponge
open SlhSignRelease.Path.Xmss (treeAddr empty)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def leafKeys (a b c : U32) : Slice U32 :=
  let x := b.wrapping_shl 1#u32
  let y := c.wrapping_shl 2#u32
  (Array.make 7#usize [a,x,x.wrapping_add 1#u32,y,y.wrapping_add 1#u32,
    y.wrapping_add 2#u32,y.wrapping_add 3#u32]).to_slice

def parentKeys (b c : U32) : Array U32 3#usize :=
  let y := c.wrapping_shl 1#u32
  Array.make 3#usize [b,y,y.wrapping_add 1#u32]

def takeNodes (n : Usize) (s : Slice Node) := Array.from_slice (empty n) s

theorem slot {n : Usize} (s : Slice Node) (h : s.val.length = n.val) (i : Nat) (hi : i < n.val) :
    Fors.get (takeNodes n s) i hi = s.val[i]'(by omega) := by
  simp only [Fors.get,takeNodes,Array.from_slice_val _ _ h]

theorem small_add (x y : U32) (h : x.val + y.val < 1024) :
    (x.wrapping_add y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]

/-- Positions 1 through 6 form the three adjacent pairs at level one. -/
theorem pair_indices (a b c : U32) (hb : b.val < 256) (hc : c.val < 128)
    (v : Array Node 7#usize) (j : Nat) (hj : j < 3) :
    let idx := Triple.index ⟨parentKeys b c,v⟩ j
    Indexed.Batch.key (leafKeys a b c) (1+2*j) = 2*idx ∧
    Indexed.Batch.key (leafKeys a b c) (2+2*j) = 2*idx+1 := by
  have e1 : (b.wrapping_shl 1#u32).val = 2*b.val :=
    Xmss.shift_index _ _ (by decide) (by change 2*b.val ≤ 512;omega)
  have e2 : (c.wrapping_shl 2#u32).val = 4*c.val :=
    Xmss.shift_index _ _ (by decide) (by change 4*c.val ≤ 512;omega)
  have e3 : (c.wrapping_shl 1#u32).val = 2*c.val :=
    Xmss.shift_index _ _ (by decide) (by change 2*c.val ≤ 512;omega)
  have u := small_add (b.wrapping_shl 1#u32) 1#u32 (by simp only [e1];scalar_tac)
  have w := small_add (c.wrapping_shl 1#u32) 1#u32 (by simp only [e3];scalar_tac)
  have x := small_add (c.wrapping_shl 2#u32) 1#u32 (by simp only [e2];scalar_tac)
  have y := small_add (c.wrapping_shl 2#u32) 2#u32 (by simp only [e2];scalar_tac)
  have z := small_add (c.wrapping_shl 2#u32) 3#u32 (by simp only [e2];scalar_tac)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · change (b.wrapping_shl 1#u32).val = 2*b.val ∧
      ((b.wrapping_shl 1#u32).wrapping_add 1#u32).val = 2*b.val+1
    rw [u,e1];exact ⟨rfl,rfl⟩
  · change (c.wrapping_shl 2#u32).val = 2*(c.wrapping_shl 1#u32).val ∧
      ((c.wrapping_shl 2#u32).wrapping_add 1#u32).val = 2*(c.wrapping_shl 1#u32).val+1
    rw [x,e2,e3];simp;omega
  · change ((c.wrapping_shl 2#u32).wrapping_add 2#u32).val =
        2*((c.wrapping_shl 1#u32).wrapping_add 1#u32).val ∧
      ((c.wrapping_shl 2#u32).wrapping_add 3#u32).val =
        2*((c.wrapping_shl 1#u32).wrapping_add 1#u32).val+1
    rw [y,z,w,e2,e3];simp;omega

variable (p : Site)

theorem low_nodes (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a b c : U32) (hb : b.val < 256) (hc : c.val < 128) :
    ∃ (v w : Slice Node) (x : Node),
      wots_pk_gen_indexed.default s sk p.base (leafKeys a b c) (empty 7#usize).to_slice = ok v ∧
      h_many_5 s (treeAddr p 1#u32) (parentKeys b c,takeNodes 7#usize v) (empty 3#usize).to_slice = ok w ∧
      h s {treeAddr p 2#u32 with tree_index := ⟨c⟩}
        (Fors.get (takeNodes 3#usize w) 1 (by decide)) (Fors.get (takeNodes 3#usize w) 2 (by decide)) = ok x ∧
      Split.bytes (Fors.get (takeNodes 7#usize v) 0 (by decide)) =
        xmssNode shake_128s (Split.bytes sk) a.val 0 pk p.top ∧
      Split.bytes (Fors.get (takeNodes 3#usize w) 0 (by decide)) =
        xmssNode shake_128s (Split.bytes sk) b.val 1 pk p.top ∧
      Split.bytes x = xmssNode shake_128s (Split.bytes sk) c.val 2 pk p.top := by
  obtain ⟨v,hv,lv,ev⟩ := Indexed.leaves p s pk hs sk (leafKeys a b c) rfl (empty 7#usize).to_slice (by simp)
  let pack : Triple.Pack := ⟨parentKeys b c,takeNodes 7#usize v⟩
  obtain ⟨w,hw,lw,ew⟩ := triple_refines s pk hs (treeAddr p 1#u32) pack (empty 3#usize).to_slice (by simp)
  have len : w.val.length = 3 := by simp [lw]
  let r := takeNodes 3#usize w
  have parent (j : Nat) (hj : j < 3) : Split.bytes (Fors.get r j hj) =
      xmssNode shake_128s (Split.bytes sk) (Triple.index pack j) 1 pk p.top := by
    have e := ew j (by simp [hj]) (by omega)
    have l := ev (1+2*j) (by omega)
    have u := ev (2+2*j) (by omega)
    obtain ⟨e1,e2⟩ := pair_indices a b c hb hc pack.nodes j hj
    rw [e1] at l
    rw [e2] at u
    rw [slot _ len,Split.bytes,e,Triple.hValue,dite_eq_left hj,xmssNode]
    change H _ _ _ (Split.bytes (Fors.get (takeNodes 7#usize v) (1+2*j) (by simp;omega)) ++
      Split.bytes (Fors.get (takeNodes 7#usize v) (2+2*j) (by simp;omega))) = _
    rw [slot _ lv,slot _ lv,l,u]
    simp [pack,Address.hashTree,treeAddr,Site.top,Ht.location,Adrs.setTypeAndClear,TREE]
  obtain ⟨x,hx,ex⟩ := tree_h_refines s {treeAddr p 2#u32 with tree_index := ⟨c⟩}
    (Fors.get r 1 (by decide)) (Fors.get r 2 (by decide)) pk hs
  refine ⟨v,w,x,hv,hw,hx,?_,parent 0 (by decide),?_⟩
  · rw [slot _ lv];exact ev 0 (by omega)
  · have h1 : Triple.index pack 1 = 2*c.val :=
      Xmss.shift_index c 1#u32 (by decide) (by change 2*c.val ≤ 512;omega)
    have h2 : Triple.index pack 2 = 2*c.val+1 := by
      change ((c.wrapping_shl 1#u32).wrapping_add 1#u32).val = _
      change (c.wrapping_shl 1#u32).val = _ at h1
      rw [small_add _ _ (by simp only [h1];scalar_tac),h1];rfl
    have l := parent 1 (by decide)
    have u := parent 2 (by decide)
    rw [h1] at l
    rw [h2] at u
    rw [Split.bytes,ex,xmssNode]
    change H _ _ _ (Split.bytes (Fors.get r 1 (by decide)) ++ Split.bytes (Fors.get r 2 (by decide))) = _
    rw [l,u]
    simp [Address.hashTree,treeAddr,Site.top,Ht.location,Adrs.setTypeAndClear,TREE]

end SlhSignRelease.Path
