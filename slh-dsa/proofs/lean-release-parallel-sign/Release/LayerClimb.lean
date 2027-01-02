import Release.Xmss
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Xmss
namespace SlhParallel
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem step_hash (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : slh_dsa.xmss.XmssSig)
    (j k : U32) (hj : j.val < 9) (hk : Mono.range_next_u32 ⟨j,9#u32⟩ = ok (some j,⟨k,9#u32⟩))
    (ak : U32.wrapping_add j 1#u32 = k) (x : Node) (a : Tree) (v : U32) :
    let b := {a with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
    let z := block shake_128s (sig.auth.val.flatMap Split.bytes) j.val
    ∃ y, layer_root_loop.body s sig ⟨j,9#u32⟩ a v x = ok (.cont (⟨k,9#u32⟩,b,parent v,y)) ∧
      Split.bytes y = H shake_128s seed (Address.hashTree b)
        (if v.val % 2 = 0 then Split.bytes x ++ z else z ++ Split.bytes x) := by
  let b := {a with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
  let u := UScalar.cast .Usize j
  have eu : u.val = j.val := Advance.cast_index j (by omega)
  let z := sig.auth.val[u.val]'(by simp;omega)
  have ez : block shake_128s (sig.auth.val.flatMap Split.bytes) j.val = Split.bytes z := by
    rw [← eu];exact fixed_chunk sig.auth.val Split.bytes 16 node_length _ (by simp;omega)
  dsimp only
  rw [layer_root_loop.body,hk,bind_pair];dsimp only
  simp only [lift,ak,bind_ok,zerocopy.byteorder.U32BigEndian.set,bit,Mono.ha_index_usize,
    ez]
  by_cases h : v.val % 2 = 0
  · obtain ⟨y,hy,ey⟩ := tree_h_refines s b x z seed hs
    refine ⟨y,?_,?_⟩
    · erw [ite_eq_left h,read_element sig.auth u (by simp;omega),bind_ok,hy,bind_ok];rfl
    · rw [ite_eq_left h];exact ey
  · obtain ⟨y,hy,ey⟩ := tree_h_refines s b z x seed hs
    refine ⟨y,?_,?_⟩
    · erw [ite_eq_right h,read_element sig.auth u (by simp;omega),bind_ok,hy,bind_ok];rfl
    · rw [ite_eq_right h];exact ey

theorem layer_climb (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : slh_dsa.xmss.XmssSig) (idx : U32)
    (a : Tree) (x : Node) :
    ∃ y, layer_root s a idx x sig = ok y ∧
      Split.bytes y = climb shake_128s (Split.bytes x) idx.val idx.val
        (sig.auth.val.flatMap Split.bytes) 9 seed (Address.hashTree a) := by
  let cur (n : Nat) := climb shake_128s (Split.bytes x) idx.val idx.val
    (sig.auth.val.flatMap Split.bytes) n seed (Address.hashTree a)
  have go (n : Nat) (j : U32) (r : Node) (b : Tree) (v : U32) (hj : j.val + n = 9)
      (ev : v.val = idx.val / 2^j.val) (er : Split.bytes r = cur j.val)
      (eb : ∀ i k, Address.hashTree {b with tree_height := ⟨i⟩,tree_index := ⟨k⟩} =
        {Address.hashTree a with word2 := i.val,word3 := k.val}) :
      ∃ y, layer_root_loop ⟨j,9#u32⟩ s b v r sig = ok y ∧ Split.bytes y = cur 9 := by
    induction n generalizing j r b v with
    | zero =>
      have done : layer_root_loop.body s sig ⟨j,9#u32⟩ b v r = ok (.done r) := by
        rw [layer_root_loop.body,Mono.range_next_u32,
          ite_eq_right (show ¬ j < 9#u32 by change ¬ j.val < 9;omega),bind_ok];rfl
      refine ⟨r,?_,by rw [show 9 = j.val by omega];exact er⟩
      unfold layer_root_loop;rw [loop.eq_1];dsimp only;rw [done,bind_ok]
    | succ n ih =>
      have lt : j.val < 9 := by omega
      obtain ⟨k,hk,ek,ak⟩ := Recovery.range32 j 9#u32 lt
      obtain ⟨z,hz,ez⟩ := step_hash s seed hs sig j k lt hk ak r b v
      have ep : (parent v).val = idx.val / 2^k.val := by
        rw [parent_val,ev,ek,Nat.pow_succ,Nat.div_div_eq_div_mul]
      have en : Split.bytes z = cur k.val := by
        rw [eb,ep,ev,er,ek] at ez
        unfold cur
        rw [ek,climb_fold,climb_succ _ _ _ _ _ _ _ (by simp) le_rfl]
        exact ez
      obtain ⟨y,hy,ey⟩ := ih k z {b with tree_height := ⟨k⟩,tree_index := ⟨parent v⟩}
        (parent v) (by omega) ep en eb
      refine ⟨y,?_,ey⟩
      unfold layer_root_loop at hy ⊢
      rw [loop.eq_1];dsimp only;rw [hz,bind_ok];exact hy
  rw [layer_root,Mono.range_into_iter,bind_ok,typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32]
  exact go 9 0#u32 x a idx rfl (by simp) rfl (fun _ _ => rfl)

end SlhParallel
