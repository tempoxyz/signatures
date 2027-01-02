import Release.VectorPairs
import Release.Low
import Release.Stream

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Path
open SlhSignRelease.Path.Xmss (treeAddr row row_step)
open SlhSignRelease.Path.Batch (Parents)
namespace SlhParallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def level (p : Site) (sk : Node) (pk : Bytes) (first height : Nat) (v : Buf Node) :=
  ∀ i (hi : i < v.val.length),
    Split.bytes v.val[i] = xmssNode shake_128s (Split.bytes sk) (first+i) height pk p.top

theorem halve (p : Site) (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (prev h first : U32) (hl : h.val < 9) (hf : first.val < 16)
    (v : Buf Node) (hc : 1 < v.val.length) (hb : v.val.length ≤ 8)
    (hr : level p sk pk first.val h.val v) (even : first.val % 2 = 0) :
    ∃ (w : Buf Node) (k : U32),
      complete_auth_path_loop0_loop0.body s (treeAddr p prev) v h first =
        ok (.cont (treeAddr p k,w,k,SlhSignRelease.Xmss.parent first)) ∧
      w.val.length = v.val.length / 2 ∧ k.val = h.val+1 ∧
      level p sk pk (SlhSignRelease.Xmss.parent first).val k.val w := by
  obtain ⟨k,_,ek,ak⟩ := Fors.range32 h 9#u32 hl
  let l := SlhSignRelease.Xmss.parent first
  have el : l.val = first.val/2 := SlhSignRelease.Xmss.parent_val first
  obtain ⟨n,hn,en⟩ := success (r := v.len / 2#usize)
    (p := fun n : Usize => n.val = v.len.val / 2) (by step;omega)
  rw [Aeneas.Std.alloc.vec.Vec.len_val] at en
  change n.val = v.val.length / 2 at en
  let a := Array.from (n := v.len) v.val (by simp)
  let idx : Parents v.len := ⟨l,a,by omega,by simp;omega⟩
  have row0 : row p (Split.bytes sk) pk (2*idx.first.val) h.val (2*n.val) idx.nodes := by
    have e : 2*idx.first.val = first.val := by change 2*l.val = _;omega
    rw [e]
    simp only [row,idx,a,Array.from_val]
    intro i _ hi;exact hr i hi
  let z := Array.repeat 16#usize 0#u8
  let dst := Slice.from (List.replicate n.val z) (by simp;scalar_tac)
  have ld : dst.val.length = n.val := by simp [dst]
  obtain ⟨out,ho,lo,eo⟩ := vector_refines s pk hs (treeAddr p k) idx dst (by simp [ld,en])
  have e : VectorPairs.vecArgs idx = (l,v) := by
    change (l, (⟨a.to_slice⟩ : Buf Node)) = _
    congr 1
    apply Aeneas.Std.alloc.vec.Vec.ext
    simp [Aeneas.Std.alloc.vec.Vec.val,a]
  rw [e] at ho
  refine ⟨⟨out⟩,k,?_,lo.trans (ld.trans en),ek,?_⟩
  · have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Node) = ok z := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,z]
    rw [complete_auth_path_loop0_loop0.body,alloc.vec.VecArrayU816Global.len,bind_ok,
      ite_eq_left (show v.len > 1#usize by change (1#usize).val < v.len.val;simpa using hc),
      lift,ak,bind_ok,lift,bind_ok,hn,bind_ok,init,bind_ok,slh_dsa_gate_b.alloc.vec.from_elem,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,alloc.vec.Vec.Insts.CoreOpsDerefDerefMut.deref_mut,
      bind_pair]
    erw [ho,bind_ok]
    rfl
  · intro i hi
    change i < out.val.length at hi
    have hi' : i < n.val := by omega
    have hv : i < v.len.val / 2 := by simp;omega
    have he := eo i (by omega) hi
    change Split.bytes out.val[i] = xmssNode _ _ (l.val+i) k.val _ _
    rw [Split.bytes,he,VectorPairs.hValue,dite_eq_left hv,ek]
    exact row_step p _ _ idx h.val n.val k ek row0 i hi' hv

theorem reduce_jobs (p : Site) (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (idx n : Nat) (prev h first : U32) (hl : h.val+n ≤ 8)
    (hf : first.val = 2^n*idx) (hb : first.val < 16)
    (v : Buf Node) (hn : v.val.length = 2^n) (hv : v.val.length ≤ 8)
    (hr : level p sk pk first.val h.val v) :
    ∃ l w x, complete_auth_path_loop0_loop0 s (treeAddr p prev) v h first =
      ok (treeAddr p l,w) ∧ w.val = [x] ∧
      Split.bytes x = xmssNode shake_128s (Split.bytes sk) idx (h.val+n) pk p.top := by
  induction n generalizing prev h first v with
  | zero =>
    simp only [pow_zero,one_mul] at hn hf
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hn
    refine ⟨prev,v,x,?_,hx,?_⟩
    · rw [complete_auth_path_loop0_loop0,loop.eq_1];dsimp only
      rw [complete_auth_path_loop0_loop0.body,alloc.vec.VecArrayU816Global.len,bind_ok,
        ite_eq_right (show ¬ v.len > 1#usize by change ¬(1#usize).val < v.len.val;simp [hn]),bind_ok]
    · have he := hr 0 (by omega)
      simpa [hx,hf] using he
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc] at hf
    rw [pow_succ'] at hn
    obtain ⟨w,k,hw,ew,ek,rw'⟩ := halve p s sk pk hs prev h first (by omega) hb v
      (by have := Nat.two_pow_pos n;omega) hv hr (by omega)
    have ep := SlhSignRelease.Xmss.parent_val first
    obtain ⟨l,z,x,hz,ez,ex⟩ := ih k k _ (by omega) (by rw [ep];omega)
      (by omega) w (by omega) (by omega) rw'
    refine ⟨l,z,x,?_,ez,by rw [show h.val+(n+1) = k.val+n by omega];exact ex⟩
    unfold complete_auth_path_loop0_loop0 at hz ⊢
    rw [loop.eq_1];dsimp only
    rw [hw,bind_ok];exact hz

end SlhParallel
