import Release.SubtreeStream

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Path
open SlhSignRelease.Path.Xmss (treeAddr)
namespace SlhParallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

abbrev Enumeration := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Coord)

def place (j : Usize) (t : U64) (i : U32) : Site := ⟨UScalar.cast .U32 j,t,i⟩

theorem high (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (leaf : U32) (hi : leaf.val < 512)
    (e : Enumeration) (n : Nat) (h : U32) (hl : 5 ≤ h.val) (hh : h.val + n = 9)
    (v : Tasks) (hv : v.val.length + 8*n ≤ 256) :
    ∃ w xs, build_jobs_loop1_loop0 ⟨h,9#u32⟩ v e j t leaf = ok (w,e.iter,e.count) ∧
      w.val.length ≤ v.val.length + 8*n ∧ Writes (run_job s sk a) v w xs ∧
      ∀ it tail prev auth, rest it = xs ++ tail → correct (place j t leaf) sk pk h.val auth →
        ∃ it' last out, complete_auth_path_loop0 ⟨h,9#u32⟩ s it (treeAddr (base j t) prev) leaf auth =
            ok (.Ok (),it',treeAddr (base j t) last,out) ∧
          rest it' = tail ∧ correct (place j t leaf) sk pk 9 out := by
  induction n generalizing h v with
  | zero =>
    refine ⟨v,[],?_,by omega,Writes.empty _ _,?_⟩
    · rw [build_jobs_loop1_loop0,loop.eq_1];dsimp only
      rw [build_jobs_loop1_loop0.body,Mono.range_next_u32,
        ite_eq_right (show ¬ h < 9#u32 by change ¬h.val < 9;omega),bind_pair,bind_ok]
    · intro it tail prev auth hit ha
      refine ⟨it,prev,auth,?_,hit,by rw [← hh,Nat.add_zero];exact ha⟩
      rw [complete_auth_path_loop0,loop.eq_1];dsimp only
      rw [complete_auth_path_loop0.body,Mono.range_next_u32,
        ite_eq_right (show ¬ h < 9#u32 by change ¬h.val < 9;omega),bind_pair,bind_ok]
  | succ n ih =>
    have lt : h.val < 9 := by omega
    obtain ⟨k,hk,ek,_⟩ := Fors.range32 h 9#u32 lt
    let node := siblingIndex leaf h
    obtain ⟨ej,bj⟩ := sibling_index leaf h hi lt
    change node.val < _ at bj
    let d := h.wrapping_sub 5#u32
    have ed : d.val = h.val - 5 := by simp [d,UScalar.size_def];omega
    let count := Usize.wrapping_shl 1#usize d
    have ec : count.val = 2^d.val := by
      change ((1#usize).bv <<< (d.val % UScalarTy.Usize.numBits)).toNat = _
      have bd : d.val < UScalarTy.Usize.numBits := by
        change d.val < System.Platform.numBits
        rcases System.Platform.numBits_eq with e|e <;> omega
      rw [BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt bd,Nat.shiftLeft_eq,UScalar.bv_toNat,
        show (1#usize).val = 1 by rfl,one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) bd)]
    have bc : count.val ≤ 8 := by
      rw [ec];exact Nat.pow_le_pow_right (by decide : 0 < 2) (show d.val ≤ 3 by omega)
    have pos : 0 < count.val := by rw [ec];exact Nat.two_pow_pos _
    have bound : 2^d.val * node.val + 2^d.val ≤ 16 := by
      have b := Nat.mul_le_mul_left (2^d.val) bj
      rw [Nat.mul_succ,← Nat.pow_add,show d.val + (9-h.val) = 4 by omega] at b
      exact b
    let first := node.wrapping_shl d
    have ef : first.val = 2^d.val * node.val := Path.Xmss.shift_index node d (by omega) (by omega)
    obtain ⟨u,xs,hu,eu,ju,cu⟩ := subtree_stream s sk pk hs a j hj t first count (by omega)
      count.val 0#usize (by simp) v (by omega)
    obtain ⟨w,ys,hw,ew,jw,cw⟩ := ih k (by omega) (by omega) u (by omega)
    refine ⟨w,xs++ys,?_,by omega,ju.join jw,?_⟩
    · unfold build_jobs_loop1_loop0 at hw ⊢
      rw [loop.eq_1];dsimp only
      rw [build_jobs_loop1_loop0.body,hk,bind_pair];dsimp only
      simp only [lift,bind_ok,XMSS_JOB_HEIGHT,Mono.range_into_iter]
      erw [hu,bind_ok,bind_ok]
      exact hw
    · intro it tail prev auth hit ha
      rw [List.append_assoc] at hit
      let empty := Aeneas.Std.alloc.vec.Vec.with_capacity Node count
      have hem : empty.val = [] := rfl
      obtain ⟨nodes,it1,hn,en,ln,rn⟩ := cu it (ys++tail) empty hit rfl
        (by intro q hq;rw [hem] at hq;cases hq)
      have read : collect_subtrees it count = ok (.Ok nodes,it1) := by
        rw [collect_subtrees,alloc.vec.VecArrayU816Global.with_capacity,bind_ok,Mono.range_into_iter,bind_ok]
        exact hn
      obtain ⟨l,z,x,hz,ez,ex⟩ := reduce_jobs (base j t) s sk pk hs node.val d.val prev 5#u32 first
        (by simp;omega) ef (by omega) nodes (ln.trans ec) (by omega) rn
      obtain ⟨⟨o,b⟩,hb,_,hb'⟩ := success (Aeneas.Std.alloc.vec.Vec.pop.spec z)
      have ho : o = some x := (hb' [] x ez).1
      subst o
      have ex' : Split.bytes x = expected (place j t leaf) sk pk h.val := by
        rw [show (5#u32).val + d.val = h.val by simp;omega,show node.val = _ from ej] at ex
        exact ex
      let auth' := auth.set (UScalar.cast .Usize h) x
      have ha' : correct (place j t leaf) sk pk k.val auth' := by
        intro m hm hm'
        unfold auth'
        rw [Fors.get_set]
        split
        · subst m;exact ex'
        · exact ha m (by omega) hm'
      obtain ⟨i',last,out,hh',he',ho'⟩ := cw it1 tail l auth' en ha'
      refine ⟨i',last,out,?_,he',ho'⟩
      unfold complete_auth_path_loop0 at hh' ⊢
      rw [loop.eq_1];dsimp only
      rw [complete_auth_path_loop0.body,hk,bind_pair];dsimp only
      simp only [lift,bind_ok,XMSS_JOB_HEIGHT]
      erw [read,bind_pair]
      erw [core.result.Result.Insts.CoreOpsTry.branch,bind_ok];dsimp only
      erw [hz,bind_pair]
      unfold alloc.vec.VecArrayU816Global.pop
      erw [hb,bind_pair,slh_dsa_gate_b.core.option.Option.ok_or_else,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok];dsimp only
      erw [Fors.edit auth h lt,bind_pair,bind_ok]
      exact hh'

end SlhParallel
