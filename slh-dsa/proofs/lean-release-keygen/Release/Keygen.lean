import Release.TFinish

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhKeygenRelease
open Direct Batch Sponge Wots Compress
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem t_many_refines (s : Suite) (pk : Bytes) (hs : Prepared s pk) : Compression s pk := by
  intro first hf m dst hd
  let inv (n : Nat) (a : Slice Node) := a.val.length = 8 ∧
    ∀ j (_ : j < n) (hj : j < a.val.length) (hm : j < m.val.length),
      bytes a.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs Tree.top (first.val+j)))
        (m.val[j].val.flatMap bytes)
  have go (n : Nat) (i : Usize) (a : Slice Node) (hi : i.val+n = 8) (ha : inv i.val a) :
      ∃ out, run6_loop0 (seedWords pk) pkAddr first m.to_slice a 1#usize 8#usize i = ok out ∧
        inv 8 out := by
    induction n generalizing i a with
    | zero =>
      refine ⟨a,?_,by rw [Nat.add_zero] at hi; rw [← hi];exact ha⟩
      unfold run6_loop0
      rw [loop.eq_1];dsimp only
      rw [run6_loop0.body,ite_eq_right (by change ¬ i.val < 8;omega),bind_ok]
    | succ n ih =>
      obtain ⟨x,j,hx,ej,ex⟩ := compress_one pk hs.1 first hf m a ha.1 i (by omega)
      have h : inv j.val (a.set i x) := by
        refine ⟨by simp [ha.1],?_⟩
        intro k hk hk' hm
        simp only [Slice.set_val_eq]
        by_cases e : k = i.val
        · subst k;rw [List.getElem_set_self];exact ex
        · rw [List.getElem_set_ne (by omega)]
          exact ha.2 k (by omega) _ _
      obtain ⟨out,ho,eo⟩ := ih j _ (by omega) h
      refine ⟨out,?_,eo⟩
      unfold run6_loop0 at ho ⊢
      rw [loop.eq_1];dsimp only;rw [hx,bind_ok];exact ho
  obtain ⟨out,ho,lo,eo⟩ := go 8 0#usize dst rfl ⟨hd,fun _ h => False.elim (by simp at h)⟩
  let job : TMany := ⟨s.pk_seed,pkAddr,first,m.to_slice,dst⟩
  have hcount : core.cmp.impls.OrdUsize.min dst.len m.to_slice.len = 8#usize := by
    have l : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
    have r : m.to_slice.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len])
    rw [l,r];unfold core.cmp.impls.OrdUsize.min;simp
  have run : run6 job = ok {job with out := out} := by
    unfold run6
    simp only [job, hcount, hs.2.1,lift,bind_ok,typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  have soft : TMany.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold TMany.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run6 job) _ = _
    rw [run,bind_ok]
  refine ⟨out,?_,lo,fun j hj hm => eo j (by omega) hj hm⟩
  rw [t_many,t_many_portable]
  erw [soft,bind_ok,bind_ok]

/-- FIPS 205 Algorithm 18 on the monomorphic Gate B key generator.
    The three 16-byte inputs are SK.seed, SK.prf and PK.seed in order. -/
theorem keygen_refines_fips205 (sk prf pk : Node) :
    (do let k ← keygen sk prf pk; ok (keyBytes k)) =
      ok (keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk)) :=
  keygen_of_compression sk prf pk fun s hs => t_many_refines s _ hs

end SlhKeygenRelease
