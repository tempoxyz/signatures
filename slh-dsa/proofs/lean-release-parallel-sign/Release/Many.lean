import Release.BatchLeaf

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct

theorem lane_count (s : Slice Node) (i : Usize) (hi : i.val < s.val.length) :
    core.cmp.impls.OrdUsize.min (Usize.wrapping_sub s.len i)
      typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE = 1#usize := by
  have v : (Usize.wrapping_sub s.len i).val = s.val.length - i.val := by
    have hl : s.len.val = s.val.length := by simp [Slice.len]
    have hb : s.len.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact s.len.hBounds
    rw [Usize.wrapping_sub_val_eq,
      show s.len.val + (UScalar.size .Usize - i.val) = s.len.val - i.val + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hl]
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE core.cmp.impls.OrdUsize.min
  simp
  intro h
  apply UScalar.eq_of_val_eq
  simp at v ⊢
  omega

def fValue (seed : Bytes) (base : Tree) (idx : Indices) (i : Nat) (x : Node) : Bytes :=
  F shake_128s seed { treeView base with word3 := leaf idx i } (x.val.map Wire.byte)

theorem f_step (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (b : Rows)
    (h : Frame (state t) 6 b) (idx : Indices) (ft : Tree) (s : Slice Node) (d : Two)
    (i : Usize) (hi : i.val < 14) (hl : i.val < s.val.length) :
    ∃ (a : Tree) (block : Rows) (dig : Two) (j : Usize) (out : Node),
      run_6_loop0.body idx 2#usize 2#usize ft s b d i =
        ok (.cont (a,s.set i out,block,dig,j)) ∧
      j.val = i.val + 1 ∧ treeView a = { treeView ft with word3 := leaf idx i.val } ∧
      Frame (state t) 6 block ∧ out.val.map Wire.byte = fValue seed ft idx i.val s.val[i.val] := by
  obtain ⟨a,block,hb,ea,eb,hd⟩ := leaf_block seed hs t ht b h idx ft s i hi hl
  obtain ⟨out,ho,eo⟩ := write_node seed (treeView a) (s.val[i.val].val.map Wire.byte) s i hl
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  let dig := firstColumns (finalize 136 31 (absorb 136
    (seed ++ (treeView a).bytes ++ s.val[i.val].val.map Wire.byte)))
  refine ⟨a,block,dig,j,out,?_,ej,ea,eb,?_⟩
  · have e : i < s.len := by change i.val < s.len.val; simpa [Slice.len] using hl
    simp only [run_6_loop0.body, e, ↓reduceIte, lift, bind_ok, lane_count s i hl,
      Mono.range_into_iter, hj]
    erw [hb,bind_pair,hd,bind_ok,ho,bind_ok]
  · rw [eo,ea]; rfl

def Mapped (seed : Bytes) (base : Tree) (idx : Indices) (src dst : Slice Node) :=
  dst.val.length = src.val.length ∧ ∀ j (hi : j < src.val.length) (hj : j < dst.val.length),
    dst.val[j].val.map Wire.byte = fValue seed base idx j src.val[j]

theorem f_loop (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (idx : Indices) (base : Tree) (src : Slice Node) (h : src.val.length ≤ 14) (d : Two) :
    ∃ out, run_6_loop0 idx base 2#usize src 2#usize (rateColumns (state t)) d 0#usize = ok out ∧
      Mapped seed base idx src out := by
  let inv (i : Usize) (s : Slice Node) := s.val.length = src.val.length ∧
    ∀ j (hj : j < s.val.length) (hj' : j < src.val.length),
      if j < i.val then s.val[j].val.map Wire.byte = fValue seed base idx j src.val[j]
      else s.val[j] = src.val[j]
  have go (n : Nat) (i : Usize) (ft : Tree) (s : Slice Node) (b : Rows) (dig : Two)
      (hi : i.val + n = src.val.length) (hf : ∀ k, {treeView ft with word3 := k} =
        {treeView base with word3 := k}) (hb : Frame (state t) 6 b) (hv : inv i s) :
      ∃ out, run_6_loop0 idx ft 2#usize s 2#usize b dig i = ok out ∧ Mapped seed base idx src out := by
    obtain ⟨hl,he⟩ := hv
    induction n generalizing i ft s b dig with
    | zero =>
      have done : run_6_loop0.body idx 2#usize 2#usize ft s b dig i = ok (.done s) := by
        have e : ¬ i < s.len := by change ¬i.val < s.len.val; simp [Slice.len]; omega
        simp only [run_6_loop0.body, e, ↓reduceIte]
      refine ⟨s, ?_, hl, ?_⟩
      · unfold run_6_loop0; rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · intro j hj hj'
        simpa only [show j < i.val by omega, ↓reduceIte] using he j hj' hj
    | succ n ih =>
      obtain ⟨a,block,dig',k,x,body,ek,ea,eb,ex⟩ :=
        f_step seed hs t ht b hb idx ft s dig i (by omega) (by omega)
      have en : inv k (s.set i x) := by
        refine ⟨by simp [hl],?_⟩
        intro j hj hj'
        simp only [Slice.set_val_eq]
        have e := he j (by omega) hj'
        by_cases eq : j = i.val
        · subst j
          rw [ite_eq_right (by omega)] at e
          rw [ite_eq_left (by omega), List.getElem_set_self, ex]
          simp only [fValue, e, hf]
        · rw [List.getElem_set_ne (by omega)]
          split_ifs at e ⊢ <;> first | exact e | omega
      obtain ⟨out,ho,eo⟩ := ih k a (s.set i x) block dig' (by omega)
        (fun p => by rw [ea]; exact hf p) eb en.1 en.2
      refine ⟨out,?_,eo⟩
      unfold run_6_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go src.val.length 0#usize base src _ d (by simp) (fun _ => rfl)
    (frame_init _ _) (by simp [inv])

theorem clone_tree (ft : Tree) : slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone ft = ok ft := by
  simp only [slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone, zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

end SlhSignRelease.Batch

namespace SlhSignRelease
open Batch Direct
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Every output of the release FORS leaf batch uses its own indexed
address and the corresponding input node. Includes all 14 trees. -/
theorem f_many_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (base : Tree) (idx : Indices) (src : Slice Node) (h : src.val.length ≤ 14) :
    ∃ out, f_many s base idx src = ok out ∧ Mapped seed base idx src out := by
  obtain ⟨hl,hk,ht,_⟩ := hs
  obtain ⟨out,ho,eo⟩ := f_loop seed hl s.template_f ht idx base src h (firstColumns State.zero)
  let job : Many := ⟨base, s.pk_seed, false, (idx,2#usize), src⟩
  have run : run_6 job = ok {job with out := out} := by
    unfold run_6
    change Std.bind (ok 2#usize) _ = _
    dsimp only [job]
    erw [bind_ok, hk,ht,bind_ok,splat_refines,bind_ok,initial_digest,bind_ok,ho,bind_ok]
  have soft : Many.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold Many.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_6 job) _ = _
    rw [run,bind_ok]
  have backend : keccak.Keccak.with_backend s.keccak job = ok {job with out := out} := by
    rw [f_many_portable]
    change Std.bind (Many.Insts.KeccakBackendsBackendClosure.call_once_2 job) _ = _
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  erw [f_many,node_words,bind_ok,clone_tree,bind_ok,backend,bind_ok]

theorem f_many_from_seed (seed : Node) (base : Tree) (idx : Indices) (src : Array Node 14#usize) :
    ∃ (s : Suite) (out : Slice Node), new_from_pk_seed seed = ok s ∧
      f_many s base idx src.to_slice = ok out ∧
      Mapped (seed.val.map Wire.byte) base idx src.to_slice out := by
  obtain ⟨s,hs,es⟩ := new_from_pk_seed_refines seed
  obtain ⟨out,ho,eo⟩ := f_many_refines s _ es base idx src.to_slice (by simp)
  exact ⟨s,out,hs,ho,eo⟩

end SlhSignRelease
