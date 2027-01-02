import Release.PairLane
import Release.Many

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct

def hValue (seed : Bytes) (base : Tree) (idx : Indices) (level : U32) (fs : Forest)
    (i : Nat) (x : Node) : Bytes :=
  Spec.Fips205.H shake_128s seed { treeView base with word3 := parent idx level i }
    (if h : i < 14 ∧ level.val < 12 then joined (pair idx level fs i h.1 h.2 x) else [])

theorem h_step (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t) (b : Rows)
    (h : Frame (state t) 8 b) (idx : Indices) (level : U32) (fs : Forest) (lv : level.val < 12) (ft : Tree) (s : Slice Node) (d : Two)
    (i : Usize) (hi : i.val < 14) (hl : i.val < s.val.length) :
    ∃ (a : Tree) (block : Rows) (dig : Two) (j : Usize) (out : Node),
      run_6_loop0.body idx level fs idx 2#usize 4#usize ft s b d i =
        ok (.cont (a,s.set i out,block,dig,j)) ∧
      j.val = i.val + 1 ∧ treeView a = { treeView ft with word3 := parent idx level i.val } ∧
      Frame (state t) 8 block ∧ out.val.map Wire.byte = hValue seed ft idx level fs i.val s.val[i.val] := by
  obtain ⟨a,block,hb,ea,eb,hd⟩ := pair_block seed hs t ht b h idx level fs lv ft s i hi hl
  obtain ⟨out,ho,eo⟩ := write_node seed (treeView a) (joined (pair idx level fs i.val hi lv s.val[i.val])) s i hl
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  let dig := firstColumns (finalize 136 31 (absorb 136
    (seed ++ (treeView a).bytes ++ joined (pair idx level fs i.val hi lv s.val[i.val]))))
  have hw : run_6_loop0_loop1 ⟨0#usize,1#usize⟩ s dig i = ok (s.set i out) := ho
  refine ⟨a,block,dig,j,out,?_,ej,ea,eb,?_⟩
  · have e : i < s.len := by change i.val < s.len.val; simpa [Slice.len] using hl
    simp only [run_6_loop0.body, e, ↓reduceIte, lift, bind_ok, lane_count s i hl,
      Mono.range_into_iter, hj]
    erw [hb,bind_pair,hd,bind_ok,hw,bind_ok]
  · rw [eo,ea,hValue,dite_eq_left ⟨hi,lv⟩]; rfl

def HMapped (seed : Bytes) (base : Tree) (idx : Indices) (level : U32) (fs : Forest) (src dst : Slice Node) :=
  dst.val.length = src.val.length ∧ ∀ j (hi : j < src.val.length) (hj : j < dst.val.length),
    dst.val[j].val.map Wire.byte = hValue seed base idx level fs j src.val[j]

theorem h_loop (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t)
    (idx : Indices) (level : U32) (fs : Forest) (lv : level.val < 12) (base : Tree) (src : Slice Node) (h : src.val.length ≤ 14) (d : Two) :
    ∃ out, run_6_loop0 idx level fs idx base 2#usize src 4#usize (rateColumns (state t)) d 0#usize = ok out ∧
      HMapped seed base idx level fs src out := by
  let inv (i : Usize) (s : Slice Node) := s.val.length = src.val.length ∧
    ∀ j (hj : j < s.val.length) (hj' : j < src.val.length),
      if j < i.val then s.val[j].val.map Wire.byte = hValue seed base idx level fs j src.val[j]
      else s.val[j] = src.val[j]
  have go (n : Nat) (i : Usize) (ft : Tree) (s : Slice Node) (b : Rows) (dig : Two)
      (hi : i.val + n = src.val.length) (hf : ∀ k, {treeView ft with word3 := k} =
        {treeView base with word3 := k}) (hb : Frame (state t) 8 b) (hv : inv i s) :
      ∃ out, run_6_loop0 idx level fs idx ft 2#usize s 4#usize b dig i = ok out ∧ HMapped seed base idx level fs src out := by
    obtain ⟨hl,he⟩ := hv
    induction n generalizing i ft s b dig with
    | zero =>
      have done : run_6_loop0.body idx level fs idx 2#usize 4#usize ft s b dig i = ok (.done s) := by
        have e : ¬ i < s.len := by change ¬i.val < s.len.val; simp [Slice.len]; omega
        simp only [run_6_loop0.body, e, ↓reduceIte]
      refine ⟨s, ?_, hl, ?_⟩
      · unfold run_6_loop0; rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · intro j hj hj'
        simpa only [show j < i.val by omega, ↓reduceIte] using he j hj' hj
    | succ n ih =>
      obtain ⟨a,block,dig',k,x,body,ek,ea,eb,ex⟩ :=
        h_step seed hs t ht b hb idx level fs lv ft s dig i (by omega) (by omega)
      have en : inv k (s.set i x) := by
        refine ⟨by simp [hl],?_⟩
        intro j hj hj'
        simp only [Slice.set_val_eq]
        have e := he j (by omega) hj'
        by_cases eq : j = i.val
        · subst j
          rw [ite_eq_right (by omega)] at e
          rw [ite_eq_left (by omega), List.getElem_set_self, ex]
          simp only [hValue, e, hf]
        · rw [List.getElem_set_ne (by omega)]
          split_ifs at e ⊢ <;> first | exact e | omega
      obtain ⟨out,ho,eo⟩ := ih k a (s.set i x) block dig' (by omega)
        (fun p => by rw [ea]; exact hf p) eb en.1 en.2
      refine ⟨out,?_,eo⟩
      unfold run_6_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go src.val.length 0#usize base src _ d (by simp) (fun _ => rfl)
    (frame_init _ _) (by simp [inv])

end SlhSignRelease.Batch

namespace SlhSignRelease
open Batch Direct
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- One complete authentication level. The branch bit determines the
position of the sibling, and the address uses the shifted global leaf. -/
theorem h_many_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (base : Tree) (idx : Indices) (level : U32) (fs : Forest) (lv : level.val < 12)
    (src : Slice Node) (h : src.val.length ≤ 14) :
    ∃ out, h_many s base (idx,level,fs,idx) src = ok out ∧ HMapped seed base idx level fs src out := by
  obtain ⟨hl,hk,_,ht⟩ := hs
  obtain ⟨out,ho,eo⟩ := h_loop seed hl s.template_h ht idx level fs lv base src h (firstColumns State.zero)
  let job : Many_1 := ⟨base, s.pk_seed, true, ((idx,level,fs,idx),2#usize), src⟩
  have dbl : Usize.wrapping_mul 2#usize 2#usize = 4#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have init : Mono.array_from_fn_mut 2#usize run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1 () =
      ok (firstColumns State.zero) := initial_digest
  have run : run_6 job = ok {job with out := out} := by
    unfold run_6
    change Std.bind (ok (Usize.wrapping_mul 2#usize 2#usize)) _ = _
    dsimp only [job]
    erw [dbl,bind_ok,hk,ht,bind_ok,splat_refines,bind_ok,init,bind_ok,ho,bind_ok]
  have soft : Many_1.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold Many_1.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_6 job) _ = _
    rw [run,bind_ok]
  have backend : keccak.Keccak.with_backend_1 s.keccak job = ok {job with out := out} := by
    rw [h_many_portable]
    change Std.bind (Many_1.Insts.KeccakBackendsBackendClosure.call_once_2 job) _ = _
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  unfold h_many
  change Std.bind (typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE / 8#usize) _ = _
  erw [node_words,bind_ok,clone_tree,bind_ok,backend,bind_ok]

end SlhSignRelease
