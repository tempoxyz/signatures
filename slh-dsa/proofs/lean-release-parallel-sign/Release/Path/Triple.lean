import Release.Path.Pair

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_11UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0HashTreeclosure_5UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0HashTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Path.Triple
open SlhSignRelease.Batch (Frame frame_init Rows Two payload_slice pair_columns one_next add_zero write_node lane_count window cap_eq)
open SlhSignRelease.Path.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes
open h_many.closure_5.Insts.CoreOpsFunctionFnTupleMutHashTreeUsizeSharedArrayU816MutSliceU64

structure Pack where
  indices : Array U32 3#usize
  nodes : Array Node 7#usize

def Pack.atFn (p : Pack) := (p.indices,p.nodes)
def index (p : Pack) (i : Nat) := (p.indices.val[i]?.getD 0#u32).val

def pair (p : Pack) (i : Nat) (hi : i < 3) : Node × Node :=
  (p.nodes.val[1+2*i]'(by simp;omega),p.nodes.val[2+2*i]'(by simp;omega))

open SlhSignRelease.Batch (ha_clone_u8)

theorem select_triple (p : Pack) (ft : TreeAddr) (i : Usize) (hi : i.val < 3) (x : Node) :
    ∃ a, slh_dsa.xmss.XmssParams.xmss_auth_path.closure_2.Insts.CoreOpsFunctionFnTupleMutHashTreeUsizeSharedArrayU816.call
      p.atFn (ft,i,x) = ok (pair p i.val hi, a) ∧
      Address.hashTree a = { Address.hashTree ft with word3 := index p i.val } := by
  obtain ⟨l,el,vl⟩ := Wire.wrapping_mul_ok 2#usize i (by scalar_tac)
  obtain ⟨u,eu,vu⟩ := Wire.wrapping_add_ok 1#usize l (by scalar_tac)
  obtain ⟨v,ev,vv⟩ := Wire.wrapping_add_ok 2#usize l (by scalar_tac)
  simp at vl vu vv
  unfold slh_dsa.xmss.XmssParams.xmss_auth_path.closure_2.Insts.CoreOpsFunctionFnTupleMutHashTreeUsizeSharedArrayU816.call Pack.atFn
  change ∃ a, Std.bind (Array.index_usize p.indices i) _ = ok (pair p i.val hi, a) ∧ _
  rw [read_element _ _ (by simp [hi]),bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
    el,lift,bind_ok,eu,lift,bind_ok,read_element _ _ (by simp;omega),bind_ok,ha_clone_u8,bind_ok,
    bind_ok,ev,lift,bind_ok,read_element _ _ (by simp;omega),bind_ok,ha_clone_u8,bind_ok]
  refine ⟨{ft with tree_index := ⟨p.indices.val[i.val]'(by simp [hi])⟩},?_,?_⟩
  · simp only [pair,vu,vv,vl]
  · simp only [Address.hashTree,index,List.getElem?_eq_getElem (show i.val < p.indices.val.length by simp [hi]),Option.getD_some]

theorem fill_pair (idx : Pack) (ft : TreeAddr) (i : Usize) (hi : i.val < 3) (x : Node)
    (dst : Slice U64) (hl : dst.val.length = 8) (t : State) :
    ∃ (a : TreeAddr) (ws wa wm wr : Slice U64),
      call (idx.atFn,2#usize) (ft,i,x,dst) = ok (a,ws) ∧
      Address.hashTree a = { Address.hashTree ft with word3 := index idx i.val } ∧
      ws.val = wa.val ++ wm.val ++ wr.val ∧ wa.val.length = 4 ∧ wm.val.length = 2 ∧ wr.val.length = 2 ∧
      ((Address.hashTree a).bytes ++ joined (pair idx i.val hi)).foldl (absorbByte 136) (t,16) =
        bytePos (rateWords (rateWords (rateWords (t,2) wa 4) wm 2) wr 2) := by
  obtain ⟨a,ha,ea⟩ := select_triple idx ft i hi x
  obtain ⟨⟨left,right⟩,ep⟩ : ∃ y, pair idx i.val hi = y := ⟨_,rfl⟩
  rw [ep] at ha ⊢
  obtain ⟨ab,hab,eab⟩ := mut_tree_bytes a
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes, Adrs.bytes, Spec.Fips205.toByte] using congrArg List.length eab
  obtain ⟨⟨da,fa⟩,hd,_,ld,hfa⟩ :=
    success (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨4#usize⟩ dst (by simp [Slice.length,hl]))
  have dal : da.val.length = 4 := ld
  obtain ⟨wa,hwa,ewa,_⟩ := load_absorb_refines_fips205 ab da t 2 (.inr al) (by decide) (.inr dal)
  obtain ⟨_,hwa',la,_⟩ := load_refines_fips205 ab da (.inr al) (.inr dal)
  rw [hwa] at hwa'
  have wal : wa.val.length = 4 := by rw [Result.ok_injective hwa',la,dal]
  have fl : (fa wa).val.length = 8 := by rw [hfa]; simp [hl]
  obtain ⟨⟨dm,fm⟩,hm,_,lm,hfm⟩ :=
    success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨4#usize,6#usize⟩ (fa wa) (by simp) (by simp [Slice.length,fl]))
  have dml : dm.val.length = 2 := lm
  obtain ⟨wm,hwm,ewm,_⟩ := load_absorb_refines_fips205 left.to_slice dm (rateWords (t,2) wa 4).1 6
    (.inl (by simp)) (by decide) (.inl (by simp [dml]))
  obtain ⟨_,hwm',lm',_⟩ := load_refines_fips205 left.to_slice dm (.inl (by simp)) (.inl (by simp [dml]))
  rw [hwm] at hwm'
  have wml : wm.val.length = 2 := by rw [Result.ok_injective hwm',lm',dml]
  have ml : (fm wm).val.length = 8 := by rw [hfm]; simp [Slice.setSlice!,Slice.from_val,fl]
  obtain ⟨⟨dr,fr⟩,hr,_,lr,hfr⟩ :=
    success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨6#usize,8#usize⟩ (fm wm) (by simp) (by simp [Slice.length,ml]))
  have drl : dr.val.length = 2 := lr
  obtain ⟨wr,hwr,ewr,_⟩ := load_absorb_refines_fips205 right.to_slice dr
    (rateWords (rateWords (t,2) wa 4) wm 2).1 8
    (.inl (by simp)) (by decide) (.inl (by simp [drl]))
  obtain ⟨_,hwr',lr',_⟩ := load_refines_fips205 right.to_slice dr (.inl (by simp)) (.inl (by simp [drl]))
  rw [hwr] at hwr'
  have wrl : wr.val.length = 2 := by rw [Result.ok_injective hwr',lr',drl]
  refine ⟨a,fr wr,wa,wm,wr,?_,ea,?_,wal,wml,wrl,?_⟩
  · have add : Usize.wrapping_add ADRS 2#usize = 6#usize := by
      apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have add8 : Usize.wrapping_add ADRS (Usize.wrapping_mul 2#usize 2#usize) = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    unfold call
    change Std.bind (slh_dsa.xmss.XmssParams.xmss_auth_path.closure_2.Insts.CoreOpsFunctionFnTupleMutHashTreeUsizeSharedArrayU816.call idx.atFn (ft,i,x)) _ = _
    erw [ha,bind_ok]
    change Std.bind (MutHashTree.Insts.CoreConvertAsRefSliceU8.as_ref a) _ = _
    erw [hab,bind_ok,Mono.slice_index_mut_range_to]
    unfold ADRS at add add8
    simp only [lift, bind_ok, add, add8, ADRS, Mono.ha_as_slice, Mono.slice_index_mut_range]
    erw [hd,bind_pair,hwa,bind_ok,hm,bind_pair,hwm,bind_ok,hr,bind_pair,hwr,bind_ok]
  · rw [hfr,hfm]
    simp [Slice.setSlice!, Slice.from_val, hfa, List.setSlice!, hl, wal, wml, wrl,
      List.take_of_length_le (le_of_eq wal), List.take_of_length_le (le_of_eq wml),
      List.take_of_length_le (le_of_eq wrl)]
    have eq : 6 = (wa.val ++ wm.val).length := by simp [wal,wml]
    rw [← List.append_assoc, eq, List.take_left, List.append_assoc]
  · rw [al,eab] at ewa
    rw [List.foldl_append,ewa,joined,List.foldl_append]
    simp only [Wire.bytes, Array.val_to_slice, Array.property, show (16#usize).val = 16 by rfl,
      show 16 / 8 = 2 by decide] at ewm ewr
    change (left.val.map Wire.byte).foldl (absorbByte 136) (bytePos (rateWords (t,2) wa (32/8))) = _ at ewm
    rw [ewm]
    exact ewr

theorem pair_block (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t) (b : Rows)
    (h : Frame (state t) 8 b) (idx : Pack) (ft : TreeAddr) (s : Slice Node)
    (i : Usize) (hi : i.val < 3) (hl : i.val < s.val.length) :
    ∃ (a : TreeAddr) (out : Rows),
      run_15_loop0_loop0 idx.atFn ⟨0#usize,1#usize⟩ ft 2#usize s 4#usize b i = ok (a,out) ∧
      Address.hashTree a = { Address.hashTree ft with word3 := index idx i.val } ∧ Frame (state t) 8 out ∧
      ∀ d, first_block_6 out d =
        ok (firstColumns (finalize 136 31 (absorb 136
          (seed ++ (Address.hashTree a).bytes ++ joined (pair idx i.val hi))))) := by
  obtain ⟨dst,back,hd,ld,hp⟩ := payload_slice 8#usize (by decide)
  obtain ⟨a,ws,wa,wm,wr,hf,ea,ew,la,lm,lr,ef⟩ := fill_pair idx ft i hi s.val[i.val] dst ld (state t)
  have hw : (back ws).val.take 8 = wa.val ++ wm.val ++ wr.val := by
    rw [← ew]
    exact hp ws (by simp [ew,la,lm,lr])
  obtain ⟨hc,ec,cap⟩ := pair_columns seed hs t ht b h (back ws) wa wm wr hw la lm lr
  let fin := (rateWords (rateWords (rateWords (state t,2) wa 4) wm 2) wr 2).1
  have add : Usize.wrapping_add ADRS 4#usize = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  obtain ⟨_,hr,rfl⟩ := success (Slice.index_usize_spec s i hl)
  have body : run_15_loop0_loop0.body idx.atFn 2#usize s 4#usize i ⟨0#usize,1#usize⟩ ft b =
      ok (.cont (⟨1#usize,1#usize⟩,a,rateColumns fin)) := by
    unfold run_15_loop0_loop0.body
    rw [one_next, bind_pair]
    simp only [lift, add_zero, add, bind_ok, hr]
    have same : run_15_loop0_loop0_loop0 ⟨0#usize,8#usize⟩ b 0#usize (back ws) =
        ok (rateColumns fin) := hc
    erw [hd, bind_pair, hf, bind_pair, Mono.range_into_iter, bind_ok, same, bind_ok]
  have done : run_15_loop0_loop0.body idx.atFn 2#usize s 4#usize i ⟨1#usize,1#usize⟩ a (rateColumns fin) =
      ok (.done (a,rateColumns fin)) := by
    unfold run_15_loop0_loop0.body
    rw [Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  refine ⟨a,rateColumns fin,?_,ea,ec,?_⟩
  · unfold run_15_loop0_loop0
    rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  · intro d
    have ml : (joined (pair idx i.val hi)).length = 32 := by simp [joined]
    obtain ⟨t',he,_,ep,_⟩ := template_refines_fips205 seed (Address.hashTree a) _ hs (.inr ml)
    rw [ite_eq_right (by omega), ht] at he
    obtain rfl := Result.ok_injective he
    change ((Address.hashTree a).bytes ++ joined (pair idx i.val hi)).foldl (absorbByte 136)
      (lanes t,16) = _ at ef
    rw [ef] at ep
    rw [first_block_refines, ← ep]
    exact congrArg (fun z => ok (firstColumns (keccakF1600 z))) cap

def hValue (seed : Bytes) (base : TreeAddr) (idx : Pack)
    (i : Nat) : Bytes :=
  Spec.Fips205.H shake_128s seed { Address.hashTree base with word3 := index idx i }
    (if h : i < 3 then joined (pair idx i h) else [])

theorem h_step (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t) (b : Rows)
    (h : Frame (state t) 8 b) (idx : Pack) (ft : TreeAddr) (s : Slice Node) (d : Two)
    (i : Usize) (hi : i.val < 3) (hl : i.val < s.val.length) :
    ∃ (a : TreeAddr) (block : Rows) (dig : Two) (j : Usize) (out : Node),
      run_15_loop0.body idx.atFn 2#usize 4#usize ft s b d i =
        ok (.cont (a,s.set i out,block,dig,j)) ∧
      j.val = i.val + 1 ∧ Address.hashTree a = { Address.hashTree ft with word3 := index idx i.val } ∧
      Frame (state t) 8 block ∧ out.val.map Wire.byte = hValue seed ft idx i.val := by
  obtain ⟨a,block,hb,ea,eb,hd⟩ := pair_block seed hs t ht b h idx ft s i hi hl
  obtain ⟨out,ho,eo⟩ := write_node seed (Address.hashTree a) (joined (pair idx i.val hi)) s i hl
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  let dig := firstColumns (finalize 136 31 (absorb 136
    (seed ++ (Address.hashTree a).bytes ++ joined (pair idx i.val hi))))
  have hw : run_15_loop0_loop1 ⟨0#usize,1#usize⟩ s dig i = ok (s.set i out) := ho
  refine ⟨a,block,dig,j,out,?_,ej,ea,eb,?_⟩
  · have e : i < s.len := by change i.val < s.len.val; simpa [Slice.len] using hl
    simp only [run_15_loop0.body, e, ↓reduceIte, lift, bind_ok, lane_count s i hl,
      Mono.range_into_iter, hj]
    erw [hb,bind_pair,hd,bind_ok,hw,bind_ok]
  · rw [eo,ea,hValue,dite_eq_left hi]; rfl

def HMapped (seed : Bytes) (base : TreeAddr) (idx : Pack) (src dst : Slice Node) :=
  dst.val.length = src.val.length ∧ ∀ j (_hi : j < src.val.length) (hj : j < dst.val.length),
    dst.val[j].val.map Wire.byte = hValue seed base idx j

theorem h_loop (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t)
    (idx : Pack) (base : TreeAddr) (src : Slice Node) (h : src.val.length ≤ 3) (d : Two) :
    ∃ out, run_15_loop0 idx.atFn base 2#usize src 4#usize (rateColumns (state t)) d 0#usize = ok out ∧
      HMapped seed base idx src out := by
  let inv (i : Usize) (s : Slice Node) := s.val.length = src.val.length ∧
    ∀ j (hj : j < s.val.length) (hj' : j < src.val.length),
      if j < i.val then s.val[j].val.map Wire.byte = hValue seed base idx j
      else s.val[j] = src.val[j]
  have go (n : Nat) (i : Usize) (ft : TreeAddr) (s : Slice Node) (b : Rows) (dig : Two)
      (hi : i.val + n = src.val.length) (hf : ∀ k, {Address.hashTree ft with word3 := k} =
        {Address.hashTree base with word3 := k}) (hb : Frame (state t) 8 b) (hv : inv i s) :
      ∃ out, run_15_loop0 idx.atFn ft 2#usize s 4#usize b dig i = ok out ∧ HMapped seed base idx src out := by
    obtain ⟨hl,he⟩ := hv
    induction n generalizing i ft s b dig with
    | zero =>
      have done : run_15_loop0.body idx.atFn 2#usize 4#usize ft s b dig i = ok (.done s) := by
        have e : ¬ i < s.len := by change ¬i.val < s.len.val; simp [Slice.len]; omega
        simp only [run_15_loop0.body, e, ↓reduceIte]
      refine ⟨s, ?_, hl, ?_⟩
      · unfold run_15_loop0; rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · intro j hj hj'
        simpa only [show j < i.val by omega, ↓reduceIte] using he j hj' hj
    | succ n ih =>
      obtain ⟨a,block,dig',k,x,body,ek,ea,eb,ex⟩ :=
        h_step seed hs t ht b hb idx ft s dig i (by omega) (by omega)
      have en : inv k (s.set i x) := by
        refine ⟨by simp [hl],?_⟩
        intro j hj hj'
        simp only [Slice.set_val_eq]
        have e := he j (by omega) hj'
        by_cases eq : j = i.val
        · subst j
          rw [ite_eq_left (by omega), List.getElem_set_self, ex]
          simp only [hValue, hf]
        · rw [List.getElem_set_ne (by omega)]
          split_ifs at e ⊢ <;> first | exact e | omega
      obtain ⟨out,ho,eo⟩ := ih k a (s.set i x) block dig' (by omega)
        (fun p => by rw [ea]; exact hf p) eb en.1 en.2
      refine ⟨out,?_,eo⟩
      unfold run_15_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go src.val.length 0#usize base src _ d (by simp) (fun _ => rfl)
    (frame_init _ _) (by simp [inv])

end SlhSignRelease.Path.Triple

namespace SlhSignRelease.Path
open SlhSignRelease.Path.Batch Direct Triple
open SlhSignRelease.Batch (initial_digest splat_refines)
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Process up to three sibling pairs following the single leaf. -/
theorem triple_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (base : TreeAddr) (idx : Pack)
    (src : Slice Node) (h : src.val.length ≤ 3) :
    ∃ out, h_many_5 s base idx.atFn src = ok out ∧ HMapped seed base idx src out := by
  obtain ⟨hl,hk,_,ht⟩ := hs
  obtain ⟨out,ho,eo⟩ := h_loop seed hl s.template_h ht idx base src h (firstColumns State.zero)
  let job : Many_11 := ⟨base, s.pk_seed, true, (idx.atFn,2#usize), src⟩
  have dbl : Usize.wrapping_mul 2#usize 2#usize = 4#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have init : Mono.array_from_fn_mut 2#usize run.closure_15.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1 () =
      ok (firstColumns State.zero) := initial_digest
  have run : run_15 job = ok {job with out := out} := by
    unfold run_15
    change Std.bind (ok (Usize.wrapping_mul 2#usize 2#usize)) _ = _
    dsimp only [job]
    erw [dbl,bind_ok,hk,ht,bind_ok,splat_refines,bind_ok,init,bind_ok,ho,bind_ok]
  have soft : Many_11.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold Many_11.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_15 job) _ = _
    rw [run,bind_ok]
  have backend : keccak.Keccak.with_backend_20 s.keccak job = ok {job with out := out} := by
    rw [triple_portable]
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  unfold h_many_5
  change Std.bind (typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE / 8#usize) _ = _
  erw [node_words,bind_ok,clone_tree,bind_ok,backend,bind_ok]

end SlhSignRelease.Path
