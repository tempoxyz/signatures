import Release.Path.TFinish
import Release.Path.ConsecutiveIndex

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_pk_gen_many
namespace SlhSignRelease.Path.Consecutive.Compress
open Direct SlhSignRelease.Path.Consecutive.Batch Sponge Lanes
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

open SlhSignRelease.Batch (one_next add_zero lane_count)
open SlhSignRelease.Path.Compress
variable (p : Site)

def addr (first : U32) (base : Usize) := wotsPkAdrs (wotsLeafAdrs p.top (first.val + base.val))

theorem select_pk (first : U32) (hf : first.val ≤ 504) (base : Usize) (hb : base.val < 8) :
    ∃ a, closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call first (pkAddr p,base) = ok a ∧
      Address.wots a = addr p first base := by
  obtain ⟨j,hj,ej⟩ := chain_index base (by omega)
  have e : (first.wrapping_add j).val = first.val + base.val := by
    rw [U32.wrapping_add_val_eq,ej,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]
  unfold closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call
  change ∃ a, Std.bind (slh_dsa.wots.chain base) _ = ok a ∧ _
  rw [hj,bind_ok,lift,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [Address.wots,e,addr,pkAddr,Site.top,Ht.location,wotsPkAdrs,wotsLeafAdrs,Adrs.setTypeAndClear,WOTS_PK]

theorem address_start (pk : Bytes) (hp : pk.length = 16) (first : U32) (hf : first.val ≤ 504)
    (base : Usize) (hb : base.val < 8) :
    ∃ w s, run15_loop0_loop1 one first base scratch (pkAddr p) = ok w ∧
      run15_loop0_loop2 ⟨0#usize,ADRS⟩ 1#usize (grid (absorb 136 pk).1) 2#usize w =
        ok (grid s,6#usize) ∧ absorb 136 (pk ++ (addr p first base).bytes) = (s,48) := by
  obtain ⟨a,ha,ea⟩ := select_pk p first hf base hb
  obtain ⟨ab,hab,eab⟩ := Address.wots_bytes a
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes,Adrs.bytes,Spec.Fips205.toByte] using congrArg List.length eab
  have h4 : blankWords.to_slice.val.length = 4 := by simp
  obtain ⟨ws,hw,ew,_⟩ := load_absorb_refines_fips205 ab blankWords.to_slice (absorb 136 pk).1 2
    (.inr al) (by decide) (.inr h4)
  obtain ⟨_,hw',lw,_⟩ := load_refines_fips205 ab blankWords.to_slice (.inr al) (.inr h4)
  rw [hw] at hw'
  have wl : ws.val.length = 4 := by rw [Result.ok_injective hw',lw,h4]
  let w := scratch.set 0#usize (Array.from_slice blankWords ws)
  have ready : Loaded w ws 4 := loaded _ _ _ (by decide) (by
    rw [Array.from_slice_val _ _ wl,List.take_of_length_le wl.le])
  refine ⟨w,(rateWords ((absorb 136 pk).1,2) ws 4).1,?_,?_,?_⟩
  · have body : run15_loop0_loop1.body first base one scratch (pkAddr p) =
        ok (.cont (⟨1#usize,1#usize⟩,w,a)) := by
      rw [run15_loop0_loop1.body,one,one_next,bind_pair];dsimp only
      erw [add_zero,lift,bind_ok,ha,bind_ok,hab,bind_ok,scratch_zero,bind_pair,
        lift,Array.to_slice_mut,bind_pair,hw,bind_ok]
    unfold run15_loop0_loop1
    rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    rw [run15_loop0_loop1.body,Wire.range_next_ge _ _ (by simp),bind_pair]
    dsimp only;rw [bind_ok]
  · unfold ADRS; exact addr_words w ws ready _
  · rw [al,eab,ea] at ew
    have e : absorb 136 pk = ((absorb 136 pk).1,16) := by
      obtain ⟨x,y,es⟩ := seedShape pk hp.le
      rw [es,hp]
    change (pk ++ _).foldl _ _ = _
    rw [List.foldl_append]
    change List.foldl _ (absorb 136 pk) _ = _
    rw [e,ew]
    rfl

theorem clone_pk : slh_dsa.address.WotsPk.Insts.CoreCloneClone.clone (pkAddr p) = ok (pkAddr p) := by
  simp only [slh_dsa.address.WotsPk.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,zerocopy.byteorder.U64.Insts.CoreCloneClone.clone,bind_ok]

theorem compress_one (pk : Bytes) (hp : pk.length = 16) (first : U32) (hf : first.val ≤ 504)
    (m : Slice ChainsRow) (hm : m.val.length = 8) (dst : Slice Node) (hd : dst.val.length = 8)
    (i : Usize) (hi : i.val < 8) :
    ∃ (x : Node) (j : Usize),
      run15_loop0.body (seedWords pk) (pkAddr p) first m 1#usize 8#usize dst i =
        ok (.cont (dst.set i x,j)) ∧ j.val = i.val+1 ∧
      Split.bytes x = T shake_128s pk (addr p first i) ((m.val[i.val]'(by simp [hm,hi])).val.flatMap Split.bytes) := by
  obtain ⟨w,s,hw,hs,es⟩ := address_start p pk hp first hf i hi
  obtain ⟨r,hr,er⟩ := success (Slice.index_usize_spec m i (by simp [hm,hi]))
  obtain ⟨t,q,ht,hq,et⟩ := read_message _ _ r hr s
  have absorbed : absorb 136 (pk ++ (addr p first i).bytes ++ r.val.flatMap Split.bytes) = (t,8*q.val) := by
    unfold absorb at es ⊢
    rw [List.foldl_append,es,et]
  have final : permute_lanes_2 (grid (padded (t,8*q.val))) =
      ok (grid (finalize 136 31 (absorb 136 (pk ++ (addr p first i).bytes ++ r.val.flatMap Split.bytes)))) := by
    rw [absorbed,perm];rfl
  obtain ⟨x,hx,ex⟩ := write pk (addr p first i) (r.val.flatMap Split.bytes) dst i (by omega)
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  have count := lane_count dst i (by omega)
  have len : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
  rw [len] at count
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE at count
  have zero15 : Mono.array_from_fn_mut 25#usize run.closure15.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (grid State.zero) := zero_grid
  have seed15 : run15_loop0_loop0 two (seedWords pk) 1#usize (grid State.zero) =
      ok (grid (absorb 136 pk).1) := seed_start pk hp
  have msg15 : run15_loop0_loop3 two ⟨0#usize,35#usize⟩ m i 1#usize (grid s) 6#usize =
      ok (grid t,q) := ht
  have pad15 : run15_loop0_loop4 one (grid t) q =
      ok (grid (padded (t,8*q.val))) := pad t q hq
  have write15 : run15_loop0_loop5 two one dst i
      (grid (finalize 136 31 (absorb 136 (pk ++ (addr p first i).bytes ++ r.val.flatMap Split.bytes)))) =
      ok (dst.set i x) := hx
  refine ⟨x,j,?_,ej,?_⟩
  · rw [run15_loop0.body,ite_eq_left (show i < 8#usize from hi)]
    simp only [lift,bind_ok,count,zero15,Mono.range_into_iter,
      clone_pk,typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE]
    erw [seed15,bind_ok,hw,bind_ok,hs,bind_pair,msg15,bind_pair,pad15,bind_ok,final,bind_ok,write15,bind_ok,hj]
  · simpa only [er] using ex

end SlhSignRelease.Path.Consecutive.Compress

open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease.Path.Consecutive
open Direct SlhSignRelease.Path.Consecutive.Batch Sponge SlhSignRelease.Path.Consecutive.Compress
variable (p : Site)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def Compression (s : Suite) (pk : Bytes) : Prop :=
  ∀ (first : U32), first.val ≤ 504 → ∀ (m : Slice ChainsRow), m.val.length = 8 →
    ∀ (dst : Slice Node), dst.val.length = 8 →
    ∃ out, t_many_1 s (pkAddr p) first m dst = ok out ∧ out.val.length = 8 ∧
      ∀ j (hj : j < out.val.length) (hm : j < m.val.length),
        Split.bytes out.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs p.top (first.val+j)))
          (m.val[j].val.flatMap Split.bytes)

theorem t_many_refines (s : Suite) (pk : Bytes) (hs : Prepared s pk) : Compression p s pk := by
  intro first hf m hm dst hd
  let inv (n : Nat) (a : Slice Node) := a.val.length = 8 ∧
    ∀ j (_ : j < n) (hj : j < a.val.length) (hm : j < m.val.length),
      Split.bytes a.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs p.top (first.val+j)))
        (m.val[j].val.flatMap Split.bytes)
  have go (n : Nat) (i : Usize) (a : Slice Node) (hi : i.val+n = 8) (ha : inv i.val a) :
      ∃ out, run15_loop0 (seedWords pk) (pkAddr p) first m a 1#usize 8#usize i = ok out ∧
        inv 8 out := by
    induction n generalizing i a with
    | zero =>
      refine ⟨a,?_,by rw [Nat.add_zero] at hi; rw [← hi];exact ha⟩
      unfold run15_loop0
      rw [loop.eq_1];dsimp only
      rw [run15_loop0.body,ite_eq_right (by change ¬ i.val < 8;omega),bind_ok]
    | succ n ih =>
      obtain ⟨x,j,hx,ej,ex⟩ := compress_one p pk hs.1 first hf m hm a ha.1 i (by omega)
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
      unfold run15_loop0 at ho ⊢
      rw [loop.eq_1];dsimp only;rw [hx,bind_ok];exact ho
  obtain ⟨out,ho,lo,eo⟩ := go 8 0#usize dst rfl ⟨hd,fun _ h => False.elim (by simp at h)⟩
  let job : TMany1 := ⟨s.pk_seed,pkAddr p,first,m,dst⟩
  have hcount : core.cmp.impls.OrdUsize.min dst.len m.len = 8#usize := by
    have l : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
    have r : m.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hm])
    rw [l,r];unfold core.cmp.impls.OrdUsize.min;simp
  have run : run15 job = ok {job with out := out} := by
    unfold run15
    simp only [job, hcount, hs.2.1,lift,bind_ok,typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  have soft : TMany1.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold TMany1.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run15 job) _ = _
    rw [run,bind_ok]
  refine ⟨out,?_,lo,fun j hj hm => eo j (by omega) hj hm⟩
  rw [t_many_1,t_many_portable]
  erw [soft,bind_ok,bind_ok]

end SlhSignRelease.Path.Consecutive
