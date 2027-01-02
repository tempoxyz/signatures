import Release.Path.TFinish
import Release.Path.IndexedIndex

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_pk_gen_indexed
namespace SlhSignRelease.Path.Indexed.Compress
open Direct SlhSignRelease.Path.Indexed.Batch Sponge Lanes
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

open SlhSignRelease.Batch (one_next add_zero lane_count)
open SlhSignRelease.Path.Compress
variable (p : Site)

def addr (first : Slice U32) (base : Usize) := wotsPkAdrs (wotsLeafAdrs p.top (key first base.val))

theorem select_pk (first : Slice U32) (hf : first.val.length = 7) (base : Usize) (hb : base.val < 7) :
    ∃ a, closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call first (pkAddr p,base) = ok a ∧
      Address.wots a = addr p first base := by
  obtain ⟨j,hj,ej⟩ := success (Slice.index_usize_spec first base (by simp [Slice.length,hf,hb]))
  unfold closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call
  change ∃ a, Std.bind (Slice.index_usize first base) _ = ok a ∧ _
  rw [hj,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [Address.wots,ej,key,List.getElem?_eq_getElem (show base.val < first.val.length by omega),addr,pkAddr,Site.top,Ht.location,wotsPkAdrs,wotsLeafAdrs,Adrs.setTypeAndClear,WOTS_PK]

theorem address_start (pk : Bytes) (hp : pk.length = 16) (first : Slice U32) (hf : first.val.length = 7)
    (base : Usize) (hb : base.val < 7) :
    ∃ w s, run6_loop0_loop1 one first base scratch (pkAddr p) = ok w ∧
      run6_loop0_loop2 ⟨0#usize,ADRS⟩ 1#usize (grid (absorb 136 pk).1) 2#usize w =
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
  · have body : run6_loop0_loop1.body first base one scratch (pkAddr p) =
        ok (.cont (⟨1#usize,1#usize⟩,w,a)) := by
      rw [run6_loop0_loop1.body,one,one_next,bind_pair];dsimp only
      erw [add_zero,lift,bind_ok,ha,bind_ok,hab,bind_ok,scratch_zero,bind_pair,
        lift,Array.to_slice_mut,bind_pair,hw,bind_ok]
    unfold run6_loop0_loop1
    rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    rw [run6_loop0_loop1.body,Wire.range_next_ge _ _ (by simp),bind_pair]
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

theorem compress_one (pk : Bytes) (hp : pk.length = 16) (first : Slice U32) (hf : first.val.length = 7)
    (m : Slice ChainsRow) (hm : m.val.length = 7) (dst : Slice Node) (hd : dst.val.length = 7)
    (i : Usize) (hi : i.val < 7) :
    ∃ (x : Node) (j : Usize),
      run6_loop0.body (seedWords pk) (pkAddr p) first m 1#usize 7#usize dst i =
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
  have len : dst.len = 7#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
  rw [len] at count
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE at count
  refine ⟨x,j,?_,ej,?_⟩
  · rw [run6_loop0.body,ite_eq_left (show i < 7#usize from hi)]
    simp only [lift,bind_ok,count,zero_grid,Mono.range_into_iter,
      clone_pk,typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE]
    erw [seed_start pk hp,bind_ok,hw,bind_ok,hs,bind_pair,ht,bind_pair,pad _ _ hq,bind_ok,final,bind_ok,hx,bind_ok,hj]
  · simpa only [er] using ex

end SlhSignRelease.Path.Indexed.Compress

open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease.Path.Indexed
open Direct SlhSignRelease.Path.Indexed.Batch Sponge SlhSignRelease.Path.Indexed.Compress
variable (p : Site)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def Compression (s : Suite) (pk : Bytes) : Prop :=
  ∀ (first : Slice U32), first.val.length = 7 → ∀ (m : Slice ChainsRow), m.val.length = 7 →
    ∀ (dst : Slice Node), dst.val.length = 7 →
    ∃ out, t_many s (pkAddr p) first m dst = ok out ∧ out.val.length = 7 ∧
      ∀ j (hj : j < out.val.length) (hm : j < m.val.length),
        Split.bytes out.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs p.top (key first j)))
          (m.val[j].val.flatMap Split.bytes)

theorem t_many_refines (s : Suite) (pk : Bytes) (hs : Prepared s pk) : Compression p s pk := by
  intro first hf m hm dst hd
  let inv (n : Nat) (a : Slice Node) := a.val.length = 7 ∧
    ∀ j (_ : j < n) (hj : j < a.val.length) (hm : j < m.val.length),
      Split.bytes a.val[j] = T shake_128s pk (wotsPkAdrs (wotsLeafAdrs p.top (key first j)))
        (m.val[j].val.flatMap Split.bytes)
  have go (n : Nat) (i : Usize) (a : Slice Node) (hi : i.val+n = 7) (ha : inv i.val a) :
      ∃ out, run6_loop0 (seedWords pk) (pkAddr p) first m a 1#usize 7#usize i = ok out ∧
        inv 7 out := by
    induction n generalizing i a with
    | zero =>
      refine ⟨a,?_,by rw [Nat.add_zero] at hi; rw [← hi];exact ha⟩
      unfold run6_loop0
      rw [loop.eq_1];dsimp only
      rw [run6_loop0.body,ite_eq_right (by change ¬ i.val < 7;omega),bind_ok]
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
      unfold run6_loop0 at ho ⊢
      rw [loop.eq_1];dsimp only;rw [hx,bind_ok];exact ho
  obtain ⟨out,ho,lo,eo⟩ := go 7 0#usize dst rfl ⟨hd,fun _ h => False.elim (by simp at h)⟩
  let job : TMany := ⟨s.pk_seed,pkAddr p,first,m,dst⟩
  have hcount : core.cmp.impls.OrdUsize.min dst.len m.len = 7#usize := by
    have l : dst.len = 7#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
    have r : m.len = 7#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hm])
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

end SlhSignRelease.Path.Indexed
