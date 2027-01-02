import Release.TWords

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_pk_gen_many
namespace SlhKeygenRelease.Compress
open Direct Batch Sponge Lanes Wots
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem zero_grid :
    Mono.array_from_fn_mut 25#usize run.closure6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut () =
      ok (grid State.zero) := by
  have h : grid State.zero = Array.repeat 25#usize (singleton 0#u64) := by rfl
  rw [h]
  apply tabulate
  intro i hi
  unfold run.closure6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  have hd : (Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [Mono.ha_default, Mono.MonoDefault.default]; rfl
  rw [hd,bind_ok]
  simp only [Array.repeat_val,List.getElem_replicate]

theorem two_start : Mono.range_next_usize two = ok (some 0#usize,⟨1#usize,2#usize⟩) := by
  obtain ⟨k,hk,ek⟩ := Wire.range_next_lt 0#usize 2#usize (by decide)
  rw [two,hk,show k = 1#usize from UScalar.eq_of_val_eq ek]

theorem two_end : Mono.range_next_usize ⟨1#usize,2#usize⟩ = ok (some 1#usize,⟨2#usize,2#usize⟩) := by
  obtain ⟨k,hk,ek⟩ := Wire.range_next_lt 1#usize 2#usize (by decide)
  rw [hk,show k = 2#usize from UScalar.eq_of_val_eq ek]

theorem put_seed (a : Array U64 4#usize) (s : State) (k : Usize) (hk : k.val < 4)
    (v : U64) (hv : Array.index_usize a k = ok v) :
    run6_loop0_loop0_loop0 one a (grid s) k = ok (grid (s.set k.val v.bv)) := by
  have body : run6_loop0_loop0_loop0.body a k one (grid s) =
      ok (.cont (⟨1#usize,1#usize⟩,grid (s.set k.val v.bv))) := by
    rw [run6_loop0_loop0_loop0.body,one,one_next,bind_pair]
    dsimp only
    erw [hv,bind_ok,grid_mut _ _ (by omega),bind_pair,single_mut,bind_pair,set_cell _ _ (by omega)]
  unfold run6_loop0_loop0_loop0
  rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop0_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair]
  dsimp only;rw [bind_ok]

theorem put_both (a : Array U64 4#usize) (x y : U64)
    (hx : Array.index_usize a 0#usize = ok x) (hy : Array.index_usize a 1#usize = ok y) :
    run6_loop0_loop0 two a 1#usize (grid State.zero) =
      ok (grid ((State.zero.set 0 x.bv).set 1 y.bv)) := by
  have h0 := put_seed a State.zero _ (by decide) x hx
  have h1 := put_seed a (State.zero.set 0 x.bv) _ (by decide) y hy
  unfold run6_loop0_loop0
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop0.body,two_start,bind_pair];dsimp only
  erw [Mono.range_into_iter,bind_ok,h0,bind_ok,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop0.body,two_end,bind_pair];dsimp only
  erw [Mono.range_into_iter,bind_ok,h1,bind_ok,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair]
  dsimp only; erw [bind_ok];rfl

theorem seed_start (pk : Bytes) (hp : pk.length = 16) :
    run6_loop0_loop0 two (seedWords pk) 1#usize (grid State.zero) = ok (grid (absorb 136 pk).1) := by
  obtain ⟨x,y,e⟩ := seedShape pk hp.le
  unfold seedWords
  rw [e]
  exact put_both _ ⟨x⟩ ⟨y⟩ rfl rfl

theorem scratch_zero : Array.index_mut_usize scratch 0#usize = ok (blankWords,scratch.set 0#usize) := by
  rw [Array.index_mut_usize,read_element _ _ (by decide),bind_tc_ok];rfl

theorem loaded (a : Array U64 4#usize) (ws : Slice U64) (n : Nat) (h : n ≤ 4)
    (e : a.val.take n = ws.val) : Loaded (scratch.set 0#usize a) ws n := by
  intro k hk
  have h0 : ((scratch.set 0#usize a).val[0]'(by simp)) = a := by
    simp [Array.set_val_eq]
  rw [h0,read_element _ _ (by simp;omega),← e,List.getElem?_take_of_lt hk,
    List.getElem?_eq_getElem (by simp;omega),Option.getD_some]

def addr (first : U32) (base : Usize) := wotsPkAdrs (wotsLeafAdrs Tree.top (first.val + base.val))

theorem select_pk (first : U32) (hf : first.val ≤ 504) (base : Usize) (hb : base.val < 8) :
    ∃ a, closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call first (pkAddr,base) = ok a ∧
      Address.wots a = addr first base := by
  obtain ⟨j,hj,ej⟩ := chain_index base (by omega)
  have e : (first.wrapping_add j).val = first.val + base.val := by
    rw [U32.wrapping_add_val_eq,ej,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]
  unfold closure_3.Insts.CoreOpsFunctionFnPairMutWotsPkUsize.call
  change ∃ a, Std.bind (slh_dsa.wots.chain base) _ = ok a ∧ _
  rw [hj,bind_ok,lift,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [Address.wots,e];rfl

theorem address_start (pk : Bytes) (hp : pk.length = 16) (first : U32) (hf : first.val ≤ 504)
    (base : Usize) (hb : base.val < 8) :
    ∃ w s, run6_loop0_loop1 one first base scratch pkAddr = ok w ∧
      run6_loop0_loop2 ⟨0#usize,ADRS⟩ 1#usize (grid (absorb 136 pk).1) 2#usize w =
        ok (grid s,6#usize) ∧ absorb 136 (pk ++ (addr first base).bytes) = (s,48) := by
  obtain ⟨a,ha,ea⟩ := select_pk first hf base hb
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
  · have body : run6_loop0_loop1.body first base one scratch pkAddr =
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

end SlhKeygenRelease.Compress
