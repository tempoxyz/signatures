import Release.Path.Site
import Release.Path.TWords

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_pk_gen_many
namespace SlhSignRelease.Path.Compress
open Direct SlhSignRelease.Batch Sponge Lanes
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
  have hd : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default, Mono.ha_default, Mono.MonoDefault.default]; rfl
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

end SlhSignRelease.Path.Compress
