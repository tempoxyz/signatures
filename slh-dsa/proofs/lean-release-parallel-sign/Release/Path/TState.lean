import Release.Path.Site
import Release.Path.Front

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
namespace SlhSignRelease.Path.Compress
open Direct SlhSignRelease.Batch Sponge Lanes
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

abbrev Grid := Array (Array U64 1#usize) 25#usize
abbrev Scratch := Array (Array U64 4#usize) 8#usize
def grid (s : State) := columns (words s)
def blankWords := Array.repeat 4#usize 0#u64
def scratch := Array.repeat 8#usize blankWords
def one : core.ops.range.Range Usize := ⟨0#usize,1#usize⟩
def two : core.ops.range.Range Usize := ⟨0#usize,2#usize⟩

theorem perm (s : State) : permute_lanes_2 (grid s) = ok (grid (keccakF1600 s)) := by
  rw [permute_lanes_2,keccak.backends.Backend.get_par_f1600_lanes.default,bind_ok,
    grid,par_lanes_refines,state_words]
  rfl

theorem cell (s : State) (j : Nat) (hj : j < 25) :
    (grid s).val[j]'(by simp;omega) = singleton (⟨s.get j⟩ : U64) := by
  simp only [grid,columns,Array.from_val,List.getElem_map]
  have e := lane (words s) j hj
  rw [state_words] at e
  rw [e]

theorem set_cell (s : State) (i : Usize) (hi : i.val < 25) (v : U64) :
    (grid s).set i (singleton v) = grid (s.set i.val v.bv) := by
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  intro j hj _
  have hj' : j < 25 := by simpa using hj
  simp only [Array.set_val_eq]
  rw [cell _ j hj',get_set _ _ _ _ hi hj']
  by_cases h : j = i.val
  · subst j; rw [List.getElem_set_self,ite_eq_left rfl]
  · rw [List.getElem_set_ne (Ne.symm h),cell _ _ hj',ite_eq_right h]

theorem grid_mut (s : State) (i : Usize) (hi : i.val < 25) :
    Array.index_mut_usize (grid s) i = ok (singleton (⟨s.get i.val⟩ : U64), (grid s).set i) := by
  rw [Array.index_mut_usize,read_element _ _ hi,bind_tc_ok,cell _ _ hi]

theorem single_mut (x : U64) : Mono.ha_index_mut_usize (singleton x) 0#usize =
    ok (x, fun y => singleton y) := by
  rw [Mono.ha_index_mut_usize,Array.index_mut_usize,
    show Array.index_usize (singleton x) 0#usize = ok x by rfl,bind_tc_ok]
  rfl

def inject (s : State) (i : Nat) (v : U64) := s.set i (s.get i ^^^ v.bv)

theorem xor_lane (s : State) (pos k : Usize) (hp : pos.val < 17) (w : Scratch)
    (v : U64) (hv : Array.index_usize (w.val[0]'(by simp)) k = ok v) :
    run6_loop0_loop2_loop0 one (grid s) pos w k =
      ok (grid (inject s pos.val v)) := by
  have body : run6_loop0_loop2_loop0.body pos w k one (grid s) =
      ok (.cont (⟨1#usize,1#usize⟩,grid (inject s pos.val v))) := by
    rw [run6_loop0_loop2_loop0.body,one,one_next,bind_pair]
    dsimp only
    erw [read_element w 0#usize (by decide),bind_ok,hv,bind_ok,grid_mut _ _ (by omega),bind_pair,
      single_mut,bind_pair,lift,bind_ok,set_cell _ _ (by omega)]
    rfl
  unfold run6_loop0_loop2_loop0
  rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop2_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair]
  dsimp only;rw [bind_ok]

theorem pad (s : State) (pos : Usize) (hp : pos.val < 17) :
    run6_loop0_loop4 one (grid s) pos =
      ok (grid (padded (s,8*pos.val))) := by
  have last : Usize.wrapping_sub RATE 1#usize = 16#usize := by
    apply UScalar.eq_of_val_eq; simp [RATE,UScalar.size_def]
    rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  have body : run6_loop0_loop4.body pos one (grid s) =
      ok (.cont (⟨1#usize,1#usize⟩,grid (padded (s,8*pos.val)))) := by
    rw [run6_loop0_loop4.body,one,one_next,bind_pair]
    dsimp only
    erw [grid_mut _ _ (by omega),bind_pair,single_mut,bind_pair,lift,bind_ok,lift,bind_ok,
      last,lift,bind_ok,set_cell _ _ (by omega),grid_mut _ _ (by decide),bind_pair,single_mut,
      bind_pair,lift,bind_ok,set_cell _ _ (by decide)]
    simp only [padded,xorByte,show 8*pos.val/8 = pos.val by omega,show 8*pos.val%8 = 0 by omega]
    rfl
  unfold run6_loop0_loop4
  rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop4.body,Wire.range_next_ge _ _ (by simp),bind_pair]
  dsimp only; rw [bind_ok]

end SlhSignRelease.Path.Compress
