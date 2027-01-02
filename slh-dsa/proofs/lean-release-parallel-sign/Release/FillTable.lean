import Release.Kernels
import Release.WotsSign
import Release.Wots
import Release.Table

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_chain_table
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge
namespace SlhParallel.Chains
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Column := Array Node 35#usize
abbrev Row := Array Node 16#usize
abbrev Grid := Array Row 35#usize

def atPos (grid : Grid) (i k : Nat) (hi : i < 35) (hk : k < 16) :=
  Fors.get (Fors.get grid i hi) k hk

theorem update {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (j : Nat) (hj : j < n.val) :
    Fors.get (v.set i x) j hj = if j = i.val then x else Fors.get v j hj := by
  simp only [Fors.get,Array.set_val_eq]
  split
  · subst j; rw [List.getElem_set_self]
  · rw [List.getElem_set_ne (by omega)]

theorem edit {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Mono.ha_index_mut_usize a i = ok (Fors.get a i.val hi, a.set i) := by
  rw [Mono.ha_index_mut_usize,Array.index_mut_usize,read_element _ _ hi,bind_tc_ok];rfl

theorem write_column (cur : Column) (g : Grid) (step : Usize) (hs : step.val < 16) :
    ∃ out, default_loop1_loop0 ⟨0#usize,35#usize⟩ cur g step = ok out ∧
      ∀ i k (hi : i < 35) (hk : k < 16), atPos out i k hi hk =
        if k = step.val then Fors.get cur i hi else atPos g i k hi hk := by
  let inv (n : Nat) (v : Grid) := ∀ i k (hi : i < 35) (hk : k < 16),
    atPos v i k hi hk = if i < n ∧ k = step.val then Fors.get cur i hi else atPos g i k hi hk
  have go (n : Nat) (j : Usize) (v : Grid) (hj : j.val+n = 35) (hv : inv j.val v) :
      ∃ w, default_loop1_loop0 ⟨j,35#usize⟩ cur v step = ok w ∧ inv 35 w := by
    induction n generalizing j v with
    | zero =>
      refine ⟨v,?_,by rw [Nat.add_zero] at hj;rw [← hj];exact hv⟩
      rw [default_loop1_loop0,loop.eq_1];dsimp only
      rw [default_loop1_loop0.body,Wire.range_next_ge _ _ (by simp;omega),bind_pair,bind_ok]
    | succ n ih =>
      have lt : j.val < 35 := by omega
      obtain ⟨l,hl,el⟩ := Wire.range_next_lt j 35#usize lt
      let row := Fors.get v j.val lt
      let v' := v.set j (row.set step (Fors.get cur j.val lt))
      have hv' : inv l.val v' := by
        intro i k hi hk
        unfold inv at hv
        unfold atPos at hv
        unfold v' atPos
        rw [update]
        split
        next he =>
          subst i
          rw [update]
          split
          · rw [ite_eq_left (by omega)]
          · erw [hv j.val k lt hk]
            split_ifs <;> first | rfl | omega
        next =>
          rw [hv i k hi hk]
          split_ifs <;> first | rfl | omega
      obtain ⟨w,hw,ew⟩ := ih l v' (by omega) hv'
      refine ⟨w,?_,ew⟩
      unfold default_loop1_loop0 at hw ⊢
      rw [loop.eq_1];dsimp only
      rw [default_loop1_loop0.body,hl,bind_pair]
      dsimp only
      erw [Mono.ha_index_usize,read_element cur j lt,bind_ok,Batch.ha_clone_u8,bind_ok,
        edit v j lt,bind_pair,Array.index_mut_usize,read_element _ _ hs,bind_tc_ok,bind_pair,bind_ok]
      exact hw
  obtain ⟨w,hw,ew⟩ := go 35 0#usize g (by decide) (by simp [inv])
  refine ⟨w,hw,?_⟩
  intro i k hi hk
  simpa only [hi,true_and] using ew i k hi hk

def expected (sk : Node) (seed : Bytes) (a : Wots.Address) (i k : Nat) :=
  chain shake_128s (wotsSk shake_128s (Split.bytes sk) seed (Wots.view a) i) 0 k seed
    {Wots.view a with word2 := i}

def current (sk : Node) (seed : Bytes) (a : Wots.Address) (n : Nat) (v : Column) :=
  ∀ i (hi : i < 35), Split.bytes (Fors.get v i hi) = expected sk seed a i n

def filled (sk : Node) (seed : Bytes) (a : Wots.Address) (n : Nat) (v : Grid) :=
  ∀ i k (hi : i < 35) (hk : k < 16), k ≤ n →
    Split.bytes (atPos v i k hi hk) = expected sk seed a i k

def counters (n : U32) := (Array.repeat 35#usize n).to_slice

theorem single (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed) (a : Wots.Address)
    (j : U32) (hj : j.val < 15) (v : Column) (hv : current sk seed a j.val v) :
    ∃ out, slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_chains s a ()
      v.to_slice (counters j) (counters 1#u32) = ok out ∧
      current sk seed a (j.val+1) (Array.from_slice v out) := by
  have valid : Wots.Valid (counters j) (counters 1#u32) 35 := by
    refine ⟨by simp [counters],by simp [counters],?_⟩
    intro i hi hk
    simp only [counters, Array.val_to_slice, Array.repeat_val, List.getElem_replicate]
    change j.val + 1 ≤ 15;omega
  obtain ⟨out,ho,lo,eo⟩ := chains_refines s seed hs a v.to_slice _ _ (by simp) valid
  rw [f_chains_eq]
  refine ⟨out,ho,?_⟩
  intro i hi
  have h := eo i (by simp [hi]) (by simp [counters,hi]) (by simp [counters,hi]) (by omega)
  simp only [counters,Array.val_to_slice,Array.repeat_val,List.getElem_replicate] at h
  have e := hv i hi
  simp only [Fors.get,Array.from_slice_val _ _ (show out.val.length = (35#usize).val from lo),h]
  unfold Fors.get at e
  rw [e,expected,expected,Advance.chain_succ]
  simp [chain]

end SlhParallel.Chains
