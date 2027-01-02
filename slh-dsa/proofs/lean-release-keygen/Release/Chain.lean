import Release.Transition

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
namespace SlhKeygenRelease.Advance
open Sponge Batch Direct
set_option maxHeartbeats 60000
set_option maxRecDepth 6000

def Saved (seed msg : Bytes) (s : State) := ∃ (a : Adrs) (x : Bytes),
  let y := finalize 136 31 (absorb 136 (seed ++ a.bytes ++ x))
  s.l6 = y.l0 ∧ s.l7 = y.l1 ∧ msg = T shake_128s seed a x

theorem update_frame (t s y : State) (h : Frame t 6 (rateColumns s)) :
    Frame t 6 (rateColumns (update s y)) := by
  intro j hj hk
  rw [← h j hj hk,rate_get _ _ hj,rate_get _ _ hj]
  have e : update s y = ((s.set 5 (s.l5 + (1#64 <<< 56))).set 6 y.l0).set 7 y.l1 := by
    simp only [update,State.set]
  rw [e,get_set _ _ _ _ (by decide) (by omega),ite_eq_right (by omega),
      get_set _ _ _ _ (by decide) (by omega),ite_eq_right (by omega),
      get_set _ _ _ _ (by decide) (by omega),ite_eq_right (by omega)]

theorem update_capacity (s y : State) (h : clearCapacity s = s) :
    clearCapacity (update s y) = update s y := by
  apply Batch.cap_eq _ s h
  intro j hj hl
  have e : update s y = ((s.set 5 (s.l5 + (1#64 <<< 56))).set 6 y.l0).set 7 y.l1 := by
    simp only [update,State.set]
  rw [e,get_set _ _ _ _ (by decide) hl,ite_eq_right (by omega),
      get_set _ _ _ _ (by decide) hl,ite_eq_right (by omega),
      get_set _ _ _ _ (by decide) hl,ite_eq_right (by omega)]

theorem rounds_succ (s : State) (n : Nat) :
    rounds s (n+1) = update (rounds s n) (keccakF1600 (clearCapacity (rounds s n))) :=
  by unfold rounds iterate; rw [Function.iterate_succ_apply']

theorem chain_succ (seed msg : Bytes) (a : Adrs) (start n : Nat) :
    chain shake_128s msg start (n+1) seed a =
      F shake_128s seed {a with word3 := start+n} (chain shake_128s msg start n seed a) := by
  rw [chain,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl

theorem saved_update (seed msg : Bytes) (a : Adrs) (s : State) :
    Saved seed (F shake_128s seed a msg)
      (update s (finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg)))) := by
  refine ⟨a,msg,?_,?_,?_⟩
  · simp only [update]
  · simp only [update]
  · rfl

theorem chain_step (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (s : State)
    (hc : clearCapacity s = s) (hf : Frame (state t) 6 (rateColumns s))
    (a : Adrs) (x : Bytes) (hm : x.length = 16) (i : Nat) (hi : i < 15)
    (he : s = input (state t) {a with word3 := i} x) :
    let msg := F shake_128s seed {a with word3 := i} x
    let u := update s (keccakF1600 (clearCapacity s))
    msg.length = 16 ∧ u = input (state t) {a with word3 := i+1} msg ∧
      clearCapacity u = u ∧ Frame (state t) 6 (rateColumns u) ∧ Saved seed msg u := by
  let ad := {a with word3 := i}
  let y := finalize 136 31 (absorb 136 (seed ++ ad.bytes ++ x))
  have ep : keccakF1600 (clearCapacity s) = y := by
    rw [hc,he]; exact permute seed hs t ht ad x hm
  dsimp only
  rw [ep]
  refine ⟨?_,?_,update_capacity s y hc,update_frame _ _ y hf,saved_update seed x ad s⟩
  · exact shake256_length (seed ++ ad.bytes ++ x) 16
  · have eq : F shake_128s seed ad x = squeeze 136 y 0 16 := rfl
    rw [he,eq]
    exact replace (state t) (ready seed hs t ht) a x hm i hi y

theorem chain_rounds (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (s : State)
    (hc : clearCapacity s = s) (hf : Frame (state t) 6 (rateColumns s))
    (a : Adrs) (msg : Bytes) (hm : msg.length = 16) (start n : Nat) (hn : start+n ≤ 15)
    (e : s = input (state t) {a with word3 := start} msg) :
    let x := chain shake_128s msg start n seed a
    let y := rounds s n
    x.length = 16 ∧ y = input (state t) {a with word3 := start+n} x ∧
      clearCapacity y = y ∧ Frame (state t) 6 (rateColumns y) ∧
      (0 < n → Saved seed x y) := by
  induction n with
  | zero => exact ⟨hm,e,hc,hf,fun h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨hl,he,cap,frame,_⟩ := ih (by omega)
    obtain ⟨lm,ey,cy,fy,sy⟩ := chain_step seed hs t ht (rounds s n) cap frame a
      (chain shake_128s msg start n seed a) hl (start+n) (by omega) he
    dsimp only
    rw [chain_succ,rounds_succ,← Nat.add_assoc]
    exact ⟨lm,ey,cy,fy,fun _ => sy⟩

end SlhKeygenRelease.Advance
