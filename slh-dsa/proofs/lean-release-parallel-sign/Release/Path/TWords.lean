import Release.Path.Site
import Release.Path.TState

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
namespace SlhSignRelease.Path.Compress
open Direct SlhSignRelease.Batch Sponge Lanes
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def Loaded (w : Scratch) (ws : Slice U64) (n : Nat) : Prop :=
  ∀ k : Usize, k.val < n → Array.index_usize (w.val[0]'(by simp)) k = ok (ws.val[k.val]?.getD 0#u64)

abbrev Range := core.ops.range.Range Usize
abbrev Frame := Range × Grid × Usize
abbrev Body := Range → Grid → Usize → Result (ControlFlow Frame (Grid × Usize))

def roundWord (st : State × Nat) (v : U64) :=
  let u := inject st.1 st.2 v
  if st.2 + 1 = 17 then (keccakF1600 u, 0) else (u, st.2+1)

theorem word_loop (body : Body) (ws : Slice U64) (n : Usize) (s : State) (p : Usize)
    (_hp : p.val < 17) (safe : ∀ k, k < n.val → (rateWords (s,p.val) ws k).2 < 17)
    (done : ∀ (a : State) (pos : Usize), body ⟨n,n⟩ (grid a) pos = ok (.done (grid a,pos)))
    (step : ∀ (a : State) (pos i j : Usize), pos.val < 17 → i.val < n.val →
      Mono.range_next_usize ⟨i,n⟩ = ok (some i,⟨j,n⟩) →
      (∃ v : Usize, body ⟨i,n⟩ (grid a) pos =
          ok (.cont (⟨j,n⟩,grid (roundWord (a,pos.val) (ws.val[i.val]?.getD 0#u64)).1,v)) ∧
        v.val = (roundWord (a,pos.val) (ws.val[i.val]?.getD 0#u64)).2) ∨ pos.val + 1 = 17 ∧ n.val = 4)
    (small : n.val = 4 → p.val = 2) :
    ∃ pos : Usize, loop (fun (r,g,k) => body r g k) (⟨0#usize,n⟩,grid s,p) =
      ok (grid (rateWords (s,p.val) ws n.val).1,pos) ∧
      pos.val = (rateWords (s,p.val) ws n.val).2 := by
  have go (k : Nat) (i pos : Usize) (a : State) (hk : i.val+k = n.val)
      (he : rateWords (s,p.val) ws i.val = (a,pos.val)) :
      ∃ z : Usize, loop (fun (r,g,q) => body r g q) (⟨i,n⟩,grid a,pos) =
        ok (grid (rateWords (s,p.val) ws n.val).1,z) ∧ z.val = (rateWords (s,p.val) ws n.val).2 := by
    induction k generalizing i pos a with
    | zero =>
      obtain rfl : i = n := UScalar.eq_of_val_eq (by omega)
      refine ⟨pos,?_,by rw [he]⟩
      rw [loop.eq_1];dsimp only;rw [done,bind_ok,he]
    | succ k ih =>
      have hpos := safe i.val (by omega)
      rw [he] at hpos
      obtain ⟨j,hj,ej⟩ := Wire.range_next_lt i n (by omega)
      rcases step a pos i j hpos (by omega) hj with ⟨z,hz,ez⟩|⟨eq,hn⟩
      · have next : rateWords (s,p.val) ws j.val =
            ((roundWord (a,pos.val) (ws.val[i.val]?.getD 0#u64)).1,z.val) := by
          rw [ej,rateWords,he,ez];rfl
        obtain ⟨v,hv,ev⟩ := ih j z _ (by omega) next
        refine ⟨v,?_,ev⟩
        rw [loop.eq_1];dsimp only;rw [hz,bind_ok];exact hv
      · have := small hn
        have hh := (window (s,p.val) ws i.val (by simp;omega)).1
        rw [he] at hh
        simp only at hh
        omega
  exact go n.val 0#usize p s (by simp) rfl

theorem addr_words (w : Scratch) (ws : Slice U64) (h : Loaded w ws 4) (s : State) :
    run6_loop0_loop2 ⟨0#usize,4#usize⟩ 1#usize (grid s) 2#usize w =
      ok (grid (rateWords (s,2) ws 4).1,6#usize) := by
  have safe (k : Nat) (hk : k < (4#usize).val) : (rateWords (s,(2#usize).val) ws k).2 < 17 := by
    have hkx27 : k < 4 := hk
    rw [(window (s,(2#usize).val) ws k (by simp;omega)).1]; simp;omega
  have done (a : State) (pos : Usize) :
      run6_loop0_loop2.body 1#usize w ⟨4#usize,4#usize⟩ (grid a) pos = ok (.done (grid a,pos)) := by
    rw [run6_loop0_loop2.body, Wire.range_next_ge _ _ (by simp), bind_ok];rfl
  obtain ⟨p,he,ep⟩ := word_loop _ ws 4#usize s 2#usize (by decide) safe done (by
    intro a pos i j hp hi next
    by_cases e : pos.val + 1 = 17
    · exact .inr ⟨e,rfl⟩
    obtain ⟨v,hv,ev⟩ := Wire.wrapping_add_ok pos 1#usize (by scalar_tac)
    refine .inl ⟨v,?_,?_⟩
    · rw [run6_loop0_loop2.body,next,bind_pair];dsimp only
      erw [Mono.range_into_iter,bind_ok,xor_lane a pos i hp w _ (h i hi),bind_ok,hv,lift,bind_ok]
      simp only [roundWord,ite_eq_right e]
    · simp only [roundWord,ite_eq_right e];exact ev) (fun _ => rfl)
  have h6 : p = 6#usize := UScalar.eq_of_val_eq (by rw [ep];rfl)
  subst p
  exact he

theorem msg_words (w : Scratch) (ws : Slice U64) (h : Loaded w ws 2) (s : State)
    (p : Usize) (hp : p.val < 17) :
    ∃ pos : Usize, run6_loop0_loop3_loop1 two 1#usize (grid s) p w =
      ok (grid (rateWords (s,p.val) ws 2).1,pos) ∧ pos.val = (rateWords (s,p.val) ws 2).2 := by
  apply word_loop (run6_loop0_loop3_loop1.body 1#usize w) ws 2#usize s p hp
  · intro k hk
    rcases show k = 0 ∨ k = 1 by simp at hk;omega with rfl|rfl
    · exact hp
    · rw [rateWords,rateWords]; dsimp only;split <;> simp; omega
  · intro a pos
    rw [run6_loop0_loop3_loop1.body,Wire.range_next_ge _ _ (by simp),bind_ok];rfl
  · intro a pos i j hl hi next
    let u := inject a pos.val (ws.val[i.val]?.getD 0#u64)
    have xl : run6_loop0_loop3_loop1_loop0 one (grid a) pos w i = ok (grid u) :=
      xor_lane a pos i hl w _ (h i hi)
    obtain ⟨v,hv,ev⟩ := Wire.wrapping_add_ok pos 1#usize (by scalar_tac)
    have iff : v = RATE ↔ pos.val+1 = 17 := by
      constructor
      · intro e; rw [← show v.val = pos.val+1 from ev,e]; unfold RATE; rfl
      · intro e; apply UScalar.eq_of_val_eq; rw [show v.val = pos.val+1 from ev,e]; unfold RATE;rfl
    left
    rw [run6_loop0_loop3_loop1.body,next,bind_pair]
    dsimp only
    erw [Mono.range_into_iter,bind_ok,xl,bind_ok,hv,lift,bind_ok]
    by_cases e : pos.val+1 = 17
    · refine ⟨0#usize,?_,?_⟩
      · rw [ite_eq_left (iff.mpr e),perm,bind_ok];simp only [roundWord,ite_eq_left e];rfl
      · simp only [roundWord,ite_eq_left e];rfl
    · refine ⟨v,?_,?_⟩
      · rw [ite_eq_right (mt iff.mp e)];simp only [roundWord,ite_eq_right e];rfl
      · simp only [roundWord,ite_eq_right e];exact ev
  · simp

end SlhSignRelease.Path.Compress
