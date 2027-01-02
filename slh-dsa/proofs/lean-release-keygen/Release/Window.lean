import Release.LeafBlock

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhKeygenRelease.Sponge
namespace SlhKeygenRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Lanes

theorem window (st : State × Nat) (ws : Slice U64) (n : Nat) (hn : st.2 + n < 17) :
    (rateWords st ws n).2 = st.2 + n ∧
    ∀ j, j < 25 → (rateWords st ws n).1.get j = if st.2 ≤ j ∧ j < st.2+n
      then st.1.get j ^^^ (ws.val[j-st.2]?.getD 0#u64).bv else st.1.get j := by
  induction n with
  | zero => simp [rateWords]
  | succ n ih =>
    obtain ⟨hp,hg⟩ := ih (by omega)
    rw [rateWords]
    generalize he : rateWords st ws n = u at *
    rcases u with ⟨s,p⟩
    dsimp only at hp hg ⊢
    rw [ite_eq_right (show ¬p+1 = 17 by omega)]
    refine ⟨by dsimp only; omega, ?_⟩
    intro j hj
    dsimp only
    rw [get_set _ _ _ _ (by omega) hj, hg p (by omega), hg j hj]
    by_cases e : j = p
    · subst j
      simp only [ite_eq_right (show ¬(st.2 ≤ p ∧ p < st.2+n) by omega),
        ite_eq_left (show st.2 ≤ p ∧ p < st.2+(n+1) by omega), ite_true,
        show p - st.2 = n by omega]
    · split_ifs <;> first | rfl | omega

theorem cap_eq (s t : State) (ht : clearCapacity t = t)
    (h : ∀ j, 17 ≤ j → j < 25 → s.get j = t.get j) : clearCapacity s = s := by
  have hz (j : Nat) (hj : 17 ≤ j) (hl : j < 25) : s.get j = 0#64 := by
    rw [h j hj hl, ← ht]
    rcases show j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold clearCapacity
  cases s
  simp only [State.mk.injEq]
  repeat' apply And.intro
  all_goals first | trivial | exact (hz 17 (by decide) (by decide)).symm |
    exact (hz 18 (by decide) (by decide)).symm | exact (hz 19 (by decide) (by decide)).symm |
    exact (hz 20 (by decide) (by decide)).symm | exact (hz 21 (by decide) (by decide)).symm |
    exact (hz 22 (by decide) (by decide)).symm | exact (hz 23 (by decide) (by decide)).symm |
    exact (hz 24 (by decide) (by decide)).symm

end SlhKeygenRelease.Batch
