import Release.Path.ConsecutiveIndex

open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_4UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease.Path.Consecutive.Wots
open Direct Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def Valid (start steps : Slice U32) (n : Nat) :=
  start.val.length = n ∧ steps.val.length = n ∧
    ∀ i (hi : i < start.val.length) (hj : i < steps.val.length),
      start.val[i].val + steps.val[i].val = 15

theorem node_length (x : Node) : (Split.bytes x).length = 16 := by simp [Split.bytes]

def Pending (want : U32) (next : Usize) (i : Nat) (steps : U32) : Prop :=
  0 < steps.val ∧ (steps.val < want.val ∨ (steps.val = want.val ∧ next.val ≤ i))

theorem scan (s : Slice Node) (steps : Slice U32) (want : U32) (i : Usize)
    (hs : s.val.length = 280) (ht : steps.val.length = 280) (hi : i.val ≤ 280) :
    ∃ j : Usize, run_15_loop0_loop0_loop0_loop0 s steps want i = ok j ∧
      i.val ≤ j.val ∧ j.val ≤ 280 ∧
      (∀ h : j.val < 280, (steps.val[j.val]'(by omega)) = want) ∧
      ∀ k, i.val ≤ k → k < j.val → ∀ hk : k < steps.val.length, (steps.val[k]'hk) ≠ want := by
  induction i using (measure (fun u : Usize => 280-u.val)).wf.induction with
  | h i ih =>
    by_cases e : i.val < 280
    · have el : i < s.len := by change i.val < s.len.val; simp [Slice.len,hs,e]
      obtain ⟨v,hv,ev⟩ := success (Slice.index_usize_spec steps i (by simp [Slice.length,ht,e]))
      by_cases eq : v = want
      · have done : run_15_loop0_loop0_loop0_loop0.body s steps want i = ok (.done i) := by
          simp only [run_15_loop0_loop0_loop0_loop0.body,el,↓reduceIte,hv,bind_ok,eq,bne_self_eq_false,
            Bool.false_eq_true]
        refine ⟨i,?_,le_rfl,hi,fun _ => ev.symm.trans eq,fun k h h' _ => by omega⟩
        unfold run_15_loop0_loop0_loop0_loop0
        rw [loop.eq_1,done,bind_ok]
      · obtain ⟨k,hk,ek⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
        simp at ek
        have more : run_15_loop0_loop0_loop0_loop0.body s steps want i = ok (.cont k) := by
          simp only [run_15_loop0_loop0_loop0_loop0.body,el,↓reduceIte,hv,bind_ok,bne_iff_ne,
            ite_eq_left eq,lift,hk]
        obtain ⟨j,hj,lo,up,hit,skip⟩ := ih k (by change 280-k.val < 280-i.val;omega) (by omega)
        refine ⟨j,?_,by omega,up,hit,?_⟩
        · unfold run_15_loop0_loop0_loop0_loop0 at hj ⊢
          rw [loop.eq_1,more,bind_ok]; exact hj
        intro l h h' _
        by_cases r : l = i.val
        · subst l; exact fun he => eq (ev.trans he)
        · exact skip l (by omega) h' (by omega)
    · have done : run_15_loop0_loop0_loop0_loop0.body s steps want i = ok (.done i) := by
        have el : ¬ i < s.len := by change ¬ i.val < s.len.val; simp [Slice.len,hs,e]
        simp only [run_15_loop0_loop0_loop0_loop0.body,ite_eq_right el]
      refine ⟨i,?_,le_rfl,hi,fun h => by omega,fun k h h' _ => by omega⟩
      unfold run_15_loop0_loop0_loop0_loop0
      rw [loop.eq_1,done,bind_ok]

/-- Each successful search visits exactly one pending chain. Exhaustion
means all nonzero chains have been visited, including skipped lengths. -/
theorem seek (s : Slice Node) (steps : Slice U32) (want : U32) (i : Usize)
    (hs : s.val.length = 280) (ht : steps.val.length = 280) (hi : i.val ≤ 280)
    (hw : want.val ≤ 15) :
    ∃ (w : U32) (j : Usize), run_15_loop0_loop0_loop0 s steps want i = ok (w,j) ∧
      w.val ≤ want.val ∧ (w.val = want.val → i.val ≤ j.val) ∧
      (∀ k (hk : k < steps.val.length),
        Pending w j k steps.val[k] ↔ Pending want i k steps.val[k]) ∧
      (w.val > 0 → ∃ hj : j.val < 280, (steps.val[j.val]'(by omega)) = w) := by
  induction want using (measure (fun u : U32 => u.val)).wf.induction generalizing i with
  | h want ih =>
    by_cases pos : want.val > 0
    · have hpos : want > 0#u32 := pos
      obtain ⟨j,hj,lo,up,hit,skip⟩ := scan s steps want i hs ht hi
      have keep (k : Nat) (hk : k < steps.val.length) :
          Pending want j k steps.val[k] ↔ Pending want i k steps.val[k] := by
        by_cases eq : steps.val[k].val = want.val
        · have : k < i.val ∨ j.val ≤ k := by
            by_contra h
            exact skip k (by omega) (by omega) hk (UScalar.eq_of_val_eq eq)
          unfold Pending;omega
        · unfold Pending; omega
      by_cases e : j.val < 280
      · have el : j < s.len := by change j.val < s.len.val; simp [Slice.len,hs,e]
        have done : run_15_loop0_loop0_loop0.body s steps want i = ok (.done (want,j)) := by
          simp only [run_15_loop0_loop0_loop0.body,hpos,↓reduceIte,hj,bind_ok,el]
        refine ⟨want,j,?_,le_rfl,fun _ => lo,keep,fun _ => ⟨e,hit e⟩⟩
        unfold run_15_loop0_loop0_loop0
        rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · let v := U32.wrapping_sub want 1#u32
        have ev : v.val = want.val-1 := by simp [v,UScalar.size_def]; omega
        have el : ¬ j < s.len := by change ¬ j.val < s.len.val; simp [Slice.len,hs,e]
        have more : run_15_loop0_loop0_loop0.body s steps want i = ok (.cont (v,0#usize)) := by
          simp only [run_15_loop0_loop0_loop0.body,hpos,↓reduceIte,hj,bind_ok,ite_eq_right el,lift,v]
        obtain ⟨w,l,he,ew,_,eq,win⟩ := ih v (by change v.val < want.val;omega)
          0#usize (by simp) (by omega)
        refine ⟨w,l,?_,by omega,by omega,?_,win⟩
        · unfold run_15_loop0_loop0_loop0 at he ⊢
          rw [loop.eq_1]; dsimp only; rw [more,bind_ok]; exact he
        intro k hk
        rw [eq k hk,← keep k hk]
        unfold Pending; simp only [show (0#usize).val = 0 by rfl];omega
    · have done : run_15_loop0_loop0_loop0.body s steps want i = ok (.done (want,i)) := by
        rw [run_15_loop0_loop0_loop0.body,ite_eq_right (show ¬ want > 0#u32 from pos)]
      refine ⟨want,i,?_,le_rfl,fun _ => le_rfl,fun _ _ => Iff.rfl,fun e => False.elim (pos e)⟩
      unfold run_15_loop0_loop0_loop0
      rw [loop.eq_1]; dsimp only; rw [done,bind_ok]

end SlhSignRelease.Path.Consecutive.Wots
