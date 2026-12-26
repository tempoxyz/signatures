import RpqBinary.Lemmas

/-!
# The \`Runs\` judgement and the one-step rule

\`Runs n s P\`: from \`s\`, exactly \`n\` steps of the model over \`Program.code\`
succeed (no fetch, decode or alignment fault) and end in a state satisfying \`P\`.
-/

namespace RpqBinary
open Program

def Runs (n : Nat) (s : S) (P : S → Prop) : Prop := ∃ t, run code n s = some t ∧ P t

theorem Runs.done {s : S} {P : S → Prop} (h : P s) : Runs 0 s P := ⟨s, rfl, h⟩

theorem step_eq (s : S) : step code s = (fetch s.pc).bind (fun i => exec i s) := by
  unfold step fetch
  cases hc : code s.pc with
  | none => simp
  | some w => cases hd : decode w <;> simp [hd]

/-- The one-step rule, in the form \`simp\` evaluates: fetch, then execute. -/
theorem Runs.succ {n : Nat} {s : S} {P : S → Prop}
    (h : match fetch s.pc with
      | some i => (match exec i s with | some t => Runs n t P | none => False)
      | none => False) : Runs (n + 1) s P := by
  split at h
  · rename_i i hf
    split at h
    · rename_i t he
      obtain ⟨u, hu, hp⟩ := h
      refine ⟨u, ?_, hp⟩
      show (match step code s with | none => none | some s' => run code n s') = some u
      rw [step_eq, hf]; simp [he, hu]
    · exact h.elim
  · exact h.elim

theorem run_add (a b : Nat) (s : S) :
    run code (a + b) s = (run code a s).bind (run code b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    show (match step code s with | none => none | some s' => run code (a + b) s') =
      (match step code s with | none => none | some s' => run code a s').bind (run code b)
    cases step code s with
    | none => rfl
    | some s' => exact ih s'

theorem Runs.seq {a b : Nat} {s : S} {P Q : S → Prop} (h : Runs a s P)
    (k : ∀ t, P t → Runs b t Q) : Runs (a + b) s Q := by
  obtain ⟨t, ht, hp⟩ := h
  obtain ⟨u, hu, hq⟩ := k t hp
  exact ⟨u, by rw [run_add, ht]; exact hu, hq⟩

theorem Runs.mono {n : Nat} {s : S} {P Q : S → Prop} (h : Runs n s P) (k : ∀ t, P t → Q t) :
    Runs n s Q := by
  obtain ⟨t, ht, hp⟩ := h; exact ⟨t, ht, k t hp⟩

theorem Runs.run_eq {n : Nat} {s : S} {P : S → Prop} (h : Runs n s P) :
    ∃ t, run code n s = some t ∧ P t := h

end RpqBinary

/-- One symbolic step: fetch the (now literal) pc, decode via the generated
\`fetch_<addr>\` lemmas, execute, and normalize the successor state. -/
macro "rstep" : tactic => `(tactic| (apply RpqBinary.Runs.succ; simp (disch := first | decide | bv_omega) only [*, rpq_fetch, RpqBinary.exec, RpqBinary.X, RpqBinary.XSP, RpqBinary.setX, RpqBinary.setXSP,
  RpqBinary.next, RpqBinary.setFlags, RpqBinary.base, RpqBinary.shiftBy, RpqBinary.logOp, RpqBinary.condHolds,
  RpqBinary.addSubW_add, RpqBinary.addSubW_sub, RpqBinary.upd_same, RpqBinary.upd_ne, RpqBinary.read64, RpqBinary.read128,
  RpqBinary.write64, RpqBinary.write128, RpqBinary.sw32, RpqBinary.extr_ror, RpqBinary.ex_lo, RpqBinary.ex_hi,
  RpqBinary.moviImm_zero, BitVec.zero_or, BitVec.add_assoc, ↓reduceIte, Nat.reduceEqDiff, BitVec.shiftLeft_zero, BitVec.setWidth_zero, RpqBinary.sw_zero, RpqBinary.zero_or', BitVec.add_zero, BitVec.reduceOfInt, decide_true, decide_false, ne_eq, not_false_eq_true, Bool.true_and, BitVec.reduceAdd, ite_true, ite_false, Bool.not_true, Bool.not_false,
  Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true]))


/-- \`rstep\` that also resolves branch conditions and reads over earlier
stores, discharging the side conditions with \`bv_omega\`. -/
macro "rstepb" : tactic => `(tactic| (apply RpqBinary.Runs.succ; simp (disch := first | decide | (unfold RpqBinary.Disj; decide) | (apply RpqBinary.disj_add; unfold RpqBinary.Disj; decide) | (apply RpqBinary.disj_add0l; unfold RpqBinary.Disj; decide) | (apply RpqBinary.disj_add0r; unfold RpqBinary.Disj; decide) | bv_omega | (unfold RpqBinary.Disj; constructor <;> bv_omega)) only [*, rpq_fetch, RpqBinary.exec, RpqBinary.X, RpqBinary.XSP, RpqBinary.setX, RpqBinary.setXSP,
  RpqBinary.next, RpqBinary.setFlags, RpqBinary.base, RpqBinary.shiftBy, RpqBinary.logOp, RpqBinary.condHolds,
  RpqBinary.addSubW_add, RpqBinary.addSubW_sub, RpqBinary.upd_same, RpqBinary.upd_ne, RpqBinary.read64, RpqBinary.read128,
  RpqBinary.write64, RpqBinary.write128, RpqBinary.sw32, RpqBinary.extr_ror, RpqBinary.ex_lo, RpqBinary.ex_hi,
  RpqBinary.moviImm_zero, BitVec.zero_or, BitVec.add_assoc, ↓reduceIte, Nat.reduceEqDiff, BitVec.shiftLeft_zero, BitVec.setWidth_zero, RpqBinary.sw_zero, RpqBinary.zero_or', BitVec.add_zero, BitVec.reduceOfInt, decide_true, decide_false, ne_eq, not_false_eq_true, Bool.true_and, BitVec.reduceAdd, ite_true, ite_false, Bool.not_true, Bool.not_false,
  Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
  RpqBinary.read32_write32_same, RpqBinary.read32_write32_disj, BitVec.add_sub_cancel,
  Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.reduceMod, BitVec.toNat_ofNat, Nat.reducePow, decide_eq_false, RpqBinary.ite_neg']))

