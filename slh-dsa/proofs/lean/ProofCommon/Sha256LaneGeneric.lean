import Aeneas
import Spec.Sha256

open Aeneas Aeneas.Std Result

namespace ProofCommon.Sha256LaneGeneric

open Spec.SHA256

/-- A `W`-wide SIMD register carrying one 32-bit SHA-256 word per lane. -/
abbrev LaneReg (W : Nat) := Fin W → Word

/-- Project lane `j` from an 8-register SHA-256 working state. -/
def laneState {W : Nat} (a : Array (LaneReg W) 8#usize) (j : Fin W) : State :=
  (a.val[0]! j, a.val[1]! j, a.val[2]! j, a.val[3]! j,
   a.val[4]! j, a.val[5]! j, a.val[6]! j, a.val[7]! j)

theorem laneState_make {W : Nat} (a b c d e f g h : LaneReg W) (j : Fin W) :
    laneState (Array.make 8#usize [a, b, c, d, e, f, g, h]) j =
      (a j, b j, c j, d j, e j, f j, g j, h j) := rfl

theorem readSlotOk {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok (a.val[i.val]!) := by
  have hi : i.val < a.val.length := by simpa using h
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, getElem?_pos a.val i.val hi, getElem!_pos a.val i.val hi]

theorem setSame {α : Type u} [Inhabited α] (xs : List α) (i : Nat) (x : α) (hi : i < xs.length) :
    (xs.set i x)[i]! = x := by
  simp [hi]

theorem setOther {α : Type u} [Inhabited α] (xs : List α) (i k : Nat) (x : α) (hne : i ≠ k) :
    (xs.set i x)[k]! = xs[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- Feed-forward addition of initial and post-round SHA-256 working states. -/
def feedForward (left right : State) : State :=
  let (a, b, c, d, e, f, g, h) := left
  let (u, v, w, x, y, z, r, s) := right
  (a + u, b + v, c + w, d + x, e + y, f + z, g + r, h + s)

/-- Bitwise majority factorization used by AVX2 (`(a & b) ^ (c & (a ^ b))`). -/
theorem majority_xor_and (a b c : Word) : (a &&& b) ^^^ (c &&& (a ^^^ b)) = maj a b c := by
  ext i hi
  simp only [maj, BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> decide

/-- Word-schedule recurrence associativity/commutativity helper. -/
theorem schedule_add_rearrange (s0 s1 w16 w7 : Word) :
    (s0 + s1) + (w16 + w7) = s1 + w7 + s0 + w16 := by
  ac_rfl

/-- Round `t1` addition reassociation helper. -/
theorem t1_add_rearrange (h s c w k : Word) :
    (h + s) + (c + (w + k)) = h + s + c + k + w := by
  ac_rfl

/-- Backend-agnostic 16-slot rolling message-schedule ring invariant for `W` parallel lanes. -/
def Ring {W : Nat} (w : Array (LaneReg W) 16#usize) (Wsched : Fin W → List Word) (t : Nat) : Prop :=
  ∀ k, t - 16 ≤ k → k < max 16 t → ∀ j, w.val[k % 16]! j = (Wsched j)[k]!

/-- Backend-agnostic SHA-256 round trace invariant after `t` rounds for `W` parallel lanes. -/
def Trace {W : Nat} (s : Array (LaneReg W) 8#usize) (Wsched : Fin W → List Word)
    (initial : Fin W → State) (t : Nat) : Prop :=
  ∀ j, laneState s j = (List.range t).foldl (round (Wsched j)) (initial j)

/-- Backend-agnostic SHA-256 message-schedule recurrence hypothesis over `W` parallel lanes. -/
abbrev ScheduleRec {W : Nat} (Wsched : Fin W → List Word) : Prop :=
  ∀ k, 16 ≤ k → k < 64 → ∀ j,
    (Wsched j)[k]! = ssig1 (Wsched j)[k - 2]! + (Wsched j)[k - 7]! +
      ssig0 (Wsched j)[k - 15]! + (Wsched j)[k - 16]!

theorem Ring.read {W : Nat} {w : Array (LaneReg W) 16#usize} {Wsched : Fin W → List Word} {t : Nat}
    (hr : Ring w Wsched t) {v : LaneReg W} {idx : Usize} {k : Nat}
    (ev : v = w.val[idx.val]!) (ei : idx.val = k % 16)
    (hlo : t - 16 ≤ k) (hk : k < max 16 t) (j : Fin W) :
    v j = (Wsched j)[k]! := by
  rw [ev, ei]
  exact hr k hlo hk j

theorem Ring.step_lt16 {W : Nat} {w : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {t : Nat}
    (hr : Ring w Wsched t) (ht : t < 16) :
    Ring w Wsched (t + 1) ∧ ∀ j, w.val[t % 16]! j = (Wsched j)[t]! := by
  refine ⟨?_, hr t (by omega) (by omega)⟩
  intro k hlo hhi j
  exact hr k (by omega) (by omega) j

theorem Ring.step_ge16 {W : Nat} {w r : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {t : Nat} {slot : Usize} {nextWord : LaneReg W}
    (hr : Ring w Wsched t) (ht16 : 16 ≤ t)
    (hslot : slot.val = t % 16) (hr_post : r = w.set slot nextWord)
    (hnext : ∀ j, nextWord j = (Wsched j)[t]!) :
    Ring r Wsched (t + 1) ∧ ∀ j, r.val[t % 16]! j = (Wsched j)[t]! := by
  have hn : ∀ j, r.val[t % 16]! j = (Wsched j)[t]! := by
    intro j
    rw [hr_post, Array.set_val_eq, hslot]
    have bound : t % 16 < w.val.length := by simp; omega
    rw [setSame _ _ _ bound]
    exact hnext j
  refine ⟨?_, hn⟩
  intro k hlo hhi j
  by_cases he : k = t
  · subst k; exact hn j
  · have hnslot : slot.val ≠ k % 16 := by omega
    rw [hr_post, Array.set_val_eq, setOther _ _ _ _ hnslot]
    exact hr k (by omega) (by omega) j

theorem Trace.init {W : Nat} (s : Array (LaneReg W) 8#usize) (Wsched : Fin W → List Word) :
    Trace s Wsched (laneState s) 0 :=
  fun _ => rfl

theorem Trace.step {W : Nat} {state s : Array (LaneReg W) 8#usize}
    {Wsched : Fin W → List Word} {initial : Fin W → State} {t : Nat}
    (hs : Trace state Wsched initial t)
    (hround : ∀ j, laneState s j = round (Wsched j) (laneState state j) t) :
    Trace s Wsched initial (t + 1) := by
  intro j
  rw [hround j, hs j, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Sealed combined `(Trace, Ring)` state predicate used to chain unrolled compression steps
without exposing or unfolding `Trace`/`Ring` bodies across step boundaries. -/
@[irreducible]
def StepState {W : Nat} (s : Array (LaneReg W) 8#usize) (w : Array (LaneReg W) 16#usize)
    (Wsched : Fin W → List Word) (initial : Fin W → State) (t : Nat) : Prop :=
  Trace s Wsched initial t ∧ Ring w Wsched t

theorem StepState.mk {W : Nat} {s : Array (LaneReg W) 8#usize} {w : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {initial : Fin W → State} {t : Nat}
    (hs : Trace s Wsched initial t) (hr : Ring w Wsched t) :
    StepState s w Wsched initial t := by
  unfold StepState
  exact ⟨hs, hr⟩

theorem StepState.trace {W : Nat} {s : Array (LaneReg W) 8#usize} {w : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {initial : Fin W → State} {t : Nat}
    (h : StepState s w Wsched initial t) : Trace s Wsched initial t := by
  unfold StepState at h
  exact h.1

theorem StepState.ring {W : Nat} {s : Array (LaneReg W) 8#usize} {w : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {initial : Fin W → State} {t : Nat}
    (h : StepState s w Wsched initial t) : Ring w Wsched t := by
  unfold StepState at h
  exact h.2

/-- Generic step-chaining combinator over sealed `StepState` for unrolled multi-round backends. -/
theorem StepState.bind {W : Nat} {α : Type}
    {stepFn : Array (LaneReg W) 8#usize → Array (LaneReg W) 16#usize →
      Result (Array (LaneReg W) 8#usize × Array (LaneReg W) 16#usize)}
    {state : Array (LaneReg W) 8#usize} {w : Array (LaneReg W) 16#usize}
    {Wsched : Fin W → List Word} {initial : Fin W → State} {t' : Nat}
    (hstep : stepFn state w ⦃ s r => StepState s r Wsched initial t' ⦄)
    {k : Array (LaneReg W) 8#usize × Array (LaneReg W) 16#usize → Result α}
    {P : α → Prop}
    (hk : ∀ s r, StepState s r Wsched initial t' → k (s, r) ⦃ P ⦄) :
    (stepFn state w >>= k) ⦃ P ⦄ :=
  WP.spec_bind hstep (fun ⟨s, r⟩ h => hk s r h)

end ProofCommon.Sha256LaneGeneric
