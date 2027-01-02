import Release.Funs
import Spec.Keccak
import Lean
open Aeneas Aeneas.Std Result

namespace SlhSignRelease

private theorem step {α β : Type} (x : Result α) (f : α → Result β) (a : α) (b : β)
    (hx : x = ok a) (hy : f a = ok b) : Aeneas.Std.bind x f = ok b := by
  rw [hx, bind_ok, hy]

private def bounded (n : Nat) (h : decide (n < 32) = true) : Usize :=
  UScalar.ofNatCore n (by have := of_decide_eq_true h; scalar_tac)

private theorem add_small (x y : Usize) (h : decide (x.val + y.val < 32) = true) :
    lift (x.wrapping_add y) = ok (bounded (x.val + y.val) h) := by
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by
    rw [UScalar.size_def]; have := of_decide_eq_true h; scalar_tac)]
  rfl

private theorem mul_small (x y : Usize) (h : decide (x.val * y.val < 32) = true) :
    lift (x.wrapping_mul y) = ok (bounded (x.val * y.val) h) := by
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt (by
    rw [UScalar.size_def]; have := of_decide_eq_true h; scalar_tac)]
  rfl

private theorem list_index (α : Type) (n : Usize) (l : List α) (h : l.length = n.val)
    (i : Usize) (hi : decide (i.val < n.val) = true) :
    Array.index_usize (Array.from l h) i =
      ok (l[i.val]'(by rw [h]; exact of_decide_eq_true hi)) := by
  have hh : i.val < l.length := by rw [h]; exact of_decide_eq_true hi
  unfold Array.index_usize
  change (match (Array.from (n := n) l h).val[i.val]? with
    | none => fail Error.arrayOutOfBounds | some x => ok x) = _
  rw [Array.from_val, List.getElem?_eq_getElem hh]

private theorem list_index_mut (α : Type) (n : Usize) (l : List α) (h : l.length = n.val)
    (i : Usize) (hi : decide (i.val < n.val) = true) :
    Array.index_mut_usize (Array.from l h) i =
      ok (l[i.val]'(by rw [h]; exact of_decide_eq_true hi),
        fun x => Array.from (n := n) (l.set i.val x) (by simp [h])) := by
  unfold Array.index_mut_usize
  rw [list_index α n l h i hi, bind_tc_ok]
  delta Aeneas.Std.Array.set
  simp only [Array.from_val]

section
open Lean Meta Elab Tactic

/-- Construct a proof term by reducing successful binds, keeping array storage
in list form. All bounds are checked by the kernel with the index lemmas. -/
private def evalOk : Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "bind depth exceeded"
  | fuel+1, e => do
      let t ← whnfHeadPred e fun t => pure (!(t.isAppOf ``Aeneas.Std.bind || t.isAppOf ``Result.ok ||
        t.isAppOf ``Aeneas.Std.Array.index_usize || t.isAppOf ``Aeneas.Std.Array.index_mut_usize))
      if t.isAppOf ``Aeneas.Std.Array.index_usize || t.isAppOf ``Aeneas.Std.Array.index_mut_usize then
        let #[α, len, arr, i] := t.getAppArgs | throwError "index arguments"
        let some a ← whnfUntil arr ``Aeneas.Std.Array.from | throwError "array expected"
        let l := a.appFn!.appArg!
        let nm := if t.isAppOf ``Aeneas.Std.Array.index_usize then ``list_index else ``list_index_mut
        let pr := mkApp6 (mkConst nm) α len l a.appArg! i (← mkEqRefl (mkConst ``Bool.true))
        let some (_, _, rhs) := (← inferType pr).eq? | throwError "expected read equality"
        return (rhs.appArg!, pr)
      if t.isAppOf ``Result.ok then
        let v := t.appArg!
        if v.isAppOf ``Usize.wrapping_mul || v.isAppOf ``Usize.wrapping_add then
          let lemmaName := if v.isAppOf ``Usize.wrapping_mul then ``mul_small else ``add_small
          let pr := mkApp3 (mkConst lemmaName) v.appFn!.appArg! v.appArg! (← mkEqRefl (mkConst ``Bool.true))
          let some (_, _, rhs) := (← inferType pr).eq? | throwError "expected index equality"
          return (rhs.appArg!, pr)
        return (v, ← mkEqRefl t)
      unless t.isAppOf ``Aeneas.Std.bind do
        throwError "cannot reduce {e.getAppFn} to a successful result, stopped at {t.getAppFn}"
      let #[α, β, x, f] := t.getAppArgs | throwError "expected bind"
      let (a, hx) ← evalOk fuel x
      let (b, hy) ← evalOk fuel (mkApp f a)
      return (b, mkApp8 (mkConst ``step) α β x f a b hx hy)

elab "eval_ok" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, _) := (← g.getType).eq? | throwError "expected equality"
  let (_, h) ← withTransparency .all (evalOk 4096 l)
  closeMainGoal `eval_ok h

end
open Spec.Keccak
set_option maxRecDepth 15000
set_option maxHeartbeats 50000000

def words (s : State) : Array U64 25#usize :=
  Array.make 25#usize (s.toList.map fun w => (⟨w⟩ : U64)) (by rfl)

def state (a : Array U64 25#usize) : State :=
  let w := fun i : Fin 25 => (a.val[i.val]'(by rw [a.property]; exact i.isLt)).bv
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12,
   w 13, w 14, w 15, w 16, w 17, w 18, w 19, w 20, w 21, w 22, w 23, w 24⟩

theorem words_state (a : Array U64 25#usize) : words (state a) = a := by
  apply Std.Array.ext
  apply List.ext_getElem
  · rw [Std.Array.property, Std.Array.property]
  intro i hi _
  have : i < 25 := by rw [Std.Array.property] at hi; exact hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem state_words (s : State) : state (words s) = s := rfl

/-- Each of the five column accumulators starts at zero. -/
private theorem theta_init (a : State) : theta a = (
  let c0 := 0#64 ^^^ a.l0 ^^^ a.l5  ^^^ a.l10 ^^^ a.l15 ^^^ a.l20
  let c1 := 0#64 ^^^ a.l1 ^^^ a.l6  ^^^ a.l11 ^^^ a.l16 ^^^ a.l21
  let c2 := 0#64 ^^^ a.l2 ^^^ a.l7  ^^^ a.l12 ^^^ a.l17 ^^^ a.l22
  let c3 := 0#64 ^^^ a.l3 ^^^ a.l8  ^^^ a.l13 ^^^ a.l18 ^^^ a.l23
  let c4 := 0#64 ^^^ a.l4 ^^^ a.l9  ^^^ a.l14 ^^^ a.l19 ^^^ a.l24
  let d0 := c4 ^^^ c1.rotateLeft 1
  let d1 := c0 ^^^ c2.rotateLeft 1
  let d2 := c1 ^^^ c3.rotateLeft 1
  let d3 := c2 ^^^ c4.rotateLeft 1
  let d4 := c3 ^^^ c0.rotateLeft 1
  ⟨ a.l0  ^^^ d0, a.l1  ^^^ d1, a.l2  ^^^ d2, a.l3  ^^^ d3, a.l4  ^^^ d4,
    a.l5  ^^^ d0, a.l6  ^^^ d1, a.l7  ^^^ d2, a.l8  ^^^ d3, a.l9  ^^^ d4,
    a.l10 ^^^ d0, a.l11 ^^^ d1, a.l12 ^^^ d2, a.l13 ^^^ d3, a.l14 ^^^ d4,
    a.l15 ^^^ d0, a.l16 ^^^ d1, a.l17 ^^^ d2, a.l18 ^^^ d3, a.l19 ^^^ d4,
    a.l20 ^^^ d0, a.l21 ^^^ d1, a.l22 ^^^ d2, a.l23 ^^^ d3, a.l24 ^^^ d4 ⟩) := by
  simp only [BitVec.zero_xor]
  rfl


open slh_dsa_gate_b
open slh_dsa_gate_b.keccak.backends.soft

set_option pp.maxSteps 1500
private theorem round_body (it : core.slice.iter.Iter U64) (s : State)
    (c : U64) (next : core.slice.iter.Iter U64)
    (h : core.slice.iter.IteratorSliceIter.next it = ok (some c, next)) :
    keccak_p_inline_loop.body it (words s) = ok (.cont (next, words (Spec.Keccak.round s c.bv))) := by
  unfold keccak_p_inline_loop.body
  rw [h, bind_ok]
  unfold Spec.Keccak.round
  rw [theta_init]
  eval_ok
open ControlFlow
private theorem bind_step {α β : Type _} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h1 : m = ok a) (h2 : f a = r) : (m >>= f) = r := by
  rw [h1, bind_tc_ok, h2]
private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a + b : Result Std.Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.add a b = ok c ∧ c.val = a.val + b.val
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem rc_spec :
    U64.Insts.KeccakBackendsSoftLaneSize.RC = ok (Array.to_slice keccak.consts.RC) := by
  have hloop : ∀ (rem : ℕ) (i : Std.Usize), rem = 24 - i.val → (hle : i.val ≤ 24) →
      ∀ (acc : Array Std.U64 24#usize),
      (∀ k (hk : k < i.val), acc.val[k]'(by rw [acc.property]; simp; omega) =
        keccak.consts.RC.val[k]'(by rw [keccak.consts.RC.property]; simp; omega)) →
      U64.Insts.KeccakBackendsSoftLaneSize.RC_loop acc i = ok keccak.consts.RC := by
    intro rem
    induction rem with
    | zero =>
      intro i hrem hle acc hacc
      have hi24 : i.val = 24 := by omega
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      apply loop_step_done
      dsimp only
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
      have hlen : (Slice.len (Array.to_slice acc)).val = 24 := by
        simp [Slice.len, Array.to_slice, Slice.from_val, acc.property]
      have hnot : ¬ (i < Slice.len (Array.to_slice acc)) := by
        change ¬ (i.val < (Slice.len (Array.to_slice acc)).val); omega
      simp only [lift, bind_ok, hnot, ↓reduceIte]
      congr 1; congr 1
      have hlist : acc.val = keccak.consts.RC.val :=
        List.ext_getElem (by rw [acc.property, keccak.consts.RC.property])
          (fun k hk1 _ => hacc k (by rw [acc.property] at hk1; simp at hk1; omega))
      exact Std.Array.ext acc keccak.consts.RC hlist
    | succ r ih =>
      intro i hrem hle acc hacc
      have hilt : i.val < 24 := by omega
      have hlen : (Slice.len (Array.to_slice acc)).val = 24 := by
        simp [Slice.len, Array.to_slice, Slice.from_val, acc.property]
      have hlt : i < Slice.len (Array.to_slice acc) := by
        change i.val < (Slice.len (Array.to_slice acc)).val; omega
      have hidx_rc := array_index_ok keccak.consts.RC i (by simp; omega)
      have hmut := array_index_mut_ok acc i (by simp; omega)
      obtain ⟨i1, hi1_eq, hi1_val⟩ := usize_add_ok i 1#usize (by have := i.hBounds; scalar_tac)
      have hi1_val' : i1.val = i.val + 1 := by simpa using hi1_val
      let acc1 := Std.Array.set acc i (keccak.consts.RC.val[i.val]'(by rw [keccak.consts.RC.property]; simp; omega))
      unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      apply loop_step_cont (a' := (acc1, i1))
      · dsimp only
        unfold U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
        simp only [lift, bind_ok, hlt, ↓reduceIte, hidx_rc, hmut, hi1_eq]; rfl
      · apply ih i1 (by omega) (by omega) acc1
        intro k hk
        simp only [acc1, Std.Array.set, Array.from_val]
        by_cases hki : k = i.val
        · subst hki; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega : i.val ≠ k)]
          exact hacc k (by omega)
  unfold U64.Insts.KeccakBackendsSoftLaneSize.RC
  dsimp only
  rw [hloop 24 0#usize rfl (by decide) (Array.repeat 24#usize 0#u64) (fun _ hk => by simp at hk), bind_ok]

private theorem rounds (xs : List U64) (it : core.slice.iter.Iter U64) (s : State)
    (h : it.slice.val.drop it.i = xs) :
    keccak_p_inline_loop it (words s) =
      ok (words ((xs.map U64.bv).foldl Spec.Keccak.round s)) := by
  induction xs generalizing it s with
  | nil =>
    have hge : ¬ it.i < it.slice.len.val := by
      have h' := List.drop_eq_nil_iff.mp h
      simpa [Slice.len] using (Nat.not_lt.mpr h')
    unfold keccak_p_inline_loop
    apply loop_step_done
    have hn : core.slice.iter.IteratorSliceIter.next it =
        ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right hge]
    dsimp only
    unfold keccak_p_inline_loop.body
    rw [hn, bind_ok]
    rfl
  | cons c cs ih =>
    have hi : it.i < it.slice.val.length := by
      have hh := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at hh
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
    let it' := { it with i := it.i + 1 }
    have hn : core.slice.iter.IteratorSliceIter.next it =
        ok (some c, it') := by
      have hl : it.i < it.slice.len.val := by simpa [Slice.len] using hi
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left hl, ← h.1]
      rfl
    unfold keccak_p_inline_loop
    apply loop_step_cont (a' := (it', words (Spec.Keccak.round s c.bv)))
    · exact round_body it s c it' hn
    · exact ih it' _ h.2

theorem keccak_soft_refines (a : Array U64 25#usize) :
    keccak_p a = ok (words (keccakF1600 (state a))) := by
  unfold keccak_p keccak_p_inline
  rw [rc_spec, bind_ok]
  have hchunk : Mono.slice_last_chunk (N := 24#usize) (Array.to_slice keccak.consts.RC) =
      ok (some keccak.consts.RC) := by unfold keccak.consts.RC; rfl
  rw [hchunk, bind_ok]
  simp only [core.option.Option.expect, ofOption, bind_ok,
    Mono.ha_iter, core.slice.Slice.iter]
  have h := rounds keccak.consts.RC.val ⟨Array.to_slice keccak.consts.RC, 0⟩ (state a) (by simp [Array.to_slice, Slice.from_val])
  have hrc : keccak.consts.RC.val.map U64.bv = Spec.Keccak.rc := by
    unfold keccak.consts.RC; rfl
  rw [words_state, hrc] at h
  exact h

end SlhSignRelease

#print axioms SlhSignRelease.step
#print axioms SlhSignRelease.add_small
#print axioms SlhSignRelease.mul_small
#print axioms SlhSignRelease.list_index
#print axioms SlhSignRelease.list_index_mut
#print axioms SlhSignRelease.theta_init
#print axioms SlhSignRelease.round_body
#print axioms SlhSignRelease.bind_step
#print axioms SlhSignRelease.loop_step_done
#print axioms SlhSignRelease.loop_step_cont
#print axioms SlhSignRelease.array_index_ok
#print axioms SlhSignRelease.array_index_mut_ok
#print axioms SlhSignRelease.usize_add_ok
#print axioms SlhSignRelease.rc_spec
#print axioms SlhSignRelease.rounds
