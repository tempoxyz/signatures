import MlReleaseAvx2.Keccak
import Release.Wire
import Lean

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open keccak.backends.x86.times4 Lanes.Insts
namespace MlReleaseAvx2.Keccak

/- Proof-producing symbolic evaluation for a fixed round, based on the scalar
suite's index lemmas. Fuel limits tactic recursion only, not MIR execution. -/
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

private theorem plus (x y : Usize) (h : decide (x.val+y.val < 32) = true) :
    (x+y : Result Usize) = ok (bounded (x.val+y.val) h) := by
  obtain ⟨z,hz,ez⟩ := MlRelease.Wire.usize_add_ok x y (by have := of_decide_eq_true h; scalar_tac)
  rw [hz]; apply congrArg Result.ok; apply UScalar.eq_of_val_eq; exact ez

private theorem minus (x y : Usize) (h : decide (y.val ≤ x.val) = true)
    (b : decide (x.val-y.val < 32) = true) :
    (x-y : Result Usize) = ok (bounded (x.val-y.val) b) := by
  change UScalar.sub x y = _
  rw [UScalar.sub,ite_eq_right (by have := of_decide_eq_true h; omega)]
  apply congrArg Result.ok; apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ (x.val-y.val)).toNat = x.val-y.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := of_decide_eq_true b; scalar_tac)]

private theorem rem5 (x : Usize) :
    (x % 5#usize : Result Usize) = ok (bounded (x.val % 5) (by simp; omega)) := by
  change UScalar.rem x 5#usize = _
  unfold UScalar.rem
  rw [ite_eq_left (by decide)]
  apply congrArg Result.ok; apply UScalar.eq_of_val_eq
  exact BitVec.toNat_umod

private theorem assert_avx (h : Features) :
    massert (target_feature_enabled "avx2") = ok () := by simp [massert,h.avx2]

private theorem rol (h : Features) (sse : target_feature_enabled "sse2" = true)
    (a : Word) (n : U32) (hn : decide (0 < n.val ∧ n.val < 64) = true) :
    KeccakBackendsSoftLaneSize.rotate_left (pack a) n = ok (pack fun k => (a k).rotateLeft n.val) :=
  rotate4 h sse a n (of_decide_eq_true hn)

private theorem finished {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) (b : β)
    (h : f a = ok (.done b)) : loop f a = ok b := by rw [loop.eq_1,h,bind_ok]

private theorem continued {α β : Type} (f : α → Result (ControlFlow α β)) (a a' : α) (b : β)
    (h : f a = ok (.cont a')) (t : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1,h,bind_ok]; exact t

open CoreArch.Raw
theorem splat4 (x : U64) : splat x = ok (pack fun _ => x.bv) := by
  unfold splat CoreArch.bitcast
  apply congrArg Result.ok
  apply pack_ext
  intro i
  change getLane (packLanes 256 64 4 fun j =>
    if hj : j < (Array.repeat 4#usize x).val.length then
      (Array.repeat 4#usize x).val[j].bv else 0) 64 i.val = x.bv
  rw [getLane_packLanes _ _ i.isLt (by omega)]
  simp [i.isLt]; fin_cases i <;> rfl

section
open Lean Meta Elab Tactic

private def resultOf (pr : Expr) : MetaM (Expr × Expr) := do
  let some (_, _, rhs) := (← instantiateMVars (← inferType pr)).consumeMData.eq? | throwError "expected equation {pr.getAppFn}"
  return (rhs.appArg!,pr)

private def unpack (v : Expr) : MetaM Expr := do
  let some a ← whnfUntil v ``pack | throwError "expected packed register, got {v.getAppFn}"
  return a.appArg!

/- Reduce one short list update at a time, preserving the packed words.
   Letting many nested updates accumulate makes projection expensive. -/
private def spine : Nat → Expr → MetaM Expr
  | 0, _ => throwError "unexpected round array length"
  | n+1, e => do
    let t ← whnf e
    if t.isAppOf ``List.nil then return t
    unless t.isAppOf ``List.cons do throwError "expected concrete list, found {t.getAppFn}"
    return mkApp t.appFn! (← spine n t.appArg!)

private def evaluate (h sse : Expr) (pi : Option Expr) : Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "round proof ran out of steps"
  | fuel + 1, e => do
    let stop := #[``Aeneas.Std.bind, ``Result.ok, ``Aeneas.Std.loop, ``Aeneas.Std.massert,
      ``Aeneas.Std.Array.index_usize, ``Aeneas.Std.Array.index_mut_usize,
      ``splat, ``UScalar.add, ``UScalar.sub, ``UScalar.rem, ``CoreDefaultDefault.default,
      ``CoreOpsBitBitXorLanes.bitxor, ``CoreOpsBitBitAndLanes.bitand, ``CoreOpsBitNot.not,
      ``KeccakBackendsSoftLaneSize.rotate_left]
    let t ← whnfHeadPred e fun t => pure (!(stop.contains (t.getAppFn.constName?.getD .anonymous) ||
      (pi.isSome && t.isAppOf ``PI_SOURCE)))
    let yes ← mkEqRefl (mkConst ``Bool.true)
    if t.isAppOf ``PI_SOURCE then
      if let some pr := pi then return ← resultOf pr
    if t.isAppOf ``Aeneas.Std.Array.index_usize || t.isAppOf ``Aeneas.Std.Array.index_mut_usize then
      let #[α,len,arr,i] := t.getAppArgs | throwError "index arguments"
      let some a ← whnfUntil arr ``Aeneas.Std.Array.from | throwError "array expected: {arr.getAppFn}"
      let nm := if t.isAppOf ``Aeneas.Std.Array.index_usize then ``list_index else ``list_index_mut
      return ← resultOf (mkApp6 (mkConst nm) α len (← spine 32 a.appFn!.appArg!) a.appArg! i yes)
    if t.isAppOf ``Aeneas.Std.massert then return ← resultOf (mkApp (mkConst ``assert_avx) h)
    if t.isAppOf ``splat then return ← resultOf (mkApp (mkConst ``splat4) t.appArg!)
    if t.isAppOf ``UScalar.add then
      return ← resultOf (mkApp3 (mkConst ``plus) t.appFn!.appArg! t.appArg! yes)
    if t.isAppOf ``UScalar.sub then
      return ← resultOf (mkApp4 (mkConst ``minus) t.appFn!.appArg! t.appArg! yes yes)
    if t.isAppOf ``UScalar.rem then
      return ← resultOf (mkApp (mkConst ``rem5) t.appFn!.appArg!)
    if t.isAppOf ``CoreDefaultDefault.default then return ← resultOf (mkApp (mkConst ``zero4) h)
    if t.isAppOf ``CoreOpsBitNot.not then
      return ← resultOf (mkApp2 (mkConst ``not4) h (← unpack t.appArg!))
    if t.isAppOf ``CoreOpsBitBitXorLanes.bitxor || t.isAppOf ``CoreOpsBitBitAndLanes.bitand then
      let nm := if t.isAppOf ``CoreOpsBitBitXorLanes.bitxor then ``xor4 else ``and4
      return ← resultOf (mkApp3 (mkConst nm) h (← unpack t.appFn!.appArg!) (← unpack t.appArg!))
    if t.isAppOf ``KeccakBackendsSoftLaneSize.rotate_left then
      return ← resultOf (mkApp5 (mkConst ``rol) h sse (← unpack t.appFn!.appArg!) t.appArg! yes)
    if t.isAppOf ``Result.ok then
      let v := t.appArg!
      if v.isAppOf ``Usize.wrapping_mul || v.isAppOf ``Usize.wrapping_add then
        let nm := if v.isAppOf ``Usize.wrapping_mul then ``mul_small else ``add_small
        return ← resultOf (mkApp3 (mkConst nm) v.appFn!.appArg! v.appArg! yes)
      return (v, ← mkEqRefl t)
    if t.isAppOf ``Aeneas.Std.loop then
      let #[α,β,f,a] := t.getAppArgs | throwError "loop arguments"
      let (cf,pr) ← evaluate h sse pi fuel (mkApp f a)
      if cf.isAppOf ``ControlFlow.done then
        return (cf.appArg!,mkApp6 (mkConst ``finished) α β f a cf.appArg! pr)
      unless cf.isAppOf ``ControlFlow.cont do throwError "expected control flow"
      let (b,tail) ← evaluate h sse pi fuel (mkApp t.appFn! cf.appArg!)
      return (b,mkApp8 (mkConst ``continued) α β f a cf.appArg! b pr tail)
    unless t.isAppOf ``Aeneas.Std.bind do
      throwError "cannot reduce {e.getAppFn} to a successful result, stopped at {t.getAppFn}"
    let #[α,β,x,f] := t.getAppArgs | throwError "bind arguments"
    let (a,hx) ← evaluate h sse pi fuel x
    let (b,hy) ← evaluate h sse pi fuel (mkApp f a)
    return (b,mkApp8 (mkConst ``step) α β x f a b hx hy)

elab "round_steps " h:ident sse:ident pi:(ident)? : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,l,_) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "expected equality"
  let p ← pi.mapM fun p => getFVarId p
  let (_,pr) ← withTransparency .all (evaluate (mkFVar (← getFVarId h)) (mkFVar (← getFVarId sse))
    (p.map mkFVar) 2048 l)
  closeMainGoal `round_steps pr

end
end MlReleaseAvx2.Keccak
