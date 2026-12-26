/-!
NOTE: This module is a hand-written monadic `CtM` trace model, NOT a constant-time proof of
Rust MIR or compiled machine code. Binary constant-time trace proofs over pinned x86-64 ELFs
(architectural PC and memory-address leakage model) live in `ml-dsa/proofs/lean-bin-x86/`.

# Constant-Time Leakage Model for ML-DSA

Models microarchitectural side-channel observations (control-flow branch decisions,
memory access indices, and variable-time instruction operands) as an explicit `LeakTrace`.
A computation `f : Pub → Sec → CtM α` is constant-time (`CtIndep f`) iff its emitted
`LeakTrace` is completely independent of the secret input `Sec`.
-/

namespace MlDsa.Ct

/-- Observable microarchitectural leakage events. -/
inductive LeakEvent where
  /-- Conditional branch outcome. -/
  | branch (cond : Bool)
  /-- Memory load/store index. -/
  | memIdx (idx : Nat)
  /-- Loop iteration marker (public trip count). -/
  | loopTick (iter : Nat)
  deriving Repr, DecidableEq

/-- Execution leakage trace. -/
abbrev LeakTrace := List LeakEvent

/-- Traced computation monad returning a value paired with its leakage trace. -/
structure CtM (α : Type) where
  val : α
  trace : LeakTrace
  deriving Repr, DecidableEq

namespace CtM

def pure {α : Type} (a : α) : CtM α := ⟨a, []⟩

def bind {α β : Type} (m : CtM α) (f : α → CtM β) : CtM β :=
  let r := f m.val
  ⟨r.val, m.trace ++ r.trace⟩

def emit (ev : LeakEvent) : CtM Unit := ⟨(), [ev]⟩

def map {α β : Type} (f : α → β) (m : CtM α) : CtM β :=
  ⟨f m.val, m.trace⟩

instance : Monad CtM where
  pure := CtM.pure
  bind := CtM.bind

/-- Public conditional branch: records the branch outcome in the trace. -/
def pubIf {α : Type} (c : Bool) (t e : CtM α) : CtM α :=
  bind (emit (.branch c)) fun () => if c then t else e

/-- Constant-time branchless select (`ctutils::CtSelect` / bitwise mask): emits NO branch event. -/
def ctSelect {α : Type} (a b : α) (choice : Bool) : CtM α :=
  pure (if choice then b else a)

/-- Public-index array read: records the accessed index in the trace. -/
def memRead {α : Type} (idx : Nat) (v : α) : CtM α :=
  bind (emit (.memIdx idx)) fun () => pure v

/-- Fixed-bound loop over `0 .. n - 1`, executing `body i` sequentially. -/
def forRange {σ : Type} (n : Nat) (init : σ) (body : Nat → σ → CtM σ) : CtM σ :=
  go 0 n init
where
  go : Nat → Nat → σ → CtM σ
  | _, 0, acc => pure acc
  | i, k + 1, acc =>
    bind (emit (.loopTick i)) fun () =>
      bind (body i acc) fun acc' =>
        go (i + 1) k acc'

end CtM

/-- Constant-time non-interference: for any fixed public input `p`, any two secret inputs
    `s₁, s₂` produce the exact same leakage trace. -/
def CtIndep {P S α : Type} (f : P → S → CtM α) : Prop :=
  ∀ (p : P) (s₁ s₂ : S), (f p s₁).trace = (f p s₂).trace

theorem ctIndep_pure {P S α : Type} (f : P → S → α) :
    CtIndep (fun p s => CtM.pure (f p s)) := by
  intro _ _ _; rfl

theorem ctIndep_emit {P S : Type} (ev : P → LeakEvent) :
    CtIndep (fun (p : P) (_ : S) => CtM.emit (ev p)) := by
  intro _ _ _; rfl

theorem ctIndep_ctSelect {P S α : Type} (a b : P → S → α) (c : P → S → Bool) :
    CtIndep (fun p s => CtM.ctSelect (a p s) (b p s) (c p s)) := by
  intro _ _ _; rfl

theorem ctIndep_memRead {P S α : Type} (idx : P → Nat) (v : P → S → α) :
    CtIndep (fun p s => CtM.memRead (idx p) (v p s)) := by
  intro _ _ _; rfl

theorem ctIndep_bind {P S α β : Type}
    {m : P → S → CtM α} {f : P → S → α → CtM β}
    (hm : CtIndep m)
    (hf : ∀ p s₁ s₂ a₁ a₂, (f p s₁ a₁).trace = (f p s₂ a₂).trace) :
    CtIndep (fun p s => CtM.bind (m p s) (f p s)) := by
  intro p s₁ s₂
  simp only [CtM.bind]
  rw [hm p s₁ s₂, hf p s₁ s₂ (m p s₁).val (m p s₂).val]

theorem ctIndep_pubIf {P S α : Type}
    (c : P → Bool) {t e : P → S → CtM α}
    (ht : CtIndep t) (he : CtIndep e) :
    CtIndep (fun p s => CtM.pubIf (c p) (t p s) (e p s)) := by
  intro p s₁ s₂
  unfold CtM.pubIf CtM.bind CtM.emit
  cases hc : c p
  · simp [hc, he p s₁ s₂]
  · simp [hc, ht p s₁ s₂]

theorem ctIndep_forRange {P S σ : Type}
    (n : P → Nat) (init : P → S → σ) (body : P → S → Nat → σ → CtM σ)
    (hbody : ∀ p i s₁ s₂ acc₁ acc₂, (body p s₁ i acc₁).trace = (body p s₂ i acc₂).trace) :
    CtIndep (fun p s => CtM.forRange (n p) (init p s) (body p s)) := by
  intro p s₁ s₂
  unfold CtM.forRange
  suffices ∀ (k start : Nat) (a₁ a₂ : σ),
      (CtM.forRange.go (body p s₁) start k a₁).trace =
      (CtM.forRange.go (body p s₂) start k a₂).trace by
    exact this (n p) 0 (init p s₁) (init p s₂)
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro start a₁ a₂
    simp only [CtM.forRange.go, CtM.bind, CtM.emit]
    rw [hbody p start s₁ s₂ a₁ a₂, ih (start + 1)]

end MlDsa.Ct
