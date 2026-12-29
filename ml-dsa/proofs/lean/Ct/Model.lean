/-!
NOTE: This module is a hand-written monadic `CtM` trace model, NOT a constant-time proof of
Rust MIR or compiled machine code. Binary constant-time trace proofs over pinned x86-64 ELFs
(architectural PC and memory-address leakage model) live in `ml-dsa/proofs/lean-bin-x86/`.

# Constant-Time Leakage Model for ML-DSA

Models microarchitectural side-channel observations (control-flow branch decisions,
memory load/store addresses, and loop trip counts) as an explicit `LeakTrace`.
A computation `f : Pub → Sec → CtM α` is constant-time (`CtIndep f`) iff its emitted
`LeakTrace` is completely independent of the secret input `Sec`, while its return value
genuinely computes over the secret inputs via constant-time ALU and branchless selection ops.
-/

namespace MlDsa.Ct

/-- Observable microarchitectural leakage events. -/
inductive LeakEvent where
  /-- Conditional branch outcome. -/
  | branch (cond : Bool)
  /-- Memory load index. -/
  | memIdx (idx : Nat)
  /-- Memory store index. -/
  | memWrite (idx : Nat)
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

/-- Constant-time fixed-latency ALU operation (add, sub, mul, bitwise): emits NO branch event. -/
def ctOp {α β γ : Type} (op : α → β → γ) (a : α) (b : β) : CtM γ :=
  pure (op a b)

/-- Constant-time bitwise mask (`0` or `x`): emits NO branch event. -/
def ctMask (cond : Bool) (x : Nat) : CtM Nat :=
  ctSelect 0 x cond

/-- Constant-time modular addition in `[0, q)` using branchless `ctSelect`:
    computes `a + b` and conditionally subtracts `q` without emitting a branch event. -/
def ctAddModQ (q a b : Nat) : CtM Nat :=
  let s := a + b
  ctSelect s (s - q) (decide (q ≤ s))

/-- Constant-time modular subtraction in `[0, q)` using branchless `ctSelect`:
    computes `a - b (mod q)` by selecting `a - b` vs `a + q - b` without branching. -/
def ctSubModQ (q a b : Nat) : CtM Nat :=
  ctSelect (a - b) (a + q - b) (decide (a < b))

/-- Public-index array read: records the accessed load index in the trace. -/
def memRead {α : Type} (idx : Nat) (v : α) : CtM α :=
  bind (emit (.memIdx idx)) fun () => pure v

/-- Public-index array write: records the accessed store index in the trace. -/
def memWrite {α : Type} (idx : Nat) (v : α) : CtM α :=
  bind (emit (.memWrite idx)) fun () => pure v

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

theorem ctIndep_ctOp {P S α β γ : Type} (op : α → β → γ) (a : P → S → α) (b : P → S → β) :
    CtIndep (fun p s => CtM.ctOp op (a p s) (b p s)) := by
  intro _ _ _; rfl

theorem ctIndep_ctMask {P S : Type} (c : P → S → Bool) (x : P → S → Nat) :
    CtIndep (fun p s => CtM.ctMask (c p s) (x p s)) := by
  intro _ _ _; rfl

theorem ctIndep_ctAddModQ {P S : Type} (q : P → Nat) (a b : P → S → Nat) :
    CtIndep (fun p s => CtM.ctAddModQ (q p) (a p s) (b p s)) := by
  intro _ _ _; rfl

theorem ctIndep_ctSubModQ {P S : Type} (q : P → Nat) (a b : P → S → Nat) :
    CtIndep (fun p s => CtM.ctSubModQ (q p) (a p s) (b p s)) := by
  intro _ _ _; rfl

theorem ctIndep_memRead {P S α : Type} (idx : P → Nat) (v : P → S → α) :
    CtIndep (fun p s => CtM.memRead (idx p) (v p s)) := by
  intro _ _ _; rfl

theorem ctIndep_memWrite {P S α : Type} (idx : P → Nat) (v : P → S → α) :
    CtIndep (fun p s => CtM.memWrite (idx p) (v p s)) := by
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

theorem val_bind {α β : Type} (m : CtM α) (f : α → CtM β) :
    (CtM.bind m f).val = (f m.val).val := rfl
theorem val_pure {α : Type} (a : α) : (CtM.pure a).val = a := rfl
theorem val_memRead {α : Type} (i : Nat) (v : α) : (CtM.memRead i v).val = v := rfl
theorem val_memWrite {α : Type} (i : Nat) (v : α) : (CtM.memWrite i v).val = v := rfl
theorem val_ctOp {α β γ : Type} (op : α → β → γ) (a : α) (b : β) :
    (CtM.ctOp op a b).val = op a b := rfl
theorem val_ctSelect {α : Type} (a b : α) (c : Bool) :
    (CtM.ctSelect a b c).val = if c then b else a := rfl
theorem val_pubIf_false {α : Type} (t e : CtM α) :
    (CtM.pubIf false t e).val = e.val := rfl
theorem val_pubIf_true {α : Type} (t e : CtM α) :
    (CtM.pubIf true t e).val = t.val := rfl
theorem val_forRange_one {σ : Type} (init : σ) (body : Nat → σ → CtM σ) :
    (CtM.forRange 1 init body).val = (body 0 init).val := rfl

theorem forRange_preserves {σ : Type} (P : σ → Prop) (n : Nat) (init : σ)
    (body : Nat → σ → CtM σ)
    (hinit : P init) (hstep : ∀ i a, i < n → P a → P (body i a).val) :
    P (CtM.forRange n init body).val := by
  unfold CtM.forRange
  suffices ∀ k start a, start + k ≤ n → P a → P (CtM.forRange.go body start k a).val by
    exact this n 0 init (by omega) hinit
  intro k
  induction k with
  | zero => intro _ a _ ha; exact ha
  | succ k ih =>
    intro start a hle ha
    simp only [CtM.forRange.go, val_bind]
    exact ih (start + 1) _ (by omega) (hstep start a (by omega) ha)

theorem forRange_rel_preserves {σ : Type} (R : σ → σ → Prop) (n : Nat)
    (body : Nat → σ → CtM σ)
    (hstep : ∀ i a b, i < n → R a b → R (body i a).val (body i b).val)
    (a₀ b₀ : σ) (h0 : R a₀ b₀) :
    R (CtM.forRange n a₀ body).val (CtM.forRange n b₀ body).val := by
  unfold CtM.forRange
  suffices ∀ k start a b, start + k ≤ n → R a b →
      R (CtM.forRange.go body start k a).val (CtM.forRange.go body start k b).val from
    this n 0 a₀ b₀ (by omega) h0
  intro k; induction k with
  | zero => intro _ _ _ _ h; exact h
  | succ k ih =>
    intro start a b hle h
    simp only [CtM.forRange.go, val_bind]
    exact ih (start + 1) _ _ (by omega) (hstep start a b (by omega) h)

theorem forRange_val_congr {σ : Type} (n : Nat) (init : σ) (b₁ b₂ : Nat → σ → CtM σ)
    (h : ∀ i a, i < n → (b₁ i a).val = (b₂ i a).val) :
    (CtM.forRange n init b₁).val = (CtM.forRange n init b₂).val := by
  unfold CtM.forRange
  suffices ∀ k start a, start + k ≤ n →
      (CtM.forRange.go b₁ start k a).val = (CtM.forRange.go b₂ start k a).val from
    this n 0 init (by omega)
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro start a hle
    simp only [CtM.forRange.go, val_bind, h start a (by omega)]
    exact ih (start + 1) _ (by omega)

theorem forRange_inv_step {σ : Type} (Inv : Nat → σ → Prop) (n : Nat) (init : σ)
    (body : Nat → σ → CtM σ)
    (h0 : Inv 0 init) (hstep : ∀ i a, i < n → Inv i a → Inv (i + 1) (body i a).val) :
    Inv n (CtM.forRange n init body).val := by
  unfold CtM.forRange
  suffices ∀ k start a, start + k = n → Inv start a → Inv n (CtM.forRange.go body start k a).val from
    this n 0 init (Nat.zero_add n) h0
  intro k; induction k with
  | zero => intro start a hsum hinv; subst hsum; exact hinv
  | succ k ih =>
    intro start a hsum hinv
    simp only [CtM.forRange.go, val_bind]
    exact ih (start + 1) _ (by omega) (hstep start a (by omega) hinv)

/-- Non-vacuity of the leakage model: branching on a secret bit via `pubIf` provably
    violates `CtIndep`. -/
theorem pubIf_secret_not_ctIndep :
    ¬ CtIndep (fun (_ : Unit) (s : Bool) => CtM.pubIf s (CtM.pure 1) (CtM.pure 0)) := by
  intro h
  have heq := h () true false
  simp [CtM.pubIf, CtM.bind, CtM.emit, CtM.pure] at heq

end MlDsa.Ct
