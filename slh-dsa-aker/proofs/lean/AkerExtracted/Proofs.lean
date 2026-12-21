import AkerExtracted.Types
import AkerExtracted.Funs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Formal Refinement Proofs for `slh-dsa-aker-core`

Every theorem in this module is proved directly over the Rust functions of
`slh-dsa-aker-core` extracted via Charon + Aeneas into `AkerExtracted.{Types,Funs}`.
There are zero standalone hand-written protocol models disconnected from Rust source.
-/

namespace AkerExtracted.Proofs

open Aeneas Aeneas.Std Result Polynomial
open slh_dsa_aker_core

/-! ## 1. Deferred-MAC Non-Leakage: `PartyFsm::open_auth_step` NEVER leaks output shares before MAC check -/

/-- Whenever a session is not aborted and ANY intermediate MAC state is pending
(`prev_own_pending`, `next_chal_pending`, or `acc_dirty`), extracted
`PartyFsm::open_auth_step` strictly returns `Ok FlushCheckFirst` and never emits shares. -/
theorem open_auth_never_leaks_before_mac_check
    (fsm : party_fsm.PartyFsm)
    (h_live : fsm.aborted = false)
    (h_pend : fsm.prev_own_pending = true ∨ fsm.next_chal_pending = true ∨ fsm.acc_dirty = true) :
    party_fsm.PartyFsm.open_auth_step fsm =
      ok (core.result.Result.Ok party_fsm.OpenAuthStep.FlushCheckFirst) := by
  unfold party_fsm.PartyFsm.open_auth_step party_fsm.PartyFsm.has_pending_macs
  simp only [h_live, Bool.false_eq_true, ↓reduceIte]
  rcases h_pend with h1 | h2 | h3
  · simp [h1]
  · cases fsm.prev_own_pending <;> simp [h2]
  · cases fsm.prev_own_pending <;> cases fsm.next_chal_pending <;> simp [h3]

/-- Unconditional non-leakage: if the session is aborted OR has any pending MACs,
extracted `PartyFsm::open_auth_step` NEVER returns `Ok EmitShares`. -/
theorem open_auth_never_emits_when_pending_or_aborted
    (fsm : party_fsm.PartyFsm)
    (h : fsm.aborted = true ∨ fsm.prev_own_pending = true ∨
         fsm.next_chal_pending = true ∨ fsm.acc_dirty = true) :
    party_fsm.PartyFsm.open_auth_step fsm ≠
      ok (core.result.Result.Ok party_fsm.OpenAuthStep.EmitShares) := by
  unfold party_fsm.PartyFsm.open_auth_step party_fsm.PartyFsm.has_pending_macs
  cases ha : fsm.aborted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with hab | h1 | h2 | h3
    · simp [ha] at hab
    · simp [h1]
    · cases fsm.prev_own_pending <;> simp [h2]
    · cases fsm.prev_own_pending <;> cases fsm.next_chal_pending <;> simp [h3]
  · simp

/-- After any successful `PartyFsm::on_exchange` (e.g. a Keccak Beaver round),
`open_auth_step` MUST return `FlushCheckFirst`, and `open_auth_emit_guard` MUST reject. -/
theorem open_auth_after_exchange_requires_flush
    (fsm fsm' : party_fsm.PartyFsm) (peer_has_chal : Bool)
    (h : party_fsm.PartyFsm.on_exchange fsm peer_has_chal =
      ok (core.result.Result.Ok (), fsm')) :
    party_fsm.PartyFsm.open_auth_step fsm' =
      ok (core.result.Result.Ok party_fsm.OpenAuthStep.FlushCheckFirst) ∧
    party_fsm.PartyFsm.open_auth_emit_guard fsm' =
      ok (core.result.Result.Err party_fsm.FsmError.PendingMacsUnchecked) := by
  unfold party_fsm.PartyFsm.on_exchange at h
  cases ha : fsm.aborted <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
  · cases hc : peer_has_chal <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨-, hfsm'⟩
      subst hfsm'
      simp [party_fsm.PartyFsm.open_auth_step, party_fsm.PartyFsm.open_auth_emit_guard,
            party_fsm.PartyFsm.has_pending_macs]
    · cases hp : fsm.prev_own_pending <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        cases h.1
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, hfsm'⟩
        subst hfsm'
        simp [party_fsm.PartyFsm.open_auth_step, party_fsm.PartyFsm.open_auth_emit_guard,
              party_fsm.PartyFsm.has_pending_macs]
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1

/-- After a failed MAC check (`on_check_finish fsm false`), the FSM transitions to
`aborted = true` and every subsequent `open_auth_step` returns `Err SessionAborted`. -/
theorem open_auth_after_failed_check_aborts
    (fsm fsm' : party_fsm.PartyFsm)
    (h : party_fsm.PartyFsm.on_check_finish fsm false =
      ok (core.result.Result.Err party_fsm.FsmError.MacCheckFailed, fsm')) :
    party_fsm.PartyFsm.open_auth_step fsm' =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted) := by
  unfold party_fsm.PartyFsm.on_check_finish at h
  cases ha : fsm.aborted <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, hfsm'⟩
    subst hfsm'
    simp [party_fsm.PartyFsm.open_auth_step]
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1

/-- After any successful `PartyFsm::on_expect`, `open_auth_step` MUST return
`FlushCheckFirst` and `open_auth_emit_guard` MUST reject with `PendingMacsUnchecked`. -/
theorem open_auth_after_expect_requires_flush
    (fsm fsm' : party_fsm.PartyFsm)
    (h : party_fsm.PartyFsm.on_expect fsm =
      ok (core.result.Result.Ok (), fsm')) :
    party_fsm.PartyFsm.open_auth_step fsm' =
      ok (core.result.Result.Ok party_fsm.OpenAuthStep.FlushCheckFirst) ∧
    party_fsm.PartyFsm.open_auth_emit_guard fsm' =
      ok (core.result.Result.Err party_fsm.FsmError.PendingMacsUnchecked) := by
  unfold party_fsm.PartyFsm.on_expect at h
  cases ha : fsm.aborted <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, hfsm'⟩
    subst hfsm'
    simp [party_fsm.PartyFsm.open_auth_step, party_fsm.PartyFsm.open_auth_emit_guard,
          party_fsm.PartyFsm.has_pending_macs]
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1

/-- Once `PartyFsm` enters `aborted = true` (e.g. after a failed MAC check),
every subsequent FSM transition and `open_auth` gate permanently fails with
`Err SessionAborted` and leaves the state unchanged. -/
theorem party_fsm_abort_is_permanent
    (fsm : party_fsm.PartyFsm) (h_ab : fsm.aborted = true) :
    (∀ peer_has_chal, party_fsm.PartyFsm.on_exchange fsm peer_has_chal =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted, fsm)) ∧
    party_fsm.PartyFsm.on_expect fsm =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted, fsm) ∧
    (∀ peer_has_chal, party_fsm.PartyFsm.on_check_start fsm peer_has_chal =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted, fsm)) ∧
    (∀ mac_ok, party_fsm.PartyFsm.on_check_finish fsm mac_ok =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted, fsm)) ∧
    party_fsm.PartyFsm.open_auth_step fsm =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted) ∧
    party_fsm.PartyFsm.open_auth_emit_guard fsm =
      ok (core.result.Result.Err party_fsm.FsmError.SessionAborted) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [party_fsm.PartyFsm.on_exchange, h_ab]
  · simp [party_fsm.PartyFsm.on_expect, h_ab]
  · intro _; simp [party_fsm.PartyFsm.on_check_start, h_ab]
  · intro _; simp [party_fsm.PartyFsm.on_check_finish, h_ab]
  · simp [party_fsm.PartyFsm.open_auth_step, h_ab]
  · simp [party_fsm.PartyFsm.open_auth_emit_guard, h_ab]

/-- Once-only MAC abort accounting directly on extracted `PartyFsm`:
after a live session fails a MAC check (`on_check_finish fsm false`),
1. the first `take_unreported_mac_abort` returns `true` and clears `mac_abort_unreported`,
2. every subsequent `take_unreported_mac_abort` returns `false` without mutating state,
3. `aborted = true` is permanently set (so by `party_fsm_abort_is_permanent`, no later
   transition can ever re-arm `mac_abort_unreported`), ensuring retrying on an already-aborted
   `Party` NEVER double-counts a single MAC abort against `KeyState::MAX_MAC_ABORTS`. -/
theorem party_fsm_mac_abort_counted_at_most_once
    (fsm fsm1 : party_fsm.PartyFsm)
    (h_fail : party_fsm.PartyFsm.on_check_finish fsm false =
      ok (core.result.Result.Err party_fsm.FsmError.MacCheckFailed, fsm1)) :
    ∃ fsm2,
      party_fsm.PartyFsm.take_unreported_mac_abort fsm1 = ok (true, fsm2) ∧
      party_fsm.PartyFsm.take_unreported_mac_abort fsm2 = ok (false, fsm2) ∧
      fsm2.aborted = true ∧
      fsm2.mac_abort_unreported = false := by
  unfold party_fsm.PartyFsm.on_check_finish at h_fail
  cases ha : fsm.aborted <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h_fail
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h_fail
    rcases h_fail with ⟨-, hfsm1⟩
    subst hfsm1
    let fsm2 : party_fsm.PartyFsm :=
      { fsm with prev_own_pending := false, next_chal_pending := false,
                 acc_dirty := false, aborted := true, mac_abort_unreported := false }
    refine ⟨fsm2, ?_, ?_, rfl, rfl⟩
    · simp [party_fsm.PartyFsm.take_unreported_mac_abort, fsm2]
    · simp [party_fsm.PartyFsm.take_unreported_mac_abort, fsm2]
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h_fail
    cases h_fail.1

/-! ## 2. `KeyState` MAC-abort retirement, dual budgets, OTS `c > 0`, WOTS+ uniqueness -/

/-- Once `mac_aborts >= MAX_MAC_ABORTS` (8), extracted `KeyState::begin` ALWAYS fails
with `KeyRetired` and leaves the state untouched. -/
theorem key_state_retired_begin_always_fails
    (s : key_state.KeyState) (mode : key_state.SigningMode)
    (layout : Option key_state.PrefixLayout) (budget : Std.U64)
    (h_ret : s.mac_aborts >= key_state.MAX_MAC_ABORTS) :
    key_state.KeyState.begin s mode layout budget =
      ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s) := by
  unfold key_state.KeyState.begin
  simp [h_ret]

/-- Extracted `KeyState::record_mac_abort` increments `mac_aborts` (saturating)
and once `mac_aborts >= MAX_MAC_ABORTS` (8), returns `Err KeyRetired` and guarantees
that every future `KeyState::begin` fails with `Err KeyRetired`. -/
theorem key_state_mac_abort_retires_key
    (s : key_state.KeyState)
    (h_thresh : s.mac_aborts.val + 1 ≥ key_state.MAX_MAC_ABORTS.val) :
    ∃ s',
      key_state.KeyState.record_mac_abort s =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s') ∧
      s'.mac_aborts >= key_state.MAX_MAC_ABORTS ∧
      (∀ mode layout budget,
        key_state.KeyState.begin s' mode layout budget =
          ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s')) := by
  unfold key_state.KeyState.record_mac_abort
  simp only [lift]
  have hval : (core.num.U64.saturating_add s.mac_aborts 1#u64).val =
      min U64.max (s.mac_aborts.val + 1) := by
    simpa [core.num.U64.saturating_add] using UScalar.saturating_add_val s.mac_aborts 1#u64
  have hmax : key_state.MAX_MAC_ABORTS.val = 8 := by simp [key_state.MAX_MAC_ABORTS]
  have h8le : 8 ≤ U64.max := by scalar_tac
  have hge : core.num.U64.saturating_add s.mac_aborts 1#u64 ≥ key_state.MAX_MAC_ABORTS := by
    change key_state.MAX_MAC_ABORTS.val ≤ (core.num.U64.saturating_add s.mac_aborts 1#u64).val
    rw [hval]
    exact le_min (by omega) h_thresh
  refine ⟨{ s with mac_aborts := core.num.U64.saturating_add s.mac_aborts 1#u64 }, ?_, hge,
    fun mode layout budget => key_state_retired_begin_always_fails _ mode layout budget hge⟩
  simp only [bind_ok, ge_iff_le, hge, ↓reduceIte]

/-- Once `s.mac_aborts >= MAX_MAC_ABORTS` (8), `is_retired` returns `true` and EVERY
key-state operation (`begin`, `register_prefix`, `reserve_wots`) unconditionally fails
with `Err KeyRetired` and leaves `s` unchanged, preventing further global MAC key probing. -/
theorem key_state_retired_all_ops_fail
    (s : key_state.KeyState)
    (h_ret : s.mac_aborts >= key_state.MAX_MAC_ABORTS) :
    key_state.KeyState.is_retired s = ok true ∧
    (∀ mode layout budget,
      key_state.KeyState.begin s mode layout budget =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s)) ∧
    (∀ l c pv,
      key_state.KeyState.register_prefix s l c pv =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s)) ∧
    (∀ addr root,
      key_state.KeyState.reserve_wots s addr root =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold key_state.KeyState.is_retired; simp [h_ret]
  · intro mode layout budget; exact key_state_retired_begin_always_fails s mode layout budget h_ret
  · intro l c pv; unfold key_state.KeyState.register_prefix; simp [h_ret]
  · intro addr root; unfold key_state.KeyState.reserve_wots; simp [h_ret]

/-- For OTS modes (`Hybrid` or `PrefixOts`), calling extracted `KeyState::begin`
with `c = 0` on a non-retired key ALWAYS returns `Err MissingCachedLayers` AND leaves
`s` completely unmodified (mode, layout, attempts, and candidates are NOT mutated/pinned). -/
theorem key_state_ots_rejects_c_zero_without_pin
    (s : key_state.KeyState) (mode : key_state.SigningMode) (l : Std.Usize) (budget : Std.U64)
    (h_not_ret : ¬ (s.mac_aborts >= key_state.MAX_MAC_ABORTS))
    (h_ots : mode = key_state.SigningMode.Hybrid ∨ mode = key_state.SigningMode.PrefixOts) :
    key_state.KeyState.begin s mode (some { l := l, c := 0#usize }) budget =
      ok (core.result.Result.Err key_state.KeyStateError.MissingCachedLayers, s) := by
  unfold key_state.KeyState.begin
  simp only [h_not_ret, ↓reduceIte]
  rcases h_ots with rfl | rfl <;>
  · unfold key_state.mode_requires_cached_layers
    by_cases hl : l = 0#usize <;> simp [hl]

@[step]
private theorem attempts_spec : key_state.ATTEMPTS ⦃ r => r.val = 2 ^ 35 ⦄ := by
  unfold key_state.ATTEMPTS
  step as ⟨r, hr, _⟩
  rw [hr]
  simp [U64.size, U64.numBits]

@[step]
private theorem candidates_spec : key_state.CANDIDATES ⦃ r => r.val = 2 ^ 64 ⦄ := by
  unfold key_state.CANDIDATES
  step as ⟨r, hr, _⟩
  rw [hr]
  simp [U128.size, U128.numBits]

/-- Concrete evaluation of the extracted `KeyState` budget and retirement constants
(`ATTEMPTS = 2^35`, `CANDIDATES = 2^64`, `MAX_MAC_ABORTS = 8`). -/
theorem key_state_constants_spec :
    (key_state.ATTEMPTS ⦃ r => r.val = 2 ^ 35 ⦄) ∧
    (key_state.CANDIDATES ⦃ r => r.val = 2 ^ 64 ⦄) ∧
    key_state.MAX_MAC_ABORTS.val = 8 := by
  refine ⟨attempts_spec, candidates_spec, ?_⟩
  simp [key_state.MAX_MAC_ABORTS]

/-- Dual per-key signing budget enforcement directly on extracted `KeyState::begin`,
parameterized directly by the extracted Rust constants `key_state.ATTEMPTS` and
`key_state.CANDIDATES`: if `budget = 0`, or `attempts >= ATTEMPTS`, or
`candidates + budget > CANDIDATES`, then `KeyState::begin` ALWAYS returns an `Err`
and NEVER mutates `s`. -/
theorem key_state_dual_budget_enforced
    (s : key_state.KeyState) (mode : key_state.SigningMode)
    (layout : Option key_state.PrefixLayout) (budget : Std.U64)
    (att : Std.U64) (cand : Std.U128)
    (h_att : key_state.ATTEMPTS = ok att)
    (h_cand : key_state.CANDIDATES = ok cand)
    (h_bud : budget = 0#u64 ∨ s.attempts ≥ att ∨ s.candidates.val + budget.val > cand.val) :
    key_state.KeyState.begin s mode layout budget ⦃ p =>
      (∃ err, p.1 = core.result.Result.Err err) ∧ p.2 = s ⦄ := by
  unfold key_state.KeyState.begin
  by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp [hret, WP.spec_ok]
  simp only [hret, ↓reduceIte]
  have hcheck : ∀ (lfin : Option key_state.PrefixLayout),
      (if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
       else do
         let i ← key_state.ATTEMPTS
         if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
         else do
           let i1 ← lift (UScalar.cast .U128 budget)
           let o ← lift (U128.checked_add s.candidates i1)
           match o with
           | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
           | some v => do
             let i2 ← key_state.CANDIDATES
             if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i3 ← s.attempts + 1#u64
               ok (core.result.Result.Ok (),
                 { s with mode := some mode, layout := lfin, attempts := i3, candidates := v }))
      ⦃ p => (∃ err, p.1 = core.result.Result.Err err) ∧ p.2 = s ⦄ := by
    intro lfin
    by_cases hb0 : budget = 0#u64
    · simp [hb0, WP.spec_ok]
    simp only [hb0, ↓reduceIte, h_att, bind_ok]
    by_cases hatt : s.attempts >= att
    · simp [hatt, WP.spec_ok]
    simp only [hatt, ↓reduceIte, lift, bind_ok]
    have hcand : s.candidates.val + budget.val > cand.val := by
      rcases h_bud with rfl | ha | hc
      · exact absurd rfl hb0
      · exact absurd ha hatt
      · exact hc
    have hcast : (UScalar.cast .U128 budget).val = budget.val := by scalar_tac
    have hspec := U128.checked_add_bv_spec s.candidates (UScalar.cast .U128 budget)
    cases hadd : U128.checked_add s.candidates (UScalar.cast .U128 budget) with
    | none =>
      simp [WP.spec_ok]
    | some v =>
      rw [hadd] at hspec
      rcases hspec with ⟨_, hv, _⟩
      simp only [h_cand, bind_ok]
      have hgt : v > cand := by change cand.val < v.val; omega
      simp [hgt, WP.spec_ok]
  cases mode
  · -- Standard
    simp only [key_state.mode_requires_cached_layers, key_state.mode_eq, bind_ok,
               Bool.false_eq_true, ↓reduceIte]
    cases layout with
    | some _ => simp [core.option.Option.is_some, WP.spec_ok]
    | none =>
      cases hsl : s.layout with
      | some _ => simp [core.option.Option.is_some, WP.spec_ok]
      | none =>
        simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte]
        cases hsm : s.mode with
        | none => exact hcheck none
        | some old_m =>
          cases old_m <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          · exact hcheck none
          · simp [WP.spec_ok]
          · simp [WP.spec_ok]
          · simp [WP.spec_ok]
  · -- Cached
    simp only [key_state.mode_requires_cached_layers, key_state.mode_eq, bind_ok,
               Bool.false_eq_true, ↓reduceIte]
    cases layout with
    | none => simp [WP.spec_ok]
    | some lc =>
      by_cases hl : lc.l = 0#usize
      · simp [hl, WP.spec_ok]
      simp only [hl, ↓reduceIte]
      cases hsm : s.mode with
      | none =>
        cases hsl : s.layout with
        | none => exact hcheck (some lc)
        | some old_lc =>
          unfold key_state.layout_eq
          by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
            simp [h1, h2, bind_ok, WP.spec_ok]
          exact hcheck (some lc)
      | some old_m =>
        cases old_m <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · cases hsl : s.layout with
          | none => exact hcheck (some lc)
          | some old_lc =>
            unfold key_state.layout_eq
            by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
              simp [h1, h2, bind_ok, WP.spec_ok]
            exact hcheck (some lc)
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · exact ⟨⟨_, rfl⟩, trivial⟩
  · -- Hybrid
    simp only [key_state.mode_requires_cached_layers, bind_ok, ↓reduceIte]
    cases layout with
    | none => simp [WP.spec_ok]
    | some lc =>
      by_cases hl : lc.l = 0#usize
      · simp [hl, WP.spec_ok]
      by_cases hc : lc.c = 0#usize
      · simp [hl, hc, WP.spec_ok]
      simp only [hl, hc, ↓reduceIte]
      cases hsm : s.mode with
      | none =>
        cases hsl : s.layout with
        | none => exact hcheck (some lc)
        | some old_lc =>
          unfold key_state.layout_eq
          by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
            simp [h1, h2, bind_ok, WP.spec_ok]
          exact hcheck (some lc)
      | some old_m =>
        cases old_m <;> simp only [key_state.mode_eq, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · cases hsl : s.layout with
          | none => exact hcheck (some lc)
          | some old_lc =>
            unfold key_state.layout_eq
            by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
              simp [h1, h2, bind_ok, WP.spec_ok]
            exact hcheck (some lc)
        · exact ⟨⟨_, rfl⟩, trivial⟩
  · -- PrefixOts
    simp only [key_state.mode_requires_cached_layers, bind_ok, ↓reduceIte]
    cases layout with
    | none => simp [WP.spec_ok]
    | some lc =>
      by_cases hl : lc.l = 0#usize
      · simp [hl, WP.spec_ok]
      by_cases hc : lc.c = 0#usize
      · simp [hl, hc, WP.spec_ok]
      simp only [hl, hc, ↓reduceIte]
      cases hsm : s.mode with
      | none =>
        cases hsl : s.layout with
        | none => exact hcheck (some lc)
        | some old_lc =>
          unfold key_state.layout_eq
          by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
            simp [h1, h2, bind_ok, WP.spec_ok]
          exact hcheck (some lc)
      | some old_m =>
        cases old_m <;> simp only [key_state.mode_eq, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · exact ⟨⟨_, rfl⟩, trivial⟩
        · cases hsl : s.layout with
          | none => exact hcheck (some lc)
          | some old_lc =>
            unfold key_state.layout_eq
            by_cases h1 : old_lc.l = lc.l <;> by_cases h2 : old_lc.c = lc.c <;>
              simp [h1, h2, bind_ok, WP.spec_ok]
            exact hcheck (some lc)

/-! ### WOTS+ address-to-root uniqueness directly on extracted `KeyState::reserve_wots` -/

private theorem wots_addr_eq_spec (a b : key_state.WotsAddress) :
    key_state.wots_addr_eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold key_state.wots_addr_eq
  cases a with | mk la ta fa =>
  cases b with | mk lb tb fb =>
  by_cases h1 : la = lb <;> by_cases h2 : ta = tb <;> by_cases h3 : fa = fb <;>
    simp [h1, h2, h3, WP.spec_ok]

private theorem bytes_eq_slice_loop_spec (a b : Slice Std.U8) (i : Std.Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    key_state.bytes_eq_slice_loop a b i ⦃ r =>
      r = true ↔ ∀ k (hk : k < a.val.length), i.val ≤ k → a.val[k]'hk =
        b.val[k]'(by omega) ⦄ := by
  unfold key_state.bytes_eq_slice_loop
  apply loop.spec_decr_nat (measure := fun idx : Std.Usize => a.val.length - idx.val)
    (inv := fun idx => ∃ (hlo : i.val ≤ idx.val) (hidx : idx.val ≤ a.val.length),
      ∀ k (hk : k < idx.val), i.val ≤ k →
        a.val[k]'(by omega) = b.val[k]'(by omega))
  · intro idx ⟨hlo, hidx, hpre⟩
    unfold key_state.bytes_eq_slice_loop.body
    by_cases hlt : idx < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt_a : idx.val < a.val.length := by scalar_tac
      have hlt_b : idx.val < b.val.length := by omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hxe : x = a.val[idx.val]'hlt_a := hx
      have hye : y = b.val[idx.val]'hlt_b := hy
      by_cases hne : x != y
      · simp only [hne, ↓reduceIte, WP.spec_ok]
        constructor
        · intro h; cases h
        · intro hall
          have hxy := hall idx.val hlt_a hlo
          rw [← hxe, ← hye] at hxy
          simp [hxy] at hne
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hxy : x = y := UScalar.eq_of_val_eq (by simpa using hne)
        step as ⟨idx1, hidx1⟩
        refine ⟨⟨by scalar_tac, by scalar_tac, fun k hk hki => ?_⟩, by scalar_tac⟩
        by_cases hke : k = idx.val
        · subst hke; rw [← hxe, ← hye, hxy]
        · exact hpre k (by omega) hki
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = a.val.length := by scalar_tac
      constructor
      · intro _ k hk hki; exact hpre k (by omega) hki
      · intro _; exact trivial
  · exact ⟨le_rfl, hi, fun k hk hki => by omega⟩

private theorem bytes_eq_slice_spec (a b : Slice Std.U8) :
    key_state.bytes_eq_slice a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold key_state.bytes_eq_slice
  by_cases hne : Slice.len a != Slice.len b
  · simp only [hne, ↓reduceIte, WP.spec_ok]
    constructor
    · intro h; cases h
    · intro hab
      have hlen : Slice.len a = Slice.len b := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, hab]
      simp [hlen] at hne
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : a.val.length = b.val.length := by simpa using hne
    refine WP.spec_mono (bytes_eq_slice_loop_spec a b 0#usize hlen (by simp)) ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall
      apply List.ext_getElem hlen
      intro k hk1 hk2
      exact hall k hk1 (Nat.zero_le k)
    · intro hab k hk _
      simp [hab]

/-- WOTS+ address-to-root uniqueness directly on extracted `KeyState::reserve_wots`:
if `s` is not retired, `s.wots` already contains a binding for `addr`, and every
existing binding for `addr` in `s.wots` has a root different from `root`, then
`KeyState::reserve_wots s addr root` ALWAYS fails with `WotsRootConflict` and leaves `s` unchanged. -/
theorem key_state_wots_root_unique
    (s : key_state.KeyState) (addr : key_state.WotsAddress) (root : Slice Std.U8)
    (h_not_ret : ¬ (s.mac_aborts >= key_state.MAX_MAC_ABORTS))
    (h_exists : ∃ (k : ℕ) (hk : k < s.wots.val.length), s.wots.val[k].addr = addr)
    (h_diff : ∀ (k : ℕ) (hk : k < s.wots.val.length), s.wots.val[k].addr = addr →
      s.wots.val[k].root.val ≠ root.val) :
    key_state.KeyState.reserve_wots s addr root ⦃ p =>
      p = (core.result.Result.Err key_state.KeyStateError.WotsRootConflict, s) ⦄ := by
  unfold key_state.KeyState.reserve_wots
  simp only [h_not_ret, ↓reduceIte]
  have hloop :
      key_state.KeyState.reserve_wots_loop s.wots addr root 0#usize
        ⦃ p => p = (core.result.Result.Err key_state.KeyStateError.WotsRootConflict, s.wots) ⦄ := by
    unfold key_state.KeyState.reserve_wots_loop
    apply loop.spec_decr_nat (measure := fun idx : Std.Usize => s.wots.val.length - idx.val)
      (inv := fun idx => idx.val ≤ s.wots.val.length ∧
        ∃ (k : ℕ) (hk : k < s.wots.val.length), idx.val ≤ k ∧ s.wots.val[k].addr = addr)
    · intro idx ⟨hidx, k, hk_lt, hk_ge, hk_addr⟩
      unfold key_state.KeyState.reserve_wots_loop.body
      have hlt : idx < alloc.vec.Vec.len s.wots := by
        change idx.val < s.wots.val.length
        omega
      simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < s.wots.val.length := by omega
      step as ⟨wc, hwc⟩
      let* ⟨b_addr, hb_addr⟩ ← wots_addr_eq_spec wc.addr addr
      cases hb_val : b_addr with
      | true =>
        simp only [↓reduceIte]
        have had : wc.addr = addr := hb_addr.mp hb_val
        have hne_root : (alloc.vec.Vec.deref wc.root).val ≠ root.val := by
          have := h_diff idx.val hlt' (by rw [← hwc]; exact had)
          simpa [alloc.vec.Vec.deref, hwc] using this
        let* ⟨b1, hb1⟩ ← bytes_eq_slice_spec (alloc.vec.Vec.deref wc.root) root
        have hb1_false : b1 = false := by
          cases hb : b1
          · rfl
          · exfalso; exact hne_root (hb1.mp hb)
        simp [hb1_false, WP.spec_ok]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have had : wc.addr ≠ addr := fun heq => by
          have := hb_addr.mpr heq; rw [hb_val] at this; cases this
        step as ⟨idx1, hidx1⟩
        have hne_k : idx.val ≠ k := by
          intro heq
          apply had
          rw [hwc]
          simpa [heq] using hk_addr
        exact ⟨by scalar_tac, ⟨k, hk_lt, by scalar_tac, hk_addr⟩, by scalar_tac⟩
    · rcases h_exists with ⟨k, hk_lt, hk_addr⟩
      exact ⟨by simp, ⟨k, hk_lt, Nat.zero_le k, hk_addr⟩⟩
  refine WP.spec_bind hloop ?_
  rintro ⟨r, v⟩ hr
  injection hr with h1 h2
  subst h1 h2
  cases s
  change ok _ ⦃ _ ⦄
  simp [WP.spec_ok]

/-- `first_wots_root l addr r` holds when `addr` appears in `l` and its first occurrence
is bound to root `r`. -/
def first_wots_root (l : List key_state.WotsClaim) (addr : key_state.WotsAddress)
    (r : List Std.U8) : Prop :=
  ∃ (k : ℕ) (hk : k < l.length),
    l[k].addr = addr ∧ l[k].root.val = r ∧ ∀ (j : ℕ) (hj : j < k), l[j].addr ≠ addr

private theorem clone_bytes_loop_spec (src : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (i : Std.Usize) (hi : i.val ≤ src.length)
    (hcap : out.length + (src.length - i.val) ≤ Usize.max) :
    key_state.clone_bytes_loop src out i ⦃ r =>
      r.val = out.val ++ src.val.drop i.val ⦄ := by
  unfold key_state.clone_bytes_loop
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec Std.U8 × Std.Usize => src.length - p.2.val)
    (inv := fun p => p.2.val ≤ src.length ∧
      p.1.length + (src.length - p.2.val) ≤ Usize.max ∧
      p.1.val ++ src.val.drop p.2.val = out.val ++ src.val.drop i.val)
  · rintro ⟨o1, idx⟩ ⟨hidx, hcap1, hinv⟩
    simp only at hidx hcap1 hinv
    dsimp only
    unfold key_state.clone_bytes_loop.body
    by_cases hlt : idx < Slice.len src
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < src.length := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨o2, ho2⟩
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hdrop : src.val.drop idx.val = b :: src.val.drop (idx.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt')]
        congr 1
        exact hb.symm
      rw [ho2, hidx1]
      simpa [List.append_assoc, hdrop] using hinv
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = src.length := by scalar_tac
      have hdrop : src.val.drop idx.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using heq.ge)
      simpa [hdrop] using hinv
  · exact ⟨hi, hcap, rfl⟩

private theorem spec_to_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact False.elim ((WP.spec_vis i k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem clone_bytes_spec (src : Slice Std.U8) :
    key_state.clone_bytes src ⦃ r => r.val = src.val ⦄ := by
  unfold key_state.clone_bytes
  have hcap : (alloc.vec.Vec.new Std.U8).length + (src.length - (0#usize).val) ≤ Usize.max := by
    have := src.property
    simp [alloc.vec.Vec.new, Slice.length] at *
  refine WP.spec_mono (clone_bytes_loop_spec src (alloc.vec.Vec.new Std.U8) 0#usize (by simp) hcap) ?_
  intro r hr
  simpa [alloc.vec.Vec.new] using hr

private theorem reserve_wots_loop_found
    (v : alloc.vec.Vec key_state.WotsClaim) (addr : key_state.WotsAddress)
    (root : Slice Std.U8) (r : List Std.U8)
    (hfirst : first_wots_root v.val addr r) :
    key_state.KeyState.reserve_wots_loop v addr root 0#usize ⦃ p =>
      p = (if r = root.val then core.result.Result.Ok ()
           else core.result.Result.Err key_state.KeyStateError.WotsRootConflict, v) ⦄ := by
  rcases hfirst with ⟨k, hk_lt, hk_addr, hk_root, hk_min⟩
  unfold key_state.KeyState.reserve_wots_loop
  apply loop.spec_decr_nat (measure := fun idx : Std.Usize => k - idx.val)
    (inv := fun idx => idx.val ≤ k)
  · intro idx hidx
    unfold key_state.KeyState.reserve_wots_loop.body
    have hlt_v : idx.val < v.val.length := Nat.lt_of_le_of_lt hidx hk_lt
    have hlt : idx < alloc.vec.Vec.len v := by change idx.val < v.val.length; exact hlt_v
    simp only [hlt, ↓reduceIte]
    step as ⟨wc, hwc⟩
    let* ⟨b_addr, hb_addr⟩ ← wots_addr_eq_spec wc.addr addr
    by_cases heq : idx.val = k
    · have haddr : wc.addr = addr := by rw [hwc]; simpa [heq] using hk_addr
      have hb_true : b_addr = true := hb_addr.mpr haddr
      simp only [hb_true, ↓reduceIte]
      have hwc_root : (alloc.vec.Vec.deref wc.root).val = r := by
        simpa [alloc.vec.Vec.deref, hwc, heq] using hk_root
      let* ⟨b1, hb1⟩ ← bytes_eq_slice_spec (alloc.vec.Vec.deref wc.root) root
      by_cases hrr : r = root.val
      · have hb1_t : b1 = true := hb1.mpr (by rw [hwc_root]; exact hrr)
        simp [hb1_t, hrr, WP.spec_ok]
      · have hb1_f : b1 = false := by
          cases hb : b1
          · rfl
          · exfalso; exact hrr (by rw [← hwc_root]; exact hb1.mp hb)
        simp [hb1_f, hrr, WP.spec_ok]
    · have hlt_k : idx.val < k := Nat.lt_of_le_of_ne hidx heq
      have haddr_ne : wc.addr ≠ addr := by rw [hwc]; exact hk_min idx.val hlt_k
      have hb_false : b_addr = false := by
        cases hb : b_addr
        · rfl
        · exfalso; exact haddr_ne (hb_addr.mp hb)
      simp only [hb_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨idx1, hidx1⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
  · simp

private theorem reserve_wots_loop_not_found
    (v : alloc.vec.Vec key_state.WotsClaim) (addr : key_state.WotsAddress)
    (root : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ v.val.length)
    (hnone : ∀ (j : ℕ) (hj : j < v.val.length), i.val ≤ j → v.val[j].addr ≠ addr) :
    key_state.KeyState.reserve_wots_loop v addr root i =
      (do
        let v1 ← key_state.clone_bytes root
        let v2 ← alloc.vec.Vec.push v ({ addr, root := v1 } : key_state.WotsClaim)
        ok (core.result.Result.Ok (), v2)) := by
  generalize hn : v.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    have heq : i.val = v.val.length := by omega
    rw [key_state.KeyState.reserve_wots_loop, loop]
    unfold key_state.KeyState.reserve_wots_loop.body
    have hnotlt : ¬ (i < alloc.vec.Vec.len v) := by
      change ¬ (i.val < v.val.length); omega
    simp only [hnotlt, ↓reduceIte]
    rcases spec_to_ok (clone_bytes_spec root) with ⟨v1, hv1_eq, _⟩
    rw [hv1_eq, bind_ok]
    unfold alloc.vec.Vec.push
    dsimp only
    split
    · simp [bind_ok]
    · simp [bind_fail]
  | succ m ih =>
    have hlt_v : i.val < v.val.length := by omega
    have hlt : i < alloc.vec.Vec.len v := by change i.val < v.val.length; exact hlt_v
    rw [key_state.KeyState.reserve_wots_loop, loop]
    unfold key_state.KeyState.reserve_wots_loop.body
    simp only [hlt, ↓reduceIte]
    have hidx_sp : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice key_state.WotsClaim) v i
        ⦃ wc => wc = v.val[i.val]'hlt_v ⦄ := by
      step as ⟨wc, hwc⟩; exact hwc
    rcases spec_to_ok hidx_sp with ⟨wc, hwc_eq, hwc_val⟩
    rw [hwc_eq, bind_ok]
    have hne_addr : wc.addr ≠ addr := by rw [hwc_val]; exact hnone i.val hlt_v le_rfl
    rcases spec_to_ok (wots_addr_eq_spec wc.addr addr) with ⟨b_addr, hb_eq, hb_iff⟩
    have hb_false : b_addr = false := by
      cases hb : b_addr
      · rfl
      · exfalso; exact hne_addr (hb_iff.mp hb)
    rw [hb_eq, hb_false, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hi_lt_max : i.val + 1 ≤ Usize.max := by
      have := v.property
      omega
    have hadd_sp : (i + 1#usize) ⦃ i1 => i1.val = i.val + 1 ⦄ := by
      step as ⟨i1, hi1⟩; exact hi1
    rcases spec_to_ok hadd_sp with ⟨i1, hi1_eq, hi1_val⟩
    rw [hi1_eq, bind_ok, bind_ok]
    exact ih i1 (by omega) (fun j hj hge => hnone j hj (by omega)) (by omega)

private theorem vec_push_cases {α : Type} (v : alloc.vec.Vec α) (x : α) :
    (∃ v2, alloc.vec.Vec.push v x = ok v2 ∧ v2.val = v.val ++ [x]) ∨
    alloc.vec.Vec.push v x = fail Error.maximumSizeExceeded := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact Or.inl ⟨_, rfl, by simp [List.concat_eq_append]⟩
  · exact Or.inr rfl

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have h1 : (ok a : Result α) ⦃ x => x = b ⦄ := by rw [h]; simp [WP.spec_ok]
  exact (WP.spec_ok a).mp h1

private theorem fail_ne_ok {α : Type} (e : Error) (a : α) : (fail e : Result α) ≠ ok a := by
  intro h
  have hsp : (fail e : Result α) ⦃ _ => True ⦄ := by rw [h]; simp [WP.spec_ok]
  exact (WP.spec_fail e).mp hsp

private theorem reserve_wots_establishes_first_root
    (s0 s1 : key_state.KeyState) (addr : key_state.WotsAddress) (root1 : Slice Std.U8)
    (h1 : key_state.KeyState.reserve_wots s0 addr root1 =
      ok (core.result.Result.Ok (), s1)) :
    ¬ (s1.mac_aborts >= key_state.MAX_MAC_ABORTS) ∧
    first_wots_root s1.wots.val addr root1.val := by
  unfold key_state.KeyState.reserve_wots at h1
  by_cases hret : s0.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp [hret] at h1
  simp only [hret, ↓reduceIte] at h1
  by_cases hex : ∃ (k : ℕ), ∃ (hk : k < s0.wots.val.length), s0.wots.val[k].addr = addr
  · classical
    let k := Nat.find hex
    have hk_spec : ∃ (hk : k < s0.wots.val.length), s0.wots.val[k].addr = addr := Nat.find_spec hex
    rcases hk_spec with ⟨hk_lt, hk_addr⟩
    have hk_min : ∀ j (hj : j < k), s0.wots.val[j].addr ≠ addr := by
      intro j hj heq
      exact Nat.find_min hex hj ⟨Nat.lt_trans hj hk_lt, heq⟩
    have hfirst0 : first_wots_root s0.wots.val addr s0.wots.val[k].root.val :=
      ⟨k, hk_lt, hk_addr, rfl, hk_min⟩
    have hloop := spec_to_ok (reserve_wots_loop_found s0.wots addr root1 s0.wots.val[k].root.val hfirst0)
    rcases hloop with ⟨⟨r, v⟩, hloop_eq, hloop_val⟩
    rw [hloop_eq, bind_ok] at h1
    have h1' := ok_inj h1
    simp only [Prod.mk.injEq] at h1' hloop_val
    rcases h1' with ⟨hr_ok, hs1⟩
    rcases hloop_val with ⟨hr_if, hv_eq⟩
    subst hs1 hv_eq
    by_cases hrr : s0.wots.val[k].root.val = root1.val
    · refine ⟨hret, ?_⟩
      simpa [hrr] using hfirst0
    · simp only [hrr, ↓reduceIte] at hr_if
      rw [hr_if] at hr_ok
      cases hr_ok
  · have hnone : ∀ (j : ℕ) (hj : j < s0.wots.val.length), (0#usize).val ≤ j → s0.wots.val[j].addr ≠ addr := by
      intro j hj _ heq
      exact hex ⟨j, hj, heq⟩
    have hloop_eq := reserve_wots_loop_not_found s0.wots addr root1 0#usize (by simp) hnone
    rw [hloop_eq] at h1
    rcases spec_to_ok (clone_bytes_spec root1) with ⟨v1, hv1_eq, hv1_val⟩
    rw [hv1_eq, bind_ok] at h1
    rcases vec_push_cases s0.wots ({ addr, root := v1 } : key_state.WotsClaim) with ⟨v2, hpush, hv2_val⟩ | hpush
    · rw [hpush, bind_ok, bind_ok] at h1
      have h1' := ok_inj h1
      simp only [Prod.mk.injEq] at h1'
      rcases h1' with ⟨-, hs1⟩
      subst hs1
      refine ⟨hret, s0.wots.val.length, ?_, ?_, ?_, ?_⟩
      · simp [hv2_val]
      · simp [hv2_val]
      · simp [hv2_val, hv1_val]
      · intro j hj
        have hget : (s0.wots.val ++ [{ addr, root := v1 }])[j]'(by simp; omega) = s0.wots.val[j]'hj :=
          List.getElem_append_left hj
        simp only [hv2_val]
        rw [hget]
        exact hnone j hj (Nat.zero_le j)
    · rw [hpush, bind_fail, bind_fail] at h1
      exact absurd h1 (fail_ne_ok _ _)

private theorem reserve_wots_preserves_first_root
    (s s' : key_state.KeyState) (addr addr' : key_state.WotsAddress)
    (r : List Std.U8) (root' : Slice Std.U8)
    (res : core.result.Result Unit key_state.KeyStateError)
    (hfirst : first_wots_root s.wots.val addr r)
    (hstep : key_state.KeyState.reserve_wots s addr' root' = ok (res, s')) :
    first_wots_root s'.wots.val addr r := by
  unfold key_state.KeyState.reserve_wots at hstep
  by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp only [hret, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, hs'⟩
    subst hs'
    exact hfirst
  simp only [hret, ↓reduceIte] at hstep
  by_cases hex : ∃ (k : ℕ), ∃ (hk : k < s.wots.val.length), s.wots.val[k].addr = addr'
  · classical
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk_lt, hk_addr⟩
    have hk_min : ∀ j (hj : j < k), s.wots.val[j].addr ≠ addr' := by
      intro j hj heq; exact Nat.find_min hex hj ⟨Nat.lt_trans hj hk_lt, heq⟩
    have hfirst' : first_wots_root s.wots.val addr' s.wots.val[k].root.val :=
      ⟨k, hk_lt, hk_addr, rfl, hk_min⟩
    rcases spec_to_ok (reserve_wots_loop_found s.wots addr' root' s.wots.val[k].root.val hfirst')
      with ⟨⟨_, v⟩, hloop_eq, hloop_val⟩
    rw [hloop_eq, bind_ok] at hstep
    have hstep' := ok_inj hstep
    simp only [Prod.mk.injEq] at hstep' hloop_val
    rcases hstep' with ⟨-, hs'⟩
    rcases hloop_val with ⟨-, hv_eq⟩
    subst hs' hv_eq
    exact hfirst
  · have hnone : ∀ (j : ℕ) (hj : j < s.wots.val.length), (0#usize).val ≤ j → s.wots.val[j].addr ≠ addr' := by
      intro j hj _ heq; exact hex ⟨j, hj, heq⟩
    rw [reserve_wots_loop_not_found s.wots addr' root' 0#usize (by simp) hnone] at hstep
    rcases spec_to_ok (clone_bytes_spec root') with ⟨v1, hv1_eq, _⟩
    rw [hv1_eq, bind_ok] at hstep
    rcases vec_push_cases s.wots ({ addr := addr', root := v1 } : key_state.WotsClaim) with ⟨v2, hpush, hv2_val⟩ | hpush
    · rw [hpush, bind_ok, bind_ok] at hstep
      have hstep' := ok_inj hstep
      simp only [Prod.mk.injEq] at hstep'
      rcases hstep' with ⟨-, hs'⟩
      subst hs'
      rcases hfirst with ⟨k, hk_lt, hk_addr, hk_root, hk_min⟩
      refine ⟨k, by simp [hv2_val]; omega, ?_, ?_, ?_⟩
      · simp only [hv2_val]
        rw [List.getElem_append_left hk_lt]
        exact hk_addr
      · simp only [hv2_val]
        rw [List.getElem_append_left hk_lt]
        exact hk_root
      · intro j hj
        simp only [hv2_val]
        rw [List.getElem_append_left (Nat.lt_trans hj hk_lt)]
        exact hk_min j hj
    · rw [hpush, bind_fail, bind_fail] at hstep
      exact absurd hstep (fail_ne_ok _ _)

/-- Explicit WOTS+ one-time key reuse / grafting forgery impossibility directly on
extracted `KeyState::reserve_wots`: starting from ANY `KeyState` `s0`, for any
`(layer, tree, leaf)` address `addr` and any two distinct roots `root1 ≠ root2`,
if `reserve_wots s0 addr root1` succeeds with `Ok ()` producing `s1`, then
`reserve_wots s1 addr root2` MUST fail with `Err WotsRootConflict` and leave `s1`
unchanged — two distinct roots for the same `(layer, tree, leaf)` can NEVER both be accepted. -/
theorem key_state_wots_two_distinct_roots_impossible
    (s0 s1 : key_state.KeyState) (addr : key_state.WotsAddress)
    (root1 root2 : Slice Std.U8)
    (hne : root1.val ≠ root2.val)
    (h1 : key_state.KeyState.reserve_wots s0 addr root1 =
      ok (core.result.Result.Ok (), s1)) :
    key_state.KeyState.reserve_wots s1 addr root2 ⦃ p =>
      p = (core.result.Result.Err key_state.KeyStateError.WotsRootConflict, s1) ⦄ := by
  rcases reserve_wots_establishes_first_root s0 s1 addr root1 h1 with ⟨h_not_ret, hfirst⟩
  unfold key_state.KeyState.reserve_wots
  simp only [h_not_ret, ↓reduceIte]
  have hloop := reserve_wots_loop_found s1.wots addr root2 root1.val hfirst
  simp only [hne, ↓reduceIte] at hloop
  refine WP.spec_bind hloop ?_
  rintro ⟨r, v⟩ hr
  injection hr with h1' h2'
  subst h1' h2'
  cases s1
  change ok _ ⦃ _ ⦄
  simp [WP.spec_ok]

/-- Reflexive-transitive closure of `KeyState::reserve_wots` transitions. -/
inductive WotsReach : key_state.KeyState → key_state.KeyState → Prop
  | refl (s : key_state.KeyState) : WotsReach s s
  | step {s s' s'' : key_state.KeyState} (addr' : key_state.WotsAddress) (root' : Slice Std.U8)
      (res : core.result.Result Unit key_state.KeyStateError) :
      key_state.KeyState.reserve_wots s addr' root' = ok (res, s') →
      WotsReach s' s'' →
      WotsReach s s''

/-- Multi-step WOTS+ grafting forgery impossibility: once `reserve_wots` accepts
`(addr, root1)`, after ANY finite sequence of subsequent `reserve_wots` operations
reaching `s2`, no distinct `root2 ≠ root1` can EVER be accepted for `addr`. -/
theorem key_state_wots_grafting_impossible_after_steps
    (s0 s1 s2 : key_state.KeyState) (addr : key_state.WotsAddress)
    (root1 root2 : Slice Std.U8)
    (hne : root1.val ≠ root2.val)
    (h1 : key_state.KeyState.reserve_wots s0 addr root1 =
      ok (core.result.Result.Ok (), s1))
    (hreach : WotsReach s1 s2) :
    key_state.KeyState.reserve_wots s2 addr root2 ⦃ p =>
      (p.1 = core.result.Result.Err key_state.KeyStateError.KeyRetired ∨
       p.1 = core.result.Result.Err key_state.KeyStateError.WotsRootConflict) ∧
      p.2 = s2 ⦄ := by
  have hfirst1 : first_wots_root s1.wots.val addr root1.val :=
    (reserve_wots_establishes_first_root s0 s1 addr root1 h1).2
  have hpres : ∀ a b, WotsReach a b → first_wots_root a.wots.val addr root1.val →
      first_wots_root b.wots.val addr root1.val := by
    intro a b hr
    induction hr with
    | refl _ => intro h; exact h
    | step addr' root' res hstep _ ih =>
      intro h
      exact ih (reserve_wots_preserves_first_root _ _ addr addr' root1.val root' res h hstep)
  have hfirst2 : first_wots_root s2.wots.val addr root1.val := hpres s1 s2 hreach hfirst1
  unfold key_state.KeyState.reserve_wots
  by_cases hret : s2.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp [hret, WP.spec_ok]
  · simp only [hret, ↓reduceIte]
    have hloop := reserve_wots_loop_found s2.wots addr root2 root1.val hfirst2
    simp only [hne, ↓reduceIte] at hloop
    refine WP.spec_bind hloop ?_
    rintro ⟨r, v⟩ hr
    injection hr with h1' h2'
    subst h1' h2'
    cases s2
    change ok _ ⦃ _ ⦄
    simp [WP.spec_ok]

/-! ## 3. Randomizer joint seed length = 32 bytes (256 bits) & `max_counter` -/

/-- Extracted `randomizer::joint_seed_len` ALWAYS returns 32 bytes (256 bits)
for all SLH-DSA parameter sets (including 128s/128f where `p.n = 16`). -/
theorem randomizer_seed_len_is_32 :
    randomizer.joint_seed_len = ok 32#usize ∧
    randomizer.JOINT_SEED_LEN.val = 32 ∧
    2 ^ (8 * randomizer.JOINT_SEED_LEN.val) = 2 ^ 256 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold randomizer.joint_seed_len randomizer.JOINT_SEED_LEN; rfl
  · unfold randomizer.JOINT_SEED_LEN; decide
  · unfold randomizer.JOINT_SEED_LEN; norm_num

private theorem usize_max_ge_64 : 64 ≤ Usize.max := by scalar_tac

/-- Extracted `randomizer::max_counter` returns `2^(l * hp + 8)` whenever `l > 0`, `hp > 0`,
and `l * hp + 8 < 64`. -/
theorem randomizer_max_counter_spec
    (l hp : Std.Usize) (hl : 0 < l.val) (hhp : 0 < hp.val)
    (hbound : l.val * hp.val + 8 < 64) :
    randomizer.max_counter l hp ⦃ r => r.val = 2 ^ (l.val * hp.val + 8) ⦄ := by
  unfold randomizer.max_counter
  have hl0 : l ≠ 0#usize := fun h => by rw [h] at hl; simp at hl
  have hhp0 : hp ≠ 0#usize := fun h => by rw [h] at hhp; simp at hhp
  simp only [hl0, hhp0, ↓reduceIte, lift, bind_ok]
  have h64 := usize_max_ge_64
  have h8 : (8#usize).val = 8 := by decide
  have hms := Usize.checked_mul_bv_spec l hp
  cases hmul : Usize.checked_mul l hp with
  | none =>
    rw [hmul] at hms; omega
  | some v =>
    rw [hmul] at hms
    rcases hms with ⟨_, hv_val, _⟩
    have has := Usize.checked_add_bv_spec v 8#usize
    cases hadd : Usize.checked_add v 8#usize with
    | none =>
      rw [hadd] at has; omega
    | some v1 =>
      rw [hadd] at has
      rcases has with ⟨_, hv1_val, _⟩
      have hv1 : v1.val = l.val * hp.val + 8 := by omega
      have hlt64 : ¬ (v1 ≥ 64#usize) := by change ¬ (64 ≤ v1.val); omega
      simp only [hadd, hlt64, ↓reduceIte]
      step as ⟨r, hr, _⟩
      have hpow_lt : 2 ^ (l.val * hp.val + 8) < 2 ^ 64 :=
        Nat.pow_lt_pow_right (by decide) hbound
      have hr' : r.val = 2 ^ (l.val * hp.val + 8) % 2 ^ 64 := by
        simpa [U64.size, U64.numBits, Nat.shiftLeft_eq, hv1] using hr
      rw [hr', Nat.mod_eq_of_lt hpow_lt]

/-- Extracted `randomizer::max_counter` returns `0` whenever `l = 0`, `hp = 0`,
or `l * hp + 8 >= 64`, preventing shift-overflow counter wrapping. -/
theorem randomizer_max_counter_zero_on_invalid
    (l hp : Std.Usize) (hbad : l.val = 0 ∨ hp.val = 0 ∨ l.val * hp.val + 8 ≥ 64) :
    randomizer.max_counter l hp = ok 0#u64 := by
  unfold randomizer.max_counter
  by_cases hl : l = 0#usize
  · simp [hl]
  by_cases hhp : hp = 0#usize
  · simp [hl, hhp]
  simp only [hl, hhp, ↓reduceIte, lift, bind_ok]
  have h8 : (8#usize).val = 8 := by decide
  have hge64 : l.val * hp.val + 8 ≥ 64 := by
    rcases hbad with h1 | h2 | h3
    · exact absurd (UScalar.eq_of_val_eq h1) hl
    · exact absurd (UScalar.eq_of_val_eq h2) hhp
    · exact h3
  have hms := Usize.checked_mul_bv_spec l hp
  cases hmul : Usize.checked_mul l hp with
  | none => simp
  | some v =>
    rw [hmul] at hms
    rcases hms with ⟨_, hv_val, _⟩
    have has := Usize.checked_add_bv_spec v 8#usize
    cases hadd : Usize.checked_add v 8#usize with
    | none => simp [hadd]
    | some v1 =>
      rw [hadd] at has
      rcases has with ⟨_, hv1_val, _⟩
      have hcond : v1 ≥ 64#usize := by change 64 ≤ v1.val; omega
      simp [hadd, hcond]

/-! ## 4. Bounded peer prefix skip in `prefix_alloc::allocate_prefix_next` -/

/-- Extracted `prefix_alloc::allocate_prefix_next` ALWAYS returns `Err PeerSkipTooLarge`
whenever `theirs > mine + MAX_PREFIX_SKIP` (1024) on valid prefix parameters. -/
theorem allocate_prefix_skip_bounded
    (mine theirs : Std.U64) (l hp : Std.Usize)
    (hl : 0 < l.val) (hhp : 0 < hp.val) (hbound : l.val * hp.val + 8 < 64)
    (hskip : theirs.val > mine.val + prefix_alloc.MAX_PREFIX_SKIP.val) :
    prefix_alloc.allocate_prefix_next mine theirs l hp ⦃ r =>
      r = core.result.Result.Err prefix_alloc.PrefixAllocError.PeerSkipTooLarge ⦄ := by
  unfold prefix_alloc.allocate_prefix_next
  have hl0 : l ≠ 0#usize := fun h => by rw [h] at hl; simp at hl
  have hhp0 : hp ≠ 0#usize := fun h => by rw [h] at hhp; simp at hhp
  simp only [hl0, hhp0, ↓reduceIte, lift, bind_ok]
  have h64 := usize_max_ge_64
  have h8 : (8#usize).val = 8 := by decide
  have hms := Usize.checked_mul_bv_spec l hp
  cases hmul : Usize.checked_mul l hp with
  | none => rw [hmul] at hms; omega
  | some v =>
    rw [hmul] at hms
    rcases hms with ⟨_, hv_val, _⟩
    have has := Usize.checked_add_bv_spec v 8#usize
    cases hadd : Usize.checked_add v 8#usize with
    | none => rw [hadd] at has; omega
    | some v1 =>
      rw [hadd] at has
      rcases has with ⟨_, hv1_val, _⟩
      have hlt64 : ¬ (v1 ≥ 64#usize) := by change ¬ (64 ≤ v1.val); omega
      have hgt : theirs > mine := by change mine.val < theirs.val; omega
      simp only [hadd, hlt64, hgt, ↓reduceIte]
      have hsub_ge : mine.val ≤ theirs.val := by omega
      step as ⟨d, hd⟩
      have hd_gt : d > prefix_alloc.MAX_PREFIX_SKIP := by
        change prefix_alloc.MAX_PREFIX_SKIP.val < d.val; omega
      simp [hd_gt, WP.spec_ok]

/-- Extracted `prefix_alloc::allocate_prefix_next` ALWAYS returns `Err InvalidParams`
whenever `l * hp + 8 >= 64` (or `l = 0` or `hp = 0`). -/
theorem allocate_prefix_rejects_overflow_depth
    (mine theirs : Std.U64) (l hp : Std.Usize)
    (hbad : l.val = 0 ∨ hp.val = 0 ∨ l.val * hp.val + 8 ≥ 64) :
    prefix_alloc.allocate_prefix_next mine theirs l hp =
      ok (core.result.Result.Err prefix_alloc.PrefixAllocError.InvalidParams) := by
  unfold prefix_alloc.allocate_prefix_next
  by_cases hl : l = 0#usize
  · simp [hl]
  by_cases hhp : hp = 0#usize
  · simp [hl, hhp]
  simp only [hl, hhp, ↓reduceIte, lift, bind_ok]
  have h8 : (8#usize).val = 8 := by decide
  have hge64 : l.val * hp.val + 8 ≥ 64 := by
    rcases hbad with h1 | h2 | h3
    · exact absurd (UScalar.eq_of_val_eq h1) hl
    · exact absurd (UScalar.eq_of_val_eq h2) hhp
    · exact h3
  have hms := Usize.checked_mul_bv_spec l hp
  cases hmul : Usize.checked_mul l hp with
  | none => simp
  | some v =>
    rw [hmul] at hms
    rcases hms with ⟨_, hv_val, _⟩
    have has := Usize.checked_add_bv_spec v 8#usize
    cases hadd : Usize.checked_add v 8#usize with
    | none => simp [hadd]
    | some v1 =>
      rw [hadd] at has
      rcases has with ⟨_, hv1_val, _⟩
      have hcond : v1 ≥ 64#usize := by change 64 ≤ v1.val; omega
      simp [hadd, hcond]

/-- Every accepted allocation from extracted `prefix_alloc::allocate_prefix_next` is
monotone (`mine <= pv`), bounded by `MAX_PREFIX_SKIP` (`pv <= mine + 1024`), and strictly
below the prefix capacity `2 ^ (l * hp)`, preventing both prefix rewind and single-step
prefix-exhaustion DoS. -/
theorem allocate_prefix_ok_bounded
    (mine theirs pv : Std.U64) (l hp : Std.Usize)
    (hok : prefix_alloc.allocate_prefix_next mine theirs l hp =
      ok (core.result.Result.Ok pv)) :
    mine.val ≤ pv.val ∧
    pv.val ≤ mine.val + prefix_alloc.MAX_PREFIX_SKIP.val ∧
    pv.val < 2 ^ (l.val * hp.val) := by
  unfold prefix_alloc.allocate_prefix_next at hok
  by_cases hl : l = 0#usize
  · simp [hl] at hok
  by_cases hhp : hp = 0#usize
  · simp [hl, hhp] at hok
  simp only [hl, hhp, ↓reduceIte, lift, bind_ok] at hok
  have hms := Usize.checked_mul_bv_spec l hp
  cases hmul : Usize.checked_mul l hp with
  | none => simp [hmul] at hok
  | some v =>
    rw [hmul] at hms hok
    simp only at hok
    rcases hms with ⟨_, hv_val, _⟩
    have has := Usize.checked_add_bv_spec v 8#usize
    cases hadd : Usize.checked_add v 8#usize with
    | none => simp [hadd] at hok
    | some v1 =>
      rw [hadd] at has hok
      simp only at hok
      rcases has with ⟨_, hv1_val, _⟩
      by_cases hge64 : v1 ≥ 64#usize
      · simp [hge64] at hok
      simp only [hge64, ↓reduceIte] at hok
      have hv_lt64 : v.val < 64 := by
        have h8 : (8#usize).val = 8 := by decide
        have : ¬ (64 ≤ v1.val) := hge64
        omega
      have hcap_spec : (1#u64 <<< v) ⦃ cap => cap.val = 2 ^ (l.val * hp.val) ⦄ := by
        step as ⟨cap, hcap, _⟩
        have hpow_lt : 2 ^ (l.val * hp.val) < 2 ^ 64 :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have hcap' : cap.val = 2 ^ (l.val * hp.val) % 2 ^ 64 := by
          simpa [U64.size, U64.numBits, Nat.shiftLeft_eq, hv_val] using hcap
        rw [hcap', Nat.mod_eq_of_lt hpow_lt]
      rcases spec_to_ok hcap_spec with ⟨cap, hcap_eq, hcap_val⟩
      by_cases hgt : theirs > mine
      · simp only [hgt, ↓reduceIte] at hok
        have hsub_ok : ∃ d : Std.U64, theirs - mine = ok d ∧ d.val = theirs.val - mine.val := by
          have hle : mine.val ≤ theirs.val := by
            have : mine.val < theirs.val := hgt
            omega
          have hsp : (theirs - mine) ⦃ d => d.val = theirs.val - mine.val ⦄ := by
            step as ⟨d, hd⟩; exact hd
          exact spec_to_ok hsp
        rcases hsub_ok with ⟨d, hd_eq, hd_val⟩
        rw [hd_eq, bind_ok] at hok
        by_cases hdgt : d > prefix_alloc.MAX_PREFIX_SKIP
        · simp [hdgt] at hok
        simp only [hdgt, ↓reduceIte, bind_ok] at hok
        rw [hcap_eq, bind_ok] at hok
        by_cases hge_cap : theirs ≥ cap
        · simp [hge_cap] at hok
        simp only [hge_cap, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hok
        subst hok
        have h1 : mine.val < theirs.val := hgt
        have h2 : ¬ (prefix_alloc.MAX_PREFIX_SKIP.val < d.val) := hdgt
        have h3 : ¬ (cap.val ≤ theirs.val) := hge_cap
        omega
      · simp only [hgt, ↓reduceIte, bind_ok] at hok
        rw [hcap_eq, bind_ok] at hok
        by_cases hge_cap : mine ≥ cap
        · simp [hge_cap] at hok
        simp only [hge_cap, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hok
        subst hok
        have h3 : ¬ (cap.val ≤ mine.val) := hge_cap
        omega

/-! ## 5. FIPS 205 Alg. 22 `pure_msg::pure_message` framing -/

/-- Extracted `pure_msg::pure_message` rejects any context longer than `pure_msg.MAX_CTX_LEN` (255 bytes). -/
theorem pure_message_rejects_long_ctx
    (m ctx : Slice Std.U8) (h : ctx.length > pure_msg.MAX_CTX_LEN.val) :
    pure_msg.pure_message m ctx =
      ok (core.result.Result.Err pure_msg.PureMsgError.ContextTooLong) := by
  unfold pure_msg.pure_message
  have hgt : Slice.len ctx > pure_msg.MAX_CTX_LEN := by
    change pure_msg.MAX_CTX_LEN.val < ctx.length
    exact h
  simp [hgt]

private theorem pure_message_loop0_spec (ctx : Slice Std.U8) (mp : alloc.vec.Vec Std.U8)
    (i : Std.Usize) (hi : i.val ≤ ctx.length)
    (hcap : mp.length + (ctx.length - i.val) ≤ Usize.max) :
    pure_msg.pure_message_loop0 ctx mp i ⦃ r =>
      r.val = mp.val ++ ctx.val.drop i.val ⦄ := by
  unfold pure_msg.pure_message_loop0
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec Std.U8 × Std.Usize => ctx.length - p.2.val)
    (inv := fun p => p.2.val ≤ ctx.length ∧
      p.1.length + (ctx.length - p.2.val) ≤ Usize.max ∧
      p.1.val ++ ctx.val.drop p.2.val = mp.val ++ ctx.val.drop i.val)
  · rintro ⟨mp1, idx⟩ ⟨hidx, hcap1, hinv⟩
    simp only at hidx hcap1 hinv
    dsimp only
    unfold pure_msg.pure_message_loop0.body
    by_cases hlt : idx < Slice.len ctx
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < ctx.length := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨mp2, hmp2⟩
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hdrop : ctx.val.drop idx.val = b :: ctx.val.drop (idx.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt')]
        congr 1
        exact hb.symm
      rw [hmp2, hidx1]
      simpa [List.append_assoc, hdrop] using hinv
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = ctx.length := by scalar_tac
      have hdrop : ctx.val.drop idx.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using heq.ge)
      simpa [hdrop] using hinv
  · exact ⟨hi, hcap, rfl⟩

private theorem pure_message_loop1_spec (m : Slice Std.U8) (mp : alloc.vec.Vec Std.U8)
    (j : Std.Usize) (hj : j.val ≤ m.length)
    (hcap : mp.length + (m.length - j.val) ≤ Usize.max) :
    pure_msg.pure_message_loop1 m mp j ⦃ r =>
      r.val = mp.val ++ m.val.drop j.val ⦄ := by
  unfold pure_msg.pure_message_loop1
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec Std.U8 × Std.Usize => m.length - p.2.val)
    (inv := fun p => p.2.val ≤ m.length ∧
      p.1.length + (m.length - p.2.val) ≤ Usize.max ∧
      p.1.val ++ m.val.drop p.2.val = mp.val ++ m.val.drop j.val)
  · rintro ⟨mp1, idx⟩ ⟨hidx, hcap1, hinv⟩
    simp only at hidx hcap1 hinv
    dsimp only
    unfold pure_msg.pure_message_loop1.body
    by_cases hlt : idx < Slice.len m
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < m.length := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨mp2, hmp2⟩
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hdrop : m.val.drop idx.val = b :: m.val.drop (idx.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt')]
        congr 1
        exact hb.symm
      rw [hmp2, hidx1]
      simpa [List.append_assoc, hdrop] using hinv
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = m.length := by scalar_tac
      have hdrop : m.val.drop idx.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using heq.ge)
      simpa [hdrop] using hinv
  · exact ⟨hj, hcap, rfl⟩

/-- Extracted `pure_msg::pure_message` implements exact FIPS 205 Alg. 22 framing
`0x00 || toByte(|ctx|, 1) || ctx || m` whenever `ctx.length <= pure_msg.MAX_CTX_LEN`. -/
theorem pure_message_alg22_spec
    (m ctx : Slice Std.U8) (hctx : ctx.length ≤ pure_msg.MAX_CTX_LEN.val)
    (hcap : 2 + ctx.length + m.length ≤ Usize.max) :
    pure_msg.pure_message m ctx ⦃ res =>
      ∃ mp, res = core.result.Result.Ok mp ∧
        mp.val = [0#u8, UScalar.cast .U8 (Slice.len ctx)] ++ ctx.val ++ m.val ⦄ := by
  unfold pure_msg.pure_message
  have hle : ¬ (Slice.len ctx > pure_msg.MAX_CTX_LEN) := by
    change ¬ (pure_msg.MAX_CTX_LEN.val < ctx.length)
    omega
  simp only [hle, ↓reduceIte]
  step as ⟨mp, hmp⟩
  simp only [lift, bind_ok]
  step as ⟨mp1, hmp1⟩
  have hmp1_val : mp1.val = [0#u8, UScalar.cast .U8 (Slice.len ctx)] := by
    simp [hmp1, hmp, alloc.vec.Vec.new]
  have hmp1_len : mp1.length = 2 := by
    change mp1.val.length = 2; rw [hmp1_val]; rfl
  let* ⟨mp2, hmp2⟩ ← pure_message_loop0_spec ctx mp1 0#usize (by simp) (by omega)
  have hmp2_len : mp2.length = 2 + ctx.length := by
    change mp2.val.length = 2 + ctx.val.length
    rw [hmp2, hmp1_val]; simp; omega
  let* ⟨mp3, hmp3⟩ ← pure_message_loop1_spec m mp2 0#usize (by simp) (by omega)
  refine ⟨mp3, rfl, ?_⟩
  simp [hmp3, hmp2, hmp1_val]

/-! ## 6. Branchless `GF(2^64)` arithmetic & MPC XOR reconstruction -/

/-- The polynomial over GF(2) whose coefficients are the bits of a 64-bit word. -/
noncomputable def toPoly (x : BitVec 64) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 64, C (if x.getLsbD i then 1 else 0) * X ^ i

noncomputable def lowPart : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X + 1
noncomputable def gfModulus : (ZMod 2)[X] := X ^ 64 + lowPart
noncomputable def gfMul (a b : BitVec 64) : (ZMod 2)[X] := (toPoly a * toPoly b) %ₘ gfModulus

private def bitval (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitval_xor (a b : Bool) : bitval (a ^^ b) = bitval a + bitval b := by
  cases a <;> cases b <;> decide

private theorem coeff_toPoly (x : BitVec 64) (k : Nat) :
    (toPoly x).coeff k = bitval (x.getLsbD k) := by
  simp only [toPoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hk : k < 64
  · simp [hk, bitval]
  · simp [hk, bitval, BitVec.getLsbD_of_ge x k (by omega)]

private theorem toPoly_xor (x y : BitVec 64) : toPoly (x ^^^ y) = toPoly x + toPoly y := by
  ext k; simp [coeff_toPoly, BitVec.getLsbD_xor, bitval_xor]

private theorem toPoly_zero_word : toPoly (0#64) = 0 := by
  ext k; simp [coeff_toPoly, bitval]

private theorem bitval_shl (k s : Nat) (y : Bool) :
    bitval (!decide (k < s) && y) = if s ≤ k then bitval y else 0 := by
  by_cases h : k < s
  · simp [h, bitval, show ¬ s ≤ k by omega]
  · simp [h, show s ≤ k by omega]

private theorem shl_split (x : BitVec 64) (i : Nat) (hi0 : 0 < i) (hi : i < 64) :
    toPoly (x <<< i) + X ^ 64 * toPoly (x >>> (64 - i)) = X ^ i * toPoly x := by
  ext k
  simp only [coeff_add, coeff_toPoly, coeff_X_pow_mul', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases hk : k < 64
  · simp only [hk, decide_true, Bool.true_and, show ¬ 64 ≤ k by omega, ite_false, add_zero,
      bitval_shl]
  · have hik : i ≤ k := by omega
    simp only [hk, decide_false, Bool.false_and, show 64 ≤ k by omega, hik, ite_true]
    rw [show 64 - i + (k - 64) = k - i by omega]
    simp [bitval]

private theorem coeff_X_mul' (p : (ZMod 2)[X]) (k : Nat) :
    (X * p).coeff k = if 1 ≤ k then p.coeff (k - 1) else 0 := by
  simpa using coeff_X_pow_mul' p 1 k

private theorem coeff_lowPart_mul (p : (ZMod 2)[X]) (k : Nat) :
    (lowPart * p).coeff k =
      (if 4 ≤ k then p.coeff (k - 4) else 0) + (if 3 ≤ k then p.coeff (k - 3) else 0) +
      (if 1 ≤ k then p.coeff (k - 1) else 0) + p.coeff k := by
  simp only [lowPart, add_mul, one_mul, coeff_add, coeff_X_pow_mul', coeff_X_mul']

private theorem fold_split (h : BitVec 64) :
    lowPart * toPoly h =
      toPoly (h ^^^ h <<< 1 ^^^ h <<< 3 ^^^ h <<< 4) +
        X ^ 64 * toPoly (h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63) := by
  ext k
  rw [coeff_lowPart_mul, coeff_add, coeff_X_pow_mul']
  simp only [coeff_toPoly, BitVec.getLsbD_xor, bitval_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases hk : k < 64
  · simp only [hk, decide_true, Bool.true_and, show ¬ 64 ≤ k by omega, ite_false, add_zero,
      bitval_shl]
    ring
  · simp only [hk, decide_false, Bool.false_and, show 64 ≤ k by omega, show 4 ≤ k by omega,
      show 3 ≤ k by omega, show 1 ≤ k by omega, ite_true,
      BitVec.getLsbD_of_ge h k (by omega)]
    rw [show 60 + (k - 64) = k - 4 by omega, show 61 + (k - 64) = k - 3 by omega,
      show 63 + (k - 64) = k - 1 by omega]
    simp only [bitval, Bool.false_eq_true, ite_false, zero_add, add_zero]

private theorem overflow_stable (h : BitVec 64) :
    let t := ((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63
    t >>> 60 ^^^ t >>> 61 ^^^ t >>> 63 = h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63 := by
  intro t
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [t, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  simp (disch := omega) only [BitVec.getLsbD_of_ge, Bool.xor_false]

private theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = C 1 + C 1 by rw [C_1]; norm_num, ← C_add,
    show (1 : ZMod 2) + 1 = 0 by decide, C_0]

private theorem modulus_monic : gfModulus.Monic := by
  unfold gfModulus lowPart; monicity!

private theorem modulus_degree : gfModulus.degree = 64 := by
  unfold gfModulus lowPart; compute_degree!

private theorem toPoly_degree (x : BitVec 64) : (toPoly x).degree < 64 := by
  have := (degree_lt_iff_coeff_zero (toPoly x) 64).2 (fun m hm => by
    rw [coeff_toPoly, BitVec.getLsbD_of_ge x m hm]; rfl)
  exact_mod_cast this

private theorem reduce_poly (h l : BitVec 64) :
    toPoly ((((l ^^^ (((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63)) ^^^
      (((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63) <<< 1) ^^^
      (((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63) <<< 3) ^^^
      (((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63) <<< 4) =
    (toPoly l + X ^ 64 * toPoly h) %ₘ gfModulus := by
  generalize ht : ((h ^^^ h >>> 60) ^^^ h >>> 61) ^^^ h >>> 63 = t
  set o := h >>> 60 ^^^ h >>> 61 ^^^ h >>> 63
  have hto : toPoly t = toPoly h + toPoly o := by
    rw [← ht]; simp only [o, toPoly_xor]; ring
  have hk := fold_split t
  have hov : t >>> 60 ^^^ t >>> 61 ^^^ t >>> 63 = o := by rw [← ht]; exact overflow_stable h
  rw [hov] at hk
  have hk' : lowPart * (toPoly h + toPoly o) =
      toPoly t + toPoly (t <<< 1) + toPoly (t <<< 3) + toPoly (t <<< 4) + X ^ 64 * toPoly o := by
    rw [← hto, hk]; simp only [toPoly_xor]
  symm
  apply (div_modByMonic_unique (toPoly h + toPoly o) _ modulus_monic ⟨?_, ?_⟩).2
  · simp only [toPoly_xor, gfModulus]
    linear_combination hk' + (toPoly t + toPoly (t <<< 1) + toPoly (t <<< 3) +
      toPoly (t <<< 4) + X ^ 64 * toPoly o) * two_eq_zero
  · rw [modulus_degree]; exact toPoly_degree _

/-- Branchless conditional select specification directly on extracted `share::sel`. -/
@[step]
theorem share_sel_spec (b delta : Std.U64) :
    share.sel b delta ⦃ r => r.bv = if b.bv.getLsbD 0 then delta.bv else 0#64 ⦄ := by
  unfold share.sel
  simp only [lift, bind_ok, WP.spec_ok]
  have hand : (b &&& 1#u64).bv = if b.bv.getLsbD 0 then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    cases j with
    | zero =>
      cases hb : b.bv.getLsbD 0 <;>
        simp [UScalar.bv_and, -BitVec.getLsbD_eq_getElem, hb]
    | succ k =>
      have h1k : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
      cases b.bv.getLsbD 0 <;> simp [UScalar.bv_and, BitVec.getLsbD_and, h1k]
  cases hb : b.bv.getLsbD 0 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hand ⊢
  · have h0 : b &&& 1#u64 = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change (b &&& 1#u64).bv.toNat = (0#64 : BitVec 64).toNat
      rw [hand]
    rw [h0]
    have hw : (core.num.U64.wrapping_sub 0#u64 0#u64).bv = 0#64 := by decide
    change (core.num.U64.wrapping_sub 0#u64 0#u64).bv &&& delta.bv = 0#64
    rw [hw]; simp
  · have h1 : b &&& 1#u64 = 1#u64 := by
      apply UScalar.eq_of_val_eq
      change (b &&& 1#u64).bv.toNat = (1#64 : BitVec 64).toNat
      rw [hand]
    rw [h1]
    have hw : (core.num.U64.wrapping_sub 0#u64 1#u64).bv = BitVec.allOnes 64 := by decide
    change (core.num.U64.wrapping_sub 0#u64 1#u64).bv &&& delta.bv = delta.bv
    rw [hw]; simp

/-- Reduction modulo `X^64 + X^4 + X^3 + X + 1` directly on extracted `gf::reduce`. -/
@[step]
theorem gf_reduce_spec (hi lo : Std.U64) :
    gf.reduce hi lo ⦃ r => toPoly r.bv = (toPoly lo.bv + X ^ 64 * toPoly hi.bv) %ₘ gfModulus ⦄ := by
  unfold gf.reduce
  step*
  rw [← reduce_poly hi.bv lo.bv]
  congr 1
  simp only [UScalar.bv_xor, i9_post1, i7_post1, i5_post1, i6_post1, i8_post1, i10_post1,
    t_post1, i3_post1, i1_post1, i_post1, i2_post1, i4_post1]

private noncomputable def bpart (b : BitVec 64) (i : Nat) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range i, C (bitval (b.getLsbD j)) * X ^ j

private theorem bpart_coeff (x : BitVec 64) (n k : Nat) :
    (bpart x n).coeff k = if k < n then bitval (x.getLsbD k) else 0 := by
  simp only [bpart, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

private theorem nibble_split (d : BitVec 64) :
    toPoly d = X ^ 4 * toPoly (d >>> 4) + bpart d 4 := by
  ext k
  simp only [coeff_add, coeff_X_pow_mul', bpart_coeff, coeff_toPoly, BitVec.getLsbD_ushiftRight]
  by_cases hk : k < 4
  · simp [hk, show ¬ 4 ≤ k by omega]
  · simp [hk, show 4 ≤ k by omega, show 4 + (k - 4) = k by omega]

private theorem nibble_terms (d : BitVec 64) :
    bpart d 4 = C (bitval (d.getLsbD 0)) + C (bitval (d.getLsbD 1)) * X ^ 1 +
      C (bitval (d.getLsbD 2)) * X ^ 2 + C (bitval (d.getLsbD 3)) * X ^ 3 := by
  simp [bpart, Finset.sum_range_succ]

private theorem rem_mul_rem_right (p q : (ZMod 2)[X]) :
    (p * (q %ₘ gfModulus)) %ₘ gfModulus = (p * q) %ₘ gfModulus := by
  calc
    _ = ((p %ₘ gfModulus) * ((q %ₘ gfModulus) %ₘ gfModulus)) %ₘ gfModulus := mul_modByMonic _ _ _
    _ = ((p %ₘ gfModulus) * (q %ₘ gfModulus)) %ₘ gfModulus := by
      rw [(modByMonic_eq_self_iff modulus_monic).2 (degree_modByMonic_lt q modulus_monic)]
    _ = _ := (mul_modByMonic _ _ _).symm

private theorem selected_poly (s : Bool) (x : BitVec 64) :
    toPoly (if s then x else 0#64) = C (bitval s) * toPoly x := by
  cases s <;> simp [bitval, toPoly_zero_word]

private theorem selected_mod (s : Bool) (p q : (ZMod 2)[X]) (h : p = q %ₘ gfModulus) :
    C (bitval s) * p = (C (bitval s) * q) %ₘ gfModulus := by
  cases s <;> simp [bitval, h]

private theorem reduced_shift (x : BitVec 64) (n : Nat) (h0 : 0 < n) (hn : n < 64) :
    (toPoly (x <<< n) + X ^ 64 * toPoly (x >>> (64 - n))) %ₘ gfModulus =
      (X ^ n * toPoly x) %ₘ gfModulus := by
  rw [shl_split x n h0 hn]

private theorem horner_round (a d acc a1 a2 a3 shifted : BitVec 64)
    (hacc : toPoly acc = (toPoly (d >>> 4) * toPoly a) %ₘ gfModulus)
    (ha1 : toPoly a1 = (X ^ 1 * toPoly a) %ₘ gfModulus)
    (ha2 : toPoly a2 = (X ^ 2 * toPoly a) %ₘ gfModulus)
    (ha3 : toPoly a3 = (X ^ 3 * toPoly a) %ₘ gfModulus)
    (hshift : toPoly shifted = (X ^ 4 * toPoly acc) %ₘ gfModulus) :
    toPoly (shifted ^^^ ((if d.getLsbD 0 then a else 0#64) ^^^
      (if d.getLsbD 1 then a1 else 0#64) ^^^ (if d.getLsbD 2 then a2 else 0#64) ^^^
      (if d.getLsbD 3 then a3 else 0#64))) = (toPoly d * toPoly a) %ₘ gfModulus := by
  have ha : toPoly a = (toPoly a) %ₘ gfModulus :=
    ((modByMonic_eq_self_iff modulus_monic).2 (by rw [modulus_degree]; exact toPoly_degree _)).symm
  simp only [toPoly_xor, selected_poly]
  rw [hshift, hacc, rem_mul_rem_right, selected_mod _ _ _ ha, selected_mod _ _ _ ha1,
    selected_mod _ _ _ ha2, selected_mod _ _ _ ha3]
  simp only [← add_modByMonic]
  apply congrArg (fun p : (ZMod 2)[X] => p %ₘ gfModulus)
  rw [nibble_split d, nibble_terms d]
  ring

private theorem shift_right_four (x : BitVec 64) (i : Nat) :
    (x >>> i) >>> 4 = x >>> (i + 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro j _; simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

private theorem shift_right_sixtyfour (x : BitVec 64) : x >>> 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j _; simp [BitVec.getLsbD_ushiftRight]

private theorem gf_mul_loop_spec (a b a1 a2 a3 acc : Std.U64) (i : Std.U32)
    (ha1 : toPoly a1.bv = (X ^ 1 * toPoly a.bv) %ₘ gfModulus)
    (ha2 : toPoly a2.bv = (X ^ 2 * toPoly a.bv) %ₘ gfModulus)
    (ha3 : toPoly a3.bv = (X ^ 3 * toPoly a.bv) %ₘ gfModulus)
    (hi : i.val ≤ 64) (h4 : i.val % 4 = 0)
    (hinv : toPoly acc.bv = (toPoly (b.bv >>> i.val) * toPoly a.bv) %ₘ gfModulus) :
    gf.gf_mul_loop a b a1 a2 a3 acc i ⦃ r => toPoly r.bv = gfMul a.bv b.bv ⦄ := by
  unfold gf.gf_mul_loop
  apply loop.spec_decr_nat (measure := fun (q : Std.U64 × Std.U32) => q.2.val)
    (inv := fun q => q.2.val ≤ 64 ∧ q.2.val % 4 = 0 ∧
      toPoly q.1.bv = (toPoly (b.bv >>> q.2.val) * toPoly a.bv) %ₘ gfModulus)
  · rintro ⟨acc, i⟩ ⟨hi, h4, hinv⟩
    simp only at hi h4 hinv
    simp only [gf.gf_mul_loop.body]
    spec_split
    · have hge : 4 ≤ i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hlt : i1.val < 64 := by scalar_tac
      step as ⟨d, _, hd_bv⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, _, hi3_bv⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, _, hi5_bv⟩
      step as ⟨i6, _, hi6_bv⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, _, hi8_bv⟩
      step as ⟨i9, _, hi9_bv⟩
      step as ⟨i10, hi10⟩
      step as ⟨digit, _, hdig_bv⟩
      step as ⟨i11, _, hi11_bv⟩
      step as ⟨i12, _, hi12_bv⟩
      step as ⟨i13, hi13⟩
      step as ⟨acc1, _, hacc1_bv⟩
      refine ⟨by scalar_tac, by omega, ?_, by scalar_tac⟩
      have hprior : toPoly acc.bv = (toPoly (d.bv >>> 4) * toPoly a.bv) %ₘ gfModulus := by
        simp only [hd_bv, shift_right_four, show i1.val + 4 = i.val by scalar_tac]
        exact hinv
      have hshift : toPoly i13.bv = (X ^ 4 * toPoly acc.bv) %ₘ gfModulus := by
        simp only [hi13, hi11_bv, hi12_bv]
        exact reduced_shift acc.bv 4 (by decide) (by decide)
      have hbit1 : i3.bv.getLsbD 0 = d.bv.getLsbD 1 := by simp [hi3_bv]
      have hbit2 : i6.bv.getLsbD 0 = d.bv.getLsbD 2 := by simp [hi6_bv]
      have hbit3 : i9.bv.getLsbD 0 = d.bv.getLsbD 3 := by simp [hi9_bv]
      have h4' : i4.bv = if d.bv.getLsbD 1 then a1.bv else 0#64 := by rw [hi4, hbit1]
      have h7' : i7.bv = if d.bv.getLsbD 2 then a2.bv else 0#64 := by rw [hi7, hbit2]
      have h10' : i10.bv = if d.bv.getLsbD 3 then a3.bv else 0#64 := by rw [hi10, hbit3]
      have hacc1' : acc1.bv = i13.bv ^^^ digit.bv := hacc1_bv
      have hdig' : digit.bv = i8.bv ^^^ i10.bv := hdig_bv
      have hi8' : i8.bv = i5.bv ^^^ i7.bv := hi8_bv
      have hi5' : i5.bv = i2.bv ^^^ i4.bv := hi5_bv
      have hbv_eq : acc1.bv = i13.bv ^^^ ((if d.bv.getLsbD 0 then a.bv else 0#64) ^^^
          (if d.bv.getLsbD 1 then a1.bv else 0#64) ^^^
          (if d.bv.getLsbD 2 then a2.bv else 0#64) ^^^
          (if d.bv.getLsbD 3 then a3.bv else 0#64)) := by
        rw [hacc1', hdig', hi8', hi5', hi2, h4', h7', h10']
      rw [hbv_eq, ← hd_bv]
      exact horner_round a.bv d.bv acc.bv a1.bv a2.bv a3.bv i13.bv hprior ha1 ha2 ha3 hshift
    · simp only [step_simps]
      have hi0 : i.val = 0 := by scalar_tac
      rw [hi0] at hinv
      simpa [gfMul, mul_comm] using hinv
  · exact ⟨hi, h4, hinv⟩

/-- Full algebraic specification of branchless `gf::gf_mul` directly over extracted Rust code:
`gf.gf_mul a b` terminates and computes exact polynomial multiplication in
`GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`. -/
@[step]
theorem gf_mul_spec (a b : Std.U64) :
    gf.gf_mul a b ⦃ r => toPoly r.bv = gfMul a.bv b.bv ⦄ := by
  unfold gf.gf_mul
  step as ⟨i, _, hi_bv⟩
  step as ⟨i1, _, hi1_bv⟩
  step as ⟨a1, ha1⟩
  step as ⟨i2, _, hi2_bv⟩
  step as ⟨i3, _, hi3_bv⟩
  step as ⟨a2, ha2⟩
  step as ⟨i4, _, hi4_bv⟩
  step as ⟨i5, _, hi5_bv⟩
  step as ⟨a3, ha3⟩
  have ha1' : toPoly a1.bv = (X ^ 1 * toPoly a.bv) %ₘ gfModulus := by
    simp only [ha1, hi_bv, hi1_bv]; exact reduced_shift a.bv 1 (by decide) (by decide)
  have ha2' : toPoly a2.bv = (X ^ 2 * toPoly a.bv) %ₘ gfModulus := by
    simp only [ha2, hi2_bv, hi3_bv]; exact reduced_shift a.bv 2 (by decide) (by decide)
  have ha3' : toPoly a3.bv = (X ^ 3 * toPoly a.bv) %ₘ gfModulus := by
    simp only [ha3, hi4_bv, hi5_bv]; exact reduced_shift a.bv 3 (by decide) (by decide)
  exact gf_mul_loop_spec a b a1 a2 a3 0#u64 64#u32 ha1' ha2' ha3' (by decide) (by decide)
    (by simp [shift_right_sixtyfour, toPoly_zero_word])

/-- Bit-extraction helper specification on extracted `share::bit`. -/
@[step]
private theorem share_bit_spec (v : Std.U64) (z : Std.Usize) (hz : z.val < 64) :
    share.bit v z ⦃ r => r.bv.getLsbD 0 = v.bv.getLsbD z.val ⦄ := by
  unfold share.bit
  step as ⟨i, _, hi_bv⟩
  simp [UScalar.bv_and, hi_bv, hz]

private theorem share_open_bits_loop_spec
    (mine : share.Lanes) (other_bits : Slice Std.U64)
    (out : alloc.vec.Vec Std.U64) (l : Std.Usize)
    (hlen : other_bits.val.length ≤ mine.bits.val.length)
    (hl : l.val ≤ other_bits.val.length)
    (hout_len : out.val.length = l.val)
    (hpre : ∀ k (hk : k < l.val),
      out.val[k]'(by omega) = (mine.bits.val[k]'(by omega) ^^^ other_bits.val[k]'(by omega))) :
    share.open_bits_loop mine other_bits out l ⦃ r =>
      ∃ (hr_len : r.val.length = other_bits.val.length),
      ∀ k (hk : k < other_bits.val.length),
        r.val[k]'(by omega) = (mine.bits.val[k]'(by omega) ^^^ other_bits.val[k]'hk) ⦄ := by
  unfold share.open_bits_loop
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec Std.U64 × Std.Usize => other_bits.val.length - p.2.val)
    (inv := fun p => ∃ (hidx : p.2.val ≤ other_bits.val.length) (hp1 : p.1.val.length = p.2.val),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by omega) = (mine.bits.val[k]'(by omega) ^^^ other_bits.val[k]'(by omega)))
  · rintro ⟨o1, idx⟩ ⟨hidx, ho1_len, hinv⟩
    simp only at hidx ho1_len hinv
    dsimp only
    unfold share.open_bits_loop.body
    by_cases hlt : idx < Slice.len other_bits
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < other_bits.val.length := by scalar_tac
      have hcap : o1.val.length + 1 ≤ Usize.max := by
        have := other_bits.property
        scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz, _⟩
      step as ⟨o2, ho2⟩
      step as ⟨idx1, hidx1⟩
      have hzx : z = x ^^^ y := UScalar.eq_of_val_eq hz
      have ho2_len : o2.val.length = idx1.val := by
        rw [ho2]; simp; scalar_tac
      refine ⟨⟨by scalar_tac, ho2_len, fun k hk => ?_⟩, by scalar_tac⟩
      by_cases hki : k = idx.val
      · subst hki
        have hget : o2.val[idx.val]'(by omega) = z := by
          simp [ho2, ho1_len]
        rw [hget, hzx, hx, hy]
      · have hk_lt : k < idx.val := by scalar_tac
        have hget : o2.val[k]'(by omega) = o1.val[k]'(by omega) := by
          simp only [ho2]
          exact List.getElem_append_left (by omega)
        rw [hget]
        exact hinv k hk_lt
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = other_bits.val.length := by scalar_tac
      refine ⟨by omega, fun k hk => hinv k (by omega)⟩
  · exact ⟨hl, hout_len, hpre⟩

/-- Authenticated share opening reconstruction directly on extracted `share::open_bits`
(invoked live in `PartyInner::open`): reconstructing from both parties' bit lanes produces
exact lane-wise XOR `mine.bits[l] ^ other_bits[l]`. -/
theorem share_open_bits_reconstructs
    (mine : share.Lanes) (other_bits : Slice Std.U64)
    (hlen : other_bits.val.length ≤ mine.bits.val.length) :
    share.open_bits mine other_bits ⦃ r =>
      ∃ (hr_len : r.val.length = other_bits.val.length),
      ∀ k (hk : k < other_bits.val.length),
        r.val[k]'(by omega) = (mine.bits.val[k]'(by omega) ^^^ other_bits.val[k]'hk) ⦄ := by
  unfold share.open_bits
  exact share_open_bits_loop_spec mine other_bits (alloc.vec.Vec.new Std.U64) 0#usize
    hlen (by simp) (by simp [alloc.vec.Vec.new]) (fun k hk => by simp at hk)

private theorem share_expected_tags_inner_spec
    (delta : Std.U64) (mine : share.Lanes) (other_bits : Slice Std.U64)
    (out : alloc.vec.Vec Std.U64) (l : Std.Usize)
    (hkey : 64 * other_bits.val.length ≤ mine.key.val.length)
    (hl : l.val < other_bits.val.length)
    (hout_len : out.val.length = 64 * l.val)
    (hpre : ∀ l' (hl' : l' < l.val) z' (hz' : z' < 64),
      (out.val[64 * l' + z']'(by omega)).bv =
        (mine.key.val[64 * l' + z']'(by omega)).bv ^^^
          (if (other_bits.val[l']'(by omega)).bv.getLsbD z' then delta.bv else 0#64)) :
    share.expected_tags_loop0_loop0 delta mine other_bits out l 0#usize ⦃ p =>
      ∃ (_ : p.1 = mine) (hp2_len : p.2.val.length = 64 * (l.val + 1)),
      ∀ l' (hl' : l' < l.val + 1) z' (hz' : z' < 64),
        (p.2.val[64 * l' + z']'(by omega)).bv =
          (mine.key.val[64 * l' + z']'(by omega)).bv ^^^
            (if (other_bits.val[l']'(by omega)).bv.getLsbD z' then delta.bv else 0#64) ⦄ := by
  unfold share.expected_tags_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Std.U64 × Std.Usize => 64 - q.2.val)
    (inv := fun q => ∃ (hz_le : q.2.val ≤ 64) (hq1_len : q.1.val.length = 64 * l.val + q.2.val),
      (∀ l' (hl' : l' < l.val) z' (hz' : z' < 64),
        (q.1.val[64 * l' + z']'(by omega)).bv =
          (mine.key.val[64 * l' + z']'(by omega)).bv ^^^
            (if (other_bits.val[l']'(by omega)).bv.getLsbD z' then delta.bv else 0#64)) ∧
      (∀ z' (hz' : z' < q.2.val),
        (q.1.val[64 * l.val + z']'(by omega)).bv =
          (mine.key.val[64 * l.val + z']'(by omega)).bv ^^^
            (if (other_bits.val[l.val]'hl).bv.getLsbD z' then delta.bv else 0#64)))
  · rintro ⟨o1, z⟩ ⟨hz_le, ho1_len, hprev_l, hcurr_l⟩
    simp only at hz_le ho1_len hprev_l hcurr_l
    dsimp only
    unfold share.expected_tags_loop0_loop0.body
    by_cases hlt : z < 64#usize
    · simp only [hlt, ↓reduceIte]
      have hz_lt : z.val < 64 := by scalar_tac
      have hmax : 64 * other_bits.val.length ≤ Usize.max := by
        have := mine.key.property
        omega
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨kval, hkval⟩
      step as ⟨ob, hob⟩
      let* ⟨b, hb⟩ ← share_bit_spec ob z hz_lt
      let* ⟨s, hs⟩ ← share_sel_spec b delta
      step as ⟨tag, htag, htag_bv⟩
      step as ⟨o2, ho2⟩
      step as ⟨z1, hz1⟩
      have ho2_len : o2.val.length = 64 * l.val + z1.val := by
        rw [ho2]; simp; scalar_tac
      refine ⟨⟨by scalar_tac, ho2_len, ?_, ?_⟩, by scalar_tac⟩
      · intro l' hl' z' hz'
        have hget : o2.val[64 * l' + z']'(by omega) = o1.val[64 * l' + z']'(by omega) := by
          simp only [ho2]
          exact List.getElem_append_left (by omega)
        rw [hget]
        exact hprev_l l' hl' z' hz'
      · intro z' hz'
        by_cases hzeq : z' = z.val
        · subst hzeq
          have hget : o2.val[64 * l.val + z.val]'(by omega) = tag := by
            simp [ho2, ho1_len]
          rw [hget]
          have hi1_eq : i1.val = 64 * l.val + z.val := by scalar_tac
          have hkval' : kval = mine.key.val[64 * l.val + z.val]'(by omega) := by
            simpa [hi1_eq] using hkval
          simp [htag_bv, hs, -BitVec.getLsbD_eq_getElem, hb, hkval', hob]
        · have hz'_lt : z' < z.val := by scalar_tac
          have hget : o2.val[64 * l.val + z']'(by omega) = o1.val[64 * l.val + z']'(by omega) := by
            simp only [ho2]
            exact List.getElem_append_left (by omega)
          rw [hget]
          exact hcurr_l z' hz'_lt
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hz_eq : z.val = 64 := by scalar_tac
      refine ⟨trivial, by omega, fun l' hl' z' hz' => ?_⟩
      by_cases hle : l' = l.val
      · subst hle
        exact hcurr_l z' (by omega)
      · exact hprev_l l' (by omega) z' hz'
  · exact ⟨by simp, by simpa using hout_len, hpre, fun z' hz' => by simp at hz'⟩

/-- Tinier/FKOS15 honest MAC tag equation directly on extracted `share::expected_tags`
(invoked live in `PartyInner::open`): for every lane `l < other_bits.val.length` and bit
position `z < 64`, `out[64 * l + z] = mine.key[64 * l + z] ⊕ (bit_z(other_bits[l]) · delta)`
(`m_i = k_j ⊕ x_i · Δ_j`). -/
theorem share_expected_tags_spec
    (delta : Std.U64) (mine : share.Lanes) (other_bits : Slice Std.U64)
    (hkey : 64 * other_bits.val.length ≤ mine.key.val.length) :
    share.expected_tags delta mine other_bits ⦃ out =>
      ∃ (hout_len : out.val.length = 64 * other_bits.val.length),
      ∀ l (hl : l < other_bits.val.length) z (hz : z < 64),
        (out.val[64 * l + z]'(by omega)).bv =
          (mine.key.val[64 * l + z]'(by omega)).bv ^^^
            (if (other_bits.val[l]'hl).bv.getLsbD z then delta.bv else 0#64) ⦄ := by
  unfold share.expected_tags share.expected_tags_loop0
  apply loop.spec_decr_nat
    (measure := fun p : share.Lanes × alloc.vec.Vec Std.U64 × Std.Usize => other_bits.val.length - p.2.2.val)
    (inv := fun p => ∃ (_ : p.1 = mine) (hidx : p.2.2.val ≤ other_bits.val.length)
      (hp_len : p.2.1.val.length = 64 * p.2.2.val),
      ∀ l' (hl' : l' < p.2.2.val) z' (hz' : z' < 64),
        (p.2.1.val[64 * l' + z']'(by omega)).bv =
          (mine.key.val[64 * l' + z']'(by omega)).bv ^^^
            (if (other_bits.val[l']'(by omega)).bv.getLsbD z' then delta.bv else 0#64))
  · rintro ⟨m1, o1, idx⟩ ⟨hm1, hidx, ho1_len, hinv⟩
    simp only at hm1 hidx ho1_len hinv
    subst m1
    dsimp only
    unfold share.expected_tags_loop0.body
    by_cases hlt : idx < Slice.len other_bits
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx.val < other_bits.val.length := by scalar_tac
      let* ⟨m2, o2, hm2, ho2_len, ho2_spec⟩ ←
        share_expected_tags_inner_spec delta mine other_bits o1 idx hkey hlt' ho1_len hinv
      step as ⟨idx1, hidx1⟩
      refine ⟨⟨hm2, by scalar_tac, by rw [ho2_len, hidx1], ?_⟩, by scalar_tac⟩
      intro l' hl' z' hz'
      exact ho2_spec l' (by scalar_tac) z' hz'
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : idx.val = other_bits.val.length := by scalar_tac
      exact ⟨by omega, fun l hl z hz => hinv l (by omega) z hz⟩
  · exact ⟨rfl, by simp, by simp [alloc.vec.Vec.new], fun l' hl' => by simp at hl'⟩

/-- Lane-wise XOR reconstruction directly on extracted `mpc_keccak::combine`
(invoked live in `PartyInner::keccak_shard`). -/
theorem mpc_keccak_combine_reconstructs (mine other : Array Std.U64 25#usize) :
    mpc_keccak.combine mine other ⦃ r =>
      ∀ k, k < 25 → r.val[k]! = (mine.val[k]! ^^^ other.val[k]!) ⦄ := by
  unfold mpc_keccak.combine mpc_keccak.combine_loop
  apply loop.spec_decr_nat (measure := fun p : Array Std.U64 25#usize × Std.Usize => 25 - p.2.val)
    (inv := fun p => p.2.val ≤ 25 ∧
      ∀ k < p.2.val, p.1.val[k]! = (mine.val[k]! ^^^ other.val[k]!))
  · rintro ⟨o1, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv
    dsimp only
    unfold mpc_keccak.combine_loop.body
    by_cases hc : i < 25#usize
    · simp only [hc, ↓reduceIte]
      have hilt : i.val < 25 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz, hzb⟩
      step as ⟨o2, ho2⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      rw [ho2]
      have hzx : z = x ^^^ y := UScalar.eq_of_val_eq hz
      have hlen : i.val < o1.val.length := by simpa [o1.property] using hilt
      have hm' : i.val < mine.val.length := by simpa [mine.property] using hilt
      have ho' : i.val < other.val.length := by simpa [other.property] using hilt
      by_cases hki : k = i.val
      · subst hki
        simp [Array.set_val_eq, hzx, hx, hy, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_self hlen, List.getElem?_eq_getElem hm', List.getElem?_eq_getElem ho']
      · have hk' : k < i.val := by scalar_tac
        simp [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki)]
        have := hinv k hk'
        simpa [List.getElem!_eq_getElem?_getD] using this
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      exact fun k hk => hinv k (by scalar_tac)
  · exact ⟨by scalar_tac, fun k hk => by simp at hk⟩

/-- Beaver-triple multiplication reconstruction directly on extracted `mpc_keccak::close_bits`
(invoked live inside `mpc_keccak::close` on every Keccak chi lane):
given valid two-party shares of a Beaver triple `c = a & b` and opened masked inputs
`d = u ^ a`, `e = v ^ b`, the XOR of party 0's and party 1's outputs equals
`(b0 ^ b1) ^ (u & v)`. -/
theorem mpc_keccak_close_bits_spec
    (b0 b1 ta0 ta1 tb0 tb1 tc0 tc1 u v : Std.U64)
    (htriple : (tc0 ^^^ tc1) = ((ta0 ^^^ ta1) &&& (tb0 ^^^ tb1))) :
    let d := u ^^^ (ta0 ^^^ ta1)
    let e := v ^^^ (tb0 ^^^ tb1)
    (do
      let out0 ← mpc_keccak.close_bits 0#u8 b0 ta0 tb0 tc0 d e
      let out1 ← mpc_keccak.close_bits 1#u8 b1 ta1 tb1 tc1 d e
      ok (out0 ^^^ out1))
    ⦃ r => r = ((b0 ^^^ b1) ^^^ (u &&& v)) ⦄ := by
  intro d e
  unfold mpc_keccak.close_bits
  simp only [lift, bind_ok, ↓reduceIte, show (1#u8 : Std.U8) ≠ 0#u8 by decide, WP.spec_ok]
  apply UScalar.eq_of_val_eq
  change (((b0 ^^^ (((tc0 ^^^ (d &&& tb0)) ^^^ (e &&& ta0)) ^^^ (d &&& e))) ^^^
    (b1 ^^^ (((tc1 ^^^ (d &&& tb1)) ^^^ (e &&& ta1)) ^^^ 0#u64))).bv).toNat =
    (((b0 ^^^ b1) ^^^ (u &&& v)).bv).toNat
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have htr_j : (tc0.bv.getLsbD j ^^ tc1.bv.getLsbD j) =
      ((ta0.bv.getLsbD j ^^ ta1.bv.getLsbD j) && (tb0.bv.getLsbD j ^^ tb1.bv.getLsbD j)) := by
    have := congrArg (fun x : Std.U64 => x.bv.getLsbD j) htriple
    simpa [UScalar.bv_xor, UScalar.bv_and, BitVec.getLsbD_xor, BitVec.getLsbD_and] using this
  simp only [d, e, UScalar.bv_xor, UScalar.bv_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  generalize b0.bv.getLsbD j = B0
  generalize b1.bv.getLsbD j = B1
  generalize ta0.bv.getLsbD j = A0 at htr_j ⊢
  generalize ta1.bv.getLsbD j = A1 at htr_j ⊢
  generalize tb0.bv.getLsbD j = T0 at htr_j ⊢
  generalize tb1.bv.getLsbD j = T1 at htr_j ⊢
  generalize tc0.bv.getLsbD j = C0 at htr_j ⊢
  generalize tc1.bv.getLsbD j = C1 at htr_j ⊢
  generalize u.bv.getLsbD j = U
  generalize v.bv.getLsbD j = V
  cases B0 <;> cases B1 <;> cases A0 <;> cases A1 <;> cases T0 <;> cases T1 <;>
    cases C0 <;> cases C1 <;> cases U <;> cases V <;> simp_all

/-! ## 7. Combined OTS + Fixed-Prefix Joint-Seed Concrete ROM Security Bound -/

/-- Concrete ROM advantage bound for OTS + fixed-prefix joint-seed Aker signing,
directly parameterized by the **extracted Rust constants and functions**:
`randomizer.joint_seed_len` (= 32 bytes / 256 bits),
`key_state.ATTEMPTS` (= 2^35),
`key_state.CANDIDATES` (= 2^64),
`key_state.MAX_MAC_ABORTS` (= 8), and
`randomizer.max_counter l hp` (= `nCand = 2^(l * hp + 8)`).

Simultaneously accounts for:
1. Fixed-prefix `nCand` candidate expansion (`attempts * nCand <= CANDIDATES`
   uniform-randomizer SLH-DSA queries);
2. Joint-seed ROM programming / collision loss `A_max * (q_R + A_max) / 2^(8 * seed_len)`,
   strictly `< 2^-155` for all `A_max <= ATTEMPTS` and `q_R <= CANDIDATES`;
3. OTS boundary WOTS+ one-timeness (enforced by `key_state_wots_root_unique` — at most 1 root
   signed per boundary leaf, zero multi-message WOTS+ leakage) combined with the per-key MAC
   abort soundness loss `MAX_MAC_ABORTS / 2^64 <= 2^-61`. -/
theorem ots_prefix_joint_seed_rom_bound
    (l hp : Std.Usize) (hl : 0 < l.val) (hhp : 0 < hp.val) (hbound : l.val * hp.val + 8 < 64)
    (seed_len : Std.Usize) (att : Std.U64) (cand : Std.U128)
    (h_seed : randomizer.joint_seed_len = ok seed_len)
    (h_att : key_state.ATTEMPTS = ok att)
    (h_cand : key_state.CANDIDATES = ok cand)
    (A_max q_R : ℕ)
    (hA : A_max ≤ att.val) (hqR : q_R ≤ cand.val)
    (adv_slh : ℚ) (adv_ots_pfx : ℚ)
    (h_red : adv_ots_pfx ≤ adv_slh +
      ((A_max * (q_R + A_max) : ℕ) : ℚ) / ((2 ^ (8 * seed_len.val) : ℕ) : ℚ) +
      ((key_state.MAX_MAC_ABORTS.val : ℕ) : ℚ) / ((2 ^ 64 : ℕ) : ℚ)) :
    (randomizer.max_counter l hp ⦃ nCand => nCand.val = 2 ^ (l.val * hp.val + 8) ⦄) ∧
    ((A_max * (q_R + A_max) : ℕ) : ℚ) / ((2 ^ (8 * seed_len.val) : ℕ) : ℚ) <
      (1 : ℚ) / ((2 ^ 155 : ℕ) : ℚ) ∧
    ((key_state.MAX_MAC_ABORTS.val : ℕ) : ℚ) / ((2 ^ 64 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 61 : ℕ) : ℚ) ∧
    adv_ots_pfx < adv_slh + (1 : ℚ) / ((2 ^ 155 : ℕ) : ℚ) + (1 : ℚ) / ((2 ^ 61 : ℕ) : ℚ) := by
  have hmc := randomizer_max_counter_spec l hp hl hhp hbound
  have hseed_eq : seed_len = 32#usize := ok_inj (h_seed.symm.trans randomizer_seed_len_is_32.1)
  have hseed_pow : 2 ^ (8 * seed_len.val) = 2 ^ 256 := by rw [hseed_eq]; norm_num
  have hatt_val : att.val = 2 ^ 35 := by
    rcases spec_to_ok attempts_spec with ⟨r, hr, hrv⟩
    have := ok_inj (h_att.symm.trans hr)
    subst this; exact hrv
  have hcand_val : cand.val = 2 ^ 64 := by
    rcases spec_to_ok candidates_spec with ⟨r, hr, hrv⟩
    have := ok_inj (h_cand.symm.trans hr)
    subst this; exact hrv
  have hmac_val : key_state.MAX_MAC_ABORTS.val = 8 := by simp [key_state.MAX_MAC_ABORTS]
  have hnum_lt : A_max * (q_R + A_max) < 2 ^ 101 := by
    have hA' : A_max ≤ 2 ^ 35 := by omega
    have hqR' : q_R ≤ 2 ^ 64 := by omega
    have h1 : q_R + A_max ≤ 2 ^ 64 + 2 ^ 35 := Nat.add_le_add hqR' hA'
    have h2 : A_max * (q_R + A_max) ≤ 2 ^ 35 * (2 ^ 64 + 2 ^ 35) := Nat.mul_le_mul hA' h1
    omega
  have hseed_lt :
      ((A_max * (q_R + A_max) : ℕ) : ℚ) / ((2 ^ (8 * seed_len.val) : ℕ) : ℚ) <
        (1 : ℚ) / ((2 ^ 155 : ℕ) : ℚ) := by
    rw [hseed_pow]
    have hpos1 : (0 : ℚ) < ((2 ^ 256 : ℕ) : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < ((2 ^ 155 : ℕ) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hpos1 hpos2]
    have hcast : ((A_max * (q_R + A_max) : ℕ) : ℚ) < ((2 ^ 101 : ℕ) : ℚ) := by
      exact_mod_cast hnum_lt
    calc
      ((A_max * (q_R + A_max) : ℕ) : ℚ) * ((2 ^ 155 : ℕ) : ℚ)
          < ((2 ^ 101 : ℕ) : ℚ) * ((2 ^ 155 : ℕ) : ℚ) := by nlinarith
      _ = 1 * ((2 ^ 256 : ℕ) : ℚ) := by norm_num
  have hmac_le :
      ((key_state.MAX_MAC_ABORTS.val : ℕ) : ℚ) / ((2 ^ 64 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 61 : ℕ) : ℚ) := by
    rw [hmac_val]; norm_num
  refine ⟨hmc, hseed_lt, hmac_le, by linarith⟩

/-! ## 8. Durability FSM, Canonical Snapshot Header Codec, and Crash/Restart Recovery -/

/-- Pre-rename failures (`CommitOutcome.Uncommitted`) leave the in-memory revision untouched
directly on extracted `durability::apply_commit_outcome`. -/
theorem durability_uncommitted_preserves_revision (mem_rev : Std.U64) :
    durability.apply_commit_outcome mem_rev durability.CommitOutcome.Uncommitted =
      ok (some mem_rev) := by
  unfold durability.apply_commit_outcome
  rfl

/-- Post-rename outcomes (`CommitOutcome.CommittedSyncFailed` and `CommitOutcome.Durable`)
both advance `mem_rev` by exactly 1 (matching `disk_rev = mem_rev + 1`) whenever
`mem_rev < U64.max`, and reject wraparound at `U64.max` with `none`. -/
theorem durability_post_rename_keeps_revisions_in_sync
    (mem_rev : Std.U64) (outcome : durability.CommitOutcome)
    (h_post : outcome = durability.CommitOutcome.CommittedSyncFailed ∨
              outcome = durability.CommitOutcome.Durable) :
    (mem_rev.val < U64.max →
      ∃ next : Std.U64,
        durability.apply_commit_outcome mem_rev outcome = ok (some next) ∧
        next.val = mem_rev.val + 1) ∧
    (mem_rev.val = U64.max →
      durability.apply_commit_outcome mem_rev outcome = ok none) := by
  have hspec := U64.checked_add_bv_spec mem_rev 1#u64
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  rcases h_post with rfl | rfl <;>
  · constructor
    · intro hlt
      cases hadd : U64.checked_add mem_rev 1#u64 with
      | none =>
        rw [hadd] at hspec
        have : (1#u64 : Std.U64).val = 1 := by decide
        omega
      | some next =>
        rw [hadd] at hspec
        rcases hspec with ⟨_, hval, _⟩
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        refine ⟨next, ?_, by omega⟩
        simp [durability.apply_commit_outcome, hadd]
    · intro heq
      cases hadd : U64.checked_add mem_rev 1#u64 with
      | none =>
        simp [durability.apply_commit_outcome, hadd]
      | some next =>
        rw [hadd] at hspec
        rcases hspec with ⟨hbound, _, _⟩
        have h1 : (1#u64 : Std.U64).val = 1 := by decide
        omega

private theorem uscalar_eq_of_bv_eq {ty : UScalarTy} {a b : UScalar ty} (h : a.bv = b.bv) :
    a = b := by
  apply UScalar.eq_of_val_eq
  change a.bv.toNat = b.bv.toNat
  rw [h]

private theorem uscalar_cast_bv {ty1 ty2 : UScalarTy} (x : UScalar ty1) :
    (UScalar.cast ty2 x).bv = x.bv.setWidth ty2.numBits := by
  rfl



private theorem bind_congr_ok {α β : Type} {m : Result α} {a : α} {f : α → Result β}
    (h : m = ok a) : (do let x ← m; f x) = f a := by
  rw [h, bind_ok]

private theorem lift_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← lift x; f y) = f x := by
  simp [lift, bind_ok]

private theorem read_u32_le_eq (b0 b1 b2 b3 : Std.U8) (v : Std.U32)
    (h0 : b0.bv = v.bv.setWidth 8)
    (h1 : b1.bv = (v.bv >>> 8).setWidth 8)
    (h2 : b2.bv = (v.bv >>> 16).setWidth 8)
    (h3 : b3.bv = (v.bv >>> 24).setWidth 8) :
    durability.read_u32_le b0 b1 b2 b3 = ok v := by
  have hsp : durability.read_u32_le b0 b1 b2 b3 ⦃ r => r = v ⦄ := by
    unfold durability.read_u32_le
    simp only [lift, bind_ok]
    step as ⟨i2, _, hi2⟩
    step as ⟨i5, _, hi5⟩
    step as ⟨i8, _, hi8⟩
    apply uscalar_eq_of_bv_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change j < 32 at hj
    simp only [UScalar.bv_or, BitVec.getLsbD_or, hi2, hi5, hi8,
      BitVec.getLsbD_shiftLeft, uscalar_cast_bv, UScalarTy.numBits, h0, h1, h2, h3,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    have hcase : (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) := by omega
    rcases hcase with h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [hj, h, show j < 16 by omega, show j < 24 by omega]
    · simp [hj, show ¬ (j < 8) by omega, hb, show j < 24 by omega,
        show j - 8 < 32 by omega, show j - 8 < 8 by omega, show 8 + (j - 8) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, hb,
        show ¬ (j - 8 < 8) by omega, show j - 16 < 32 by omega, show j - 16 < 8 by omega,
        show 16 + (j - 16) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
        show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega,
        show j - 24 < 32 by omega, show j - 24 < 8 by omega, show 24 + (j - 24) = j by omega]
  rcases spec_to_ok hsp with ⟨r, hr, hreq⟩
  rw [hr, hreq]

private theorem read_u64_le_eq (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) (v : Std.U64)
    (h0 : b0.bv = v.bv.setWidth 8)
    (h1 : b1.bv = (v.bv >>> 8).setWidth 8)
    (h2 : b2.bv = (v.bv >>> 16).setWidth 8)
    (h3 : b3.bv = (v.bv >>> 24).setWidth 8)
    (h4 : b4.bv = (v.bv >>> 32).setWidth 8)
    (h5 : b5.bv = (v.bv >>> 40).setWidth 8)
    (h6 : b6.bv = (v.bv >>> 48).setWidth 8)
    (h7 : b7.bv = (v.bv >>> 56).setWidth 8) :
    durability.read_u64_le b0 b1 b2 b3 b4 b5 b6 b7 = ok v := by
  have hsp : durability.read_u64_le b0 b1 b2 b3 b4 b5 b6 b7 ⦃ r => r = v ⦄ := by
    unfold durability.read_u64_le
    simp only [lift, bind_ok]
    step as ⟨i2, _, hi2⟩
    step as ⟨i5, _, hi5⟩
    step as ⟨i8, _, hi8⟩
    step as ⟨i11, _, hi11⟩
    step as ⟨i14, _, hi14⟩
    step as ⟨i17, _, hi17⟩
    step as ⟨i20, _, hi20⟩
    apply uscalar_eq_of_bv_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change j < 64 at hj
    simp only [UScalar.bv_or, BitVec.getLsbD_or, hi2, hi5, hi8, hi11, hi14, hi17, hi20,
      BitVec.getLsbD_shiftLeft, uscalar_cast_bv, UScalarTy.numBits, h0, h1, h2, h3, h4, h5, h6, h7,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    have hcase :
        (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
        (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by
      omega
    rcases hcase with h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [hj, h, show j < 16 by omega, show j < 24 by omega, show j < 32 by omega,
        show j < 40 by omega, show j < 48 by omega, show j < 56 by omega]
    · simp [hj, show ¬ (j < 8) by omega, hb, show j < 24 by omega, show j < 32 by omega,
        show j < 40 by omega, show j < 48 by omega, show j < 56 by omega,
        show j - 8 < 64 by omega, show j - 8 < 8 by omega, show 8 + (j - 8) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, hb, show j < 32 by omega,
        show j < 40 by omega, show j < 48 by omega, show j < 56 by omega,
        show ¬ (j - 8 < 8) by omega, show j - 16 < 64 by omega, show j - 16 < 8 by omega,
        show 16 + (j - 16) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega, hb,
        show j < 40 by omega, show j < 48 by omega, show j < 56 by omega,
        show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega,
        show j - 24 < 64 by omega, show j - 24 < 8 by omega, show 24 + (j - 24) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
        show ¬ (j < 32) by omega, hb, show j < 48 by omega, show j < 56 by omega,
        show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega, show ¬ (j - 24 < 8) by omega,
        show j - 32 < 64 by omega, show j - 32 < 8 by omega, show 32 + (j - 32) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
        show ¬ (j < 32) by omega, show ¬ (j < 40) by omega, hb, show j < 56 by omega,
        show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega, show ¬ (j - 24 < 8) by omega,
        show ¬ (j - 32 < 8) by omega, show j - 40 < 64 by omega, show j - 40 < 8 by omega,
        show 40 + (j - 40) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
        show ¬ (j < 32) by omega, show ¬ (j < 40) by omega, show ¬ (j < 48) by omega, hb,
        show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega, show ¬ (j - 24 < 8) by omega,
        show ¬ (j - 32 < 8) by omega, show ¬ (j - 40 < 8) by omega,
        show j - 48 < 64 by omega, show j - 48 < 8 by omega, show 48 + (j - 48) = j by omega]
    · simp [hj, show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
        show ¬ (j < 32) by omega, show ¬ (j < 40) by omega, show ¬ (j < 48) by omega,
        show ¬ (j < 56) by omega, show ¬ (j - 8 < 8) by omega, show ¬ (j - 16 < 8) by omega,
        show ¬ (j - 24 < 8) by omega, show ¬ (j - 32 < 8) by omega, show ¬ (j - 40 < 8) by omega,
        show ¬ (j - 48 < 8) by omega, show j - 56 < 64 by omega, show j - 56 < 8 by omega,
        show 56 + (j - 56) = j by omega]
  rcases spec_to_ok hsp with ⟨r, hr, hreq⟩
  rw [hr, hreq]

private theorem read_u128_le_eq (lo hi : Std.U64) (v : Std.U128)
    (hlo : lo.bv = v.bv.setWidth 64)
    (hhi : hi.bv = (v.bv >>> 64).setWidth 64) :
    durability.read_u128_le lo hi = ok v := by
  have hsp : durability.read_u128_le lo hi ⦃ r => r = v ⦄ := by
    unfold durability.read_u128_le
    simp only [lift, bind_ok]
    step as ⟨i2, _, hi2⟩
    apply uscalar_eq_of_bv_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change j < 128 at hj
    simp only [UScalar.bv_or, BitVec.getLsbD_or, hi2, BitVec.getLsbD_shiftLeft,
      uscalar_cast_bv, UScalarTy.numBits, hlo, hhi, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    by_cases hj64 : j < 64
    · simp [hj, hj64]
    · simp [hj, hj64, show j - 64 < 128 by omega, show j - 64 < 64 by omega,
        show 64 + (j - 64) = j by omega]
  rcases spec_to_ok hsp with ⟨r, hr, hreq⟩
  rw [hr, hreq]

private theorem array_val_index_ok {α : Type} {n : Std.Usize} (a : Array α n) (l : List α)
    (hv : a.val = l) (i : Std.Usize) (hi : i.val < l.length) :
    Array.index_usize a i = ok (l[i.val]'hi) := by
  have hlen : i.val < a.length := by simp [Array.length, hv]; exact hi
  rcases spec_to_ok (Array.index_usize_spec a i hlen) with ⟨x, hx, hxv⟩
  rw [hx, hxv]
  simp [hv]

private theorem snapshot_magic_idx :
    Array.index_usize durability.SNAPSHOT_MAGIC 0#usize = ok 65#u8 ∧
    Array.index_usize durability.SNAPSHOT_MAGIC 1#usize = ok 75#u8 ∧
    Array.index_usize durability.SNAPSHOT_MAGIC 2#usize = ok 82#u8 ∧
    Array.index_usize durability.SNAPSHOT_MAGIC 3#usize = ok 49#u8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [durability.SNAPSHOT_MAGIC, Array.index_usize, Array.make]

/-- Unconditional canonical snapshot header codec roundtrip directly on extracted
`durability::encode_header` and `durability::decode_header`: for EVERY `SnapshotHeader` `h`,
encoding `h` to 64 bytes and decoding it back yields `Ok h` losslessly. -/
theorem header_codec_roundtrip (h : durability.SnapshotHeader) :
    (do
      let buf ← durability.encode_header h
      durability.decode_header buf) = ok (core.result.Result.Ok h) := by
  rcases h with ⟨rev, mode, lay, ret, att, cand, mac, pcnt, wcnt⟩
  have hmode : ∃ mode_tag : Std.U8,
      (match mode with
       | none => ok 0#u8
       | some sm =>
         match sm with
         | key_state.SigningMode.Standard => ok 1#u8
         | key_state.SigningMode.Cached => ok 2#u8
         | key_state.SigningMode.Hybrid => ok 3#u8
         | key_state.SigningMode.PrefixOts => ok 4#u8) = ok mode_tag ∧
      durability.decode_mode_tag mode_tag = ok (core.result.Result.Ok mode) := by
    cases mode with
    | none => exact ⟨0#u8, rfl, rfl⟩
    | some sm => cases sm <;> exact ⟨_, rfl, rfl⟩
  have hlay : ∃ (layout_flag : Std.U8) (ll lc : Std.U32),
      (match lay with
       | none => ok (0#u8, 0#u32, 0#u32)
       | some x => ok (1#u8, x.l, x.c)) = ok (layout_flag, ll, lc) ∧
      durability.decode_layout_tag layout_flag ll lc = ok (core.result.Result.Ok lay) := by
    cases lay with
    | none => exact ⟨0#u8, 0#u32, 0#u32, rfl, rfl⟩
    | some x => cases x; exact ⟨1#u8, _, _, rfl, rfl⟩
  have hret : ∃ retired_flag : Std.U8,
      (if ret = true then ok 1#u8 else ok 0#u8) = ok retired_flag ∧
      durability.decode_retired_tag retired_flag = ok (core.result.Result.Ok ret) := by
    cases ret
    · exact ⟨0#u8, rfl, rfl⟩
    · exact ⟨1#u8, rfl, rfl⟩
  rcases hmode with ⟨mode_tag, hmode_enc, hmode_dec⟩
  rcases hlay with ⟨layout_flag, ll, lc, hlay_enc, hlay_dec⟩
  rcases hret with ⟨retired_flag, hret_enc, hret_dec⟩
  rcases snapshot_magic_idx with ⟨hm0, hm1, hm2, hm3⟩
  let cand_lo : Std.U64 := UScalar.cast .U64 cand
  let cand_hi : Std.U64 := UScalar.cast .U64 (⟨cand.bv >>> 64⟩ : Std.U128)
  let bytes : List Std.U8 := [
    65#u8, 75#u8, 82#u8, 49#u8, mode_tag, layout_flag, retired_flag, 0#u8,
    UScalar.cast .U8 rev,
    UScalar.cast .U8 (⟨rev.bv >>> 8⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 16⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 24⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 32⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 40⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 48⟩ : Std.U64),
    UScalar.cast .U8 (⟨rev.bv >>> 56⟩ : Std.U64),
    UScalar.cast .U8 ll,
    UScalar.cast .U8 (⟨ll.bv >>> 8⟩ : Std.U32),
    UScalar.cast .U8 (⟨ll.bv >>> 16⟩ : Std.U32),
    UScalar.cast .U8 (⟨ll.bv >>> 24⟩ : Std.U32),
    UScalar.cast .U8 lc,
    UScalar.cast .U8 (⟨lc.bv >>> 8⟩ : Std.U32),
    UScalar.cast .U8 (⟨lc.bv >>> 16⟩ : Std.U32),
    UScalar.cast .U8 (⟨lc.bv >>> 24⟩ : Std.U32),
    UScalar.cast .U8 att,
    UScalar.cast .U8 (⟨att.bv >>> 8⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 16⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 24⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 32⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 40⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 48⟩ : Std.U64),
    UScalar.cast .U8 (⟨att.bv >>> 56⟩ : Std.U64),
    UScalar.cast .U8 cand_lo,
    UScalar.cast .U8 (⟨cand_lo.bv >>> 8⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 16⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 24⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 32⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 40⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 48⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_lo.bv >>> 56⟩ : Std.U64),
    UScalar.cast .U8 cand_hi,
    UScalar.cast .U8 (⟨cand_hi.bv >>> 8⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 16⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 24⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 32⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 40⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 48⟩ : Std.U64),
    UScalar.cast .U8 (⟨cand_hi.bv >>> 56⟩ : Std.U64),
    UScalar.cast .U8 mac,
    UScalar.cast .U8 (⟨mac.bv >>> 8⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 16⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 24⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 32⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 40⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 48⟩ : Std.U64),
    UScalar.cast .U8 (⟨mac.bv >>> 56⟩ : Std.U64),
    UScalar.cast .U8 pcnt,
    UScalar.cast .U8 (⟨pcnt.bv >>> 8⟩ : Std.U32),
    UScalar.cast .U8 (⟨pcnt.bv >>> 16⟩ : Std.U32),
    UScalar.cast .U8 (⟨pcnt.bv >>> 24⟩ : Std.U32),
    UScalar.cast .U8 wcnt,
    UScalar.cast .U8 (⟨wcnt.bv >>> 8⟩ : Std.U32),
    UScalar.cast .U8 (⟨wcnt.bv >>> 16⟩ : Std.U32),
    UScalar.cast .U8 (⟨wcnt.bv >>> 24⟩ : Std.U32)
  ]
  have hbuf : ∃ buf : Array Std.U8 64#usize,
      durability.encode_header
        { revision := rev, mode := mode, layout := lay, retired := ret,
          attempts := att, candidates := cand, mac_aborts := mac,
          prefix_count := pcnt, wots_count := wcnt } = ok buf ∧
      buf.val = bytes := by
    have henc_step :
        durability.encode_header
          { revision := rev, mode := mode, layout := lay, retired := ret,
            attempts := att, candidates := cand, mac_aborts := mac,
            prefix_count := pcnt, wots_count := wcnt } =
        ok (Array.make 64#usize bytes rfl) := by
      unfold durability.encode_header
      dsimp only
      refine Eq.trans (bind_congr_ok hmode_enc) ?_
      refine Eq.trans (bind_congr_ok hlay_enc) ?_
      refine Eq.trans (bind_congr_ok hret_enc) ?_
      repeat (first
        | refine Eq.trans (lift_bind_ok _ _) ?_
        | refine Eq.trans (bind_congr_ok hm0) ?_
        | refine Eq.trans (bind_congr_ok hm1) ?_
        | refine Eq.trans (bind_congr_ok hm2) ?_
        | refine Eq.trans (bind_congr_ok hm3) ?_)
      rfl
    exact ⟨Array.make 64#usize bytes rfl, henc_step, rfl⟩
  rcases hbuf with ⟨buf, hbuf_eq, hbuf_val⟩
  refine Eq.trans (bind_congr_ok hbuf_eq) ?_
  unfold durability.decode_header
  have hb : ∀ (k : Std.Usize) (hk : k.val < 64) (x : Std.U8),
      bytes[k.val]'(by simpa [bytes] using hk) = x → Array.index_usize buf k = ok x := by
    intro k hk x hx
    have hlen : k.val < bytes.length := by simpa [bytes] using hk
    rw [array_val_index_ok buf bytes hbuf_val k hlen, hx]
  have step_u32 : ∀ (k0 k1 k2 k3 : Std.Usize) (v : Std.U32)
      (h0 : k0.val < 64) (h1 : k1.val < 64) (h2 : k2.val < 64) (h3 : k3.val < 64)
      (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
      (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U32))
      (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U32))
      (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U32))
      {β : Type} (f : Std.U32 → Result β),
      (do
        let a0 ← Array.index_usize buf k0
        let a1 ← Array.index_usize buf k1
        let a2 ← Array.index_usize buf k2
        let a3 ← Array.index_usize buf k3
        let out ← durability.read_u32_le a0 a1 a2 a3
        f out) = f v := by
    intro k0 k1 k2 k3 v h0 h1 h2 h3 e0 e1 e2 e3 β f
    rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
      hb k3 h3 _ e3, bind_ok,
      read_u32_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U32))
        (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U32)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U32))
        v rfl rfl rfl rfl, bind_ok]
  have step_u64 : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 : Std.Usize) (v : Std.U64)
      (h0 : k0.val < 64) (h1 : k1.val < 64) (h2 : k2.val < 64) (h3 : k3.val < 64)
      (h4 : k4.val < 64) (h5 : k5.val < 64) (h6 : k6.val < 64) (h7 : k7.val < 64)
      (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
      (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
      (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64))
      (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
      (e4 : bytes[k4.val]'(by simpa [bytes] using h4) = UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64))
      (e5 : bytes[k5.val]'(by simpa [bytes] using h5) = UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
      (e6 : bytes[k6.val]'(by simpa [bytes] using h6) = UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64))
      (e7 : bytes[k7.val]'(by simpa [bytes] using h7) = UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
      {β : Type} (f : Std.U64 → Result β),
      (do
        let a0 ← Array.index_usize buf k0
        let a1 ← Array.index_usize buf k1
        let a2 ← Array.index_usize buf k2
        let a3 ← Array.index_usize buf k3
        let a4 ← Array.index_usize buf k4
        let a5 ← Array.index_usize buf k5
        let a6 ← Array.index_usize buf k6
        let a7 ← Array.index_usize buf k7
        let out ← durability.read_u64_le a0 a1 a2 a3 a4 a5 a6 a7
        f out) = f v := by
    intro k0 k1 k2 k3 k4 k5 k6 k7 v h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7 β f
    rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
      hb k3 h3 _ e3, bind_ok, hb k4 h4 _ e4, bind_ok, hb k5 h5 _ e5, bind_ok,
      hb k6 h6 _ e6, bind_ok, hb k7 h7 _ e7, bind_ok,
      read_u64_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
        (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
        (UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
        (UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
        v rfl rfl rfl rfl rfl rfl rfl rfl, bind_ok]
  refine Eq.trans (bind_congr_ok (hb 0#usize (by decide) 65#u8 rfl)) ?_
  refine Eq.trans (bind_congr_ok hm0) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans (bind_congr_ok (hb 1#usize (by decide) 75#u8 rfl)) ?_
  refine Eq.trans (bind_congr_ok hm1) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans (bind_congr_ok (hb 2#usize (by decide) 82#u8 rfl)) ?_
  refine Eq.trans (bind_congr_ok hm2) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans (bind_congr_ok (hb 3#usize (by decide) 49#u8 rfl)) ?_
  refine Eq.trans (bind_congr_ok hm3) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans (bind_congr_ok (hb 7#usize (by decide) 0#u8 rfl)) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans (bind_congr_ok (hb 4#usize (by decide) mode_tag rfl)) ?_
  refine Eq.trans (bind_congr_ok hmode_dec) ?_
  dsimp only
  refine Eq.trans (step_u32 16#usize 17#usize 18#usize 19#usize ll
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u32 20#usize 21#usize 22#usize 23#usize lc
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl _) ?_
  refine Eq.trans (bind_congr_ok (hb 5#usize (by decide) layout_flag rfl)) ?_
  refine Eq.trans (bind_congr_ok hlay_dec) ?_
  dsimp only
  refine Eq.trans (bind_congr_ok (hb 6#usize (by decide) retired_flag rfl)) ?_
  refine Eq.trans (bind_congr_ok hret_dec) ?_
  dsimp only
  refine Eq.trans (step_u64 8#usize 9#usize 10#usize 11#usize 12#usize 13#usize 14#usize 15#usize rev
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u64 24#usize 25#usize 26#usize 27#usize 28#usize 29#usize 30#usize 31#usize att
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u64 32#usize 33#usize 34#usize 35#usize 36#usize 37#usize 38#usize 39#usize
    cand_lo
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u64 40#usize 41#usize 42#usize 43#usize 44#usize 45#usize 46#usize 47#usize
    cand_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
  refine Eq.trans (bind_congr_ok (read_u128_le_eq cand_lo cand_hi cand rfl rfl)) ?_
  refine Eq.trans (step_u64 48#usize 49#usize 50#usize 51#usize 52#usize 53#usize 54#usize 55#usize mac
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u32 56#usize 57#usize 58#usize 59#usize pcnt
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl _) ?_
  refine Eq.trans (step_u32 60#usize 61#usize 62#usize 63#usize wcnt
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl _) ?_
  rfl

/-- Rollback rejection directly on extracted `durability::recover_state`:
whenever `disk_rev < min_rev`, recovery unconditionally rejects with `Err RollbackDetected`. -/
theorem recover_state_rejects_rollback
    (disk_rev min_rev : Std.U64) (retired_flag : Bool) (state : key_state.KeyState)
    (h_rb : disk_rev < min_rev) :
    durability.recover_state disk_rev min_rev retired_flag state =
      ok (core.result.Result.Err durability.DurabilityError.RollbackDetected) := by
  unfold durability.recover_state
  simp [h_rb]

private theorem recover_state_ok_props
    (disk_rev min_rev : Std.U64) (retired_flag : Bool) (state recovered : key_state.KeyState)
    (h_ok : durability.recover_state disk_rev min_rev retired_flag state =
      ok (core.result.Result.Ok recovered)) :
    recovered = state ∧
    ¬ (disk_rev < min_rev) ∧
    retired_flag = decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) := by
  unfold durability.recover_state at h_ok
  by_cases hrb : disk_rev < min_rev
  · simp only [hrb, ↓reduceIte] at h_ok
    have := ok_inj h_ok
    cases this
  simp only [hrb, ↓reduceIte] at h_ok
  cases hrf : (retired_flag != decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS))
  · simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h_ok
    rcases spec_to_ok attempts_spec with ⟨att, hatt_eq, _⟩
    rw [hatt_eq, bind_ok] at h_ok
    by_cases ha : state.attempts > att
    · simp only [ha, ↓reduceIte] at h_ok
      have := ok_inj h_ok
      cases this
    simp only [ha, ↓reduceIte] at h_ok
    rcases spec_to_ok candidates_spec with ⟨cand, hcand_eq, _⟩
    rw [hcand_eq, bind_ok] at h_ok
    by_cases hc : state.candidates > cand
    · simp only [hc, ↓reduceIte] at h_ok
      have := ok_inj h_ok
      cases this
    simp only [hc, ↓reduceIte] at h_ok
    have heq := ok_inj h_ok
    injection heq with hst
    have hrf_eq : retired_flag = decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) := by
      cases retired_flag <;> cases hdec : decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) <;>
        simp_all; omega
    exact ⟨hst.symm, hrb, hrf_eq⟩
  · simp only [hrf, ↓reduceIte] at h_ok
    have := ok_inj h_ok
    cases this

/-- Invariant validation on extracted `durability::recover_state`:
when `disk_rev >= min_rev`, recovery rejects any inconsistent `retired_flag` (mismatching
`mac_aborts >= MAX_MAC_ABORTS`) and any out-of-bounds `attempts > ATTEMPTS` or
`candidates > CANDIDATES`. -/
theorem recover_state_validates_invariants
    (disk_rev min_rev : Std.U64) (retired_flag : Bool) (state : key_state.KeyState)
    (att : Std.U64) (cand : Std.U128)
    (h_att : key_state.ATTEMPTS = ok att)
    (h_cand : key_state.CANDIDATES = ok cand)
    (h_ge : ¬ (disk_rev < min_rev))
    (h_bad : retired_flag ≠ decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) ∨
             state.attempts > att ∨ state.candidates > cand) :
    ∃ err, durability.recover_state disk_rev min_rev retired_flag state =
      ok (core.result.Result.Err err) := by
  unfold durability.recover_state
  simp only [h_ge, ↓reduceIte]
  cases hrf : (retired_flag != decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS))
  · simp only [Bool.false_eq_true, ↓reduceIte, h_att, bind_ok]
    by_cases ha : state.attempts > att
    · exact ⟨durability.DurabilityError.BudgetOutOfBounds, by simp only [ha, ↓reduceIte]⟩
    simp only [ha, ↓reduceIte, h_cand, bind_ok]
    have hrf_eq : retired_flag = decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) := by
      cases retired_flag <;> cases hdec : decide (state.mac_aborts >= key_state.MAX_MAC_ABORTS) <;>
        simp_all; omega
    have hc : state.candidates > cand := by
      rcases h_bad with h1 | h2 | h3
      · exact absurd hrf_eq h1
      · exact absurd h2 ha
      · exact h3
    exact ⟨durability.DurabilityError.BudgetOutOfBounds, by simp only [hc, ↓reduceIte]⟩
  · exact ⟨durability.DurabilityError.InvalidRetiredFlag, by simp only [↓reduceIte]⟩

/-- Crash/restart WOTS+ grafting impossibility directly on extracted `KeyState::reserve_wots`
and `durability::recover_state`: if `(layer, tree, leaf)` was reserved with `root1` before
a crash (and after any finite sequence of subsequent `WotsReach` transitions), then after
`recover_state` succeeds on the persisted `KeyState`, reserving `(layer, tree, leaf)` with
any distinct `root2 ≠ root1` ALWAYS fails and leaves the recovered state unchanged. -/
theorem wots_grafting_impossible_across_crash_and_restart
    (s0 s1 s_crash s_rec : key_state.KeyState)
    (addr : key_state.WotsAddress) (root1 root2 : Slice Std.U8)
    (disk_rev min_rev : Std.U64) (retired_flag : Bool)
    (hne : root1.val ≠ root2.val)
    (h_pre : key_state.KeyState.reserve_wots s0 addr root1 =
      ok (core.result.Result.Ok (), s1))
    (h_reach : WotsReach s1 s_crash)
    (h_rec : durability.recover_state disk_rev min_rev retired_flag s_crash =
      ok (core.result.Result.Ok s_rec)) :
    key_state.KeyState.reserve_wots s_rec addr root2 ⦃ p =>
      (p.1 = core.result.Result.Err key_state.KeyStateError.KeyRetired ∨
       p.1 = core.result.Result.Err key_state.KeyStateError.WotsRootConflict) ∧
      p.2 = s_rec ⦄ := by
  rcases recover_state_ok_props disk_rev min_rev retired_flag s_crash s_rec h_rec with ⟨hs, -, -⟩
  subst s_rec
  exact key_state_wots_grafting_impossible_after_steps s0 s1 s_crash addr root1 root2 hne h_pre h_reach

/-- Crash/restart MAC-abort retirement persistence directly on extracted `KeyState` and
`durability::recover_state`: a key retired via `mac_aborts >= MAX_MAC_ABORTS` can ONLY
recover with `retired_flag = true`, remains permanently retired (`is_retired = true`),
and rejects EVERY `begin`, `register_prefix`, and `reserve_wots` after recovery. -/
theorem retirement_persists_across_crash_and_restart
    (s s_rec : key_state.KeyState)
    (disk_rev min_rev : Std.U64) (retired_flag : Bool)
    (h_ret : s.mac_aborts >= key_state.MAX_MAC_ABORTS)
    (h_rec : durability.recover_state disk_rev min_rev retired_flag s =
      ok (core.result.Result.Ok s_rec)) :
    retired_flag = true ∧
    key_state.KeyState.is_retired s_rec = ok true ∧
    (∀ mode layout budget,
      key_state.KeyState.begin s_rec mode layout budget =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s_rec)) ∧
    (∀ l c pv,
      key_state.KeyState.register_prefix s_rec l c pv =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s_rec)) ∧
    (∀ addr root,
      key_state.KeyState.reserve_wots s_rec addr root =
        ok (core.result.Result.Err key_state.KeyStateError.KeyRetired, s_rec)) := by
  rcases recover_state_ok_props disk_rev min_rev retired_flag s s_rec h_rec with ⟨hs, -, hrf⟩
  subst s_rec
  have hrf_true : retired_flag = true := by simpa [h_ret] using hrf
  exact ⟨hrf_true, key_state_retired_all_ops_fail s h_ret⟩

/-! ## 8. O(1) append-only WAL codec roundtrip & replay invariants -/

private theorem nonzero2_zero : durability.nonzero2 0#u8 0#u8 = ok false := by
  unfold durability.nonzero2
  simp [lift, bind_ok]

private theorem nonzero4_zero : durability.nonzero4 0#u8 0#u8 0#u8 0#u8 = ok false := by
  unfold durability.nonzero4
  simp [lift, bind_ok]

private theorem nonzero8_zero :
    durability.nonzero8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 = ok false := by
  unfold durability.nonzero8
  simp [lift, bind_ok]

private theorem bind_eq_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa [bind_ok] using h⟩
  | vis i k =>
    rw [bind_vis] at h
    have hsp : (Result.vis i (fun x => do let a ← k x; f a)) ⦃ _ => True ⦄ := by
      rw [h]; simp [WP.spec_ok]
    exact False.elim ((WP.spec_vis _ _).mp hsp)
  | div =>
    rw [bind_div] at h
    have hsp : (Result.div : Result β) ⦃ _ => True ⦄ := by
      rw [h]; simp [WP.spec_ok]
    exact False.elim (WP.spec_div.mp hsp)

private theorem decode_wal_tag_1 (buf : Array Std.U8 48#usize)
    (h0 : Array.index_usize buf 0#usize = ok 1#u8) :
    durability.decode_wal_record buf = (do
      let i1 ← Array.index_usize buf 20#usize
      let i2 ← Array.index_usize buf 21#usize
      let i3 ← Array.index_usize buf 22#usize
      let i4 ← Array.index_usize buf 23#usize
      let b ← durability.nonzero4 i1 i2 i3 i4
      if b then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
      else do
        let i5 ← Array.index_usize buf 24#usize
        let i6 ← Array.index_usize buf 25#usize
        let i7 ← Array.index_usize buf 26#usize
        let i8 ← Array.index_usize buf 27#usize
        let i9 ← Array.index_usize buf 28#usize
        let i10 ← Array.index_usize buf 29#usize
        let i11 ← Array.index_usize buf 30#usize
        let i12 ← Array.index_usize buf 31#usize
        let b1 ← durability.nonzero8 i5 i6 i7 i8 i9 i10 i11 i12
        if b1 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
        else do
          let i13 ← Array.index_usize buf 32#usize
          let i14 ← Array.index_usize buf 33#usize
          let i15 ← Array.index_usize buf 34#usize
          let i16 ← Array.index_usize buf 35#usize
          let i17 ← Array.index_usize buf 36#usize
          let i18 ← Array.index_usize buf 37#usize
          let i19 ← Array.index_usize buf 38#usize
          let i20 ← Array.index_usize buf 39#usize
          let b2 ← durability.nonzero8 i13 i14 i15 i16 i17 i18 i19 i20
          if b2 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
          else do
            let i21 ← Array.index_usize buf 40#usize
            let i22 ← Array.index_usize buf 41#usize
            let i23 ← Array.index_usize buf 42#usize
            let i24 ← Array.index_usize buf 43#usize
            let i25 ← Array.index_usize buf 44#usize
            let i26 ← Array.index_usize buf 45#usize
            let i27 ← Array.index_usize buf 46#usize
            let i28 ← Array.index_usize buf 47#usize
            let b3 ← durability.nonzero8 i21 i22 i23 i24 i25 i26 i27 i28
            if b3 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
            else do
              let i29 ← Array.index_usize buf 4#usize
              let i30 ← Array.index_usize buf 5#usize
              let i31 ← Array.index_usize buf 6#usize
              let i32 ← Array.index_usize buf 7#usize
              let i33 ← Array.index_usize buf 8#usize
              let i34 ← Array.index_usize buf 9#usize
              let i35 ← Array.index_usize buf 10#usize
              let i36 ← Array.index_usize buf 11#usize
              let attempts_delta ← durability.read_u64_le i29 i30 i31 i32 i33 i34 i35 i36
              let i37 ← Array.index_usize buf 12#usize
              let i38 ← Array.index_usize buf 13#usize
              let i39 ← Array.index_usize buf 14#usize
              let i40 ← Array.index_usize buf 15#usize
              let i41 ← Array.index_usize buf 16#usize
              let i42 ← Array.index_usize buf 17#usize
              let i43 ← Array.index_usize buf 18#usize
              let i44 ← Array.index_usize buf 19#usize
              let cand_delta ← durability.read_u64_le i37 i38 i39 i40 i41 i42 i43 i44
              let i45 ← Array.index_usize buf 1#usize
              let i46 ← Array.index_usize buf 2#usize
              let i47 ← Array.index_usize buf 3#usize
              ok (core.result.Result.Ok (durability.WalRecord.Begin attempts_delta cand_delta i45 i46 i47))) := by
  unfold durability.decode_wal_record
  rw [h0, bind_ok]
  rfl

private theorem decode_wal_tag_2 (buf : Array Std.U8 48#usize)
    (h0 : Array.index_usize buf 0#usize = ok 2#u8) :
    durability.decode_wal_record buf = (do
      let i1 ← Array.index_usize buf 2#usize
      let i2 ← Array.index_usize buf 3#usize
      let b ← durability.nonzero2 i1 i2
      if b then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
      else do
        let i3 ← Array.index_usize buf 20#usize
        let i4 ← Array.index_usize buf 21#usize
        let i5 ← Array.index_usize buf 22#usize
        let i6 ← Array.index_usize buf 23#usize
        let b1 ← durability.nonzero4 i3 i4 i5 i6
        if b1 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
        else do
          let i7 ← Array.index_usize buf 24#usize
          let i8 ← Array.index_usize buf 25#usize
          let i9 ← Array.index_usize buf 26#usize
          let i10 ← Array.index_usize buf 27#usize
          let i11 ← Array.index_usize buf 28#usize
          let i12 ← Array.index_usize buf 29#usize
          let i13 ← Array.index_usize buf 30#usize
          let i14 ← Array.index_usize buf 31#usize
          let b2 ← durability.nonzero8 i7 i8 i9 i10 i11 i12 i13 i14
          if b2 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
          else do
            let i15 ← Array.index_usize buf 32#usize
            let i16 ← Array.index_usize buf 33#usize
            let i17 ← Array.index_usize buf 34#usize
            let i18 ← Array.index_usize buf 35#usize
            let i19 ← Array.index_usize buf 36#usize
            let i20 ← Array.index_usize buf 37#usize
            let i21 ← Array.index_usize buf 38#usize
            let i22 ← Array.index_usize buf 39#usize
            let b3 ← durability.nonzero8 i15 i16 i17 i18 i19 i20 i21 i22
            if b3 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
            else do
              let i23 ← Array.index_usize buf 40#usize
              let i24 ← Array.index_usize buf 41#usize
              let i25 ← Array.index_usize buf 42#usize
              let i26 ← Array.index_usize buf 43#usize
              let i27 ← Array.index_usize buf 44#usize
              let i28 ← Array.index_usize buf 45#usize
              let i29 ← Array.index_usize buf 46#usize
              let i30 ← Array.index_usize buf 47#usize
              let b4 ← durability.nonzero8 i23 i24 i25 i26 i27 i28 i29 i30
              if b4 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
              else do
                let i31 ← Array.index_usize buf 4#usize
                let i32 ← Array.index_usize buf 5#usize
                let i33 ← Array.index_usize buf 6#usize
                let i34 ← Array.index_usize buf 7#usize
                let i35 ← Array.index_usize buf 8#usize
                let i36 ← Array.index_usize buf 9#usize
                let i37 ← Array.index_usize buf 10#usize
                let i38 ← Array.index_usize buf 11#usize
                let pv_lo ← durability.read_u64_le i31 i32 i33 i34 i35 i36 i37 i38
                let i39 ← Array.index_usize buf 12#usize
                let i40 ← Array.index_usize buf 13#usize
                let i41 ← Array.index_usize buf 14#usize
                let i42 ← Array.index_usize buf 15#usize
                let i43 ← Array.index_usize buf 16#usize
                let i44 ← Array.index_usize buf 17#usize
                let i45 ← Array.index_usize buf 18#usize
                let i46 ← Array.index_usize buf 19#usize
                let pv_hi ← durability.read_u64_le i39 i40 i41 i42 i43 i44 i45 i46
                let i47 ← Array.index_usize buf 1#usize
                ok (core.result.Result.Ok (durability.WalRecord.Prefix i47 pv_lo pv_hi))) := by
  unfold durability.decode_wal_record
  rw [h0, bind_ok]
  rfl

private theorem decode_wal_tag_3 (buf : Array Std.U8 48#usize)
    (h0 : Array.index_usize buf 0#usize = ok 3#u8) :
    durability.decode_wal_record buf = (do
      let i1 ← Array.index_usize buf 2#usize
      let i2 ← Array.index_usize buf 3#usize
      let b ← durability.nonzero2 i1 i2
      if b then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
      else do
        let i3 ← Array.index_usize buf 4#usize
        let i4 ← Array.index_usize buf 5#usize
        let i5 ← Array.index_usize buf 6#usize
        let i6 ← Array.index_usize buf 7#usize
        let i7 ← Array.index_usize buf 8#usize
        let i8 ← Array.index_usize buf 9#usize
        let i9 ← Array.index_usize buf 10#usize
        let i10 ← Array.index_usize buf 11#usize
        let tree ← durability.read_u64_le i3 i4 i5 i6 i7 i8 i9 i10
        let i11 ← Array.index_usize buf 12#usize
        let i12 ← Array.index_usize buf 13#usize
        let i13 ← Array.index_usize buf 14#usize
        let i14 ← Array.index_usize buf 15#usize
        let leaf ← durability.read_u32_le i11 i12 i13 i14
        let i15 ← Array.index_usize buf 16#usize
        let i16 ← Array.index_usize buf 17#usize
        let i17 ← Array.index_usize buf 18#usize
        let i18 ← Array.index_usize buf 19#usize
        let i19 ← Array.index_usize buf 20#usize
        let i20 ← Array.index_usize buf 21#usize
        let i21 ← Array.index_usize buf 22#usize
        let i22 ← Array.index_usize buf 23#usize
        let i23 ← Array.index_usize buf 24#usize
        let i24 ← Array.index_usize buf 25#usize
        let i25 ← Array.index_usize buf 26#usize
        let i26 ← Array.index_usize buf 27#usize
        let i27 ← Array.index_usize buf 28#usize
        let i28 ← Array.index_usize buf 29#usize
        let i29 ← Array.index_usize buf 30#usize
        let i30 ← Array.index_usize buf 31#usize
        let i31 ← Array.index_usize buf 32#usize
        let i32 ← Array.index_usize buf 33#usize
        let i33 ← Array.index_usize buf 34#usize
        let i34 ← Array.index_usize buf 35#usize
        let i35 ← Array.index_usize buf 36#usize
        let i36 ← Array.index_usize buf 37#usize
        let i37 ← Array.index_usize buf 38#usize
        let i38 ← Array.index_usize buf 39#usize
        let i39 ← Array.index_usize buf 40#usize
        let i40 ← Array.index_usize buf 41#usize
        let i41 ← Array.index_usize buf 42#usize
        let i42 ← Array.index_usize buf 43#usize
        let i43 ← Array.index_usize buf 44#usize
        let i44 ← Array.index_usize buf 45#usize
        let i45 ← Array.index_usize buf 46#usize
        let i46 ← Array.index_usize buf 47#usize
        let i47 ← Array.index_usize buf 1#usize
        ok (core.result.Result.Ok (durability.WalRecord.WotsClaim i47 tree leaf
          (Array.make 32#usize [
            i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28,
            i29, i30, i31, i32, i33, i34, i35, i36, i37, i38, i39, i40, i41, i42,
            i43, i44, i45, i46])))) := by
  unfold durability.decode_wal_record
  rw [h0, bind_ok]
  rfl

private theorem decode_wal_tag_4 (buf : Array Std.U8 48#usize)
    (h0 : Array.index_usize buf 0#usize = ok 4#u8) :
    durability.decode_wal_record buf = (do
      let i1 ← Array.index_usize buf 1#usize
      if i1 != 0#u8 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
      else do
        let i2 ← Array.index_usize buf 2#usize
        let i3 ← Array.index_usize buf 3#usize
        let b ← durability.nonzero2 i2 i3
        if b then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
        else do
          let i4 ← Array.index_usize buf 4#usize
          let i5 ← Array.index_usize buf 5#usize
          let i6 ← Array.index_usize buf 6#usize
          let i7 ← Array.index_usize buf 7#usize
          let b1 ← durability.nonzero4 i4 i5 i6 i7
          if b1 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
          else do
            let i8 ← Array.index_usize buf 8#usize
            let i9 ← Array.index_usize buf 9#usize
            let i10 ← Array.index_usize buf 10#usize
            let i11 ← Array.index_usize buf 11#usize
            let i12 ← Array.index_usize buf 12#usize
            let i13 ← Array.index_usize buf 13#usize
            let i14 ← Array.index_usize buf 14#usize
            let i15 ← Array.index_usize buf 15#usize
            let b2 ← durability.nonzero8 i8 i9 i10 i11 i12 i13 i14 i15
            if b2 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
            else do
              let i16 ← Array.index_usize buf 16#usize
              let i17 ← Array.index_usize buf 17#usize
              let i18 ← Array.index_usize buf 18#usize
              let i19 ← Array.index_usize buf 19#usize
              let i20 ← Array.index_usize buf 20#usize
              let i21 ← Array.index_usize buf 21#usize
              let i22 ← Array.index_usize buf 22#usize
              let i23 ← Array.index_usize buf 23#usize
              let b3 ← durability.nonzero8 i16 i17 i18 i19 i20 i21 i22 i23
              if b3 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
              else do
                let i24 ← Array.index_usize buf 24#usize
                let i25 ← Array.index_usize buf 25#usize
                let i26 ← Array.index_usize buf 26#usize
                let i27 ← Array.index_usize buf 27#usize
                let i28 ← Array.index_usize buf 28#usize
                let i29 ← Array.index_usize buf 29#usize
                let i30 ← Array.index_usize buf 30#usize
                let i31 ← Array.index_usize buf 31#usize
                let b4 ← durability.nonzero8 i24 i25 i26 i27 i28 i29 i30 i31
                if b4 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
                else do
                  let i32 ← Array.index_usize buf 32#usize
                  let i33 ← Array.index_usize buf 33#usize
                  let i34 ← Array.index_usize buf 34#usize
                  let i35 ← Array.index_usize buf 35#usize
                  let i36 ← Array.index_usize buf 36#usize
                  let i37 ← Array.index_usize buf 37#usize
                  let i38 ← Array.index_usize buf 38#usize
                  let i39 ← Array.index_usize buf 39#usize
                  let b5 ← durability.nonzero8 i32 i33 i34 i35 i36 i37 i38 i39
                  if b5 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
                  else do
                    let i40 ← Array.index_usize buf 40#usize
                    let i41 ← Array.index_usize buf 41#usize
                    let i42 ← Array.index_usize buf 42#usize
                    let i43 ← Array.index_usize buf 43#usize
                    let i44 ← Array.index_usize buf 44#usize
                    let i45 ← Array.index_usize buf 45#usize
                    let i46 ← Array.index_usize buf 46#usize
                    let i47 ← Array.index_usize buf 47#usize
                    let b6 ← durability.nonzero8 i40 i41 i42 i43 i44 i45 i46 i47
                    if b6 then ok (core.result.Result.Err durability.DurabilityError.InvalidWalRecord)
                    else ok (core.result.Result.Ok durability.WalRecord.MacAbort)) := by
  unfold durability.decode_wal_record
  rw [h0, bind_ok]
  rfl

private theorem array32_eta (root : Array Std.U8 32#usize)
    (hlen : root.val.length = 32) :
    Array.make 32#usize [
      root.val[0]'(by omega), root.val[1]'(by omega), root.val[2]'(by omega), root.val[3]'(by omega),
      root.val[4]'(by omega), root.val[5]'(by omega), root.val[6]'(by omega), root.val[7]'(by omega),
      root.val[8]'(by omega), root.val[9]'(by omega), root.val[10]'(by omega), root.val[11]'(by omega),
      root.val[12]'(by omega), root.val[13]'(by omega), root.val[14]'(by omega), root.val[15]'(by omega),
      root.val[16]'(by omega), root.val[17]'(by omega), root.val[18]'(by omega), root.val[19]'(by omega),
      root.val[20]'(by omega), root.val[21]'(by omega), root.val[22]'(by omega), root.val[23]'(by omega),
      root.val[24]'(by omega), root.val[25]'(by omega), root.val[26]'(by omega), root.val[27]'(by omega),
      root.val[28]'(by omega), root.val[29]'(by omega), root.val[30]'(by omega), root.val[31]'(by omega)
    ] rfl = root := by
  apply Std.Array.ext
  simp only [Array.make, Array.from_val]
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj1 hj2
    match j with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
    | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
    | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
    | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
    | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl
    | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
    | _ + 32 => simp at hj1

/-- Unconditional O(1) WAL record codec roundtrip directly on extracted
`durability::encode_wal_record` and `durability::decode_wal_record`: for EVERY
`WalRecord` `r`, encoding `r` to 48 bytes and decoding it back yields `Ok r`. -/
theorem wal_record_codec_roundtrip (r : durability.WalRecord) :
    (do
      let buf ← durability.encode_wal_record r
      durability.decode_wal_record buf) = ok (core.result.Result.Ok r) := by
  cases r with
  | Begin attempts_delta cand_delta mode l c =>
    let bytes : List Std.U8 := [
      1#u8, mode, l, c,
      UScalar.cast .U8 attempts_delta,
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 8⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 16⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 24⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 32⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 40⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 48⟩ : Std.U64),
      UScalar.cast .U8 (⟨attempts_delta.bv >>> 56⟩ : Std.U64),
      UScalar.cast .U8 cand_delta,
      UScalar.cast .U8 (⟨cand_delta.bv >>> 8⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 16⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 24⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 32⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 40⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 48⟩ : Std.U64),
      UScalar.cast .U8 (⟨cand_delta.bv >>> 56⟩ : Std.U64),
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8
    ]
    have henc : durability.encode_wal_record
        (durability.WalRecord.Begin attempts_delta cand_delta mode l c) =
        ok (Array.make 48#usize bytes rfl) := by
      unfold durability.encode_wal_record
      dsimp only
      repeat (refine Eq.trans (lift_bind_ok _ _) ?_)
      rfl
    set buf : Array Std.U8 48#usize := Array.make 48#usize bytes rfl
    have hb : ∀ (k : Std.Usize) (hk : k.val < 48) (x : Std.U8),
        bytes[k.val]'(by simpa [bytes] using hk) = x → Array.index_usize buf k = ok x := by
      intro k hk x hx
      rw [array_val_index_ok buf bytes rfl k (by simpa [bytes] using hk), hx]
    have step_u64 : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 : Std.Usize) (v : Std.U64)
        (h0 : k0.val < 48) (h1 : k1.val < 48) (h2 : k2.val < 48) (h3 : k3.val < 48)
        (h4 : k4.val < 48) (h5 : k5.val < 48) (h6 : k6.val < 48) (h7 : k7.val < 48)
        (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
        (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
        (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64))
        (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
        (e4 : bytes[k4.val]'(by simpa [bytes] using h4) = UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64))
        (e5 : bytes[k5.val]'(by simpa [bytes] using h5) = UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
        (e6 : bytes[k6.val]'(by simpa [bytes] using h6) = UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64))
        (e7 : bytes[k7.val]'(by simpa [bytes] using h7) = UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
        {β : Type} (f : Std.U64 → Result β),
        (do
          let a0 ← Array.index_usize buf k0
          let a1 ← Array.index_usize buf k1
          let a2 ← Array.index_usize buf k2
          let a3 ← Array.index_usize buf k3
          let a4 ← Array.index_usize buf k4
          let a5 ← Array.index_usize buf k5
          let a6 ← Array.index_usize buf k6
          let a7 ← Array.index_usize buf k7
          let out ← durability.read_u64_le a0 a1 a2 a3 a4 a5 a6 a7
          f out) = f v := by
      intro k0 k1 k2 k3 k4 k5 k6 k7 v h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7 β f
      rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
        hb k3 h3 _ e3, bind_ok, hb k4 h4 _ e4, bind_ok, hb k5 h5 _ e5, bind_ok,
        hb k6 h6 _ e6, bind_ok, hb k7 h7 _ e7, bind_ok,
        read_u64_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
          v rfl rfl rfl rfl rfl rfl rfl rfl, bind_ok]
    refine Eq.trans (bind_congr_ok henc) ?_
    rw [decode_wal_tag_1 buf (hb 0#usize (by decide) 1#u8 rfl)]
    rw [hb 20#usize (by decide) 0#u8 rfl, bind_ok, hb 21#usize (by decide) 0#u8 rfl, bind_ok,
        hb 22#usize (by decide) 0#u8 rfl, bind_ok, hb 23#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero4_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 24#usize (by decide) 0#u8 rfl, bind_ok, hb 25#usize (by decide) 0#u8 rfl, bind_ok,
        hb 26#usize (by decide) 0#u8 rfl, bind_ok, hb 27#usize (by decide) 0#u8 rfl, bind_ok,
        hb 28#usize (by decide) 0#u8 rfl, bind_ok, hb 29#usize (by decide) 0#u8 rfl, bind_ok,
        hb 30#usize (by decide) 0#u8 rfl, bind_ok, hb 31#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 32#usize (by decide) 0#u8 rfl, bind_ok, hb 33#usize (by decide) 0#u8 rfl, bind_ok,
        hb 34#usize (by decide) 0#u8 rfl, bind_ok, hb 35#usize (by decide) 0#u8 rfl, bind_ok,
        hb 36#usize (by decide) 0#u8 rfl, bind_ok, hb 37#usize (by decide) 0#u8 rfl, bind_ok,
        hb 38#usize (by decide) 0#u8 rfl, bind_ok, hb 39#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 40#usize (by decide) 0#u8 rfl, bind_ok, hb 41#usize (by decide) 0#u8 rfl, bind_ok,
        hb 42#usize (by decide) 0#u8 rfl, bind_ok, hb 43#usize (by decide) 0#u8 rfl, bind_ok,
        hb 44#usize (by decide) 0#u8 rfl, bind_ok, hb 45#usize (by decide) 0#u8 rfl, bind_ok,
        hb 46#usize (by decide) 0#u8 rfl, bind_ok, hb 47#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans (step_u64 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize
      attempts_delta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
    refine Eq.trans (step_u64 12#usize 13#usize 14#usize 15#usize 16#usize 17#usize 18#usize 19#usize
      cand_delta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
    rw [hb 1#usize (by decide) mode rfl, bind_ok, hb 2#usize (by decide) l rfl, bind_ok,
        hb 3#usize (by decide) c rfl, bind_ok]
  | Prefix l pv_lo pv_hi =>
    let bytes : List Std.U8 := [
      2#u8, l, 0#u8, 0#u8,
      UScalar.cast .U8 pv_lo,
      UScalar.cast .U8 (⟨pv_lo.bv >>> 8⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 16⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 24⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 32⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 40⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 48⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_lo.bv >>> 56⟩ : Std.U64),
      UScalar.cast .U8 pv_hi,
      UScalar.cast .U8 (⟨pv_hi.bv >>> 8⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 16⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 24⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 32⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 40⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 48⟩ : Std.U64),
      UScalar.cast .U8 (⟨pv_hi.bv >>> 56⟩ : Std.U64),
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8
    ]
    have henc : durability.encode_wal_record
        (durability.WalRecord.Prefix l pv_lo pv_hi) =
        ok (Array.make 48#usize bytes rfl) := by
      unfold durability.encode_wal_record
      dsimp only
      repeat (refine Eq.trans (lift_bind_ok _ _) ?_)
      rfl
    set buf : Array Std.U8 48#usize := Array.make 48#usize bytes rfl
    have hb : ∀ (k : Std.Usize) (hk : k.val < 48) (x : Std.U8),
        bytes[k.val]'(by simpa [bytes] using hk) = x → Array.index_usize buf k = ok x := by
      intro k hk x hx
      rw [array_val_index_ok buf bytes rfl k (by simpa [bytes] using hk), hx]
    have step_u64 : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 : Std.Usize) (v : Std.U64)
        (h0 : k0.val < 48) (h1 : k1.val < 48) (h2 : k2.val < 48) (h3 : k3.val < 48)
        (h4 : k4.val < 48) (h5 : k5.val < 48) (h6 : k6.val < 48) (h7 : k7.val < 48)
        (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
        (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
        (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64))
        (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
        (e4 : bytes[k4.val]'(by simpa [bytes] using h4) = UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64))
        (e5 : bytes[k5.val]'(by simpa [bytes] using h5) = UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
        (e6 : bytes[k6.val]'(by simpa [bytes] using h6) = UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64))
        (e7 : bytes[k7.val]'(by simpa [bytes] using h7) = UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
        {β : Type} (f : Std.U64 → Result β),
        (do
          let a0 ← Array.index_usize buf k0
          let a1 ← Array.index_usize buf k1
          let a2 ← Array.index_usize buf k2
          let a3 ← Array.index_usize buf k3
          let a4 ← Array.index_usize buf k4
          let a5 ← Array.index_usize buf k5
          let a6 ← Array.index_usize buf k6
          let a7 ← Array.index_usize buf k7
          let out ← durability.read_u64_le a0 a1 a2 a3 a4 a5 a6 a7
          f out) = f v := by
      intro k0 k1 k2 k3 k4 k5 k6 k7 v h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7 β f
      rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
        hb k3 h3 _ e3, bind_ok, hb k4 h4 _ e4, bind_ok, hb k5 h5 _ e5, bind_ok,
        hb k6 h6 _ e6, bind_ok, hb k7 h7 _ e7, bind_ok,
        read_u64_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
          v rfl rfl rfl rfl rfl rfl rfl rfl, bind_ok]
    refine Eq.trans (bind_congr_ok henc) ?_
    rw [decode_wal_tag_2 buf (hb 0#usize (by decide) 2#u8 rfl)]
    rw [hb 2#usize (by decide) 0#u8 rfl, bind_ok, hb 3#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero2_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 20#usize (by decide) 0#u8 rfl, bind_ok, hb 21#usize (by decide) 0#u8 rfl, bind_ok,
        hb 22#usize (by decide) 0#u8 rfl, bind_ok, hb 23#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero4_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 24#usize (by decide) 0#u8 rfl, bind_ok, hb 25#usize (by decide) 0#u8 rfl, bind_ok,
        hb 26#usize (by decide) 0#u8 rfl, bind_ok, hb 27#usize (by decide) 0#u8 rfl, bind_ok,
        hb 28#usize (by decide) 0#u8 rfl, bind_ok, hb 29#usize (by decide) 0#u8 rfl, bind_ok,
        hb 30#usize (by decide) 0#u8 rfl, bind_ok, hb 31#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 32#usize (by decide) 0#u8 rfl, bind_ok, hb 33#usize (by decide) 0#u8 rfl, bind_ok,
        hb 34#usize (by decide) 0#u8 rfl, bind_ok, hb 35#usize (by decide) 0#u8 rfl, bind_ok,
        hb 36#usize (by decide) 0#u8 rfl, bind_ok, hb 37#usize (by decide) 0#u8 rfl, bind_ok,
        hb 38#usize (by decide) 0#u8 rfl, bind_ok, hb 39#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 40#usize (by decide) 0#u8 rfl, bind_ok, hb 41#usize (by decide) 0#u8 rfl, bind_ok,
        hb 42#usize (by decide) 0#u8 rfl, bind_ok, hb 43#usize (by decide) 0#u8 rfl, bind_ok,
        hb 44#usize (by decide) 0#u8 rfl, bind_ok, hb 45#usize (by decide) 0#u8 rfl, bind_ok,
        hb 46#usize (by decide) 0#u8 rfl, bind_ok, hb 47#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans (step_u64 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize
      pv_lo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
    refine Eq.trans (step_u64 12#usize 13#usize 14#usize 15#usize 16#usize 17#usize 18#usize 19#usize
      pv_hi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
    rw [hb 1#usize (by decide) l rfl, bind_ok]
  | WotsClaim layer tree leaf root =>
    have hrl : root.val.length = 32 := by simp
    have hr : ∀ (k : Std.Usize) (hk : k.val < 32),
        Array.index_usize root k = ok (root.val[k.val]'(by omega)) := by
      intro k hk
      exact array_val_index_ok root root.val rfl k (by omega)
    let bytes : List Std.U8 := [
      3#u8, layer, 0#u8, 0#u8,
      UScalar.cast .U8 tree,
      UScalar.cast .U8 (⟨tree.bv >>> 8⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 16⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 24⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 32⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 40⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 48⟩ : Std.U64),
      UScalar.cast .U8 (⟨tree.bv >>> 56⟩ : Std.U64),
      UScalar.cast .U8 leaf,
      UScalar.cast .U8 (⟨leaf.bv >>> 8⟩ : Std.U32),
      UScalar.cast .U8 (⟨leaf.bv >>> 16⟩ : Std.U32),
      UScalar.cast .U8 (⟨leaf.bv >>> 24⟩ : Std.U32),
      root.val[0]'(by omega), root.val[1]'(by omega), root.val[2]'(by omega), root.val[3]'(by omega),
      root.val[4]'(by omega), root.val[5]'(by omega), root.val[6]'(by omega), root.val[7]'(by omega),
      root.val[8]'(by omega), root.val[9]'(by omega), root.val[10]'(by omega), root.val[11]'(by omega),
      root.val[12]'(by omega), root.val[13]'(by omega), root.val[14]'(by omega), root.val[15]'(by omega),
      root.val[16]'(by omega), root.val[17]'(by omega), root.val[18]'(by omega), root.val[19]'(by omega),
      root.val[20]'(by omega), root.val[21]'(by omega), root.val[22]'(by omega), root.val[23]'(by omega),
      root.val[24]'(by omega), root.val[25]'(by omega), root.val[26]'(by omega), root.val[27]'(by omega),
      root.val[28]'(by omega), root.val[29]'(by omega), root.val[30]'(by omega), root.val[31]'(by omega)
    ]
    have henc : durability.encode_wal_record
        (durability.WalRecord.WotsClaim layer tree leaf root) =
        ok (Array.make 48#usize bytes rfl) := by
      unfold durability.encode_wal_record
      dsimp only
      repeat (refine Eq.trans (lift_bind_ok _ _) ?_)
      rw [hr 0#usize (by decide), bind_ok, hr 1#usize (by decide), bind_ok,
          hr 2#usize (by decide), bind_ok, hr 3#usize (by decide), bind_ok,
          hr 4#usize (by decide), bind_ok, hr 5#usize (by decide), bind_ok,
          hr 6#usize (by decide), bind_ok, hr 7#usize (by decide), bind_ok,
          hr 8#usize (by decide), bind_ok, hr 9#usize (by decide), bind_ok,
          hr 10#usize (by decide), bind_ok, hr 11#usize (by decide), bind_ok,
          hr 12#usize (by decide), bind_ok, hr 13#usize (by decide), bind_ok,
          hr 14#usize (by decide), bind_ok, hr 15#usize (by decide), bind_ok,
          hr 16#usize (by decide), bind_ok, hr 17#usize (by decide), bind_ok,
          hr 18#usize (by decide), bind_ok, hr 19#usize (by decide), bind_ok,
          hr 20#usize (by decide), bind_ok, hr 21#usize (by decide), bind_ok,
          hr 22#usize (by decide), bind_ok, hr 23#usize (by decide), bind_ok,
          hr 24#usize (by decide), bind_ok, hr 25#usize (by decide), bind_ok,
          hr 26#usize (by decide), bind_ok, hr 27#usize (by decide), bind_ok,
          hr 28#usize (by decide), bind_ok, hr 29#usize (by decide), bind_ok,
          hr 30#usize (by decide), bind_ok, hr 31#usize (by decide), bind_ok]
      rfl
    set buf : Array Std.U8 48#usize := Array.make 48#usize bytes rfl
    have hb : ∀ (k : Std.Usize) (hk : k.val < 48) (x : Std.U8),
        bytes[k.val]'(by simpa [bytes] using hk) = x → Array.index_usize buf k = ok x := by
      intro k hk x hx
      rw [array_val_index_ok buf bytes rfl k (by simpa [bytes] using hk), hx]
    have step_u32 : ∀ (k0 k1 k2 k3 : Std.Usize) (v : Std.U32)
        (h0 : k0.val < 48) (h1 : k1.val < 48) (h2 : k2.val < 48) (h3 : k3.val < 48)
        (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
        (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U32))
        (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U32))
        (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U32))
        {β : Type} (f : Std.U32 → Result β),
        (do
          let a0 ← Array.index_usize buf k0
          let a1 ← Array.index_usize buf k1
          let a2 ← Array.index_usize buf k2
          let a3 ← Array.index_usize buf k3
          let out ← durability.read_u32_le a0 a1 a2 a3
          f out) = f v := by
      intro k0 k1 k2 k3 v h0 h1 h2 h3 e0 e1 e2 e3 β f
      rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
        hb k3 h3 _ e3, bind_ok,
        read_u32_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U32))
          (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U32)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U32))
          v rfl rfl rfl rfl, bind_ok]
    have step_u64 : ∀ (k0 k1 k2 k3 k4 k5 k6 k7 : Std.Usize) (v : Std.U64)
        (h0 : k0.val < 48) (h1 : k1.val < 48) (h2 : k2.val < 48) (h3 : k3.val < 48)
        (h4 : k4.val < 48) (h5 : k5.val < 48) (h6 : k6.val < 48) (h7 : k7.val < 48)
        (e0 : bytes[k0.val]'(by simpa [bytes] using h0) = UScalar.cast .U8 v)
        (e1 : bytes[k1.val]'(by simpa [bytes] using h1) = UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
        (e2 : bytes[k2.val]'(by simpa [bytes] using h2) = UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64))
        (e3 : bytes[k3.val]'(by simpa [bytes] using h3) = UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
        (e4 : bytes[k4.val]'(by simpa [bytes] using h4) = UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64))
        (e5 : bytes[k5.val]'(by simpa [bytes] using h5) = UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
        (e6 : bytes[k6.val]'(by simpa [bytes] using h6) = UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64))
        (e7 : bytes[k7.val]'(by simpa [bytes] using h7) = UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
        {β : Type} (f : Std.U64 → Result β),
        (do
          let a0 ← Array.index_usize buf k0
          let a1 ← Array.index_usize buf k1
          let a2 ← Array.index_usize buf k2
          let a3 ← Array.index_usize buf k3
          let a4 ← Array.index_usize buf k4
          let a5 ← Array.index_usize buf k5
          let a6 ← Array.index_usize buf k6
          let a7 ← Array.index_usize buf k7
          let out ← durability.read_u64_le a0 a1 a2 a3 a4 a5 a6 a7
          f out) = f v := by
      intro k0 k1 k2 k3 k4 k5 k6 k7 v h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7 β f
      rw [hb k0 h0 _ e0, bind_ok, hb k1 h1 _ e1, bind_ok, hb k2 h2 _ e2, bind_ok,
        hb k3 h3 _ e3, bind_ok, hb k4 h4 _ e4, bind_ok, hb k5 h5 _ e5, bind_ok,
        hb k6 h6 _ e6, bind_ok, hb k7 h7 _ e7, bind_ok,
        read_u64_le_eq (UScalar.cast .U8 v) (UScalar.cast .U8 (⟨v.bv >>> 8⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 16⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 24⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 32⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 40⟩ : Std.U64))
          (UScalar.cast .U8 (⟨v.bv >>> 48⟩ : Std.U64)) (UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64))
          v rfl rfl rfl rfl rfl rfl rfl rfl, bind_ok]
    refine Eq.trans (bind_congr_ok henc) ?_
    rw [decode_wal_tag_3 buf (hb 0#usize (by decide) 3#u8 rfl)]
    rw [hb 2#usize (by decide) 0#u8 rfl, bind_ok, hb 3#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero2_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans (step_u64 4#usize 5#usize 6#usize 7#usize 8#usize 9#usize 10#usize 11#usize
      tree (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl _) ?_
    refine Eq.trans (step_u32 12#usize 13#usize 14#usize 15#usize leaf
      (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl _) ?_
    rw [hb 16#usize (by decide) (root.val[0]'(by omega)) rfl, bind_ok,
        hb 17#usize (by decide) (root.val[1]'(by omega)) rfl, bind_ok,
        hb 18#usize (by decide) (root.val[2]'(by omega)) rfl, bind_ok,
        hb 19#usize (by decide) (root.val[3]'(by omega)) rfl, bind_ok,
        hb 20#usize (by decide) (root.val[4]'(by omega)) rfl, bind_ok,
        hb 21#usize (by decide) (root.val[5]'(by omega)) rfl, bind_ok,
        hb 22#usize (by decide) (root.val[6]'(by omega)) rfl, bind_ok,
        hb 23#usize (by decide) (root.val[7]'(by omega)) rfl, bind_ok,
        hb 24#usize (by decide) (root.val[8]'(by omega)) rfl, bind_ok,
        hb 25#usize (by decide) (root.val[9]'(by omega)) rfl, bind_ok,
        hb 26#usize (by decide) (root.val[10]'(by omega)) rfl, bind_ok,
        hb 27#usize (by decide) (root.val[11]'(by omega)) rfl, bind_ok,
        hb 28#usize (by decide) (root.val[12]'(by omega)) rfl, bind_ok,
        hb 29#usize (by decide) (root.val[13]'(by omega)) rfl, bind_ok,
        hb 30#usize (by decide) (root.val[14]'(by omega)) rfl, bind_ok,
        hb 31#usize (by decide) (root.val[15]'(by omega)) rfl, bind_ok,
        hb 32#usize (by decide) (root.val[16]'(by omega)) rfl, bind_ok,
        hb 33#usize (by decide) (root.val[17]'(by omega)) rfl, bind_ok,
        hb 34#usize (by decide) (root.val[18]'(by omega)) rfl, bind_ok,
        hb 35#usize (by decide) (root.val[19]'(by omega)) rfl, bind_ok,
        hb 36#usize (by decide) (root.val[20]'(by omega)) rfl, bind_ok,
        hb 37#usize (by decide) (root.val[21]'(by omega)) rfl, bind_ok,
        hb 38#usize (by decide) (root.val[22]'(by omega)) rfl, bind_ok,
        hb 39#usize (by decide) (root.val[23]'(by omega)) rfl, bind_ok,
        hb 40#usize (by decide) (root.val[24]'(by omega)) rfl, bind_ok,
        hb 41#usize (by decide) (root.val[25]'(by omega)) rfl, bind_ok,
        hb 42#usize (by decide) (root.val[26]'(by omega)) rfl, bind_ok,
        hb 43#usize (by decide) (root.val[27]'(by omega)) rfl, bind_ok,
        hb 44#usize (by decide) (root.val[28]'(by omega)) rfl, bind_ok,
        hb 45#usize (by decide) (root.val[29]'(by omega)) rfl, bind_ok,
        hb 46#usize (by decide) (root.val[30]'(by omega)) rfl, bind_ok,
        hb 47#usize (by decide) (root.val[31]'(by omega)) rfl, bind_ok,
        hb 1#usize (by decide) layer rfl, bind_ok]
    rw [array32_eta root hrl]
  | MacAbort =>
    let bytes : List Std.U8 := [
      4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8
    ]
    have henc : durability.encode_wal_record durability.WalRecord.MacAbort =
        ok (Array.make 48#usize bytes rfl) := rfl
    set buf : Array Std.U8 48#usize := Array.make 48#usize bytes rfl
    have hb : ∀ (k : Std.Usize) (hk : k.val < 48) (x : Std.U8),
        bytes[k.val]'(by simpa [bytes] using hk) = x → Array.index_usize buf k = ok x := by
      intro k hk x hx
      rw [array_val_index_ok buf bytes rfl k (by simpa [bytes] using hk), hx]
    refine Eq.trans (bind_congr_ok henc) ?_
    rw [decode_wal_tag_4 buf (hb 0#usize (by decide) 4#u8 rfl)]
    rw [hb 1#usize (by decide) 0#u8 rfl, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hb 2#usize (by decide) 0#u8 rfl, bind_ok, hb 3#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero2_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 4#usize (by decide) 0#u8 rfl, bind_ok, hb 5#usize (by decide) 0#u8 rfl, bind_ok,
        hb 6#usize (by decide) 0#u8 rfl, bind_ok, hb 7#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero4_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 8#usize (by decide) 0#u8 rfl, bind_ok, hb 9#usize (by decide) 0#u8 rfl, bind_ok,
        hb 10#usize (by decide) 0#u8 rfl, bind_ok, hb 11#usize (by decide) 0#u8 rfl, bind_ok,
        hb 12#usize (by decide) 0#u8 rfl, bind_ok, hb 13#usize (by decide) 0#u8 rfl, bind_ok,
        hb 14#usize (by decide) 0#u8 rfl, bind_ok, hb 15#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 16#usize (by decide) 0#u8 rfl, bind_ok, hb 17#usize (by decide) 0#u8 rfl, bind_ok,
        hb 18#usize (by decide) 0#u8 rfl, bind_ok, hb 19#usize (by decide) 0#u8 rfl, bind_ok,
        hb 20#usize (by decide) 0#u8 rfl, bind_ok, hb 21#usize (by decide) 0#u8 rfl, bind_ok,
        hb 22#usize (by decide) 0#u8 rfl, bind_ok, hb 23#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 24#usize (by decide) 0#u8 rfl, bind_ok, hb 25#usize (by decide) 0#u8 rfl, bind_ok,
        hb 26#usize (by decide) 0#u8 rfl, bind_ok, hb 27#usize (by decide) 0#u8 rfl, bind_ok,
        hb 28#usize (by decide) 0#u8 rfl, bind_ok, hb 29#usize (by decide) 0#u8 rfl, bind_ok,
        hb 30#usize (by decide) 0#u8 rfl, bind_ok, hb 31#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 32#usize (by decide) 0#u8 rfl, bind_ok, hb 33#usize (by decide) 0#u8 rfl, bind_ok,
        hb 34#usize (by decide) 0#u8 rfl, bind_ok, hb 35#usize (by decide) 0#u8 rfl, bind_ok,
        hb 36#usize (by decide) 0#u8 rfl, bind_ok, hb 37#usize (by decide) 0#u8 rfl, bind_ok,
        hb 38#usize (by decide) 0#u8 rfl, bind_ok, hb 39#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb 40#usize (by decide) 0#u8 rfl, bind_ok, hb 41#usize (by decide) 0#u8 rfl, bind_ok,
        hb 42#usize (by decide) 0#u8 rfl, bind_ok, hb 43#usize (by decide) 0#u8 rfl, bind_ok,
        hb 44#usize (by decide) 0#u8 rfl, bind_ok, hb 45#usize (by decide) 0#u8 rfl, bind_ok,
        hb 46#usize (by decide) 0#u8 rfl, bind_ok, hb 47#usize (by decide) 0#u8 rfl, bind_ok,
        nonzero8_zero, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- Reflexive-transitive closure of extracted `durability::apply_wal_record` replay transitions. -/
inductive WalReplay : key_state.KeyState → key_state.KeyState → Prop
  | refl (s : key_state.KeyState) : WalReplay s s
  | step {s s' s'' : key_state.KeyState} (rec : durability.WalRecord)
      (res : core.result.Result Unit Std.U8) :
      durability.apply_wal_record s rec = ok (res, s') →
      WalReplay s' s'' →
      WalReplay s s''

private theorem key_state_begin_tail_wots
    (s s' : key_state.KeyState) (mode : key_state.SigningMode)
    (lfin : Option key_state.PrefixLayout) (budget : Std.U64)
    (res : core.result.Result Unit key_state.KeyStateError)
    (ht : (if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
       else do
         let i ← key_state.ATTEMPTS
         if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
         else do
           let i1 ← lift (UScalar.cast .U128 budget)
           let o ← lift (U128.checked_add s.candidates i1)
           match o with
           | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
           | some v => do
             let i2 ← key_state.CANDIDATES
             if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i3 ← s.attempts + 1#u64
               ok (core.result.Result.Ok (),
                 { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })) =
      ok (res, s')) :
    s'.wots = s.wots := by
  by_cases hb0 : budget = 0#u64
  · simp only [hb0, ↓reduceIte] at ht
    have heq := ok_inj ht; injection heq with _ hs; subst hs; rfl
  simp only [hb0, ↓reduceIte] at ht
  rcases bind_eq_ok_elim ht with ⟨att, _, ht⟩
  by_cases ha : s.attempts >= att
  · simp only [ha, ↓reduceIte] at ht
    have heq := ok_inj ht; injection heq with _ hs; subst hs; rfl
  simp only [ha, ↓reduceIte, lift, bind_ok] at ht
  cases hadd : U128.checked_add s.candidates (UScalar.cast .U128 budget) with
  | none =>
    rw [hadd] at ht
    have heq := ok_inj ht; injection heq with _ hs; subst hs; rfl
  | some v =>
    rw [hadd] at ht
    rcases bind_eq_ok_elim ht with ⟨cand, _, ht⟩
    by_cases hc : v > cand
    · simp only [hc, ↓reduceIte] at ht
      have heq := ok_inj ht; injection heq with _ hs; subst hs; rfl
    simp only [hc, ↓reduceIte] at ht
    rcases bind_eq_ok_elim ht with ⟨i3, _, ht⟩
    have heq := ok_inj ht; injection heq with _ hs; subst hs; rfl

private theorem key_state_begin_preserves_wots
    (s s' : key_state.KeyState) (mode : key_state.SigningMode)
    (layout : Option key_state.PrefixLayout) (budget : Std.U64)
    (res : core.result.Result Unit key_state.KeyStateError)
    (h : key_state.KeyState.begin s mode layout budget = ok (res, s')) :
    s'.wots = s.wots := by
  unfold key_state.KeyState.begin at h
  by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp only [hret, ↓reduceIte] at h
    have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
  simp only [hret, ↓reduceIte] at h
  have hcheck_lc : ∀ (lc : key_state.PrefixLayout) (lfin : Option key_state.PrefixLayout),
      (match s.layout with
       | none =>
         if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
         else do
           let i ← key_state.ATTEMPTS
           if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
           else do
             let i1 ← lift (UScalar.cast .U128 budget)
             let o ← lift (U128.checked_add s.candidates i1)
             match o with
             | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             | some v => do
               let i2 ← key_state.CANDIDATES
               if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               else do
                 let i3 ← s.attempts + 1#u64
                 ok (core.result.Result.Ok (),
                   { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
       | some old_lc => do
         let b1 ← key_state.layout_eq old_lc lc
         if b1 then
           if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
           else do
             let i ← key_state.ATTEMPTS
             if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i1 ← lift (UScalar.cast .U128 budget)
               let o ← lift (U128.checked_add s.candidates i1)
               match o with
               | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               | some v => do
                 let i2 ← key_state.CANDIDATES
                 if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                 else do
                   let i3 ← s.attempts + 1#u64
                   ok (core.result.Result.Ok (),
                     { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
         else ok (core.result.Result.Err key_state.KeyStateError.LayoutChanged, s)) =
      ok (res, s') → s'.wots = s.wots := by
    intro lc lfin hl
    cases hsl : s.layout with
    | none =>
      rw [hsl] at hl
      exact key_state_begin_tail_wots s s' mode lfin budget res hl
    | some old_lc =>
      rw [hsl] at hl
      rcases bind_eq_ok_elim hl with ⟨b1, _, hl⟩
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hl
        have heq := ok_inj hl; injection heq with _ hs; subst hs; rfl
      · simp only [↓reduceIte] at hl
        exact key_state_begin_tail_wots s s' mode lfin budget res hl
  have hmode_lc : ∀ (lc : key_state.PrefixLayout) (lfin : Option key_state.PrefixLayout),
      (match s.mode with
       | none =>
         match s.layout with
         | none =>
           if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
           else do
             let i ← key_state.ATTEMPTS
             if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i1 ← lift (UScalar.cast .U128 budget)
               let o ← lift (U128.checked_add s.candidates i1)
               match o with
               | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               | some v => do
                 let i2 ← key_state.CANDIDATES
                 if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                 else do
                   let i3 ← s.attempts + 1#u64
                   ok (core.result.Result.Ok (),
                     { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
         | some old_lc => do
           let b1 ← key_state.layout_eq old_lc lc
           if b1 then
             if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i ← key_state.ATTEMPTS
               if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               else do
                 let i1 ← lift (UScalar.cast .U128 budget)
                 let o ← lift (U128.checked_add s.candidates i1)
                 match o with
                 | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                 | some v => do
                   let i2 ← key_state.CANDIDATES
                   if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                   else do
                     let i3 ← s.attempts + 1#u64
                     ok (core.result.Result.Ok (),
                       { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
           else ok (core.result.Result.Err key_state.KeyStateError.LayoutChanged, s)
       | some old_mode => do
         let b1 ← key_state.mode_eq old_mode mode
         if b1 then
           match s.layout with
           | none =>
             if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
             else do
               let i ← key_state.ATTEMPTS
               if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               else do
                 let i1 ← lift (UScalar.cast .U128 budget)
                 let o ← lift (U128.checked_add s.candidates i1)
                 match o with
                 | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                 | some v => do
                   let i2 ← key_state.CANDIDATES
                   if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                   else do
                     let i3 ← s.attempts + 1#u64
                     ok (core.result.Result.Ok (),
                       { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
           | some old_lc => do
             let b2 ← key_state.layout_eq old_lc lc
             if b2 then
               if budget = 0#u64 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
               else do
                 let i ← key_state.ATTEMPTS
                 if s.attempts >= i then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                 else do
                   let i1 ← lift (UScalar.cast .U128 budget)
                   let o ← lift (U128.checked_add s.candidates i1)
                   match o with
                   | none => ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                   | some v => do
                     let i2 ← key_state.CANDIDATES
                     if v > i2 then ok (core.result.Result.Err key_state.KeyStateError.BudgetExhausted, s)
                     else do
                       let i3 ← s.attempts + 1#u64
                       ok (core.result.Result.Ok (),
                         { s with mode := some mode, layout := lfin, attempts := i3, candidates := v })
             else ok (core.result.Result.Err key_state.KeyStateError.LayoutChanged, s)
         else ok (core.result.Result.Err key_state.KeyStateError.ModePinned, s)) =
      ok (res, s') → s'.wots = s.wots := by
    intro lc lfin hm
    cases hsm : s.mode with
    | none =>
      rw [hsm] at hm
      exact hcheck_lc lc lfin hm
    | some old_mode =>
      rw [hsm] at hm
      rcases bind_eq_ok_elim hm with ⟨b1, _, hm⟩
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        have heq := ok_inj hm; injection heq with _ hs; subst hs; rfl
      · simp only [↓reduceIte] at hm
        exact hcheck_lc lc lfin hm
  rcases bind_eq_ok_elim h with ⟨b, _, h⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok_elim h with ⟨b1, _, h⟩
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases layout with
      | some lc =>
        dsimp only [core.option.Option.is_some] at h
        have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
      | none =>
        dsimp only [core.option.Option.is_some] at h
        cases hsl : s.layout with
        | some _ =>
          rw [hsl] at h
          have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
        | none =>
          rw [hsl] at h
          cases hsm : s.mode with
          | none =>
            rw [hsm] at h
            exact key_state_begin_tail_wots s s' mode none budget res h
          | some old_mode =>
            rw [hsm] at h
            rcases bind_eq_ok_elim h with ⟨b4, _, h⟩
            cases b4
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
            · simp only [↓reduceIte] at h
              exact key_state_begin_tail_wots s s' mode none budget res h
    · simp only [↓reduceIte] at h
      cases layout with
      | none =>
        have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
      | some lc =>
        by_cases hl : lc.l = 0#usize
        · simp only [hl, ↓reduceIte] at h
          have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
        · simp only [hl, ↓reduceIte] at h
          exact hmode_lc lc (some lc) h
  · simp only [↓reduceIte] at h
    cases layout with
    | none =>
      have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
    | some lc =>
      by_cases hl : lc.l = 0#usize
      · simp only [hl, ↓reduceIte] at h
        have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
      · by_cases hc : lc.c = 0#usize
        · simp only [hl, hc, ↓reduceIte] at h
          have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
        · simp only [hl, hc, ↓reduceIte] at h
          exact hmode_lc lc (some lc) h

private theorem key_state_register_prefix_preserves_wots
    (s s' : key_state.KeyState) (l c : Std.Usize) (pv : Std.U64)
    (res : core.result.Result Unit key_state.KeyStateError)
    (h : key_state.KeyState.register_prefix s l c pv = ok (res, s')) :
    s'.wots = s.wots := by
  unfold key_state.KeyState.register_prefix at h
  by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp only [hret, ↓reduceIte] at h
    have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
  simp only [hret, ↓reduceIte] at h
  by_cases hl0 : l = 0#usize
  · simp only [hl0, ↓reduceIte] at h
    have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
  simp only [hl0, ↓reduceIte] at h
  cases hsm : s.mode with
  | none =>
    rw [hsm] at h
    cases hsl : s.layout with
    | none =>
      rw [hsl] at h
      rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
      have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
    | some old_lc =>
      rw [hsl] at h
      rcases bind_eq_ok_elim h with ⟨b, _, h⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
      · simp only [↓reduceIte] at h
        rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
        have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
  | some old_mode =>
    rw [hsm] at h
    rcases bind_eq_ok_elim h with ⟨b, _, h⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok_elim h with ⟨b1, _, h⟩
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hsl : s.layout with
        | none =>
          rw [hsl] at h
          rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
          have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
        | some old_lc =>
          rw [hsl] at h
          rcases bind_eq_ok_elim h with ⟨b2, _, h⟩
          cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
          · simp only [↓reduceIte] at h
            rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
            have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
      · simp only [↓reduceIte] at h
        by_cases hc0 : c = 0#usize
        · simp only [hc0, ↓reduceIte] at h
          have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
        · simp only [hc0, ↓reduceIte] at h
          cases hsl : s.layout with
          | none =>
            rw [hsl] at h
            rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
            have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
          | some old_lc =>
            rw [hsl] at h
            rcases bind_eq_ok_elim h with ⟨b2, _, h⟩
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
            · simp only [↓reduceIte] at h
              rcases bind_eq_ok_elim h with ⟨⟨_, _, _⟩, _, h⟩
              have heq := ok_inj h; injection heq with _ hs; subst hs; rfl
    · simp only [↓reduceIte] at h
      have heq := ok_inj h; injection heq with _ hs; subst hs; rfl

private theorem apply_wal_record_preserves_first_root
    (s s' : key_state.KeyState) (rec : durability.WalRecord)
    (addr : key_state.WotsAddress) (r : List Std.U8)
    (res : core.result.Result Unit Std.U8)
    (hfirst : first_wots_root s.wots.val addr r)
    (hstep : durability.apply_wal_record s rec = ok (res, s')) :
    first_wots_root s'.wots.val addr r := by
  unfold durability.apply_wal_record at hstep
  cases rec with
  | Begin attempts_delta cand_delta mode l c =>
    by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
    · simp only [hret, ↓reduceIte] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    simp only [hret, ↓reduceIte] at hstep
    by_cases had : attempts_delta != 1#u64
    · simp only [had, ↓reduceIte] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    simp only [had, Bool.false_eq_true, ↓reduceIte] at hstep
    rcases bind_eq_ok_elim hstep with ⟨o, _, hstep⟩
    cases o with
    | none =>
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    | some m =>
      rcases bind_eq_ok_elim hstep with ⟨layout, _, hstep⟩
      rcases bind_eq_ok_elim hstep with ⟨⟨r1, st1⟩, hbeg, hstep⟩
      have hw : st1.wots = s.wots :=
        key_state_begin_preserves_wots s st1 m layout cand_delta r1 hbeg
      cases r1 with
      | Ok _ =>
        have heq := ok_inj hstep; injection heq with _ hs; subst hs
        simpa [hw] using hfirst
      | Err _ =>
        rcases bind_eq_ok_elim hstep with ⟨_, _, hstep⟩
        have heq := ok_inj hstep; injection heq with _ hs; subst hs
        simpa [hw] using hfirst
  | Prefix l pv_lo pv_hi =>
    by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
    · simp only [hret, ↓reduceIte] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    simp only [hret, ↓reduceIte, lift, bind_ok] at hstep
    by_cases hhi : pv_hi > UScalar.cast .U64 core.num.U32.MAX
    · simp only [hhi, ↓reduceIte] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    simp only [hhi, ↓reduceIte] at hstep
    rcases bind_eq_ok_elim hstep with ⟨⟨r1, st1⟩, hrp, hstep⟩
    have hw : st1.wots = s.wots :=
      key_state_register_prefix_preserves_wots s st1
        (UScalar.cast .Usize l) (UScalar.cast .Usize pv_hi) pv_lo r1 hrp
    cases r1 with
    | Ok _ =>
      have heq := ok_inj hstep; injection heq with _ hs; subst hs
      simpa [hw] using hfirst
    | Err _ =>
      rcases bind_eq_ok_elim hstep with ⟨_, _, hstep⟩
      have heq := ok_inj hstep; injection heq with _ hs; subst hs
      simpa [hw] using hfirst
  | WotsClaim layer' tree' leaf' root' =>
    by_cases hret : s.mac_aborts >= key_state.MAX_MAC_ABORTS
    · simp only [hret, ↓reduceIte] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    simp only [hret, ↓reduceIte, lift, bind_ok] at hstep
    rcases bind_eq_ok_elim hstep with ⟨⟨r1, st1⟩, hrw, hstep⟩
    have hf1 : first_wots_root st1.wots.val addr r :=
      reserve_wots_preserves_first_root s st1 addr
        { layer := UScalar.cast .Usize layer', tree := tree', leaf := leaf' }
        r (Array.to_slice root') r1 hfirst hrw
    cases r1 with
    | Ok _ =>
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hf1
    | Err _ =>
      rcases bind_eq_ok_elim hstep with ⟨_, _, hstep⟩
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hf1
  | MacAbort =>
    unfold key_state.KeyState.record_mac_abort at hstep
    simp only [lift, bind_ok] at hstep
    by_cases hret : core.num.U64.saturating_add s.mac_aborts 1#u64 >= key_state.MAX_MAC_ABORTS
    · simp only [hret, ↓reduceIte, bind_ok] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst
    · simp only [hret, ↓reduceIte, bind_ok] at hstep
      have heq := ok_inj hstep; injection heq with _ hs; subst hs; exact hfirst

/-- WOTS+ address-to-root uniqueness across O(1) WAL replay directly on extracted
`durability::apply_wal_record`: once a `WalRecord::WotsClaim` binds `(layer, tree, leaf)`
to `root1`, after ANY finite sequence of subsequent WAL records (`Begin`, `Prefix`,
`WotsClaim`, `MacAbort`), applying any `WalRecord::WotsClaim` for the same
`(layer, tree, leaf)` with any distinct `root2 ≠ root1` ALWAYS fails and leaves state unchanged. -/
theorem wal_replay_preserves_wots_uniqueness
    (s0 s1 s2 : key_state.KeyState)
    (layer : Std.U8) (tree : Std.U64) (leaf : Std.U32)
    (root1 root2 : Array Std.U8 32#usize)
    (hne : root1 ≠ root2)
    (h1 : durability.apply_wal_record s0
      (durability.WalRecord.WotsClaim layer tree leaf root1) =
      ok (core.result.Result.Ok (), s1))
    (hreach : WalReplay s1 s2) :
    durability.apply_wal_record s2
      (durability.WalRecord.WotsClaim layer tree leaf root2) ⦃ p =>
      (p.1 = core.result.Result.Err durability.WAL_ERR_KEY_RETIRED ∨
       p.1 = core.result.Result.Err durability.WAL_ERR_WOTS_ROOT_CONFLICT) ∧
      p.2 = s2 ⦄ := by
  let addr : key_state.WotsAddress := { layer := UScalar.cast .Usize layer, tree, leaf }
  have hrw1 : key_state.KeyState.reserve_wots s0 addr (Array.to_slice root1) =
      ok (core.result.Result.Ok (), s1) := by
    unfold durability.apply_wal_record at h1
    by_cases hret : s0.mac_aborts >= key_state.MAX_MAC_ABORTS
    · simp only [hret, ↓reduceIte] at h1
      have heq := ok_inj h1; injection heq with hr _; cases hr
    simp only [hret, ↓reduceIte, lift, bind_ok] at h1
    rcases bind_eq_ok_elim h1 with ⟨⟨r1, st1⟩, hrw, h1⟩
    cases r1 with
    | Ok u =>
      cases u
      have heq := ok_inj h1; injection heq with _ hs; subst hs
      exact hrw
    | Err _ =>
      rcases bind_eq_ok_elim h1 with ⟨_, _, h1⟩
      have heq := ok_inj h1; injection heq with hr _; cases hr
  have hfirst1 : first_wots_root s1.wots.val addr (Array.to_slice root1).val :=
    (reserve_wots_establishes_first_root s0 s1 addr (Array.to_slice root1) hrw1).2
  have hpres : ∀ a b, WalReplay a b →
      first_wots_root a.wots.val addr (Array.to_slice root1).val →
      first_wots_root b.wots.val addr (Array.to_slice root1).val := by
    intro a b hr
    induction hr with
    | refl _ => intro h; exact h
    | step rec res hstep _ ih =>
      intro h
      exact ih (apply_wal_record_preserves_first_root _ _ rec addr (Array.to_slice root1).val res h hstep)
  have hfirst2 : first_wots_root s2.wots.val addr (Array.to_slice root1).val :=
    hpres s1 s2 hreach hfirst1
  have hne_val : (Array.to_slice root1).val ≠ (Array.to_slice root2).val := by
    intro heq
    apply hne
    exact Std.Array.ext root1 root2 (by simpa [Array.to_slice] using heq)
  unfold durability.apply_wal_record
  by_cases hret : s2.mac_aborts >= key_state.MAX_MAC_ABORTS
  · simp [hret, WP.spec_ok]
  simp only [hret, ↓reduceIte, lift, bind_ok]
  have hrw2 : key_state.KeyState.reserve_wots s2 addr (Array.to_slice root2) ⦃ p =>
      p = (core.result.Result.Err key_state.KeyStateError.WotsRootConflict, s2) ⦄ := by
    unfold key_state.KeyState.reserve_wots
    simp only [hret, ↓reduceIte]
    have hloop := reserve_wots_loop_found s2.wots addr (Array.to_slice root2)
      (Array.to_slice root1).val hfirst2
    simp only [hne_val, ↓reduceIte] at hloop
    refine WP.spec_bind hloop ?_
    rintro ⟨r, v⟩ hr
    injection hr with h1' h2'
    subst h1' h2'
    cases s2
    change ok _ ⦃ _ ⦄
    simp [WP.spec_ok]
  rcases spec_to_ok hrw2 with ⟨p, hp_eq, hp_val⟩
  rw [hp_eq, hp_val, bind_ok]
  simp [durability.key_state_err_to_u8, bind_ok, WP.spec_ok]

/-- Replay `n` `WalRecord::MacAbort` records sequentially through extracted
`durability::apply_wal_record`. -/
def replay_wal_mac_aborts : Nat → key_state.KeyState → Result key_state.KeyState
  | 0, s => ok s
  | n + 1, s => do
    let (_, s1) ← durability.apply_wal_record s durability.WalRecord.MacAbort
    replay_wal_mac_aborts n s1

private theorem apply_wal_mac_abort_step (s : key_state.KeyState) :
    durability.apply_wal_record s durability.WalRecord.MacAbort =
      ok (core.result.Result.Ok (),
        { s with mac_aborts := core.num.U64.saturating_add s.mac_aborts 1#u64 }) := by
  unfold durability.apply_wal_record key_state.KeyState.record_mac_abort
  simp only [lift, bind_ok]
  by_cases h : core.num.U64.saturating_add s.mac_aborts 1#u64 >= key_state.MAX_MAC_ABORTS <;>
    simp [h, bind_ok]

private theorem replay_wal_mac_aborts_ge (n : Nat) (hn : n ≤ 8) (s : key_state.KeyState) :
    ∃ s', replay_wal_mac_aborts n s = ok s' ∧ s'.mac_aborts.val ≥ min (s.mac_aborts.val + n) 8 := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, by omega⟩
  | succ m ih =>
    have h8le : 8 ≤ U64.max := by scalar_tac
    unfold replay_wal_mac_aborts
    rw [apply_wal_mac_abort_step, bind_ok]
    set s1 := { s with mac_aborts := core.num.U64.saturating_add s.mac_aborts 1#u64 }
    rcases ih (by omega) s1 with ⟨s', hs', hge⟩
    refine ⟨s', hs', ?_⟩
    have hstep_val : s1.mac_aborts.val = min U64.max (s.mac_aborts.val + 1) := by
      simpa [s1, core.num.U64.saturating_add] using UScalar.saturating_add_val s.mac_aborts 1#u64
    omega

/-- MAC-abort retirement persistence across O(1) WAL replay directly on extracted
`durability::apply_wal_record`: replaying `MAX_MAC_ABORTS` (8) `WalRecord::MacAbort` records
from ANY initial `KeyState` `s0` succeeds and produces a retired state `s_ret` on which
`is_retired = true` and EVERY subsequent `WalRecord::Begin`, `WalRecord::Prefix`, and
`WalRecord::WotsClaim` fails with `Err WAL_ERR_KEY_RETIRED` and leaves `s_ret` unchanged. -/
theorem wal_replay_preserves_retirement (s0 : key_state.KeyState) :
    ∃ s_ret,
      replay_wal_mac_aborts key_state.MAX_MAC_ABORTS.val s0 = ok s_ret ∧
      key_state.KeyState.is_retired s_ret = ok true ∧
      (∀ attempts_delta cand_delta mode l c,
        durability.apply_wal_record s_ret
          (durability.WalRecord.Begin attempts_delta cand_delta mode l c) =
          ok (core.result.Result.Err durability.WAL_ERR_KEY_RETIRED, s_ret)) ∧
      (∀ l pv_lo pv_hi,
        durability.apply_wal_record s_ret
          (durability.WalRecord.Prefix l pv_lo pv_hi) =
          ok (core.result.Result.Err durability.WAL_ERR_KEY_RETIRED, s_ret)) ∧
      (∀ layer tree leaf root,
        durability.apply_wal_record s_ret
          (durability.WalRecord.WotsClaim layer tree leaf root) =
          ok (core.result.Result.Err durability.WAL_ERR_KEY_RETIRED, s_ret)) := by
  have hm8 : key_state.MAX_MAC_ABORTS.val = 8 := by simp [key_state.MAX_MAC_ABORTS]
  rcases replay_wal_mac_aborts_ge key_state.MAX_MAC_ABORTS.val (by omega) s0 with ⟨s_ret, hrep, hge⟩
  have hret : s_ret.mac_aborts >= key_state.MAX_MAC_ABORTS := by
    change key_state.MAX_MAC_ABORTS.val ≤ s_ret.mac_aborts.val
    omega
  refine ⟨s_ret, hrep, ?_, ?_, ?_, ?_⟩
  · unfold key_state.KeyState.is_retired; simp [hret]
  · intro attempts_delta cand_delta mode l c
    unfold durability.apply_wal_record; simp [hret]
  · intro l pv_lo pv_hi
    unfold durability.apply_wal_record; simp [hret]
  · intro layer tree leaf root
    unfold durability.apply_wal_record; simp [hret]

end AkerExtracted.Proofs
