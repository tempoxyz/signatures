/-
Non-vacuity witnesses for `sk_ct_eq_correct` and `ct_trace_eq`:
concrete machine states (writable 24-byte stack frame and two readable 64-byte
`SigningKey<Shake128s>` buffers) satisfy all hypotheses of both headline theorems,
demonstrating both equal keys (returning `1`), unequal keys (returning `0`),
and identical architectural leakage traces across distinct secret inputs.
-/
import SlhDsaRustCrypto.Main

namespace SlhDsaRustCrypto
open Janus.Amd64
open Janus.Arm64.Memory
open SlhDsaRustCrypto.CtTrace

def exF : Nat := 0x70000000
def exA : Nat := 0x60000000
def exB : Nat := 0x60001000

/-- Concrete memory with equal 64-byte secret keys (all `0x42`) at `exA` and `exB`. -/
def exMemEq : Memory :=
  { bytes := fun a =>
      if exA ≤ a ∧ a < exA + 64 then 0x42
      else if exB ≤ a ∧ a < exB + 64 then 0x42
      else 0,
    regions := [⟨exF, 24, true⟩, ⟨exA, 64, false⟩, ⟨exB, 64, false⟩] }

/-- Concrete memory with unequal 64-byte secret keys (`0x42` vs `0x43` at byte 63). -/
def exMemNeq : Memory :=
  { bytes := fun a =>
      if exA ≤ a ∧ a < exA + 64 then 0x42
      else if exB ≤ a ∧ a < exB + 64 then (if a = exB + 63 then 0x43 else 0x42)
      else 0,
    regions := [⟨exF, 24, true⟩, ⟨exA, 64, false⟩, ⟨exB, 64, false⟩] }

def mkExState (m : Memory) : State :=
  { regs := fun r =>
      if r = 4 then BitVec.ofNat 64 (exF + 16)
      else if r = 7 then BitVec.ofNat 64 exA
      else if r = 6 then BitVec.ofNat 64 exB
      else 0,
    rip := BitVec.ofNat 64 base,
    flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0,
    mem := m }

def exStateEq : State := mkExState exMemEq
def exStateNeq : State := mkExState exMemNeq

theorem ex_setup_eq : Setup exF exA exB exMemEq :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ex_setup_neq : Setup exF exA exB exMemNeq :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ex_ret_eq : exMemEq.readLE (exF + 16) 8 = 0 := by decide +kernel
theorem ex_ret_neq : exMemNeq.readLE (exF + 16) 8 = 0 := by decide +kernel

/-- Non-vacuity of `sk_ct_eq_correct`: concrete equal keys return `1`, concrete unequal keys return `0`. -/
theorem sk_ct_eq_nonvacuous :
    (∃ n₁ s₁', (program.withExit 0).run n₁ exStateEq = .ok (.returned s₁') ∧ s₁'.regs 0 = 1) ∧
    (∃ n₂ s₂', (program.withExit 0).run n₂ exStateNeq = .ok (.returned s₂') ∧ s₂'.regs 0 = 0) := by
  have h1 := sk_ct_eq_correct exStateEq exF exA exB ex_setup_eq rfl rfl rfl rfl
    (by show OutCode (exMemEq.readLE (exF + 16) 8); rw [ex_ret_eq]; left; decide)
    (by show exMemEq.readLE (exF + 16) 8 < 2 ^ 47; rw [ex_ret_eq]; decide)
  have h2 := sk_ct_eq_correct exStateNeq exF exA exB ex_setup_neq rfl rfl rfl rfl
    (by show OutCode (exMemNeq.readLE (exF + 16) 8); rw [ex_ret_neq]; left; decide)
    (by show exMemNeq.readLE (exF + 16) 8 < 2 ^ 47; rw [ex_ret_neq]; decide)
  obtain ⟨n₁, s₁', hr₁, hax₁, -⟩ := h1
  obtain ⟨n₂, s₂', hr₂, hax₂, -⟩ := h2
  have hspec1 : Spec.skBytesEq (fun i => exMemEq.bytes (exA + i)) (fun i => exMemEq.bytes (exB + i)) = 1 := by
    decide +kernel
  have hspec2 : Spec.skBytesEq (fun i => exMemNeq.bytes (exA + i)) (fun i => exMemNeq.bytes (exB + i)) = 0 := by
    decide +kernel
  refine ⟨⟨n₁, s₁', ?_, hax₁.trans hspec1⟩, ⟨n₂, s₂', ?_, hax₂.trans hspec2⟩⟩
  · have : exStateEq.mem.readLE (exF + 16) 8 = 0 := ex_ret_eq
    rwa [this] at hr₁
  · have : exStateNeq.mem.readLE (exF + 16) 8 = 0 := ex_ret_neq
    rwa [this] at hr₂

/-- Non-vacuity of `ct_trace_eq`: the equal-key and unequal-key concrete states produce
    identical architectural leakage traces. -/
theorem ct_trace_eq_nonvacuous :
    ∃ n₁ n₂ s₁' s₂' tr₁ tr₂,
      runTrace (program.withExit 0) n₁ exStateEq = .ok (.returned s₁', tr₁) ∧
      runTrace (program.withExit 0) n₂ exStateNeq = .ok (.returned s₂', tr₂) ∧
      tr₁ = tr₂ :=
  ct_trace_eq exStateEq exStateNeq exF exA exB 0 ex_setup_eq ex_setup_neq
    rfl rfl rfl rfl rfl rfl rfl rfl ex_ret_eq ex_ret_neq (Or.inl (by decide)) (by decide)

end SlhDsaRustCrypto
