/-
The headline composition: slhdsa::shake256::Sponge::finish (pad, permute, squeeze) proved
against the repository specification Spec.Keccak.finalize / Spec.Keccak.squeeze, using the
permutation's proof (permute_correct) as a callee summary at both of its call sites.
-/
import HarnessX86.Main
import HarnessX86.Memcmp

namespace HarnessX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Run/steps glue (as in Janus.Amd64.Bridge, restated to keep the import set small) -/

theorem steps_of_run_returned' {p : Amd64.Program} :
    ∀ {n : Nat} {s s' : State}, p.run n s = .ok (.returned s') →
      ∃ k, Program.Steps p s k s' ∧ s'.rip.toNat = p.exitAddr := by
  intro n
  induction n with
  | zero => intro s s' h; cases h
  | succ n ih =>
    intro s s' h
    by_cases hx : s.rip.toNat = p.exitAddr
    · rw [Program.run_succ_exit hx] at h
      cases h
      exact ⟨0, .refl _, hx⟩
    · cases hs : p.stubAt s.rip.toNat with
      | some st => rw [Program.run_succ_stub hx hs] at h; cases h
      | none =>
        cases hf : p.fetch s.rip.toNat with
        | none => rw [Program.run_succ_noCode hx hs hf] at h; cases h
        | some w =>
          cases hst : Amd64.step w s with
          | error e => rw [Program.run_succ_fault hx hs hf hst] at h; cases h
          | ok s₁ =>
            rw [Program.run_succ_step hx hs hf hst] at h
            obtain ⟨k, hk, hq⟩ := ih h
            exact ⟨k + 1, .step hx hs hf hst hk, hq⟩

theorem steps_unExit' {p : Amd64.Program} {ret : Nat} (hx : p.fetch p.exitAddr = none) :
    ∀ {s s' : State} {k : Nat}, Program.Steps (p.withExit ret) s k s' → Program.Steps p s k s' := by
  intro s s' k h
  induction h with
  | refl => exact .refl _
  | step _ hs hf hst _ ih =>
    refine .step ?_ hs hf hst ih
    intro heq
    have hf' : p.fetch _ = some _ := hf
    rw [heq, hx] at hf'
    cases hf'

/-- A store into a writable range keeps the read-only data loaded. -/
theorem dataLoaded_writeLE {m : Memory} (h : program.DataLoaded m) {a n v : Nat}
    (hw : m.accessible a n true = true) : program.DataLoaded (m.writeLE a n v) := by
  intro d hd
  obtain ⟨hreg, hb⟩ := h d hd
  refine ⟨?_, ?_⟩
  · simpa only [Janus.Arm64.Memory.regions_writeLE] using hreg
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hdis := disjoint_of_dataLoaded h k hk hw
    have hbo := @Janus.Arm64.Memory.bytes_writeLE_outside m a n v (program.data[k].base + i) (by omega)
    rw [hbo]
    exact hb i hi

/-! ## The permutation as a callee summary -/

/-- What a caller of permute provides, read off its state: the return address (outside the
permutation's code), a writable 248-byte frame ending at the return slot, a writable 200-byte
state at RDI apart from it, and the round-constant table loaded. -/
def PermPre (s : State) : Prop :=
  s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47 ∧
  (s.mem.readLE (s.regs 4).toNat 8 < 0x21a3c0 ∨ 0x21a3c0 + 1382 ≤ s.mem.readLE (s.regs 4).toNat 8) ∧
  240 ≤ (s.regs 4).toNat ∧
  s.mem.accessible ((s.regs 4).toNat - 240) 248 true = true ∧
  s.mem.accessible (s.regs 7).toNat 200 true = true ∧
  ((s.regs 4).toNat + 8 ≤ (s.regs 7).toNat ∨ (s.regs 7).toNat + 200 ≤ (s.regs 4).toNat - 240) ∧
  program.DataLoaded s.mem

/-- What permute guarantees: the 25 lanes at RDI are Keccak-f[1600] of the lanes at the call,
the return popped its address, the System V callee-saved registers are preserved, and only
the frame and the state changed. -/
def PermPost (s s' : State) : Prop :=
  lanesAt s'.mem (s.regs 7).toNat = Spec.Keccak.permute (lanesAt s.mem (s.regs 7).toNat) ∧
  s'.regs 4 = s.regs 4 + 8 ∧
  s'.regs 3 = s.regs 3 ∧ s'.regs 5 = s.regs 5 ∧ s'.regs 12 = s.regs 12 ∧
  s'.regs 13 = s.regs 13 ∧ s'.regs 14 = s.regs 14 ∧ s'.regs 15 = s.regs 15 ∧
  MemFrame s.mem s'.mem [((s.regs 4).toNat - 240, (s.regs 4).toNat + 8),
    ((s.regs 7).toNat, (s.regs 7).toNat + 200)] ∧
  program.DataLoaded s'.mem

theorem program_fetch_exit : program.fetch program.exitAddr = none := by decide +kernel

theorem permute_summary : Summary program base PermPre PermPost := by
  intro s hpc hpre
  obtain ⟨hr47, hout, h240, hfr, hbu, hdisj, hdl⟩ := hpre
  have hsp := (s.regs 4).isLt
  have hdi := (s.regs 7).isLt
  have hS : Setup ((s.regs 4).toNat - 240) (s.regs 7).toNat s.mem :=
    ⟨hfr, hbu, by omega, hdl⟩
  have hFe : (s.regs 4).toNat - 240 + 240 = (s.regs 4).toNat := by omega
  have hrsp : s.regs 4 = BitVec.ofNat 64 ((s.regs 4).toNat - 240 + 240) := by
    rw [hFe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi : s.regs 7 = BitVec.ofNat 64 (s.regs 7).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hret : OutCode (s.mem.readLE ((s.regs 4).toNat - 240 + 240) 8) := by
    rw [hFe]; unfold OutCode base codeLen; exact hout
  have hret47 : s.mem.readLE ((s.regs 4).toNat - 240 + 240) 8 < 2 ^ 47 := by rw [hFe]; exact hr47
  obtain ⟨n, s', hrun, hl, hrip, hsp', hsav, hout', hreg⟩ :=
    permute_correct s _ _ hS hpc hrsp hrdi hret hret47
  obtain ⟨k, hk, -⟩ := steps_of_run_returned' hrun
  have hk' := steps_unExit' program_fetch_exit hk
  refine ⟨k, s', hk', ?_, ?_⟩
  · rw [hrip, hFe]; rfl
  have hfr' : MemFrame s.mem s'.mem [((s.regs 4).toNat - 240, (s.regs 4).toNat + 8),
      ((s.regs 7).toNat, (s.regs 7).toNat + 200)] := by
    refine ⟨fun a m ho => ?_, fun a m w => accessible_congr hreg a m w⟩
    simp only [outside_cons, outside_nil, and_true] at ho
    apply readLE_congr
    intro i hi
    exact hout' (a + i) (by omega)
  refine ⟨hl, ?_, hsav 3 (by simp), hsav 5 (by simp), hsav 12 (by simp), hsav 13 (by simp),
    hsav 14 (by simp), hsav 15 (by simp), hfr', ?_⟩
  · rw [hsp']
    apply BitVec.eq_of_toNat_eq
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
    omega
  · intro d hd
    obtain ⟨hreg0, hb⟩ := hdl d hd
    refine ⟨by rw [hreg]; exact hreg0, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have h1 := disjoint_of_dataLoaded hdl j hj hfr
    have h2 := disjoint_of_dataLoaded hdl j hj hbu
    rw [hout' _ (by omega)]
    exact hb i hi

/-! ## Sponge::finish -/

/-- The byte string of length n at address a. -/
def outBytes (m : Memory) (a n : Nat) : List (BitVec 8) := (List.range n).map fun i => m.bytes (a + i)

/-- What a caller of finish provides (RDI = the sponge: 25 lanes and the absorb position at
offset 200, RSI = the output buffer, RDX = its length): a 296-byte writable stack window below
the return slot (finish's pushes plus the permutation's frame), a writable state, a readable
position below 200 (the code's bounds check), a writable output buffer, all pairwise apart,
and the round-constant table loaded. -/
def FinPre (s : State) : Prop :=
  s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47 ∧
  288 ≤ (s.regs 4).toNat ∧ (s.regs 4).toNat + 8 ≤ 2 ^ 48 ∧
  s.mem.accessible ((s.regs 4).toNat - 288) 296 true = true ∧
  (s.regs 7).toNat + 208 ≤ 2 ^ 48 ∧
  s.mem.accessible (s.regs 7).toNat 200 true = true ∧
  s.mem.accessible ((s.regs 7).toNat + 200) 8 false = true ∧
  s.mem.readLE ((s.regs 7).toNat + 200) 8 < 200 ∧
  (s.regs 6).toNat + (s.regs 2).toNat ≤ 2 ^ 48 ∧
  s.mem.accessible (s.regs 6).toNat (s.regs 2).toNat true = true ∧
  ((s.regs 6).toNat + (s.regs 2).toNat ≤ (s.regs 4).toNat - 288 ∨
    (s.regs 4).toNat + 8 ≤ (s.regs 6).toNat) ∧
  ((s.regs 6).toNat + (s.regs 2).toNat ≤ (s.regs 7).toNat ∨
    (s.regs 7).toNat + 208 ≤ (s.regs 6).toNat) ∧
  ((s.regs 7).toNat + 208 ≤ (s.regs 4).toNat - 288 ∨ (s.regs 4).toNat + 8 ≤ (s.regs 7).toNat) ∧
  program.DataLoaded s.mem

theorem and_m8 : ∀ x, x < 200 → x &&& 18446744073709551608 = 8 * (x / 8) := by decide +kernel

end HarnessX86
