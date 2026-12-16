/-
The loop control around the abstract runs: add rdx, 16; jne closing the round loop
(offsets 1108..1118), add rsi, 136; cmp rsi, rax; jne closing the block loop
(offsets 1118..1134), and the final ret (offset 1171), each stepped against Janus exec.
-/
import KeccakAvx.Scalar

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem cond5 (f : Flags) (z : Bool) (h : f.zf = some z) : condition 5 f = some (!z) := by
  simp [condition, h]

theorem addFlags_zf (x y : W) : (addFlags x y false).2.zf = some (decide ((addFlags x y false).1 = 0)) :=
  rfl

theorem subFlags_zf (x y : W) : (subFlags x y false).2.zf = some (decide (x = y)) := by
  simp only [subFlags]
  congr 1
  rw [decide_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    have z : (0 : W).toNat = 0 := rfl
    simp only [BitVec.toNat_ofNat, Bool.toNat_false, z] at h'
    apply BitVec.eq_of_toNat_eq
    omega
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    have z : (0 : W).toNat = 0 := rfl
    simp only [BitVec.toNat_ofNat, Bool.toNat_false, z]
    omega

theorem st1108 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1108)) :
    Janus.Amd64.step (window 1108) s = .ok (((s.setReg 2 (s.regs 2 + BitVec.ofNat 64 16)).setFlags
      (addFlags (s.regs 2) (BitVec.ofNat 64 16) false).2).setRip (BitVec.ofNat 64 (base + 1112))) := by
  rw [step_of_decode decode_1108]
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, hrip, addFlags_false_fst, nextRip (show 1108 + 4 < codeLen by decide)]
  all_goals rfl

theorem st1118 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1118)) :
    Janus.Amd64.step (window 1118) s = .ok (((s.setReg 6 (s.regs 6 + BitVec.ofNat 64 136)).setFlags
      (addFlags (s.regs 6) (BitVec.ofNat 64 136) false).2).setRip (BitVec.ofNat 64 (base + 1125))) := by
  rw [step_of_decode decode_1118]
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, hrip, addFlags_false_fst, nextRip (show 1118 + 7 < codeLen by decide)]
  all_goals rfl

theorem st1125 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1125)) :
    Janus.Amd64.step (window 1125) s = .ok ((s.setFlags (subFlags (s.regs 6) (s.regs 0) false).2).setRip
      (BitVec.ofNat 64 (base + 1128))) := by
  rw [step_of_decode decode_1125]
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, hrip, nextRip (show 1125 + 3 < codeLen by decide)]
  all_goals rfl

/-- ret at offset 1171. -/
theorem st1171 (s : State) (a v : Nat) (hrsp : s.regs 4 = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hacc : s.mem.accessible a 8 false = true) (hv : s.mem.readLE a 8 = v)
    (hv47 : v < 2 ^ 47) :
    Janus.Amd64.step (window 1171) s =
      .ok ((s.setReg 4 (s.regs 4 + 8)).setRip (BitVec.ofNat 64 v)) := by
  rw [step_of_decode decode_1171]
  have hlt : (BitVec.ofNat 64 v).toNat < 2 ^ 47 := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv47
  simp only [exec, hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, load, hacc, ite_true, hv,
    branchTo, show v % 2 ^ 64 < 2 ^ 47 by rw [Nat.mod_eq_of_lt (by omega)]; exact hv47]
  rfl

theorem rdx_next {k : Nat} (hk : k < 12) :
    BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k) + BitVec.ofNat 64 16 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem rdx_zero {k : Nat} (hk : k < 12) :
    (BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * (k + 1)) = 0) ↔ k + 1 = 12 := by
  have h0 : (0 : W).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.reducePow, h0] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow, h0]
    omega

/-- The round-loop tail: add rdx, 16; jne 432. -/
theorem round_tail {ret : Nat} (hret : OutCode ret) {k : Nat} (hk : k < 12) (s : State)
    (hrip : s.rip = BitVec.ofNat 64 (base + 1108))
    (hdx : s.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * k)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ Same s s' ∧
      s'.regs 2 = BitVec.ofNat 64 (2 ^ 64 - 192 + 16 * (k + 1)) ∧
      (∀ r, r ≠ 2 → s'.regs r = s.regs r) ∧
      s'.rip = BitVec.ofNat 64 (base + if k + 1 = 12 then 1118 else 432) := by
  have h1 := st1108 s hrip
  generalize hs1 : ((s.setReg 2 (s.regs 2 + BitVec.ofNat 64 16)).setFlags
      (addFlags (s.regs 2) (BitVec.ofNat 64 16) false).2).setRip (BitVec.ofNat 64 (base + 1112)) = s1 at h1
  have hz : s1.flags.zf = some (decide (k + 1 = 12)) := by
    rw [← hs1]
    show (addFlags (s.regs 2) (BitVec.ofNat 64 16) false).2.zf = _
    rw [addFlags_zf, addFlags_false_fst, hdx, rdx_next hk]
    simp only [rdx_zero hk]
  have h2 := stJcc decode_1112 (by decide) (show 432 < codeLen by decide) (by unfold base; omega) s1
    (by rw [← hs1]; rfl) _ (cond5 _ _ hz)
  refine ⟨2, _, (single_at hret (by decide) hrip h1).trans (single_at hret (by decide) (by rw [← hs1]; rfl) h2),
    by rw [← hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [← hs1]; simp [State.setRip, State.setFlags, State.setReg, hdx, rdx_next hk]
  · intro r hr; rw [← hs1]; simp [State.setRip, State.setFlags, State.setReg, hr]
  · by_cases h : k + 1 = 12
    · simp [h, State.setRip]
    · simp [h, State.setRip]

theorem ptr_eq_iff {I q t : Nat} (ht : t < q) (hI : I + 136 * q < 2 ^ 64) :
    (BitVec.ofNat 64 (I + 136 * (t + 1)) = BitVec.ofNat 64 (I + 136 * q)) ↔ t + 1 = q := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hI' : I + 136 * q < 18446744073709551616 := e ▸ hI
  have hT : I + 136 * (t + 1) < 2 ^ 64 := by rw [e]; omega
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT, Nat.mod_eq_of_lt hI] at h1
    omega
  · intro h; rw [h]

/-- The block-loop tail: add rsi, 136; cmp rsi, rax; jne 352. -/
theorem block_tail {ret : Nat} (hret : OutCode ret) {I q t : Nat} (ht : t < q) (hI : I + 136 * q < 2 ^ 64)
    (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1118))
    (hsi : s.regs 6 = BitVec.ofNat 64 (I + 136 * t)) (hax : s.regs 0 = BitVec.ofNat 64 (I + 136 * q)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ Same s s' ∧
      s'.regs 6 = BitVec.ofNat 64 (I + 136 * (t + 1)) ∧
      (∀ r, r ≠ 6 → s'.regs r = s.regs r) ∧
      s'.rip = BitVec.ofNat 64 (base + if t + 1 = q then 1134 else 352) := by
  have h1 := st1118 s hrip
  generalize hs1 : ((s.setReg 6 (s.regs 6 + BitVec.ofNat 64 136)).setFlags
      (addFlags (s.regs 6) (BitVec.ofNat 64 136) false).2).setRip (BitVec.ofNat 64 (base + 1125)) = s1 at h1
  have e6 : s1.regs 6 = BitVec.ofNat 64 (I + 136 * (t + 1)) := by
    rw [← hs1]; simp only [State.setRip, State.setFlags, State.setReg, ite_true, hsi, BitVec.ofNat_add_ofNat]
    all_goals (congr 1 <;> omega)
  have e0 : s1.regs 0 = s.regs 0 := by rw [← hs1]; rfl
  have h2 := st1125 s1 (by rw [← hs1]; rfl)
  generalize hs2 : (s1.setFlags (subFlags (s1.regs 6) (s1.regs 0) false).2).setRip
      (BitVec.ofNat 64 (base + 1128)) = s2 at h2
  have heq := ptr_eq_iff ht hI
  have hz : s2.flags.zf = some (decide (t + 1 = q)) := by
    rw [← hs2]
    show (subFlags (s1.regs 6) (s1.regs 0) false).2.zf = _
    rw [subFlags_zf, e6, e0, hax]
    simp only [heq]
  have h3 := stJcc decode_1128 (by decide) (show 352 < codeLen by decide) (by unfold base; omega) s2
    (by rw [← hs2]; rfl) _ (cond5 _ _ hz)
  refine ⟨3, _, (single_at hret (by decide) hrip h1).trans ((single_at hret (by decide) (by rw [← hs1]; rfl) h2).trans
      (single_at hret (by decide) (by rw [← hs2]; rfl) h3)),
    by rw [← hs2, ← hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [← hs2]; exact e6
  · intro r hr; rw [← hs2, ← hs1]; simp [State.setRip, State.setFlags, State.setReg, hr]
  · by_cases h : t + 1 = q
    · simp [h, State.setRip]
    · simp [h, State.setRip]

end KeccakAvx
