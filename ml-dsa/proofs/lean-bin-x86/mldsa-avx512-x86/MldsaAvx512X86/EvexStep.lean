/-
Reusable compositional Janus x86-64 EVEX stepping and coupled constant-time trace library
for multi-layer AVX-512 ELF proofs (`Transpose`, `NttFwd`, `NttInv`).

Every step lemma establishes `ExecTo`, proving BOTH:
  1. `program.run` functional state transitions, and
  2. `execTrace` live `eaNat`-coupled PC + memory-address observations
in a single pass with zero duplicated stepping proofs.
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import MldsaAvx512X86.CtTrace
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems sint truncInt)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-! ## Coupled execution + observation relation `ExecTo` -/

/-- `ExecTo steps s0 s1 obs` means `steps` instructions of `program` take state `s0`
    to `s1` under `Janus.Amd64.exec`, emitting exact observation trace `obs`. -/
structure ExecTo (steps : Nat) (s0 s1 : State) (obs : List StepObs) : Prop where
  run : ∀ n, program.run (n + steps) s0 = program.run n s1
  trace : ∀ n, execTrace (n + steps) s0 = (execTrace n s1).map (fun p => (p.1, obs ++ p.2))

theorem ExecTo.refl (s : State) : ExecTo 0 s s [] where
  run _ := rfl
  trace n := by cases execTrace n s <;> simp

theorem ExecTo.trans {n1 n2 : Nat} {s0 s1 s2 : State} {obs1 obs2 : List StepObs}
    (h1 : ExecTo n1 s0 s1 obs1) (h2 : ExecTo n2 s1 s2 obs2) :
    ExecTo (n1 + n2) s0 s2 (obs1 ++ obs2) where
  run n := by
    rw [show n + (n1 + n2) = (n + n2) + n1 by omega, h1.run, h2.run]
  trace n := by
    rw [show n + (n1 + n2) = (n + n2) + n1 by omega, h1.trace, h2.trace]
    cases execTrace n s2 with
    | none => rfl
    | some p => simp [List.append_assoc]

theorem ExecTo.single {s0 s1 : State} {w : List Nat} {i : Instr} {len : Nat}
    (hne : s0.rip.toNat ≠ program.exitAddr)
    (hfetch : program.fetch s0.rip.toNat = some w)
    (hdec : decode w = some (i, len))
    (hexec : exec i len s0 = .ok s1) :
    let next := BitVec.ofNat 64 ((s0.rip.toNat + len) % 2 ^ 64)
    ExecTo 1 s0 s1 [instrObs s0 next i] := by
  intro next
  refine ⟨?_, ?_⟩
  · intro n
    exact Program.run_succ_step hne rfl hfetch (by simp [Janus.Amd64.step, hdec, hexec])
  · intro n
    simp only [execTrace, stepWithObs, hfetch, hdec, hexec, next]
    cases execTrace n s1 <;> simp

theorem ExecTo.finish_run {steps : Nat} {s0 sF : State} {obs : List StepObs}
    (h : ExecTo steps s0 sF obs) (hrip : sF.rip = BitVec.ofNat 64 0) :
    program.run (steps + 1) s0 = .ok (.returned sF) := by
  have h1 := h.run 1
  rw [Nat.add_comm 1 steps] at h1
  rw [h1]
  simp [Program.run, program, hrip]

theorem ExecTo.finish_trace {steps : Nat} {s0 sF : State} {obs : List StepObs}
    (h : ExecTo steps s0 sF obs) :
    execTrace steps s0 = some (sF, obs) := by
  have h0 := h.trace 0
  simp [execTrace] at h0
  exact h0

/-! ## Segment fetch lemmas for all new ELF symbols -/

theorem rip_norm {s : State} {b a d c : Nat} (h : s.rip = BitVec.ofNat 64 (b + a + d))
    (heq : a + d = c := by rfl) :
    s.rip = BitVec.ofNat 64 (b + c) := by
  rw [h, Nat.add_assoc, heq]

theorem fetch_windowTrans (off : Nat) (hoff : off < codeTransLen := by decide) :
    program.fetch (baseTrans + off) = some (windowTrans off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, base, baseTrans, codeTransLen, windowTrans] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have hc5 : code.length = 111 := by decide
  have hc6 : codeTrans.length = 274 := codeTrans_length
  have h0 : ¬ (0x203f00 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have h4 : ¬ (0x204e40 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x204e40 + codeRed.length) := by omega
  have h5 : ¬ (0x204e80 ≤ 0x204ef0 + off ∧ 0x204ef0 + off < 0x204e80 + code.length) := by omega
  have hle : 0x204ef0 ≤ 0x204ef0 + off := Nat.le_add_right _ _
  have hlt : 0x204ef0 + off < 0x204ef0 + codeTrans.length := by omega
  simp [h0, h1, h2, h3, h4, h5, hle, hlt]

theorem fetch_windowNtt (off : Nat) (hoff : off < codeNttLen := by decide) :
    program.fetch (baseNtt + off) = some (windowNtt off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt,
    codeNttLen, windowNtt] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have h0 : ¬ (0x203f00 ≤ 0x203fa0 + off ∧ 0x203fa0 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x203fa0 + off ∧ 0x203fa0 + off < 0x203f30 + codeInv.length) := by omega
  have hle : 0x203fa0 ≤ 0x203fa0 + off := Nat.le_add_right _ _
  have hlt : 0x203fa0 + off < 0x203fa0 + codeNtt.length := by omega
  simp [h0, h1, hle, hlt]

theorem fetch_windowNttPtr (off : Nat) (hoff : off < codeNttPtrLen := by decide) :
    program.fetch (baseNttPtr + off) = some (windowNttPtr off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, base, baseTrans, baseNttPtr, codeNttPtrLen, windowNttPtr] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have hc5 : code.length = 111 := by decide
  have hc6 : codeTrans.length = 274 := codeTrans_length
  have hc7 : codeNttPtr.length = 1838 := codeNttPtr_length
  have h0 : ¬ (0x203f00 ≤ 0x205660 + off ∧ 0x205660 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x205660 + off ∧ 0x205660 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x205660 + off ∧ 0x205660 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x205660 + off ∧ 0x205660 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have h4 : ¬ (0x204e40 ≤ 0x205660 + off ∧ 0x205660 + off < 0x204e40 + codeRed.length) := by omega
  have h5 : ¬ (0x204e80 ≤ 0x205660 + off ∧ 0x205660 + off < 0x204e80 + code.length) := by omega
  have h6 : ¬ (0x204ef0 ≤ 0x205660 + off ∧ 0x205660 + off < 0x204ef0 + codeTrans.length) := by omega
  have hle : 0x205660 ≤ 0x205660 + off := Nat.le_add_right _ _
  have hlt : 0x205660 + off < 0x205660 + codeNttPtr.length := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, hle, hlt]

theorem fetch_windowUnred (off : Nat) (hoff : off < codeUnredLen := by decide) :
    program.fetch (baseUnred + off) = some (windowUnred off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, base, baseTrans, baseNttPtr, baseUnred, codeUnredLen, windowUnred] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have hc5 : code.length = 111 := by decide
  have hc6 : codeTrans.length = 274 := codeTrans_length
  have hc7 : codeNttPtr.length = 1838 := codeNttPtr_length
  have hc8 : codeUnred.length = 5 := by decide
  have h0 : ¬ (0x203f00 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have h4 : ¬ (0x204e40 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x204e40 + codeRed.length) := by omega
  have h5 : ¬ (0x204e80 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x204e80 + code.length) := by omega
  have h6 : ¬ (0x204ef0 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x204ef0 + codeTrans.length) := by omega
  have h7 : ¬ (0x205660 ≤ 0x204e38 + off ∧ 0x204e38 + off < 0x205660 + codeNttPtr.length) := by omega
  have hle : 0x204e38 ≤ 0x204e38 + off := Nat.le_add_right _ _
  have hlt : 0x204e38 + off < 0x204e38 + codeUnred.length := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7, hle, hlt]

theorem fetch_windowUnredPtr (off : Nat) (hoff : off < codeUnredPtrLen := by decide) :
    program.fetch (baseUnredPtr + off) = some (windowUnredPtr off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    baseRed, base, baseTrans, baseNttPtr, baseUnred, baseUnredPtr, codeUnredPtrLen, windowUnredPtr] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have hc4 : codeRed.length = 49 := by decide
  have hc5 : code.length = 111 := by decide
  have hc6 : codeTrans.length = 274 := codeTrans_length
  have hc7 : codeNttPtr.length = 1838 := codeNttPtr_length
  have hc8 : codeUnred.length = 5 := by decide
  have hc9 : codeUnredPtr.length = 1610 := codeUnredPtr_length
  have h0 : ¬ (0x203f00 ≤ 0x205010 + off ∧ 0x205010 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x205010 + off ∧ 0x205010 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x205010 + off ∧ 0x205010 + off < 0x203fa0 + codeNtt.length) := by omega
  have h3 : ¬ (0x203fb0 ≤ 0x205010 + off ∧ 0x205010 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have h4 : ¬ (0x204e40 ≤ 0x205010 + off ∧ 0x205010 + off < 0x204e40 + codeRed.length) := by omega
  have h5 : ¬ (0x204e80 ≤ 0x205010 + off ∧ 0x205010 + off < 0x204e80 + code.length) := by omega
  have h6 : ¬ (0x204ef0 ≤ 0x205010 + off ∧ 0x205010 + off < 0x204ef0 + codeTrans.length) := by omega
  have h7 : ¬ (0x205660 ≤ 0x205010 + off ∧ 0x205010 + off < 0x205660 + codeNttPtr.length) := by omega
  have h8 : ¬ (0x204e38 ≤ 0x205010 + off ∧ 0x205010 + off < 0x204e38 + codeUnred.length) := by omega
  have hle : 0x205010 ≤ 0x205010 + off := Nat.le_add_right _ _
  have hlt : 0x205010 + off < 0x205010 + codeUnredPtr.length := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, hle, hlt]

theorem fetch_windowInvNtt (off : Nat) (hoff : off < codeInvNttLen := by decide) :
    program.fetch (baseInvNtt + off) = some (windowInvNtt off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt,
    codeInvNttLen, windowInvNtt] at hoff ⊢
  have hc0 : codeCan.length = 36 := by decide
  have hc1 : codeInv.length = 111 := by decide
  have hc2 : codeNtt.length = 5 := by decide
  have hc3 : codeInvNtt.length = 3718 := codeInvNtt_length
  have h0 : ¬ (0x203f00 ≤ 0x203fb0 + off ∧ 0x203fb0 + off < 0x203f00 + codeCan.length) := by omega
  have h1 : ¬ (0x203f30 ≤ 0x203fb0 + off ∧ 0x203fb0 + off < 0x203f30 + codeInv.length) := by omega
  have h2 : ¬ (0x203fa0 ≤ 0x203fb0 + off ∧ 0x203fb0 + off < 0x203fa0 + codeNtt.length) := by omega
  have hle : 0x203fb0 ≤ 0x203fb0 + off := Nat.le_add_right _ _
  have hlt : 0x203fb0 + off < 0x203fb0 + codeInvNtt.length := by omega
  simp [h0, h1, h2, hle, hlt]

/-! ## Lane & Memory predicates -/

def Zmm32 (s : State) (r : Nat) (f : Nat → BitVec 32) : Prop :=
  ∀ j < 16, elem (s.zmm r) 32 j = (f j).toNat

def Zmm64 (s : State) (r : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ k < 8, elem (s.zmm r) 64 k = (f k).toNat

def ZmmEven32 (s : State) (r : Nat) (f : Nat → BitVec 32) : Prop :=
  ∀ k < 8, elem (s.zmm r) 32 (2 * k) = (f k).toNat

def ZmmHi32Mask (s : State) (r : Nat) : Prop :=
  s.zmm r = ExecEVEX.repl 64 512 0xFFFFFFFF00000000

def Kreg16 (s : State) (k : Nat) (p : Nat → Bool) : Prop :=
  ∀ j < 16, ExecEVEX.kb s k j = p j

def MemChunk32 (m : Memory) (P c : Nat) (f : Nat → BitVec 32) : Prop :=
  ∀ j < 16, m.readLE (P + 64 * c + 4 * j) 4 = (f j).toNat

def MemChunk64 (m : Memory) (P c : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ k < 8, m.readLE (P + 64 * c + 8 * k) 8 = (f k).toNat

theorem Zmm32.toEven {s : State} {r : Nat} {f : Nat → BitVec 32} (h : Zmm32 s r f) :
    ZmmEven32 s r (fun k => f (2 * k)) :=
  fun k hk => h (2 * k) (by omega)

theorem Zmm32.congr {s : State} {r : Nat} {f g : Nat → BitVec 32}
    (h : Zmm32 s r f) (heq : ∀ j < 16, f j = g j) : Zmm32 s r g :=
  fun j hj => by rw [h j hj, heq j hj]

theorem Zmm64.congr {s : State} {r : Nat} {f g : Nat → BitVec 64}
    (h : Zmm64 s r f) (heq : ∀ k < 8, f k = g k) : Zmm64 s r g :=
  fun k hk => by rw [h k hk, heq k hk]

theorem Zmm32.of_zmm_eq {s s' : State} {r : Nat} {f : Nat → BitVec 32}
    (h : Zmm32 s r f) (heq : s'.zmm r = s.zmm r) : Zmm32 s' r f :=
  fun j hj => by rw [heq]; exact h j hj

theorem Zmm64.of_zmm_eq {s s' : State} {r : Nat} {f : Nat → BitVec 64}
    (h : Zmm64 s r f) (heq : s'.zmm r = s.zmm r) : Zmm64 s' r f :=
  fun k hk => by rw [heq]; exact h k hk

theorem ZmmEven32.of_zmm_eq {s s' : State} {r : Nat} {f : Nat → BitVec 32}
    (h : ZmmEven32 s r f) (heq : s'.zmm r = s.zmm r) : ZmmEven32 s' r f :=
  fun k hk => by rw [heq]; exact h k hk

theorem pow256_4' : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
theorem pow256_8' : (256 : Nat) ^ 8 = 2 ^ 64 := by
  have h8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h8, ← Nat.pow_mul]
theorem pow256_64' : (256 : Nat) ^ 64 = 2 ^ 512 := by
  have h8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h8, ← Nat.pow_mul]

theorem bv32_ofNat_toNat' (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem bv64_ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem sint32_eq_toInt' (x : Nat) (hx : x < 2 ^ 32) :
    sint 32 x = (BitVec.ofNat 32 x).toInt := by
  unfold sint
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  split <;> split <;> omega

theorem truncInt64_mul_eq' (b zbar : BitVec 32) :
    truncInt 64 (sint 32 b.toNat * sint 32 zbar.toNat) =
      (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat := by
  rw [sint32_eq_toInt' b.toNat b.isLt, sint32_eq_toInt' zbar.toNat zbar.isLt,
      bv32_ofNat_toNat' b, bv32_ofNat_toNat' zbar]
  have hsext_b : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hsext_z : (BitVec.signExtend 64 zbar).toInt = zbar.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hprod_lo : -(2 ^ 63 : Int) ≤ b.toInt * zbar.toInt := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hprod_hi : b.toInt * zbar.toInt < 2 ^ 63 := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hmul_toInt : (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toInt = b.toInt * zbar.toInt := by
    rw [BitVec.toInt_mul, hsext_b, hsext_z]
    unfold Int.bmod; dsimp only; split <;> omega
  have hmul_toNat : ((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat : Int) =
      (b.toInt * zbar.toInt) % (2 ^ 64 : Int) := by
    have hlt := (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).isLt
    have h1 := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar)
    rw [hmul_toInt] at h1
    split at h1 <;> omega
  unfold truncInt; omega

/-! ## Generic EVEX ZMM-register step combinator -/

theorem exec_zmm_setZ {s : State} {w : List Nat} {i : Instr} {pc len d v : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (i, len))
    (hexec : exec i len s = .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) }) :
    let next := BitVec.ofNat 64 (pc + len)
    ∃ s', ExecTo 1 s s' [instrObs s next i] ∧
      s'.rip = next ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  refine ⟨{ ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) }, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext] using h
  · simpa [State.zmm, State.ymm] using zmm_setZ_self s d v
  · intro m hm; simpa [State.zmm, State.ymm] using zmm_setZ_ne s hm v

/-! ## Concrete single-instruction `ExecTo 1` lemmas -/

theorem exec_evex_load64 {s : State} {w : List Nat} {pc len e d addrVal : Nat} {al : Bool} {a : Addr}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 al (.xmm d) (.mem a) 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (pc + len)) a = addrVal)
    (hal : al = true → addrVal % 64 = 0)
    (hhi : addrVal + 64 ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal 64 false = true) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.read addrVal 64] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = s.mem.readLE addrVal 64 % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hal_f : ¬(al = true ∧ addrVal % 64 ≠ 0) := fun ⟨h1, h2⟩ => h2 (hal h1)
  have hexec : exec (.evex (.mov e 512 al (.xmm d) (.mem a) 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d (s.mem.readLE addrVal 64) with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.done, ExecEVEX.merge, load,
      show 512 / 8 = 64 from rfl, hea, hal_f, show ¬(addrVal + 64 > 2 ^ 47) by omega, hr,
      Bool.false_eq_true, false_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat, hea] using htr

theorem exec_evex_store64 {s : State} {w : List Nat} {pc len e src addrVal : Nat} {al : Bool} {a : Addr}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 al (.mem a) (.xmm src) 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (pc + len)) a = addrVal)
    (hal : al = true → addrVal % 64 = 0)
    (hhi : addrVal + 64 ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal 64 false = true)
    (hw : s.mem.accessible addrVal 64 true = true) :
    let m' := s.mem.writeLE addrVal 64 (s.zmm src)
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.write addrVal 64] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = m' ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  intro m'
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hal_f : ¬(al = true ∧ addrVal % 64 ≠ 0) := fun ⟨h1, h2⟩ => h2 (hal h1)
  have hexec : exec (.evex (.mov e 512 al (.mem a) (.xmm src) 0 false)) len s =
      .ok { s with mem := m', rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, store,
      show 512 / 8 = 64 from rfl, hea, hal_f, show ¬(addrVal + 64 > 2 ^ 47) by omega, hr, hw,
      Bool.false_eq_true, ↓reduceIte, m']
  refine ⟨{ s with mem := m', rip := BitVec.ofNat 64 (pc + len) }, ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
  rw [hnext] at h
  simpa only [instrObs, hrip_nat, hea, show 512 / 8 = 64 from rfl, ↓reduceIte] using h

theorem exec_evex_mov_rr {s : State} {w : List Nat} {pc len e d src : Nat} {al : Bool}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 al (.xmm d) (.xmm src) 0 false), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = s.zmm src ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.mov e 512 al (.xmm d) (.xmm src) 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d (s.zmm src) with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.done, ExecEVEX.merge, ExecEVEX.getZ, ↓reduceIte]
  obtain ⟨s', htr, hrip', hmem', hregs', hkreg', hz', hne'⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrip', hmem', hregs', hkreg', ?_, hne'⟩
  · simpa [instrObs, hrip_nat] using htr
  · rw [hz', Nat.mod_eq_of_lt (zmm_lt s src)]

theorem exec_evex_bcast_mem {s : State} {w : List Nat} {pc len e c d addrVal : Nat} {a : Addr}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.bcast e c 512 d (.mem a) 0 false), len))
    (hea : eaNat s (BitVec.ofNat 64 (pc + len)) a = addrVal)
    (hhi : addrVal + c / 8 ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal (c / 8) false = true) :
    let val := s.mem.readLE addrVal (c / 8)
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.read addrVal (c / 8)] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = ExecEVEX.repl c 512 val % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro val
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.bcast e c 512 d (.mem a) 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d (ExecEVEX.repl c 512 val) with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdLow, ExecEVEX.done, ExecEVEX.merge, load,
      hea, show ¬(addrVal + c / 8 > 2 ^ 47) by omega, hr, ↓reduceIte, val]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat, hea] using htr

theorem exec_evex_op_rr {s : State} {w : List Nat} {pc len e d s1 s2 : Nat} {o : EOp}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.op o e 512 d s1 (.xmm s2) 0 0 false), len))
    (hnc : ExecEVEX.EOp.count o = false) :
    let v := ExecEVEX.evalOp o e 512 (s.zmm d) (s.zmm s1) (s.zmm s2)
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.op o e 512 d s1 (.xmm s2) 0 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
      ExecEVEX.merge, hnc, Bool.false_eq_true, ↓reduceIte, v]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat] using htr

theorem exec_evex_op_mem {s : State} {w : List Nat} {pc len e d s1 bc addrVal : Nat} {o : EOp} {a : Addr}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.op o e 512 d s1 (.mem a) bc 0 false), len))
    (hnc : ExecEVEX.EOp.count o = false)
    (hea : eaNat s (BitVec.ofNat 64 (pc + len)) a = addrVal)
    (hhi : addrVal + (if bc ≠ 0 then bc / 8 else 64) ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal (if bc ≠ 0 then bc / 8 else 64) false = true) :
    let sz := if bc ≠ 0 then bc / 8 else 64
    let rhs := if bc ≠ 0 then ExecEVEX.repl bc 512 (s.mem.readLE addrVal (bc / 8)) else s.mem.readLE addrVal 64
    let v := ExecEVEX.evalOp o e 512 (s.zmm d) (s.zmm s1) rhs
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.read addrVal sz] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro sz rhs v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.op o e 512 d s1 (.mem a) bc 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) } := by
    by_cases hbc : bc = 0
    · subst hbc
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hhi hr
      have hhi' : ¬(addrVal + 64 > 2 ^ 47) := by omega
      simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
        ExecEVEX.merge, hnc, Bool.false_eq_true, hea, load,
        ne_eq, not_true_eq_false, and_false, show 512 / 8 = 64 from rfl, hhi', hr, ↓reduceIte, v, rhs]
    · have hhi' : ¬(addrVal + bc / 8 > 2 ^ 47) := by simp [hbc] at hhi; omega
      have hr' : s.mem.accessible addrVal (bc / 8) false = true := by simpa [hbc] using hr
      simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
        ExecEVEX.merge, hnc, Bool.false_eq_true, ne_eq, hbc, not_false_eq_true, hea, load, hhi', hr', ↓reduceIte, v, rhs]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat, hea, sz, show 512 / 8 = 64 from rfl] using htr

theorem exec_evex_op_rr_masked {s : State} {w : List Nat} {pc len d s1 s2 k : Nat} {o : EOp}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.op o 32 512 d s1 (.xmm s2) 0 k false), len))
    (hnc : ExecEVEX.EOp.count o = false) :
    let raw := ExecEVEX.evalOp o 32 512 (s.zmm d) (s.zmm s1) (s.zmm s2)
    let v := ExecEVEX.merge s 32 512 d k false raw
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro raw v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.op o 32 512 d s1 (.xmm s2) 0 k false)) len s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
      hnc, Bool.false_eq_true, ↓reduceIte, v, raw]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat] using htr

theorem exec_evex_uop_r {s : State} {w : List Nat} {pc len e d src imm : Nat} {o : EUOp}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.uop o e 512 d (.xmm src) 0 imm 0 false), len)) :
    let v := ExecEVEX.evalUop o e 512 (s.zmm src) imm
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.uop o e 512 d (.xmm src) 0 imm 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, ExecEVEX.done,
      ExecEVEX.merge, ↓reduceIte, v]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat] using htr

theorem exec_evex_insert256_1 {s : State} {w : List Nat} {pc len e d s1 s2 : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.insert e 512 256 d s1 (.xmm s2) 1 0 false), len)) :
    let v := ofElems 256 2 fun j => if j = 1 then s.zmm s2 % 2 ^ 256 else elem (s.zmm s1) 256 j
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  intro v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.evex (.insert e 512 256 d s1 (.xmm s2) 1 0 false)) len s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (pc + len) } := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdLow, ExecEVEX.getZ, ExecEVEX.done,
      ExecEVEX.merge, show 512 / 256 = 2 from rfl, show 1 % 2 = 1 from rfl, ↓reduceIte, v]
  obtain ⟨s', htr, hrest⟩ := exec_zmm_setZ hpc_pos hpc_lt hrip hfetch hdec hexec
  refine ⟨s', ?_, hrest⟩
  simpa [instrObs, hrip_nat] using htr

theorem exec_vpxor_zero {s : State} {w : List Nat} {pc len d : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.vop .xor 128 d d (.xmm d), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      s'.zmm d = 0 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let s' := (s.setV 128 d 0).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.vop .xor 128 d d (.xmm d)) len s = .ok s' := by
    simp only [exec, hnext, readV, vecBin, Nat.xor_self, s']
  refine ⟨s', ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.zmm, State.ymm, State.setV, State.setXmm, State.setYmmHi, State.setZmmHi, State.setRip, ymmJoin]
  · intro m hm
    simp [s', State.zmm, State.ymm, State.setV, State.setXmm, State.setYmmHi, State.setZmmHi, State.setRip, hm]

private theorem bit_maskN' (n : Nat) (p : Nat → Bool) {j : Nat} (hj : j < n) :
    ExecSSE.maskN n p / 2 ^ j % 2 = if p j then 1 else 0 := by
  unfold ExecSSE.maskN
  have h := elem_ofElems (e := 1) (n := n) (j := j) (by decide) hj (fun i => (p i).toNat)
  unfold elem at h
  simp only [Nat.one_mul, Nat.pow_one] at h
  rw [h]; cases p j <;> decide

private theorem maskN_lt' (n : Nat) (p : Nat → Bool) : ExecSSE.maskN n p < 2 ^ n := by
  unfold ExecSSE.maskN
  simpa using ofElems_lt' 1 n (fun i => (p i).toNat)

theorem exec_vpcmpgtd_zero {s : State} {w : List Nat} {pc len kd sZero sVal : Nat} {f : Nat → BitVec 32}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.cmp (.int true 6) 32 512 kd sZero (.xmm sVal) 0 0), len))
    (hzero : s.zmm sZero = 0)
    (hval : Zmm32 s sVal f) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      (∀ m, s'.zmm m = s.zmm m) ∧
      Kreg16 s' kd (fun j => decide ((f j).toInt < 0)) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let pNeg : Nat → Bool := fun i => ExecEVEX.icmp true 6 32 (elem 0 32 i) (elem (s.zmm sVal) 32 i)
  let kVal := ExecSSE.maskN 16 pNeg
  let s' : State := { ExecEVEX.setK s kd kVal with rip := BitVec.ofNat 64 (pc + len) }
  have hexec : exec (.evex (.cmp (.int true 6) 32 512 kd sZero (.xmm sVal) 0 0)) len s = .ok s' := by
    simp only [exec, hnext, ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ, hzero,
      ExecEVEX.selected, beq_self_eq_true, Bool.true_or, Bool.true_and, ↓reduceIte,
      show 512 / 32 = 16 from rfl, s', kVal, pNeg]
  refine ⟨s', ?_, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · intro j hj
    unfold ExecEVEX.kb
    have hk : (s'.kreg kd).toNat = kVal := by
      have hdef : s'.kreg kd = BitVec.ofNat 64 kVal := by simp [s', ExecEVEX.setK]
      rw [hdef, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (maskN_lt' 16 pNeg) (by decide))
    rw [hk, bit_maskN' 16 pNeg hj]
    have hp : pNeg j = decide ((f j).toInt < 0) := by
      dsimp only [pNeg, ExecEVEX.icmp]
      rw [hval j hj]
      have h0 : sint 32 (elem 0 32 j) = 0 := by unfold elem sint; simp
      rw [h0, sint32_eq_toInt' _ (f j).isLt, bv32_ofNat_toNat']
      by_cases h : (f j).toInt < 0 <;> simp [h] <;> omega
    rw [hp]; by_cases h : (f j).toInt < 0 <;> simp [h]

theorem exec_vzeroupper {s : State} {w : List Nat} {pc len : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.vzeroupper, len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let s' : State :=
    { s with
      ymmHi := fun i => if i < 16 then 0 else s.ymmHi i
      zmmHi := fun i => if i < 16 then 0 else s.zmmHi i
      rip := BitVec.ofNat 64 (pc + len) }
  have hexec : exec .vzeroupper len s = .ok s' := by
    simp only [exec, hnext, State.setRip, s']
  refine ⟨s', ?_, rfl, rfl, rfl⟩
  have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
  simpa only [hnext, instrObs, hrip_nat] using h

theorem exec_ret0 {s : State} {w : List Nat} {pc len SP : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.ret 0, len))
    (hsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hsp_hi : SP + 8 ≤ 2 ^ 47)
    (hsp_r : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let s' := (s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
    ExecTo 1 s s' [{ rip := pc, mem := [.read SP 8] }] := by
  intro s'
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hsp_lt : SP < 2 ^ 64 := by omega
  have hsp_nat : (s.regs 4).toNat = SP := by
    rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp_lt]
  have hsp_add : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp_lt]
  have hexec : exec (.ret 0) len s = .ok s' := by
    simp only [exec, load, branchTo, hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp_lt,
      show ¬(SP + 8 > 2 ^ 47) by omega, hsp_r, hra, hsp_add,
      show ¬(0 > 2 ^ 47) by decide, show 0 % 2 ^ 64 < 2 ^ 47 by omega, ↓reduceIte, s']
  have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
  simpa only [hnext, instrObs, hrip_nat, hsp_nat] using h

theorem exec_nop {s : State} {w : List Nat} {pc len : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.nop, len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      s'.kreg = s.kreg ∧ (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec .nop len s = .ok (s.setRip (BitVec.ofNat 64 (pc + len))) := by
    simp only [exec, hnext]
  refine ⟨s.setRip (BitVec.ofNat 64 (pc + len)), ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
  simpa only [hnext, instrObs, hrip_nat] using h

theorem exec_jmp_rel {s : State} {w : List Nat} {pc len target rel : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64) (htarget_lt : target < 2 ^ 47)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.jmp rel, len))
    (htarget : (pc + len + rel) % 2 ^ 64 = target) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 target ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      s'.kreg = s.kreg ∧ (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hnext_nat : (BitVec.ofNat 64 (pc + len)).toNat = pc + len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc_lt]
  have hexec : exec (.jmp rel) len s = .ok (s.setRip (BitVec.ofNat 64 target)) := by
    simp only [exec, hnext, branchTo, hnext_nat, htarget, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : target < 2 ^ 64), htarget_lt, ↓reduceIte]
  refine ⟨s.setRip (BitVec.ofNat 64 target), ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
  simpa only [hnext, instrObs, hrip_nat] using h

/-! ## Scalar GPR & loop control-flow `ExecTo 1` lemmas -/

theorem exec_xor32_self {s : State} {w : List Nat} {pc len r : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.alu .xor 32 (.reg r) (.loc (.reg r)), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs r = BitVec.ofNat 64 0 ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let fl := logicFlags (((s.regs r).setWidth 32) ^^^ ((s.regs r).setWidth 32))
  let s' : State := ((s.putReg 32 r 0#32).setFlags fl).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.alu .xor 32 (.reg r) (.loc (.reg r))) len s = .ok s' := by
    simp only [exec, hnext, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg,
      BitVec.xor_self, fl, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.setFlags, State.putReg, State.setReg]
  · intro m hm; simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_mov64_rr {s : State} {w : List Nat} {pc len dst src : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.mov 64 (.reg dst) (.loc (.reg src)), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs dst = s.regs src ∧ (∀ m, m ≠ dst → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let s' : State := (s.putReg 64 dst (s.regs src)).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.mov 64 (.reg dst) (.loc (.reg src))) len s = .ok s' := by
    simp only [exec, hnext, readSrc, readLoc, writeLoc, State.getReg, BitVec.setWidth_eq, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.putReg, State.setReg]
  · intro m hm; simp [s', State.setRip, State.putReg, State.setReg, hm]

theorem exec_mov64_imm {s : State} {w : List Nat} {pc len dst imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.mov 64 (.reg dst) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs dst = BitVec.ofNat 64 imm ∧ (∀ m, m ≠ dst → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let s' : State := (s.putReg 64 dst (BitVec.ofNat 64 imm)).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.mov 64 (.reg dst) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, readSrc, writeLoc, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.putReg, State.setReg]
  · intro m hm; simp [s', State.setRip, State.putReg, State.setReg, hm]

theorem exec_mov32_imm {s : State} {w : List Nat} {pc len dst imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.mov 32 (.reg dst) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs dst = (BitVec.ofNat 32 imm).setWidth 64 ∧ (∀ m, m ≠ dst → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let s' : State := (s.putReg 32 dst (BitVec.ofNat 32 imm)).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.mov 32 (.reg dst) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, readSrc, writeLoc, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.putReg, State.setReg]
  · intro m hm; simp [s', State.setRip, State.putReg, State.setReg, hm]

theorem exec_add64_imm {s : State} {w : List Nat} {pc len r imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.alu .add 64 (.reg r) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs r = s.regs r + BitVec.ofNat 64 imm ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let af := addFlags (s.regs r) (BitVec.ofNat 64 imm) false
  let s' := ((s.putReg 64 r af.1).setFlags af.2).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.alu .add 64 (.reg r) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, BitVec.setWidth_eq, af, s']
  have haf1 : af.1 = s.regs r + BitVec.ofNat 64 imm := by
    apply BitVec.eq_of_toNat_eq
    simp [af, addFlags, BitVec.toNat_add]
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, haf1]
  · intro m hm; simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_sub64_imm {s : State} {w : List Nat} {pc len r imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.alu .sub 64 (.reg r) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs r = s.regs r - BitVec.ofNat 64 imm ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let sf := subFlags (s.regs r) (BitVec.ofNat 64 imm) false
  let s' := ((s.putReg 64 r sf.1).setFlags sf.2).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.alu .sub 64 (.reg r) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, BitVec.setWidth_eq, sf, s']
  have hsf1 : sf.1 = s.regs r - BitVec.ofNat 64 imm := by
    apply BitVec.eq_of_toNat_eq
    simp only [sf, subFlags, BitVec.toNat_sub, BitVec.toNat_ofNat, show (false : Bool).toNat = 0 from rfl]
    have ha := (s.regs r).isLt
    have hb := (BitVec.ofNat 64 imm).isLt
    omega
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hsf1]
  · intro m hm; simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_and64_imm {s : State} {w : List Nat} {pc len r imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.alu .and 64 (.reg r) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs r = s.regs r &&& BitVec.ofNat 64 imm ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let res := s.regs r &&& BitVec.ofNat 64 imm
  let s' := ((s.putReg 64 r res).setFlags (logicFlags res)).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.alu .and 64 (.reg r) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, BitVec.setWidth_eq, res, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, res]
  · intro m hm; simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_or64_imm {s : State} {w : List Nat} {pc len r imm : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.alu .or 64 (.reg r) (.imm imm), len)) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs r = s.regs r ||| BitVec.ofNat 64 imm ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  let res := s.regs r ||| BitVec.ofNat 64 imm
  let s' := ((s.putReg 64 r res).setFlags (logicFlags res)).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.alu .or 64 (.reg r) (.imm imm)) len s = .ok s' := by
    simp only [exec, hnext, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, BitVec.setWidth_eq, res, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat] using h
  · simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, res]
  · intro m hm; simp [s', State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_cmp64_jne {s : State} {w1 w2 : List Nat} {pc len1 len2 r imm rel target : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len1 + len2 < 2 ^ 64) (htarget_lt : target < 2 ^ 47)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch1 : program.fetch pc = some w1)
    (hdec1 : decode w1 = some (.alu .cmp 64 (.reg r) (.imm imm), len1))
    (hfetch2 : program.fetch (pc + len1) = some w2)
    (hdec2 : decode w2 = some (.jcc 5 rel, len2))
    (htarget : (pc + len1 + len2 + rel) % 2 ^ 64 = target) :
    let taken := s.regs r != BitVec.ofNat 64 imm
    let nextPc := if taken then target else pc + len1 + len2
    ∃ s', ExecTo 2 s s' [{ rip := pc, mem := [] }, { rip := pc + len1, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 nextPc ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  intro taken nextPc
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext1 : BitVec.ofNat 64 ((s.rip.toNat + len1) % 2 ^ 64) = BitVec.ofNat 64 (pc + len1) := by
    rw [hrip_nat, Nat.mod_eq_of_lt (by omega)]
  let sf := subFlags (s.regs r) (BitVec.ofNat 64 imm) false
  let s1 : State := (s.setFlags sf.2).setRip (BitVec.ofNat 64 (pc + len1))
  have hexec1 : exec (.alu .cmp 64 (.reg r) (.imm imm)) len1 s = .ok s1 := by
    simp only [exec, hnext1, execAlu, readLoc, readSrc, State.getReg, BitVec.setWidth_eq, sf, s1]
  have h1 : ExecTo 1 s s1 [{ rip := pc, mem := [] }] := by
    have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch1) hdec1 hexec1
    simpa only [hnext1, instrObs, hrip_nat] using h
  have hrip1_nat : s1.rip.toNat = pc + len1 := by
    simp only [s1, State.setRip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc + len1 < 2 ^ 64)]
  have hnext2 : BitVec.ofNat 64 ((s1.rip.toNat + len2) % 2 ^ 64) = BitVec.ofNat 64 (pc + len1 + len2) := by
    rw [hrip1_nat, Nat.mod_eq_of_lt hpc_lt]
  have hnext2_nat : (BitVec.ofNat 64 (pc + len1 + len2)).toNat = pc + len1 + len2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc_lt]
  have hsf_zf : sf.2.zf = some (s.regs r == BitVec.ofNat 64 imm) := by
    simp only [sf, subFlags, show (false : Bool).toNat = 0 from rfl]
    congr 1
    have ha := (s.regs r).isLt
    have hb := (BitVec.ofNat 64 imm).isLt
    by_cases heq : s.regs r = BitVec.ofNat 64 imm
    · have hnat : (s.regs r).toNat = (BitVec.ofNat 64 imm).toNat := congrArg BitVec.toNat heq
      simp only [heq, beq_self_eq_true, BitVec.toNat_ofNat]
      have hz : ((s.regs r).toNat + 2 ^ 64 - (BitVec.ofNat 64 imm).toNat) % 2 ^ 64 = 0 := by omega
      simp [BitVec.toNat_ofNat, hz]
    · have hnat : (s.regs r).toNat ≠ (BitVec.ofNat 64 imm).toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hnz : ((s.regs r).toNat + 2 ^ 64 - (BitVec.ofNat 64 imm).toNat) % 2 ^ 64 ≠ 0 := by omega
      have hbeq_f : (s.regs r == BitVec.ofNat 64 imm) = false := beq_false_of_ne heq
      have hres_ne : BitVec.ofNat 64 ((s.regs r).toNat + 2 ^ 64 - (BitVec.ofNat 64 imm).toNat) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; exact hnz this
      have hres_ne' : BitVec.ofNat 64 ((s.regs r).toNat + 18446744073709551616 - imm % 18446744073709551616) ≠ 0#64 := by
        simpa [BitVec.toNat_ofNat] using hres_ne
      simp only [hbeq_f, BitVec.toNat_ofNat]
      exact beq_false_of_ne hres_ne'
  have hcond : condition 5 s1.flags = some taken := by
    simp [condition, s1, State.setRip, State.setFlags, hsf_zf, taken, bne]
  let s2 : State := s1.setRip (BitVec.ofNat 64 nextPc)
  have hexec2 : exec (.jcc 5 rel) len2 s1 = .ok s2 := by
    simp only [exec, hnext2, hcond, branchTo, hnext2_nat, htarget, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : target < 2 ^ 64), htarget_lt, ↓reduceIte, s2, nextPc]
    cases taken <;> simp
  have h2 : ExecTo 1 s1 s2 [{ rip := pc + len1, mem := [] }] := by
    have h := ExecTo.single (by rw [hrip1_nat]; simp [program]; omega) (by rw [hrip1_nat]; exact hfetch2) hdec2 hexec2
    simpa only [hnext2, instrObs, hrip1_nat] using h
  refine ⟨s2, ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  exact h1.trans h2

theorem exec_add64_jne {s : State} {w1 w2 : List Nat} {pc len1 len2 r imm rel target : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len1 + len2 < 2 ^ 64) (htarget_lt : target < 2 ^ 47)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch1 : program.fetch pc = some w1)
    (hdec1 : decode w1 = some (.alu .add 64 (.reg r) (.imm imm), len1))
    (hfetch2 : program.fetch (pc + len1) = some w2)
    (hdec2 : decode w2 = some (.jcc 5 rel, len2))
    (htarget : (pc + len1 + len2 + rel) % 2 ^ 64 = target) :
    let res := s.regs r + BitVec.ofNat 64 imm
    let taken := res != 0#64
    let nextPc := if taken then target else pc + len1 + len2
    ∃ s', ExecTo 2 s s' [{ rip := pc, mem := [] }, { rip := pc + len1, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 nextPc ∧ s'.mem = s.mem ∧
      s'.regs r = res ∧ (∀ m, m ≠ r → s'.regs m = s.regs m) ∧ s'.kreg = s.kreg ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  intro res taken nextPc
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext1 : BitVec.ofNat 64 ((s.rip.toNat + len1) % 2 ^ 64) = BitVec.ofNat 64 (pc + len1) := by
    rw [hrip_nat, Nat.mod_eq_of_lt (by omega)]
  let af := addFlags (s.regs r) (BitVec.ofNat 64 imm) false
  let s1 : State := ((s.putReg 64 r af.1).setFlags af.2).setRip (BitVec.ofNat 64 (pc + len1))
  have hexec1 : exec (.alu .add 64 (.reg r) (.imm imm)) len1 s = .ok s1 := by
    simp only [exec, hnext1, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, BitVec.setWidth_eq, af, s1]
  have haf1 : af.1 = res := by
    apply BitVec.eq_of_toNat_eq
    simp [af, res, addFlags, BitVec.toNat_add]
  have h1 : ExecTo 1 s s1 [{ rip := pc, mem := [] }] := by
    have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch1) hdec1 hexec1
    simpa only [hnext1, instrObs, hrip_nat] using h
  have hrip1_nat : s1.rip.toNat = pc + len1 := by
    simp only [s1, State.setRip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc + len1 < 2 ^ 64)]
  have hnext2 : BitVec.ofNat 64 ((s1.rip.toNat + len2) % 2 ^ 64) = BitVec.ofNat 64 (pc + len1 + len2) := by
    rw [hrip1_nat, Nat.mod_eq_of_lt hpc_lt]
  have hnext2_nat : (BitVec.ofNat 64 (pc + len1 + len2)).toNat = pc + len1 + len2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc_lt]
  have haf_zf : af.2.zf = some (res == 0#64) := by
    have h2 : af.2.zf = some (af.1 == 0#64) := by
      simp [af, addFlags, show ∀ x : BitVec 64, decide (x = 0#64) = (x == 0#64) from fun x => by cases h : (x == 0#64) <;> simp_all]
    rw [h2, haf1]
  have hcond : condition 5 s1.flags = some taken := by
    simp [condition, s1, State.setRip, State.setFlags, haf_zf, taken, bne]
  let s2 : State := s1.setRip (BitVec.ofNat 64 nextPc)
  have hexec2 : exec (.jcc 5 rel) len2 s1 = .ok s2 := by
    simp only [exec, hnext2, hcond, branchTo, hnext2_nat, htarget, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : target < 2 ^ 64), htarget_lt, ↓reduceIte, s2, nextPc]
    cases taken <;> simp
  have h2 : ExecTo 1 s1 s2 [{ rip := pc + len1, mem := [] }] := by
    have h := ExecTo.single (by rw [hrip1_nat]; simp [program]; omega) (by rw [hrip1_nat]; exact hfetch2) hdec2 hexec2
    simpa only [hnext2, instrObs, hrip1_nat] using h
  refine ⟨s2, h1.trans h2, rfl, rfl, ?_, ?_, rfl, fun _ => rfl⟩
  · simp [s2, s1, State.setRip, State.setFlags, State.putReg, State.setReg, haf1]
  · intro m hm; simp [s2, s1, State.setRip, State.setFlags, State.putReg, State.setReg, hm]

theorem exec_push_reg {s : State} {w : List Nat} {pc len r SP : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.push (.loc (.reg r)), len))
    (hsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hsp_ge : 8 ≤ SP) (hsp_hi : SP ≤ 2 ^ 47)
    (hr : s.mem.accessible (SP - 8) 8 false = true)
    (hw : s.mem.accessible (SP - 8) 8 true = true) :
    let m' := s.mem.writeLE (SP - 8) 8 (s.regs r).toNat
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.write (SP - 8) 8] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = m' ∧ s'.kreg = s.kreg ∧
      s'.regs 4 = BitVec.ofNat 64 (SP - 8) ∧ (∀ m, m ≠ 4 → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  intro m'
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hsub : BitVec.ofNat 64 SP - 8 = BitVec.ofNat 64 (SP - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : SP < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : SP - 8 < 2 ^ 64)]
    omega
  have hsub_nat : (BitVec.ofNat 64 (SP - 8)).toNat = SP - 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let s' : State := ({ s with mem := m' }.setReg 4 (BitVec.ofNat 64 (SP - 8))).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.push (.loc (.reg r))) len s = .ok s' := by
    simp only [exec, hnext, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, push64,
      hsp, hsub, hsub_nat, store, show ¬(SP - 8 + 8 > 2 ^ 47) by omega, hr, hw, ↓reduceIte, m', s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    have hsub' : BitVec.ofNat 64 SP - 8#64 = BitVec.ofNat 64 (SP - 8) := hsub
    simpa only [hnext, instrObs, hrip_nat, hsp, hsub', hsub_nat] using h
  · simp [s', State.setRip, State.setReg]
  · intro m hm; simp [s', State.setRip, State.setReg, hm]

theorem exec_pop_reg {s : State} {w : List Nat} {pc len r SP : Nat}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.pop r, len))
    (hr_ne : r ≠ 4)
    (hsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hsp_hi : SP + 8 ≤ 2 ^ 47)
    (hr : s.mem.accessible SP 8 false = true) :
    let v := BitVec.ofNat 64 (s.mem.readLE SP 8)
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.read SP 8] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.kreg = s.kreg ∧
      s'.regs 4 = BitVec.ofNat 64 (SP + 8) ∧ s'.regs r = v ∧
      (∀ m, m ≠ 4 → m ≠ r → s'.regs m = s.regs m) ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  intro v
  have hrip_nat : s.rip.toNat = pc := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (pc + len) := by
    rw [hrip_nat, Nat.mod_eq_of_lt hpc_lt]
  have hsp_nat : (BitVec.ofNat 64 SP).toNat = SP := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : BitVec.ofNat 64 SP + 8 = BitVec.ofNat 64 (SP + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : SP < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : SP + 8 < 2 ^ 64)]
  let s' : State := ((s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setReg r v).setRip (BitVec.ofNat 64 (pc + len))
  have hexec : exec (.pop r) len s = .ok s' := by
    simp only [exec, hnext, load, hsp, hsp_nat, show ¬(SP + 8 > 2 ^ 47) by omega, hr, ↓reduceIte,
      hadd, v, s']
  refine ⟨s', ?_, rfl, rfl, rfl, ?_, ?_, ?_, fun _ => rfl⟩
  · have h := ExecTo.single (by rw [hrip_nat]; simp [program]; omega) (by rw [hrip_nat]; exact hfetch) hdec hexec
    simpa only [hnext, instrObs, hrip_nat, hsp, hsp_nat] using h
  · simp [s', State.setRip, State.setReg, hr_ne.symm]
  · simp [s', State.setRip, State.setReg]
  · intro m hm4 hmr; simp [s', State.setRip, State.setReg, hm4, hmr]

/-! ## High-level Zmm32/Zmm64 lane-transition wrappers -/

theorem zmm32_of_load64 {m : Memory} {P c : Nat} {f : Nat → BitVec 32}
    (hm : MemChunk32 m P c f) :
    ∀ j < 16, elem (m.readLE (P + 64 * c) 64 % 2 ^ 512) 32 j = (f j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_readLE64 m (P + 64 * c) hj]
  exact hm j hj

theorem zmm64_of_load64 {m : Memory} {P c : Nat} {f : Nat → BitVec 64}
    (hm : MemChunk64 m P c f) :
    ∀ k < 8, elem (m.readLE (P + 64 * c) 64 % 2 ^ 512) 64 k = (f k).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk, elem64_readLE64 m (P + 64 * c) hk]
  exact hm k hk

theorem memChunk32_of_write64 {m : Memory} {P c v : Nat} {f : Nat → BitVec 32}
    (hv : v < 2 ^ 512)
    (hf : ∀ j < 16, elem v 32 j = (f j).toNat) :
    MemChunk32 (m.writeLE (P + 64 * c) 64 v) P c f := by
  intro j hj
  rw [← elem32_readLE64 _ (P + 64 * c) hj, readLE_writeLE_self, pow256_64', Nat.mod_eq_of_lt hv]
  exact hf j hj

theorem memChunk64_of_write64 {m : Memory} {P c v : Nat} {f : Nat → BitVec 64}
    (hv : v < 2 ^ 512)
    (hf : ∀ k < 8, elem v 64 k = (f k).toNat) :
    MemChunk64 (m.writeLE (P + 64 * c) 64 v) P c f := by
  intro k hk
  rw [← elem64_readLE64 _ (P + 64 * c) hk, readLE_writeLE_self, pow256_64', Nat.mod_eq_of_lt hv]
  exact hf k hk

theorem memChunk32_of_write_disjoint {m : Memory} {P c addr v : Nat} {f : Nat → BitVec 32}
    (hdisj : P + 64 * c + 64 ≤ addr ∨ addr + 64 ≤ P + 64 * c)
    (hm : MemChunk32 m P c f) :
    MemChunk32 (m.writeLE addr 64 v) P c f := by
  intro j hj
  rw [readLE_writeLE_of_disjoint (m := m) v (by omega)]
  exact hm j hj

theorem memChunk64_of_write_disjoint {m : Memory} {P c addr v : Nat} {f : Nat → BitVec 64}
    (hdisj : P + 64 * c + 64 ≤ addr ∨ addr + 64 ≤ P + 64 * c)
    (hm : MemChunk64 m P c f) :
    MemChunk64 (m.writeLE addr 64 v) P c f := by
  intro k hk
  rw [readLE_writeLE_of_disjoint (m := m) v (by omega)]
  exact hm k hk

theorem lane32_add (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.add 32)) 32 512 old x y % 2 ^ 512) 32 j = (f j + g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega, hx j hj, hy j hj, BitVec.toNat_add]

theorem lane32_sub (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.sub 32)) 32 512 old x y % 2 ^ 512) 32 j = (f j - g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega, hx j hj, hy j hj, BitVec.toNat_sub]
  have hlt := (g j).isLt; omega

theorem lane32_mull (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.mull 32)) 32 512 old x y % 2 ^ 512) 32 j = (f j * g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega, hx j hj, hy j hj, BitVec.toNat_mul]

theorem lane64_muldq (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ k < 8, elem x 32 (2 * k) = (f k).toNat)
    (hy : ∀ k < 8, elem y 32 (2 * k) = (g k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalOp (.pint (.muldq true)) 64 512 old x y % 2 ^ 512) 64 k =
      (BitVec.signExtend 64 (f k) * BitVec.signExtend 64 (g k)).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk]
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  unfold ExecSSE.sel
  rw [elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      show 4 * (k / 2) + 2 * (k % 2) = 2 * k by omega, hx k hk, hy k hk,
      truncInt64_mul_eq', Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem lane64_srl32 (x : Nat) (f : Nat → BitVec 64)
    (hx : ∀ k < 8, elem x 64 k = (f k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalUop (.shift .srl) 64 512 x 32 % 2 ^ 512) 64 k = (f k >>> 32).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk]
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
  rw [elem64_elem128 _ _ _ (by omega), show 2 * (k / 2) + k % 2 = k by omega, hx k hk]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by have := (f k).isLt; omega : (f k).toNat / 2 ^ 32 < 2 ^ 64)]

theorem lane32_even_srl32 (x : Nat) (f : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalUop (.shift .srl) 64 512 x 32 % 2 ^ 512) 32 (2 * k) = (f (2 * k + 1)).toNat := by
  intro k hk
  rw [elem32_mod512 _ (by omega)]
  have h1 := elem32_elem64 (ExecEVEX.evalUop (.shift .srl) 64 512 x 32) k 0 (by decide)
  rw [show 2 * k + 0 = 2 * k by omega] at h1
  rw [← h1]
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
  rw [elem64_elem128 _ _ _ (by omega), show 2 * (k / 2) + k % 2 = k by omega]
  have hdiv : elem x 64 k / 2 ^ 32 = elem x 32 (2 * k + 1) := by
    have h2 := elem32_elem64 x k 1 (by decide)
    unfold elem at h2 ⊢
    rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (x / 2 ^ (64 * k)) (Nat.two_pow_pos 64); omega)] at h2
    simpa using h2
  rw [hdiv, hx (2 * k + 1) (by omega), Nat.mod_eq_of_lt (by have := (f (2 * k + 1)).isLt; omega)]
  unfold elem
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (f (2 * k + 1)).isLt]

theorem lane32_ternlog248_pack (ev od : Nat) (fe fo : Nat → BitVec 64)
    (hev_lt : ev < 2 ^ 512) (hod_lt : od < 2 ^ 512)
    (hev : ∀ k < 8, elem ev 64 k = (fe k >>> 32).toNat)
    (hod : ∀ k < 8, elem od 64 k = (fo k).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.ternlog 248) 64 512 ev od (ExecEVEX.repl 64 512 0xFFFFFFFF00000000) % 2 ^ 512) 32 j =
      (if j % 2 = 0 then ((fe (j / 2)) >>> 32).truncate 32 else ((fo (j / 2)) >>> 32).truncate 32).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.evalOp]
  rw [elem32_ternlog_248_hi32mask ev od hev_lt hod_lt hj]
  have hk : j / 2 < 8 := by omega
  by_cases he : j % 2 = 0
  · simp only [he, ↓reduceIte]
    have h1 := elem32_elem64 ev (j / 2) 0 (by decide)
    rw [show 2 * (j / 2) + 0 = j by omega] at h1
    rw [← h1, hev (j / 2) hk]
    unfold elem; simp [BitVec.truncate, BitVec.toNat_setWidth]
  · simp only [he, ↓reduceIte]
    have hj_eq : 2 * (j / 2) + 1 = j := by omega
    have h0 : elem ev 32 j = 0 := by
      have h1 := elem32_elem64 ev (j / 2) 1 (by decide)
      rw [hj_eq] at h1
      rw [← h1, hev (j / 2) hk]
      unfold elem; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hlt := (fe (j / 2)).isLt
      rw [Nat.div_eq_of_lt (by omega : (fe (j / 2)).toNat / 2 ^ 32 < 2 ^ 32)]
    have hhi : elem od 32 j = (((fo (j / 2)) >>> 32).truncate 32).toNat := by
      have h1 := elem32_elem64 od (j / 2) 1 (by decide)
      rw [hj_eq] at h1
      rw [← h1, hod (j / 2) hk]
      unfold elem; simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h0, hhi, Nat.zero_or]

theorem lane32_sra23 (x : Nat) (f : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalUop (.shift .sra) 32 512 x 23 % 2 ^ 512) 32 j =
      (BitVec.sshiftRight (f j) 23).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj]
  unfold ExecSSE.sel
  rw [elem32_elem128 _ _ _ (by omega), show 4 * (j / 4) + j % 4 = j by omega,
      show min 23 (32 - 1) = 23 by decide, hx j hj, sint32_eq_toInt' _ (f j).isLt, bv32_ofNat_toNat']
  have hfdiv : (f j).toInt.fdiv (2 ^ 23 : Int) = (f j).toInt / (2 ^ 23 : Int) := by
    rw [Int.fdiv_eq_ediv]; simp
  rw [hfdiv]
  have hbv : (BitVec.sshiftRight (f j) 23).toInt = (f j).toInt / (2 ^ 23 : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have h1 := BitVec.toInt_eq_toNat_cond (BitVec.sshiftRight (f j) 23)
  have h2 := (BitVec.sshiftRight (f j) 23).isLt
  have h3 := (f j).le_toInt
  have h4 := (f j).toInt_lt
  rw [hbv] at h1
  unfold truncInt
  split at h1 <;> omega

theorem lane32_minu (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.minu 32)) 32 512 old x y % 2 ^ 512) 32 j =
      (BitVec.ofNat 32 (min (f j).toNat (g j).toNat)).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_minu32 _ _ _ hj, hx j hj, hy j hj, BitVec.toNat_ofNat]
  have h1 := (f j).isLt
  have h2 := (g j).isLt
  exact (Nat.mod_eq_of_lt (by omega)).symm

end MldsaAvx512X86
