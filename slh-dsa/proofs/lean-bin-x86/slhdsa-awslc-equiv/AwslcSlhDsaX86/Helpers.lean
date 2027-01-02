/-
Fetch, step, and FIPS 205 ADRS specification helpers for AwslcSlhDsaX86.
-/
import AwslcSlhDsaX86.Code
import AwslcSlhDsaX86.Decodes
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace AwslcSlhDsaX86
open Janus.Amd64
open Janus.Arm64.Memory

theorem aws_stub_none (a : Nat) : awsProgram.stubAt a = none := rfl
theorem rc_stub_none  (a : Nat) : rcProgram.stubAt a = none := rfl

theorem rip_toNat_gen {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha

theorem putReg_64 (s : State) (r : Nat) (v : BitVec 64) :
    s.putReg 64 r v = s.setReg r v := by
  simp [State.putReg, State.setReg, BitVec.setWidth_eq]

theorem putReg_32 (s : State) (r : Nat) (v : BitVec 32) :
    s.putReg 32 r v = s.setReg r (v.setWidth 64) := by
  simp [State.putReg, State.setReg]

theorem setWidth_32_setWidth_64 (x : BitVec 32) :
    (x.setWidth 64).setWidth 32 = x := by
  ext i hi; simp

theorem fetch_aws_wots {off : Nat} (hoff : off < codeLen_aws_wots) :
    awsProgram.fetch (base_aws_wots + off) = some (win_aws_wots off) := by
  simp only [awsProgram, Program.fetch, Program.fetchIn, base_aws_wots, codeLen_aws_wots, win_aws_wots] at hoff ⊢
  have hlen : code_aws_wots.length = 45 := by decide
  have hle : 0x401000 ≤ 0x401000 + off := Nat.le_add_right _ _
  have hlt : 0x401000 + off < 0x401000 + code_aws_wots.length := by omega
  simp [hle, hlt]

theorem fetch_aws_fors {off : Nat} (hoff : off < codeLen_aws_fors) :
    awsProgram.fetch (base_aws_fors + off) = some (win_aws_fors off) := by
  simp only [awsProgram, Program.fetch, Program.fetchIn, base_aws_wots, base_aws_fors,
    codeLen_aws_fors, win_aws_fors] at hoff ⊢
  have hlen0 : code_aws_wots.length = 45 := by decide
  have hlen1 : code_aws_fors.length = 39 := by decide
  have hmiss0 : ¬(0x401000 ≤ 0x401030 + off ∧ 0x401030 + off < 0x401000 + code_aws_wots.length) := by omega
  have hle : 0x401030 ≤ 0x401030 + off := Nat.le_add_right _ _
  have hlt : 0x401030 + off < 0x401030 + code_aws_fors.length := by omega
  simp [hmiss0, hle, hlt]

theorem fetch_rc_wots {off : Nat} (hoff : off < codeLen_rc_wots) :
    rcProgram.fetch (base_rc_wots + off) = some (win_rc_wots off) := by
  simp only [rcProgram, Program.fetch, Program.fetchIn, base_rc_wots, codeLen_rc_wots, win_rc_wots] at hoff ⊢
  have hlen : code_rc_wots.length = 45 := by decide
  have hle : 0x402040 ≤ 0x402040 + off := Nat.le_add_right _ _
  have hlt : 0x402040 + off < 0x402040 + code_rc_wots.length := by omega
  simp [hle, hlt]

theorem fetch_rc_fors {off : Nat} (hoff : off < codeLen_rc_fors) :
    rcProgram.fetch (base_rc_fors + off) = some (win_rc_fors off) := by
  simp only [rcProgram, Program.fetch, Program.fetchIn, base_rc_wots, base_rc_fors,
    codeLen_rc_fors, win_rc_fors] at hoff ⊢
  have hlen0 : code_rc_wots.length = 45 := by decide
  have hlen1 : code_rc_fors.length = 39 := by decide
  have hmiss0 : ¬(0x402040 ≤ 0x402010 + off ∧ 0x402010 + off < 0x402040 + code_rc_wots.length) := by omega
  have hle : 0x402010 ≤ 0x402010 + off := Nat.le_add_right _ _
  have hlt : 0x402010 + off < 0x402010 + code_rc_fors.length := by omega
  simp [hmiss0, hle, hlt]

theorem run_step_reg {prog : Program} {n b off len dst : Nat} {s : State} {val : BitVec 64}
    {w : List Nat}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : prog.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ((s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', prog.run (n + 1) s = prog.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨(s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))), ?_, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb, hexit]; exact hne)
    (hstub _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

theorem run_step_store {prog : Program} {n b off len : Nat} {s : State} {m' : Memory}
    {w : List Nat}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : prog.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ({ s with mem := m' }.setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', prog.run (n + 1) s = prog.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = m' ∧
      s'.regs = s.regs := by
  refine ⟨{ s with mem := m' }.setRip (BitVec.ofNat 64 (b + (off + len))), ?_, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb, hexit]; exact hne)
    (hstub _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

theorem run_ret_exit {prog : Program} {b off SP : Nat} {s : State} {w : List Nat}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : prog.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hdec : decode w = some (.ret 0, 1))
    (hrsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPbound : SP + 8 ≤ 2 ^ 48)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    prog.run 2 s = .ok (.returned ((s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0))) := by
  have hstep : Janus.Amd64.step w s =
      .ok ((s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)) := by
    rw [step_of_decode hdec]
    simp only [exec, load, branchTo, hrsp, rip_toNat_gen (by omega : SP < 2 ^ 64), hSPacc, hra,
      BitVec.ofNat_add_ofNat, Nat.add_zero]
    rfl
  rw [Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb, hexit]; exact hne)
    (hstub _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep]
  exact Program.run_succ_exit (by simp [State.setRip, hexit])

/-- Helper: `(BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 d).toNat = P + d` when `P + d < 2^64`. -/
theorem addr_add_disp {P d : Nat} (h : P + d < 2 ^ 64) :
    (BitVec.ofNat 64 P + 0 + BitVec.ofNat 64 d).toNat = P + d := by
  have h0 : BitVec.ofNat 64 P + 0 = BitVec.ofNat 64 P := BitVec.add_zero _
  rw [h0, BitVec.toNat_add, rip_toNat_gen (by omega : P < 2 ^ 64),
    rip_toNat_gen (by omega : d < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

/-- Helper: `bswap 32` of a 32-bit value. -/
def bswap32 (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Janus.Arm64.revBytesNat 4 x.toNat)

/-- Helper: `bswap 64` of a 64-bit value. -/
def bswap64 (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (Janus.Arm64.revBytesNat 8 x.toNat)

/-- Exact FIPS 205 Section 4.2 WOTS+ hash ADRS (type = 0) memory transformation. -/
def adrsWotsMem (m0 : Memory) (P : Nat) (layer : BitVec 32) (tree : BitVec 64)
    (kp chain hash : BitVec 32) : Memory :=
  let m1 := m0.writeLE (P + 0)  4 (bswap32 layer).toNat
  let m2 := m1.writeLE (P + 4)  4 0
  let m3 := m2.writeLE (P + 8)  8 (bswap64 tree).toNat
  let m4 := m3.writeLE (P + 16) 4 0
  let m5 := m4.writeLE (P + 20) 4 (bswap32 kp).toNat
  let m6 := m5.writeLE (P + 24) 4 (bswap32 chain).toNat
  m6.writeLE (P + 28) 4 (bswap32 hash).toNat

/-- Exact FIPS 205 Section 4.2 FORS tree ADRS (type = 3) memory transformation. -/
def adrsForsMem (m0 : Memory) (P : Nat) (tree : BitVec 64)
    (kp height idx : BitVec 32) : Memory :=
  let m1 := m0.writeLE (P + 0)  8 0
  let m2 := m1.writeLE (P + 8)  8 (bswap64 tree).toNat
  let m3 := m2.writeLE (P + 16) 4 0x03000000
  let m4 := m3.writeLE (P + 20) 4 (bswap32 kp).toNat
  let m5 := m4.writeLE (P + 24) 4 (bswap32 height).toNat
  m5.writeLE (P + 28) 4 (bswap32 idx).toNat

end AwslcSlhDsaX86
