/-
Cross-Architecture Binary Equivalence: x86-64 (`Janus.Amd64`) ↔ AArch64 (`Janus.Arm64`)
for SLH-DSA WOTS+ ADRS and FORS ADRS kernels.

Trust boundary:
- The x86-64 side runs the exact compiled ELF machine bytes from both AWS-LC PR #3878
  (`awsProgram`) and RustCrypto `slh-dsa` (`rcProgram`) under `Janus.Amd64.Program.run`.
- The AArch64 side runs standard AAPCS64 32-bit machine-code words decoded by
  `Janus.Arm64.decode` and executed by `Janus.Arm64.step` (verified directly under
  `Janus.Arm64` semantics; no AArch64 cross-compiler was invoked on this x86-64 host).
- Both architectures share `Janus.Arm64.Memory`, so the equivalence theorems prove
  **exact byte-for-byte memory equality** `sf_aws.mem = sf_rc.mem = sf_arm.mem`.
-/
import Janus.Program
import AwslcSlhDsaX86.Equiv

namespace AwslcSlhDsaX86.CrossArchEquiv

open Janus.Arm64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. AArch64 AAPCS64 machine-code words & sequential runner -/

/-- AAPCS64 AArch64 machine code for `slhdsa_adrs_wots` (13 instructions, 52 bytes):
`x0 = P`, `w1 = layer`, `x2 = tree`, `w3 = kp`, `w4 = chain`, `w5 = hash`, `x30 = 0`. -/
def arm64_adrs_wots_words : List Nat := [
  0x5ac00821, -- rev w1, w1
  0xdac00c42, -- rev x2, x2
  0x5ac00863, -- rev w3, w3
  0x5ac00884, -- rev w4, w4
  0x5ac008a5, -- rev w5, w5
  0xb9000001, -- str w1, [x0, #0]
  0xb900041f, -- str wzr, [x0, #4]
  0xf9000402, -- str x2, [x0, #8]
  0xb900101f, -- str wzr, [x0, #16]
  0xb9001403, -- str w3, [x0, #20]
  0xb9001804, -- str w4, [x0, #24]
  0xb9001c05, -- str w5, [x0, #28]
  0xd65f03c0  -- ret
]

/-- AAPCS64 AArch64 machine code for `slhdsa_adrs_fors` (12 instructions, 48 bytes):
`x0 = P`, `x1 = tree`, `w2 = kp`, `w3 = height`, `w4 = index`, `x30 = 0`. -/
def arm64_adrs_fors_words : List Nat := [
  0xdac00c21, -- rev x1, x1
  0x5ac00842, -- rev w2, w2
  0x5ac00863, -- rev w3, w3
  0x5ac00884, -- rev w4, w4
  0xf900001f, -- str xzr, [x0, #0]
  0xf9000401, -- str x1, [x0, #8]
  0x52a06009, -- movz w9, #0x0300, lsl #16 (0x03000000 = 50331648)
  0xb9001009, -- str w9, [x0, #16]
  0xb9001402, -- str w2, [x0, #20]
  0xb9001803, -- str w3, [x0, #24]
  0xb9001c04, -- str w4, [x0, #28]
  0xd65f03c0  -- ret
]

/-- Execute a straight-line sequence of 32-bit AArch64 machine words under `Janus.Arm64.step`. -/
def arm64RunWords : List Nat → Janus.Arm64.State → Except Janus.Arm64.Fault Janus.Arm64.State
  | [], s => .ok s
  | w :: ws, s =>
    match Janus.Arm64.step w s with
    | .error e => .error e
    | .ok s' => arm64RunWords ws s'

private theorem revContainers_1_lt {cb x : Nat} (hx : x < 256 ^ cb) :
    Janus.Arm64.revContainersNat cb 1 x = Janus.Arm64.revBytesNat cb x := by
  simp [Janus.Arm64.revContainersNat, Nat.mod_eq_of_lt hx]

private theorem arm64_step_rev32 {w reg : Nat} (s : Janus.Arm64.State) (v : BitVec 32)
    (hd : Janus.Arm64.decode w = some (.rev false 2 reg reg))
    (hr : reg ≠ 31)
    (hreg : (s.regs reg).setWidth 32 = v) :
    Janus.Arm64.step w s =
      .ok ((s.setX reg (AwslcSlhDsaX86.bswap32 v)).next) := by
  rw [Janus.Arm64.step_of_decode hd]
  have hlt : v.toNat < 256 ^ 4 := by have := v.isLt; omega
  simp only [Janus.Arm64.exec, Bool.false_eq_true, ite_false, Janus.Arm64.execRev,
    Janus.Arm64.State.getX, Janus.Arm64.State.readZR, hr, hreg, AwslcSlhDsaX86.bswap32,
    show 2 ^ 2 = 4 from rfl, show 32 / 8 / 4 = 1 from rfl, revContainers_1_lt hlt]

private theorem arm64_step_rev64 {w reg : Nat} (s : Janus.Arm64.State) (v : BitVec 64)
    (hd : Janus.Arm64.decode w = some (.rev true 3 reg reg))
    (hr : reg ≠ 31)
    (hreg : s.regs reg = v) :
    Janus.Arm64.step w s =
      .ok ((s.setX reg (AwslcSlhDsaX86.bswap64 v)).next) := by
  rw [Janus.Arm64.step_of_decode hd]
  have hlt : v.toNat < 256 ^ 8 := by have := v.isLt; omega
  simp only [Janus.Arm64.exec, ite_true, Janus.Arm64.execRev, Janus.Arm64.State.getX,
    Janus.Arm64.State.readZR, hr, ite_false, hreg, BitVec.setWidth_eq,
    AwslcSlhDsaX86.bswap64, show 2 ^ 3 = 8 from rfl, show 64 / 8 / 8 = 1 from rfl,
    revContainers_1_lt hlt]

private theorem arm64_addr_add {P disp : Nat} (hPd : P + disp < 2 ^ 64) :
    (BitVec.ofNat 64 P + BitVec.ofNat 64 disp).toNat = P + disp := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show P < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show disp < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hPd]

private theorem arm64_step_str32 {w imm12 rt : Nat} (s : Janus.Arm64.State) {P : Nat} (v : BitVec 32)
    (hd : Janus.Arm64.decode w = some (.ldstUImm 2 0 imm12 0 rt))
    (hP : s.regs 0 = BitVec.ofNat 64 P)
    (hPd : P + imm12 * 4 < 2 ^ 64)
    (hval : (s.readZR rt).setWidth 32 = v)
    (hacc_r : s.mem.accessible (P + imm12 * 4) 4 false = true)
    (hacc_w : s.mem.accessible (P + imm12 * 4) 4 true = true) :
    Janus.Arm64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + imm12 * 4) 4 v.toNat }.next) := by
  rw [Janus.Arm64.step_of_decode hd]
  have hto : (s.readZR rt).toNat % 2 ^ 32 = v.toNat := by
    have := congrArg BitVec.toNat hval
    simpa [BitVec.toNat_setWidth] using this
  have haddr : (BitVec.ofNat 64 P + BitVec.ofNat 64 (imm12 * 4)).toNat = P + imm12 * 4 :=
    arm64_addr_add hPd
  have hwr : s.mem.writeLE (P + imm12 * 4) 4 (s.readZR rt).toNat =
      s.mem.writeLE (P + imm12 * 4) 4 v.toNat := by
    have hdiv : ∀ k < 4, (s.readZR rt).toNat / 256 ^ k % 256 = v.toNat / 256 ^ k % 256 := by
      intro k hk
      have h1 : (s.readZR rt).toNat % 2 ^ 32 = v.toNat := hto
      have : ((s.readZR rt).toNat % 2 ^ 32) / 256 ^ k % 256 = (s.readZR rt).toNat / 256 ^ k % 256 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
      rw [← this, h1]
    simp only [Memory.writeLE]
    congr 1; funext a
    split
    · rename_i ha
      have hk : a - (P + imm12 * 4) < 4 := by omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact hdiv (a - (P + imm12 * 4)) hk
    · rfl
  simp only [Janus.Arm64.exec, Janus.Arm64.memIndexed, Janus.Arm64.memSingle,
    Janus.Arm64.baseAddr, Janus.Arm64.State.readSP, Janus.Arm64.store,
    hP, haddr, hacc_r, hacc_w, Bool.false_eq_true, ite_true, ite_false,
    show 2 ^ 2 = 4 from rfl, show imm12 * 2 ^ 2 = imm12 * 4 from rfl,
    show (0 : Nat) ≠ 31 from by decide, hwr]

private theorem arm64_step_str64 {w imm12 rt : Nat} (s : Janus.Arm64.State) {P : Nat} (v : BitVec 64)
    (hd : Janus.Arm64.decode w = some (.ldstUImm 3 0 imm12 0 rt))
    (hP : s.regs 0 = BitVec.ofNat 64 P)
    (hPd : P + imm12 * 8 < 2 ^ 64)
    (hval : s.readZR rt = v)
    (hacc_r : s.mem.accessible (P + imm12 * 8) 8 false = true)
    (hacc_w : s.mem.accessible (P + imm12 * 8) 8 true = true) :
    Janus.Arm64.step w s =
      .ok ({ s with mem := s.mem.writeLE (P + imm12 * 8) 8 v.toNat }.next) := by
  rw [Janus.Arm64.step_of_decode hd]
  have haddr : (BitVec.ofNat 64 P + BitVec.ofNat 64 (imm12 * 8)).toNat = P + imm12 * 8 :=
    arm64_addr_add hPd
  simp only [Janus.Arm64.exec, Janus.Arm64.memIndexed, Janus.Arm64.memSingle,
    Janus.Arm64.baseAddr, Janus.Arm64.State.readSP, Janus.Arm64.store,
    hP, hval, haddr, hacc_r, hacc_w, Bool.false_eq_true, ite_true, ite_false,
    show 2 ^ 3 = 8 from rfl, show imm12 * 2 ^ 3 = imm12 * 8 from rfl,
    show (0 : Nat) ≠ 31 from by decide]

private theorem arm64_step_movz32 {w hw imm16 rd : Nat} (s : Janus.Arm64.State)
    (hd : Janus.Arm64.decode w = some (.moveWide false .movz hw imm16 rd)) :
    Janus.Arm64.step w s =
      .ok ((s.setX rd (BitVec.ofNat 32 imm16 <<< (hw * 16))).next) := by
  rw [Janus.Arm64.step_of_decode hd]
  simp only [Janus.Arm64.exec, Bool.false_eq_true, ite_false, Janus.Arm64.execMoveWide]

private theorem arm64_step_ret0 (s : Janus.Arm64.State)
    (hlr : s.regs 30 = BitVec.ofNat 64 0) :
    Janus.Arm64.step 0xd65f03c0 s = .ok { s with pc := BitVec.ofNat 64 0 } := by
  have hd : Janus.Arm64.decode 0xd65f03c0 = some (.ret 30) := by decide
  rw [Janus.Arm64.step_of_decode hd]
  simp only [Janus.Arm64.exec, Janus.Arm64.branchReg, Janus.Arm64.State.readZR, hlr,
    show (30 : Nat) ≠ 31 from by decide, ite_false,
    show (BitVec.ofNat 64 0).toNat % 4 = 0 from rfl,
    show ¬ ((BitVec.ofNat 64 0).toNat ≥ 2 ^ 56) from by decide, ite_true, ite_false]

private theorem setX_regs_ne {N : Nat} (s : Janus.Arm64.State) (r i : Nat) (v : BitVec N)
    (hne : i ≠ r) : (s.setX r v).regs i = s.regs i := by
  unfold Janus.Arm64.State.setX Janus.Arm64.State.writeZR
  split <;> simp [hne]

private theorem setX_regs_eq {N : Nat} (s : Janus.Arm64.State) (r : Nat) (v : BitVec N) :
    (s.setX r v).regs r = if r = 31 then s.regs r else v.setWidth 64 := by
  unfold Janus.Arm64.State.setX Janus.Arm64.State.writeZR
  split <;> simp [*]

/-! ### 2. AArch64 functional correctness theorems -/

/-- **AArch64 `slhdsa_adrs_wots` correctness under `Janus.Arm64`:**
writes the exact same 32-byte `adrsWotsMem` as x86-64 AWS-LC and RustCrypto ELFs. -/
theorem arm64_adrs_wots_correct (s0 : Janus.Arm64.State) (P : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp chain hash : BitVec 32)
    (hP : s0.regs 0 = BitVec.ofNat 64 P)
    (hlayer : (s0.regs 1).truncate 32 = layer)
    (htree : s0.regs 2 = tree)
    (hkp : (s0.regs 3).truncate 32 = kp)
    (hchain : (s0.regs 4).truncate 32 = chain)
    (hhash : (s0.regs 5).truncate 32 = hash)
    (hlr : s0.regs 30 = BitVec.ofNat 64 0)
    (hPacc : s0.mem.accessible P 32 true = true) :
    ∃ sf, arm64RunWords arm64_adrs_wots_words s0 = .ok sf ∧
      sf.mem = AwslcSlhDsaX86.adrsWotsMem s0.mem P layer tree kp chain hash ∧
      sf.pc = BitVec.ofNat 64 0 := by
  have hPb : P + 32 ≤ 2 ^ 48 := by
    simp only [Memory.accessible, Bool.and_eq_true, List.any_eq_true] at hPacc
    rcases hPacc.1 with ⟨r, _, hr⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    omega
  have hs0 := arm64_step_rev32 s0 layer (by decide : Janus.Arm64.decode 0x5ac00821 = some (.rev false 2 1 1)) (by decide)
    (by simpa [BitVec.truncate_eq_setWidth] using hlayer)
  let s1 := (s0.setX 1 (AwslcSlhDsaX86.bswap32 layer)).next
  have hs1 := arm64_step_rev64 s1 tree (by decide : Janus.Arm64.decode 0xdac00c42 = some (.rev true 3 2 2)) (by decide)
    (by simp only [s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 1), htree])
  let s2 := (s1.setX 2 (AwslcSlhDsaX86.bswap64 tree)).next
  have hs2 := arm64_step_rev32 s2 kp (by decide : Janus.Arm64.decode 0x5ac00863 = some (.rev false 2 3 3)) (by decide)
    (by simp only [s2, s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 2),
          setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 1), ← BitVec.truncate_eq_setWidth, hkp])
  let s3 := (s2.setX 3 (AwslcSlhDsaX86.bswap32 kp)).next
  have hs3 := arm64_step_rev32 s3 chain (by decide : Janus.Arm64.decode 0x5ac00884 = some (.rev false 2 4 4)) (by decide)
    (by simp only [s3, s2, s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 3),
          setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 2), setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 1),
          ← BitVec.truncate_eq_setWidth, hchain])
  let s4 := (s3.setX 4 (AwslcSlhDsaX86.bswap32 chain)).next
  have hs4 := arm64_step_rev32 s4 hash (by decide : Janus.Arm64.decode 0x5ac008a5 = some (.rev false 2 5 5)) (by decide)
    (by simp only [s4, s3, s2, s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (5 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (5 : Nat) ≠ 3), setX_regs_ne _ _ _ _ (by decide : (5 : Nat) ≠ 2),
          setX_regs_ne _ _ _ _ (by decide : (5 : Nat) ≠ 1), ← BitVec.truncate_eq_setWidth, hhash])
  let s5 := (s4.setX 5 (AwslcSlhDsaX86.bswap32 hash)).next
  have hm5 : s5.mem = s0.mem := rfl
  have hP5 : s5.regs 0 = BitVec.ofNat 64 P := by
    simp only [s5, s4, s3, s2, s1, Janus.Arm64.State.next,
      setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 5), setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 4),
      setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 3), setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 2),
      setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 1), hP]
  have hs5 := arm64_step_str32 s5 (AwslcSlhDsaX86.bswap32 layer) (by decide : Janus.Arm64.decode 0xb9000001 = some (.ldstUImm 2 0 0 0 1))
    hP5 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (1 : Nat) ≠ 31 from by decide, ite_false,
          s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 5), setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 3), setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 2),
          setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s6 := ({ s5 with mem := s5.mem.writeLE (P + 0 * 4) 4 (AwslcSlhDsaX86.bswap32 layer).toNat }).next
  have hs6 := arm64_step_str32 s6 (0 : BitVec 32) (by decide : Janus.Arm64.decode 0xb900041f = some (.ldstUImm 2 0 1 0 31))
    hP5 (by omega) (by simp [Janus.Arm64.State.readZR])
    (by simp only [s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s7 := ({ s6 with mem := s6.mem.writeLE (P + 1 * 4) 4 (0 : BitVec 32).toNat }).next
  have hs7 := arm64_step_str64 s7 (AwslcSlhDsaX86.bswap64 tree) (by decide : Janus.Arm64.decode 0xf9000402 = some (.ldstUImm 3 0 1 0 2))
    hP5 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (2 : Nat) ≠ 31 from by decide, ite_false,
          s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 5), setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 3), setX_regs_eq, BitVec.setWidth_eq])
    (by simp only [s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s8 := ({ s7 with mem := s7.mem.writeLE (P + 1 * 8) 8 (AwslcSlhDsaX86.bswap64 tree).toNat }).next
  have hs8 := arm64_step_str32 s8 (0 : BitVec 32) (by decide : Janus.Arm64.decode 0xb900101f = some (.ldstUImm 2 0 4 0 31))
    hP5 (by omega) (by simp [Janus.Arm64.State.readZR])
    (by simp only [s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s9 := ({ s8 with mem := s8.mem.writeLE (P + 4 * 4) 4 (0 : BitVec 32).toNat }).next
  have hs9 := arm64_step_str32 s9 (AwslcSlhDsaX86.bswap32 kp) (by decide : Janus.Arm64.decode 0xb9001403 = some (.ldstUImm 2 0 5 0 3))
    hP5 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (3 : Nat) ≠ 31 from by decide, ite_false,
          s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 5), setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 4),
          setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s10 := ({ s9 with mem := s9.mem.writeLE (P + 5 * 4) 4 (AwslcSlhDsaX86.bswap32 kp).toNat }).next
  have hs10 := arm64_step_str32 s10 (AwslcSlhDsaX86.bswap32 chain) (by decide : Janus.Arm64.decode 0xb9001804 = some (.ldstUImm 2 0 6 0 4))
    hP5 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (4 : Nat) ≠ 31 from by decide, ite_false,
          s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 5), setX_regs_eq,
          AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s10, s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s10, s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s11 := ({ s10 with mem := s10.mem.writeLE (P + 6 * 4) 4 (AwslcSlhDsaX86.bswap32 chain).toNat }).next
  have hs11 := arm64_step_str32 s11 (AwslcSlhDsaX86.bswap32 hash) (by decide : Janus.Arm64.decode 0xb9001c05 = some (.ldstUImm 2 0 7 0 5))
    hP5 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (5 : Nat) ≠ 31 from by decide, ite_false,
          s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s11, s10, s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s11, s10, s9, s8, s7, s6, Janus.Arm64.State.next, accessible_writeLE, hm5]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s12 := ({ s11 with mem := s11.mem.writeLE (P + 7 * 4) 4 (AwslcSlhDsaX86.bswap32 hash).toNat }).next
  have hs12 := arm64_step_ret0 s12
    (by simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 5), setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 3), setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 2),
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 1), hlr])
  refine ⟨{ s12 with pc := BitVec.ofNat 64 0 }, ?_, rfl, rfl⟩
  simp only [arm64_adrs_wots_words, arm64RunWords]
  rw [hs0]; dsimp only
  rw [hs1]; dsimp only
  rw [hs2]; dsimp only
  rw [hs3]; dsimp only
  rw [hs4]; dsimp only
  rw [hs5]; dsimp only
  rw [hs6]; dsimp only
  rw [hs7]; dsimp only
  rw [hs8]; dsimp only
  rw [hs9]; dsimp only
  rw [hs10]; dsimp only
  rw [hs11]; dsimp only
  rw [hs12]

/-- **AArch64 `slhdsa_adrs_fors` correctness under `Janus.Arm64`:**
writes the exact same 32-byte `adrsForsMem` as x86-64 AWS-LC and RustCrypto ELFs. -/
theorem arm64_adrs_fors_correct (s0 : Janus.Arm64.State) (P : Nat)
    (tree : BitVec 64) (kp height index : BitVec 32)
    (hP : s0.regs 0 = BitVec.ofNat 64 P)
    (htree : s0.regs 1 = tree)
    (hkp : (s0.regs 2).truncate 32 = kp)
    (hheight : (s0.regs 3).truncate 32 = height)
    (hindex : (s0.regs 4).truncate 32 = index)
    (hlr : s0.regs 30 = BitVec.ofNat 64 0)
    (hPacc : s0.mem.accessible P 32 true = true) :
    ∃ sf, arm64RunWords arm64_adrs_fors_words s0 = .ok sf ∧
      sf.mem = AwslcSlhDsaX86.adrsForsMem s0.mem P tree kp height index ∧
      sf.pc = BitVec.ofNat 64 0 := by
  have hPb : P + 32 ≤ 2 ^ 48 := by
    simp only [Memory.accessible, Bool.and_eq_true, List.any_eq_true] at hPacc
    rcases hPacc.1 with ⟨r, _, hr⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    omega
  have hs0 := arm64_step_rev64 s0 tree (by decide : Janus.Arm64.decode 0xdac00c21 = some (.rev true 3 1 1)) (by decide) htree
  let s1 := (s0.setX 1 (AwslcSlhDsaX86.bswap64 tree)).next
  have hs1 := arm64_step_rev32 s1 kp (by decide : Janus.Arm64.decode 0x5ac00842 = some (.rev false 2 2 2)) (by decide)
    (by simp only [s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 1),
          ← BitVec.truncate_eq_setWidth, hkp])
  let s2 := (s1.setX 2 (AwslcSlhDsaX86.bswap32 kp)).next
  have hs2 := arm64_step_rev32 s2 height (by decide : Janus.Arm64.decode 0x5ac00863 = some (.rev false 2 3 3)) (by decide)
    (by simp only [s2, s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 2),
          setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 1), ← BitVec.truncate_eq_setWidth, hheight])
  let s3 := (s2.setX 3 (AwslcSlhDsaX86.bswap32 height)).next
  have hs3 := arm64_step_rev32 s3 index (by decide : Janus.Arm64.decode 0x5ac00884 = some (.rev false 2 4 4)) (by decide)
    (by simp only [s3, s2, s1, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 3),
          setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 2), setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 1),
          ← BitVec.truncate_eq_setWidth, hindex])
  let s4 := (s3.setX 4 (AwslcSlhDsaX86.bswap32 index)).next
  have hm4 : s4.mem = s0.mem := rfl
  have hP4 : s4.regs 0 = BitVec.ofNat 64 P := by
    simp only [s4, s3, s2, s1, Janus.Arm64.State.next,
      setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 4), setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 3),
      setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 2), setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 1), hP]
  have hs4 := arm64_step_str64 s4 (0 : BitVec 64) (by decide : Janus.Arm64.decode 0xf900001f = some (.ldstUImm 3 0 0 0 31))
    hP4 (by omega) (by simp [Janus.Arm64.State.readZR])
    (accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s5 := ({ s4 with mem := s4.mem.writeLE (P + 0 * 8) 8 (0 : BitVec 64).toNat }).next
  have hs5 := arm64_step_str64 s5 (AwslcSlhDsaX86.bswap64 tree) (by decide : Janus.Arm64.decode 0xf9000401 = some (.ldstUImm 3 0 1 0 1))
    hP4 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (1 : Nat) ≠ 31 from by decide, ite_false,
          s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 4), setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 3),
          setX_regs_ne _ _ _ _ (by decide : (1 : Nat) ≠ 2), setX_regs_eq, BitVec.setWidth_eq])
    (by simp only [s5, Janus.Arm64.State.next, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s5, Janus.Arm64.State.next, accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s6 := ({ s5 with mem := s5.mem.writeLE (P + 1 * 8) 8 (AwslcSlhDsaX86.bswap64 tree).toNat }).next
  have hs6 := arm64_step_movz32 s6 (by decide : Janus.Arm64.decode 0x52a06009 = some (.moveWide false .movz 1 768 9))
  let s7 := (s6.setX 9 (BitVec.ofNat 32 768 <<< (1 * 16))).next
  have hP7 : s7.regs 0 = BitVec.ofNat 64 P := by
    simp only [s7, s6, s5, Janus.Arm64.State.next, setX_regs_ne _ _ _ _ (by decide : (0 : Nat) ≠ 9), hP4]
  have hs7 := arm64_step_str32 s7 (BitVec.ofNat 32 50331648) (by decide : Janus.Arm64.decode 0xb9001009 = some (.ldstUImm 2 0 4 0 9))
    hP7 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (9 : Nat) ≠ 31 from by decide, ite_false,
          s7, Janus.Arm64.State.next, setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64]; rfl)
    (by simp only [s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s8 := ({ s7 with mem := s7.mem.writeLE (P + 4 * 4) 4 (BitVec.ofNat 32 50331648).toNat }).next
  have hs8 := arm64_step_str32 s8 (AwslcSlhDsaX86.bswap32 kp) (by decide : Janus.Arm64.decode 0xb9001402 = some (.ldstUImm 2 0 5 0 2))
    hP7 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (2 : Nat) ≠ 31 from by decide, ite_false,
          s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 9), setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (2 : Nat) ≠ 3), setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s9 := ({ s8 with mem := s8.mem.writeLE (P + 5 * 4) 4 (AwslcSlhDsaX86.bswap32 kp).toNat }).next
  have hs9 := arm64_step_str32 s9 (AwslcSlhDsaX86.bswap32 height) (by decide : Janus.Arm64.decode 0xb9001803 = some (.ldstUImm 2 0 6 0 3))
    hP7 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (3 : Nat) ≠ 31 from by decide, ite_false,
          s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 9), setX_regs_ne _ _ _ _ (by decide : (3 : Nat) ≠ 4),
          setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s9, s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s9, s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s10 := ({ s9 with mem := s9.mem.writeLE (P + 6 * 4) 4 (AwslcSlhDsaX86.bswap32 height).toNat }).next
  have hs10 := arm64_step_str32 s10 (AwslcSlhDsaX86.bswap32 index) (by decide : Janus.Arm64.decode 0xb9001c04 = some (.ldstUImm 2 0 7 0 4))
    hP7 (by omega)
    (by simp only [Janus.Arm64.State.readZR, show (4 : Nat) ≠ 31 from by decide, ite_false,
          s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (4 : Nat) ≠ 9), setX_regs_eq, AwslcSlhDsaX86.setWidth_32_setWidth_64])
    (by simp only [s10, s9, s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega))
    (by simp only [s10, s9, s8, s7, s6, s5, Janus.Arm64.State.next, Janus.Arm64.State.setX, Janus.Arm64.State.writeZR,
          accessible_writeLE, hm4]; exact accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega))
  let s11 := ({ s10 with mem := s10.mem.writeLE (P + 7 * 4) 4 (AwslcSlhDsaX86.bswap32 index).toNat }).next
  have hs11 := arm64_step_ret0 s11
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Janus.Arm64.State.next,
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 9), setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 4),
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 3), setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 2),
          setX_regs_ne _ _ _ _ (by decide : (30 : Nat) ≠ 1), hlr])
  refine ⟨{ s11 with pc := BitVec.ofNat 64 0 }, ?_, rfl, rfl⟩
  simp only [arm64_adrs_fors_words, arm64RunWords]
  rw [hs0]; dsimp only
  rw [hs1]; dsimp only
  rw [hs2]; dsimp only
  rw [hs3]; dsimp only
  rw [hs4]; dsimp only
  rw [hs5]; dsimp only
  rw [hs6]; dsimp only
  rw [hs7]; dsimp only
  rw [hs8]; dsimp only
  rw [hs9]; dsimp only
  rw [hs10]; dsimp only
  rw [hs11]

/-! ### 3. Direct Cross-Architecture Binary Equivalence (x86-64 ↔ AArch64) -/

/-- **Cross-Arch Binary Equivalence 1: SLH-DSA WOTS+ ADRS (x86-64 AWS-LC == x86-64 RustCrypto == AArch64).** -/
theorem slhdsa_adrs_wots_x86_eq_arm64
    (s_aws s_rc : Janus.Amd64.State) (s_arm : Janus.Arm64.State)
    (P SP : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp chain hash : BitVec 32)
    (hmem_rc : s_rc.mem = s_aws.mem) (hmem_arm : s_arm.mem = s_aws.mem)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 AwslcSlhDsaX86.base_aws_wots)
    (hrip_rc  : s_rc.rip  = BitVec.ofNat 64 AwslcSlhDsaX86.base_rc_wots)
    (hP_aws : s_aws.regs 7 = BitVec.ofNat 64 P) (hP_rc : s_rc.regs 7 = BitVec.ofNat 64 P)
    (hP_arm : s_arm.regs 0 = BitVec.ofNat 64 P)
    (hlayer_aws : (s_aws.regs 6).truncate 32 = layer) (hlayer_rc : (s_rc.regs 6).truncate 32 = layer)
    (hlayer_arm : (s_arm.regs 1).truncate 32 = layer)
    (htree_aws : s_aws.regs 2 = tree) (htree_rc : s_rc.regs 2 = tree) (htree_arm : s_arm.regs 2 = tree)
    (hkp_aws : (s_aws.regs 1).truncate 32 = kp) (hkp_rc : (s_rc.regs 1).truncate 32 = kp)
    (hkp_arm : (s_arm.regs 3).truncate 32 = kp)
    (hchain_aws : (s_aws.regs 8).truncate 32 = chain) (hchain_rc : (s_rc.regs 8).truncate 32 = chain)
    (hchain_arm : (s_arm.regs 4).truncate 32 = chain)
    (hhash_aws : (s_aws.regs 9).truncate 32 = hash) (hhash_rc : (s_rc.regs 9).truncate 32 = hash)
    (hhash_arm : (s_arm.regs 5).truncate 32 = hash)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP) (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP)
    (hlr_arm : s_arm.regs 30 = BitVec.ofNat 64 0)
    (hPacc : s_aws.mem.accessible P 32 true = true)
    (hSPacc : s_aws.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s_aws.mem.readLE SP 8 = 0) :
    ∃ sf_aws sf_rc sf_arm,
      AwslcSlhDsaX86.awsProgram.run 14 s_aws = .ok (.returned sf_aws) ∧
      AwslcSlhDsaX86.rcProgram.run 14 s_rc = .ok (.returned sf_rc) ∧
      arm64RunWords arm64_adrs_wots_words s_arm = .ok sf_arm ∧
      sf_aws.mem = sf_rc.mem ∧ sf_aws.mem = sf_arm.mem := by
  obtain ⟨sf_aws, h_aws, hm_aws, _⟩ :=
    AwslcSlhDsaX86.aws_adrs_wots_correct s_aws P SP layer tree kp chain hash
      hrip_aws hP_aws hlayer_aws htree_aws hkp_aws hchain_aws hhash_aws hSP_aws hPacc hSPacc hdisj hra
  obtain ⟨sf_rc, h_rc, hm_rc, _⟩ :=
    AwslcSlhDsaX86.rc_adrs_wots_correct s_rc P SP layer tree kp chain hash
      hrip_rc hP_rc hlayer_rc htree_rc hkp_rc hchain_rc hhash_rc hSP_rc
      (hmem_rc ▸ hPacc) (hmem_rc ▸ hSPacc) hdisj (hmem_rc ▸ hra)
  obtain ⟨sf_arm, h_arm, hm_arm, _⟩ :=
    arm64_adrs_wots_correct s_arm P layer tree kp chain hash
      hP_arm hlayer_arm htree_arm hkp_arm hchain_arm hhash_arm hlr_arm (hmem_arm ▸ hPacc)
  exact ⟨sf_aws, sf_rc, sf_arm, h_aws, h_rc, h_arm,
    by rw [hm_aws, hm_rc, hmem_rc], by rw [hm_aws, hm_arm, hmem_arm]⟩

/-- **Cross-Arch Binary Equivalence 2: SLH-DSA FORS ADRS (x86-64 AWS-LC == x86-64 RustCrypto == AArch64).** -/
theorem slhdsa_adrs_fors_x86_eq_arm64
    (s_aws s_rc : Janus.Amd64.State) (s_arm : Janus.Arm64.State)
    (P SP : Nat) (tree : BitVec 64) (kp height index : BitVec 32)
    (hmem_rc : s_rc.mem = s_aws.mem) (hmem_arm : s_arm.mem = s_aws.mem)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 AwslcSlhDsaX86.base_aws_fors)
    (hrip_rc  : s_rc.rip  = BitVec.ofNat 64 AwslcSlhDsaX86.base_rc_fors)
    (hP_aws : s_aws.regs 7 = BitVec.ofNat 64 P) (hP_rc : s_rc.regs 7 = BitVec.ofNat 64 P)
    (hP_arm : s_arm.regs 0 = BitVec.ofNat 64 P)
    (htree_aws : s_aws.regs 6 = tree) (htree_rc : s_rc.regs 6 = tree) (htree_arm : s_arm.regs 1 = tree)
    (hkp_aws : (s_aws.regs 2).truncate 32 = kp) (hkp_rc : (s_rc.regs 2).truncate 32 = kp)
    (hkp_arm : (s_arm.regs 2).truncate 32 = kp)
    (hheight_aws : (s_aws.regs 1).truncate 32 = height) (hheight_rc : (s_rc.regs 1).truncate 32 = height)
    (hheight_arm : (s_arm.regs 3).truncate 32 = height)
    (hindex_aws : (s_aws.regs 8).truncate 32 = index) (hindex_rc : (s_rc.regs 8).truncate 32 = index)
    (hindex_arm : (s_arm.regs 4).truncate 32 = index)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP) (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP)
    (hlr_arm : s_arm.regs 30 = BitVec.ofNat 64 0)
    (hPacc : s_aws.mem.accessible P 32 true = true)
    (hSPacc : s_aws.mem.accessible SP 8 false = true)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s_aws.mem.readLE SP 8 = 0) :
    ∃ sf_aws sf_rc sf_arm,
      AwslcSlhDsaX86.awsProgram.run 12 s_aws = .ok (.returned sf_aws) ∧
      AwslcSlhDsaX86.rcProgram.run 12 s_rc = .ok (.returned sf_rc) ∧
      arm64RunWords arm64_adrs_fors_words s_arm = .ok sf_arm ∧
      sf_aws.mem = sf_rc.mem ∧ sf_aws.mem = sf_arm.mem := by
  obtain ⟨sf_aws, h_aws, hm_aws, _⟩ :=
    AwslcSlhDsaX86.aws_adrs_fors_correct s_aws P SP tree kp height index
      hrip_aws hP_aws htree_aws hkp_aws hheight_aws hindex_aws hSP_aws hPacc hSPacc hdisj hra
  obtain ⟨sf_rc, h_rc, hm_rc, _⟩ :=
    AwslcSlhDsaX86.rc_adrs_fors_correct s_rc P SP tree kp height index
      hrip_rc hP_rc htree_rc hkp_rc hheight_rc hindex_rc hSP_rc
      (hmem_rc ▸ hPacc) (hmem_rc ▸ hSPacc) hdisj (hmem_rc ▸ hra)
  obtain ⟨sf_arm, h_arm, hm_arm, _⟩ :=
    arm64_adrs_fors_correct s_arm P tree kp height index
      hP_arm htree_arm hkp_arm hheight_arm hindex_arm hlr_arm (hmem_arm ▸ hPacc)
  exact ⟨sf_aws, sf_rc, sf_arm, h_aws, h_rc, h_arm,
    by rw [hm_aws, hm_rc, hmem_rc], by rw [hm_aws, hm_arm, hmem_arm]⟩

end AwslcSlhDsaX86.CrossArchEquiv
