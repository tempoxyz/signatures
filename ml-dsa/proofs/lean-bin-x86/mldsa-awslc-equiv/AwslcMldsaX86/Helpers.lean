/-
Fetch, step, and bitvector-equivalence helpers for AwslcMldsaX86.
-/
import AwslcMldsaX86.Code
import AwslcMldsaX86.Decodes
import MldsaX86.Spec
import MldsaX86.Helpers
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace AwslcMldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

theorem stub_none (a : Nat) : program.stubAt a = none := rfl

theorem fetch_butterfly {off : Nat} (hoff : off < codeLen_butterfly) :
    program.fetch (base_butterfly + off) = some (window_butterfly off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, codeLen_butterfly, window_butterfly] at hoff ⊢
  have hlen : code_butterfly.length = 61 := by decide
  have hle : 0x401000 ≤ 0x401000 + off := Nat.le_add_right _ _
  have hlt : 0x401000 + off < 0x401000 + code_butterfly.length := by omega
  simp [hle, hlt]

theorem fetch_highBits44 {off : Nat} (hoff : off < codeLen_highBits44) :
    program.fetch (base_highBits44 + off) = some (window_highBits44 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44,
    codeLen_highBits44, window_highBits44] at hoff ⊢
  have hlen0 : code_butterfly.length = 61 := by decide
  have hlen1 : code_highBits44.length = 35 := by decide
  have hmiss0 : ¬(0x401000 ≤ 0x401040 + off ∧ 0x401040 + off < 0x401000 + code_butterfly.length) := by omega
  have hle : 0x401040 ≤ 0x401040 + off := Nat.le_add_right _ _
  have hlt : 0x401040 + off < 0x401040 + code_highBits44.length := by omega
  simp [hmiss0, hle, hlt]

theorem fetch_highBits6587 {off : Nat} (hoff : off < codeLen_highBits6587) :
    program.fetch (base_highBits6587 + off) = some (window_highBits6587 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44,
    base_highBits6587, codeLen_highBits6587, window_highBits6587] at hoff ⊢
  have hlen0 : code_butterfly.length = 61 := by decide
  have hlen1 : code_highBits44.length = 35 := by decide
  have hlen2 : code_highBits6587.length = 25 := by decide
  have hmiss0 : ¬(0x401000 ≤ 0x401070 + off ∧ 0x401070 + off < 0x401000 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x401040 ≤ 0x401070 + off ∧ 0x401070 + off < 0x401040 + code_highBits44.length) := by omega
  have hle : 0x401070 ≤ 0x401070 + off := Nat.le_add_right _ _
  have hlt : 0x401070 + off < 0x401070 + code_highBits6587.length := by omega
  simp [hmiss0, hmiss1, hle, hlt]

theorem rip_toNat_gen {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha

theorem run_step_reg_flags {n b off len dst : Nat} {s : State} {val : BitVec 64} {f : Flags}
    {w : List Nat}
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok (((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧ s'.flags = f ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))),
    ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb]; exact hne)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

theorem run_step_reg_noflags {n b off len dst : Nat} {s : State} {val : BitVec 64}
    {w : List Nat}
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ((s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧ s'.flags = s.flags ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨(s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))),
    ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb]; exact hne)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

theorem run_step_store {n b off len : Nat} {s : State} {m' : Memory}
    {w : List Nat}
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ({ s with mem := m' }.setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = m' ∧ s'.flags = s.flags ∧
      s'.regs = s.regs := by
  refine ⟨{ s with mem := m' }.setRip (BitVec.ofNat 64 (b + (off + len))),
    ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb]; exact hne)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

theorem run_ret_exit {b off SP : Nat} {s : State} {w : List Nat}
    (hne : b + off ≠ 0) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hdec : decode w = some (.ret 0, 1))
    (hrsp : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPbound : SP + 8 ≤ 2 ^ 48)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    program.run 2 s = .ok (.returned ((s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0))) := by
  have hstep : Janus.Amd64.step w s =
      .ok ((s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)) := by
    rw [MldsaX86.step_of_decode hdec]
    simp only [exec, load, branchTo, hrsp, rip_toNat_gen (by omega : SP < 2 ^ 64), hSPacc, hra,
      BitVec.ofNat_add_ofNat, Nat.add_zero]
    rfl
  rw [Program.run_succ_step
    (by rw [hrip, rip_toNat_gen hb]; exact hne)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep]
  exact Program.run_succ_exit (by rfl)

/-- Key algebraic equivalence between GCC's AWS-LC Montgomery reduction
(`imul 32 qinv; movslq; imul 64 (-q); add; sar 32`) and RustCrypto's LLVM Montgomery reduction
(`imul 64 (qinv << 32); sar 32; imul 64 (-q); add; shr 32`), unconditionally for all 64-bit `prod`. -/
theorem awslc_montgomery_eq_spec (prod : BitVec 64) :
    let t32 : BitVec 32 := prod.setWidth 32 * BitVec.ofNat 32 58728449
    let t64 : BitVec 64 := t32.signExtend 64
    (BitVec.sshiftRight (t64 * MldsaX86.negQ64 + prod) 32).truncate 32 =
      MldsaX86.montgomeryReduceSpec prod := by
  dsimp only [MldsaX86.montgomeryReduceSpec, MldsaX86.qinvShl32]
  have ht : (prod.setWidth 32 * BitVec.ofNat 32 58728449).signExtend 64 =
      BitVec.sshiftRight (BitVec.ofNat 64 0x0380200100000000 * prod) 32 := by
    have hmul : BitVec.ofNat 64 0x0380200100000000 * prod =
        ((prod.setWidth 32 * BitVec.ofNat 32 58728449).setWidth 64) <<< 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      change (58728449 * 2 ^ 32 * prod.toNat) % (2 ^ 32 * 2 ^ 32) =
        ((prod.toNat % 2 ^ 32 * 58728449) % 2 ^ 32 % (2 ^ 32 * 2 ^ 32) * 2 ^ 32) % (2 ^ 32 * 2 ^ 32)
      have hrearr : 58728449 * 2 ^ 32 * prod.toNat = (prod.toNat * 58728449) * 2 ^ 32 := by
        rw [Nat.mul_right_comm, Nat.mul_comm 58728449 prod.toNat]
      have hlt : (prod.toNat % 2 ^ 32 * 58728449) % 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      rw [hrearr, Nat.mod_eq_of_lt hlt, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      congr 1
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmul]
    ext i
    simp only [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft]
    by_cases hi : i < 32
    · have h1 : 32 + i < 64 := by omega
      have h2 : ¬(32 + i < 32) := by omega
      simp [hi, h1, h2, BitVec.getLsbD_eq_getElem]
    · have h1 : ¬(32 + i < 64) := by omega
      simp [hi, h1, BitVec.msb_eq_getLsbD_last]
  rw [ht]
  ext i
  have hlt : 32 + i < 64 := by omega
  have hi64 : i < 64 := by omega
  simp [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_sshiftRight,
    BitVec.getLsbD_eq_getElem, hlt, hi64]

/-- Key algebraic equivalence between GCC's AWS-LC branchless `high_bits_44`
(`r1 &&& ~~~((43 - r1) >>s 31)`) and RustCrypto's LLVM `cmovb` `highBits44Spec`,
unconditionally for all `x : BitVec 32`. -/
theorem awslc_highBits44_eq_spec (x : BitVec 32) :
    let a1 : BitVec 32 := (x + BitVec.ofNat 32 127) >>> 7
    let c : BitVec 32 := a1 * BitVec.ofNat 32 11275 + BitVec.ofNat 32 0x800000
    let r1 : BitVec 32 := c >>> 24
    r1 &&& ~~~(BitVec.sshiftRight (BitVec.ofNat 32 43 - r1) 31) = MldsaX86.highBits44Spec x := by
  dsimp only [MldsaX86.highBits44Spec]
  generalize ((x + BitVec.ofNat 32 127) >>> 7) * BitVec.ofNat 32 11275 + BitVec.ofNat 32 0x800000 = c
  let r1 : BitVec 32 := c >>> 24
  change r1 &&& ~~~(BitVec.sshiftRight (BitVec.ofNat 32 43 - r1) 31) =
    if c.toNat < 0x2c000000 then r1 else 0#32
  have hr1_toNat : r1.toNat = c.toNat / 2 ^ 24 := by
    simp [r1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hr1_lt : r1.toNat < 256 := by
    have := c.isLt; rw [hr1_toNat]; omega
  have hsub_msb : (BitVec.ofNat 32 43 - r1).msb = decide (¬(c.toNat < 0x2c000000)) := by
    rw [BitVec.msb_eq_decide]
    have hsub : (BitVec.ofNat 32 43 - r1).toNat =
        if r1.toNat ≤ 43 then 43 - r1.toNat else 2 ^ 32 + 43 - r1.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      split <;> omega
    rw [hsub]
    split <;> rename_i hle
    · have hlt : c.toNat < 0x2c000000 := by omega
      simp [hlt]; omega
    · have hge : ¬(c.toNat < 0x2c000000) := by omega
      simp [hge]; omega
  have hmask : BitVec.sshiftRight (BitVec.ofNat 32 43 - r1) 31 =
      if c.toNat < 0x2c000000 then 0#32 else BitVec.allOnes 32 := by
    ext i
    simp only [BitVec.getElem_sshiftRight]
    by_cases hlt : c.toNat < 0x2c000000
    · have hmsb : (BitVec.ofNat 32 43 - r1).msb = false := by rw [hsub_msb]; simp [hlt]
      simp only [hlt, ite_true, BitVec.getElem_zero]
      by_cases h0 : i = 0
      · subst h0
        simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] using hmsb
      · simp [show ¬(31 + i < 32) by omega, hmsb]
    · have hmsb : (BitVec.ofNat 32 43 - r1).msb = true := by rw [hsub_msb]; simp [hlt]
      simp only [hlt, ite_false, BitVec.getElem_allOnes]
      by_cases h0 : i = 0
      · subst h0
        simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] using hmsb
      · simp [show ¬(31 + i < 32) by omega, hmsb]
  rw [hmask]
  by_cases hlt : c.toNat < 0x2c000000
  · simp only [hlt, ite_true]
    rw [show ~~~(0#32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
  · simp [hlt]

end AwslcMldsaX86
