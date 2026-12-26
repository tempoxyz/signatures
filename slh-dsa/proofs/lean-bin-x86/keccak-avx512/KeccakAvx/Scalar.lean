/-
The scalar instructions outside the abstract runs: the block count (74..111), the loop
control (1108..1128) and the return (1171), each stepped against Janus exec.
-/
import KeccakAvx.Sound2

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem notExit {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) :
    (BitVec.ofNat 64 (base + pc)).toNat ≠ (program.withExit ret).exitAddr := by
  rw [rip_toNat hpc, Program.exitAddr_withExit]; unfold OutCode at hret; omega

theorem single_at {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) {s s' : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + pc)) (hst : Janus.Amd64.step (window pc) s = .ok s') :
    Program.Steps (program.withExit ret) s 1 s' :=
  Program.Steps.single (by rw [hrip]; exact notExit hret hpc) (stubAt_none ret _)
    (by rw [hrip, rip_toNat hpc]; exact fetch_at ret pc hpc) hst

theorem nextRip {pc len : Nat} (h : pc + len < codeLen) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 (base + pc)).toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (base + (pc + len)) := by
  rw [rip_toNat (by omega)]; congr 1; unfold base codeLen at *; omega

theorem decode_74 : decode (window 74) = some (.mov 64 (.reg 2) (.imm 17361641481138401521), 10) := by decide +kernel
theorem decode_84 : decode (window 84) = some (.mul1 false 64 (.reg 2), 3) := by decide +kernel
theorem decode_87 : decode (window 87) = some (.mov 64 (.reg 0) (.loc (.reg 2)), 3) := by decide +kernel
theorem decode_90 : decode (window 90) = some (.shift .shr 64 (.reg 0) (.imm 7), 4) := by decide +kernel
theorem decode_94 : decode (window 94) = some (.alu .and 64 (.reg 2) (.imm 18446744073709551488), 4) := by decide +kernel
theorem decode_98 : decode (window 98) = some (.lea 64 0 ⟨some 2, some 0, 3, 0, false, false⟩, 4) := by decide +kernel
theorem decode_102 : decode (window 102) = some (.test 64 (.reg 0) (.loc (.reg 0)), 3) := by decide +kernel
theorem decode_105 : decode (window 105) = some (.jcc 4 1023, 6) := by decide +kernel
theorem decode_111 : decode (window 111) = some (.alu .add 64 (.reg 0) (.loc (.reg 6)), 3) := by decide +kernel
theorem decode_1108 : decode (window 1108) = some (.alu .add 64 (.reg 2) (.imm 16), 4) := by decide +kernel
theorem decode_1112 : decode (window 1112) = some (.jcc 5 18446744073709550930, 6) := by decide +kernel
theorem decode_1118 : decode (window 1118) = some (.alu .add 64 (.reg 6) (.imm 136), 7) := by decide +kernel
theorem decode_1125 : decode (window 1125) = some (.alu .cmp 64 (.reg 6) (.loc (.reg 0)), 3) := by decide +kernel
theorem decode_1128 : decode (window 1128) = some (.jcc 5 18446744073709550834, 6) := by decide +kernel
theorem decode_1171 : decode (window 1171) = some (.ret 0, 1) := by decide +kernel

/-- Fields an instruction touching only registers, flags and rip leaves alone. -/
structure Same (s t : State) : Prop where
  xmm : t.xmm = s.xmm
  ymmHi : t.ymmHi = s.ymmHi
  zmmHi : t.zmmHi = s.zmmHi
  kreg : t.kreg = s.kreg
  mem : t.mem = s.mem

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {s t u : State} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.xmm.trans h1.xmm, h2.ymmHi.trans h1.ymmHi, h2.zmmHi.trans h1.zmmHi, h2.kreg.trans h1.kreg,
    h2.mem.trans h1.mem⟩
theorem Same.zmm {s t : State} (h : Same s t) (r : Nat) : t.zmm r = s.zmm r := by
  simp only [State.zmm, State.ymm, h.xmm, h.ymmHi, h.zmmHi]
theorem Same.kb {s t : State} (h : Same s t) (k j : Nat) : ExecEVEX.kb t k j = ExecEVEX.kb s k j := by
  simp only [ExecEVEX.kb, h.kreg]


abbrev K136 : Nat := 17361641481138401521

theorem st84 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 84)) : ∃ f,
    Janus.Amd64.step (window 84) s = .ok ((((s.setReg 0 (BitVec.ofNat 64 ((s.regs 0).toNat * (s.regs 2).toNat))).setReg 2
      (BitVec.ofNat 64 ((s.regs 0).toNat * (s.regs 2).toNat / 2 ^ 64))).setFlags f).setRip (BitVec.ofNat 64 (base + 87))) := by
  refine ⟨?f, ?_⟩
  rotate_left
  rw [step_of_decode decode_84]
  simp only [exec, execMul1, readLoc, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    nextRip (show 84 + 3 < codeLen by decide)]
  rfl

theorem st87 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 87)) :
    Janus.Amd64.step (window 87) s = .ok ((s.setReg 0 (s.regs 2)).setRip (BitVec.ofNat 64 (base + 90))) := by
  rw [step_of_decode decode_87]
  simp only [exec, readSrc, readLoc, writeLoc, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    nextRip (show 87 + 3 < codeLen by decide)]
  rfl

theorem st90 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 90)) : ∃ f,
    Janus.Amd64.step (window 90) s = .ok (((s.setReg 0 (s.regs 0 >>> 7)).setFlags f).setRip (BitVec.ofNat 64 (base + 94))) := by
  refine ⟨?f, ?_⟩
  rotate_left
  rw [step_of_decode decode_90]
  simp only [exec, execShift, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    nextRip (show 90 + 4 < codeLen by decide)]
  rfl

theorem st94 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 94)) : ∃ f,
    Janus.Amd64.step (window 94) s = .ok (((s.setReg 2 (s.regs 2 &&& BitVec.ofNat 64 18446744073709551488)).setFlags f).setRip (BitVec.ofNat 64 (base + 98))) := by
  refine ⟨?f, ?_⟩
  rotate_left
  rw [step_of_decode decode_94]
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    nextRip (show 94 + 4 < codeLen by decide)]
  rfl

theorem st98 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 98)) :
    Janus.Amd64.step (window 98) s = .ok ((s.setReg 0 (s.regs 2 + s.regs 0 <<< 3 + BitVec.ofNat 64 0)).setRip (BitVec.ofNat 64 (base + 102))) := by
  rw [step_of_decode decode_98]
  simp only [exec, ea, eaOff, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    nextRip (show 98 + 4 < codeLen by decide)]
  rfl

theorem st102 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 102)) :
    Janus.Amd64.step (window 102) s = .ok ((s.setFlags (logicFlags (s.regs 0 &&& s.regs 0))).setRip (BitVec.ofNat 64 (base + 105))) := by
  rw [step_of_decode decode_102]
  simp only [exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, hrip,
    nextRip (show 102 + 3 < codeLen by decide)]

theorem st111 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 111)) : ∃ f,
    Janus.Amd64.step (window 111) s = .ok (((s.setReg 0 (s.regs 0 + s.regs 6)).setFlags f).setRip (BitVec.ofNat 64 (base + 114))) := by
  refine ⟨?f, ?_⟩
  rotate_left
  rw [step_of_decode decode_111]
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg, BitVec.setWidth_eq, hrip,
    addFlags_false_fst, nextRip (show 111 + 3 < codeLen by decide)]
  rfl

/-- A conditional jump whose condition is defined. -/
theorem stJcc {pc len cc rel tgt : Nat} (hd : decode (window pc) = some (.jcc cc rel, len))
    (hpc : pc + len < codeLen) (ht : tgt < codeLen) (hrel : (base + (pc + len) + rel) % 2 ^ 64 = base + tgt)
    (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + pc)) (b : Bool) (hb : condition cc s.flags = some b) :
    Janus.Amd64.step (window pc) s = .ok (s.setRip (BitVec.ofNat 64 (base + if b then tgt else pc + len))) := by
  rw [step_of_decode hd]
  simp only [exec, hb, hrip, nextRip hpc]
  cases b
  · rfl
  · have h47 : base + tgt < 2 ^ 47 := by unfold base codeLen at *; omega
    simp only [ite_true, rip_toNat hpc, hrel, branchTo, rip_toNat ht, h47]

theorem andMask (x : BitVec 64) : x &&& BitVec.ofNat 64 18446744073709551488 = (x >>> 7) <<< 7 := by
  have hc : ∀ i (h : i < 64), (BitVec.ofNat 64 18446744073709551488)[i] = decide (7 ≤ i) := by
    decide +kernel
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, hc i hi]
  by_cases h7 : i < 7
  · simp [h7]
  · have e : 7 + (i - 7) = i := by omega
    simp [h7, e, BitVec.getLsbD_eq_getElem hi]; omega

theorem andMask_toNat (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551488).toNat = x.toNat / 128 * 128 := by
  rw [andMask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem magic136 (n : Nat) (h : n < 2 ^ 64) : n * K136 / 2 ^ 64 / 128 = n / 136 := by
  unfold K136; rw [Nat.div_div_eq_div_mul]
  apply Nat.div_eq_of_lt_le <;> omega

theorem prefix_val (x : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * K136 / 2 ^ 64) &&& BitVec.ofNat 64 18446744073709551488) +
      (BitVec.ofNat 64 (x.toNat * K136 / 2 ^ 64) >>> 7) <<< 3 + BitVec.ofNat 64 0 =
      BitVec.ofNat 64 (136 * (x.toNat / 136)) := by
  have hx := x.isLt
  have hm := magic136 x.toNat hx
  have hh : (BitVec.ofNat 64 (x.toNat * K136 / 2 ^ 64)).toNat = x.toNat * K136 / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, andMask_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hh]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem st74 (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 74)) :
    Janus.Amd64.step (window 74) s = .ok ((s.setReg 2 (BitVec.ofNat 64 K136)).setRip
      (BitVec.ofNat 64 (base + 84))) := by
  rw [step_of_decode decode_74]
  simp only [exec, readSrc, writeLoc, State.putReg, BitVec.setWidth_eq, hrip, nextRip (show 74 + 10 < codeLen by decide)]
  rfl

/-- One register-only step: `t` is `s` with register `d` set to `v`, the flags changed and rip at `pc`. -/
structure Upd (s t : State) (d : Nat) (v : BitVec 64) (pc : Nat) : Prop where
  rip : t.rip = BitVec.ofNat 64 (base + pc)
  same : Same s t
  dst : t.regs d = v
  oth : ∀ r, r ≠ d → t.regs r = s.regs r

theorem Upd.mk' (s : State) (d : Nat) (v : BitVec 64) (f : Flags) (pc : Nat) :
    Upd s (((s.setReg d v).setFlags f).setRip (BitVec.ofNat 64 (base + pc))) d v pc :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [State.setReg, State.setRip, State.setFlags],
    fun r hr => by simp [State.setReg, State.setRip, State.setFlags, hr]⟩

theorem Upd.mk0 (s : State) (d : Nat) (v : BitVec 64) (pc : Nat) :
    Upd s ((s.setReg d v).setRip (BitVec.ofNat 64 (base + pc))) d v pc :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [State.setReg, State.setRip],
    fun r hr => by simp [State.setReg, State.setRip, hr]⟩

theorem prefix_steps {ret : Nat} (hret : OutCode ret) (s : State)
    (hrip : s.rip = BitVec.ofNat 64 (base + 74)) :
    ∃ k s', Program.Steps (program.withExit ret) s k s' ∧ Same s s' ∧
      (∀ r, r ≠ 0 → r ≠ 2 → s'.regs r = s.regs r) ∧
      (if (s.regs 0).toNat / 136 = 0 then s'.rip = BitVec.ofNat 64 (base + 1134)
       else s'.rip = BitVec.ofNat 64 (base + 114) ∧
         s'.regs 0 = BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) + s.regs 6) := by
  obtain ⟨s1, h1, u1⟩ : ∃ t, Janus.Amd64.step (window 74) s = .ok t ∧ Upd s t 2 (BitVec.ofNat 64 K136) 84 :=
    ⟨_, st74 s hrip, Upd.mk0 _ _ _ _⟩
  obtain ⟨s2, h2, r2a, r2b, r2o, q2, p2⟩ : ∃ t, Janus.Amd64.step (window 84) s1 = .ok t ∧
      t.regs 0 = BitVec.ofNat 64 ((s.regs 0).toNat * K136) ∧
      t.regs 2 = BitVec.ofNat 64 ((s.regs 0).toNat * K136 / 2 ^ 64) ∧
      (∀ r, r ≠ 0 → r ≠ 2 → t.regs r = s.regs r) ∧ Same s t ∧ t.rip = BitVec.ofNat 64 (base + 87) := by
    obtain ⟨f, h⟩ := st84 s1 u1.rip
    have e0 : s1.regs 0 = s.regs 0 := u1.oth 0 (by decide)
    have e2 : (s1.regs 2).toNat = K136 := by rw [u1.dst]; rfl
    refine ⟨_, h, ?_, ?_, ?_, ?_, rfl⟩
    · simp [State.setReg, State.setRip, State.setFlags, e0, e2]
    · simp [State.setReg, State.setRip, State.setFlags, e0, e2]
    · intro r hr0 hr2; simp [State.setReg, State.setRip, State.setFlags, hr0, hr2, u1.oth r hr2]
    · exact u1.same.trans ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s3, h3, u3⟩ : ∃ t, Janus.Amd64.step (window 87) s2 = .ok t ∧ Upd s2 t 0 (s2.regs 2) 90 :=
    ⟨_, st87 s2 p2, Upd.mk0 _ _ _ _⟩
  obtain ⟨s4, h4, u4⟩ : ∃ t, Janus.Amd64.step (window 90) s3 = .ok t ∧ Upd s3 t 0 (s3.regs 0 >>> 7) 94 := by
    obtain ⟨f, h⟩ := st90 s3 u3.rip; exact ⟨_, h, Upd.mk' _ _ _ _ _⟩
  obtain ⟨s5, h5, u5⟩ : ∃ t, Janus.Amd64.step (window 94) s4 = .ok t ∧
      Upd s4 t 2 (s4.regs 2 &&& BitVec.ofNat 64 18446744073709551488) 98 := by
    obtain ⟨f, h⟩ := st94 s4 u4.rip; exact ⟨_, h, Upd.mk' _ _ _ _ _⟩
  obtain ⟨s6, h6, u6⟩ : ∃ t, Janus.Amd64.step (window 98) s5 = .ok t ∧
      Upd s5 t 0 (s5.regs 2 + s5.regs 0 <<< 3 + BitVec.ofNat 64 0) 102 :=
    ⟨_, st98 s5 u5.rip, Upd.mk0 _ _ _ _⟩
  have hv := prefix_val (s.regs 0)
  have ev : s6.regs 0 = BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) := by
    rw [u6.dst, u5.dst, u5.oth 0 (by decide), u4.dst, u4.oth 2 (by decide), u3.dst, u3.oth 2 (by decide), r2b, ← hv]
  have h7 := st102 s6 u6.rip
  generalize hs7 : (s6.setFlags (logicFlags (s6.regs 0 &&& s6.regs 0))).setRip (BitVec.ofNat 64 (base + 105)) = s7 at h7
  have q7 : Same s s7 := by
    rw [← hs7]; exact q2.trans (u3.same.trans (u4.same.trans (u5.same.trans (u6.same.trans ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have o7 : ∀ r, r ≠ 0 → r ≠ 2 → s7.regs r = s.regs r := by
    intro r h0 h2; rw [← hs7]
    show s6.regs r = _
    rw [u6.oth r h0, u5.oth r h2, u4.oth r h0, u3.oth r h0, r2o r h0 h2]
  have r7 : s7.regs 0 = BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) := by rw [← hs7]; exact ev
  have c7 : condition 4 s7.flags = some (decide (BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) = 0)) := by
    rw [← hs7]; simp [condition, State.setRip, State.setFlags, logicFlags, ev]
  have st8 := stJcc decode_105 (by decide) (show 1134 < codeLen by decide) (by unfold base; omega) s7 (by rw [← hs7]; rfl) _ c7
  have hz : BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) = 0 ↔ (s.regs 0).toNat / 136 = 0 := by
    have := (s.regs 0).isLt
    constructor
    · intro h; have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ] at h'
      have z : (0 : BitVec 64).toNat = 0 := rfl
      omega
    · intro h; simp [h]
  have S7 : Program.Steps (program.withExit ret) s 7 s7 := by
    have := (single_at hret (by decide) hrip h1).trans ((single_at hret (by decide) u1.rip h2).trans
      ((single_at hret (by decide) p2 h3).trans ((single_at hret (by decide) u3.rip h4).trans
      ((single_at hret (by decide) u4.rip h5).trans ((single_at hret (by decide) u5.rip h6).trans
      (single_at hret (by decide) u6.rip h7))))))
    exact this
  by_cases hq : (s.regs 0).toNat / 136 = 0
  · have hb : decide (BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) = 0) = true := by simp [hz.2 hq]
    rw [hb] at st8
    refine ⟨8, _, S7.trans (single_at hret (by decide) (by rw [← hs7]; rfl) st8), q7.trans ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun r h0 h2 => o7 r h0 h2, ?_⟩
    simp only [hq, ite_true]; rfl
  · have hb : decide (BitVec.ofNat 64 (136 * ((s.regs 0).toNat / 136)) = 0) = false := decide_eq_false (fun h => hq (hz.1 h))
    rw [hb] at st8
    obtain ⟨f9, h9⟩ := st111 (s7.setRip (BitVec.ofNat 64 (base + if false = true then 1134 else 105 + 6))) rfl
    refine ⟨9, _, (S7.trans (single_at hret (by decide) (by rw [← hs7]; rfl) st8)).trans
      (single_at hret (by decide) rfl h9), q7.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro r h0 h2; simp [State.setReg, State.setRip, State.setFlags, h0, o7 r h0 h2]
    · simp only [hq, ite_false]; refine ⟨rfl, ?_⟩
      simp [State.setReg, State.setRip, State.setFlags, r7, o7 6 (by decide) (by decide)]

end KeccakAvx
