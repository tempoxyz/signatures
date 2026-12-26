/-
thash_pair::<16> from the return of memset to the schedule loop (0x219778 to 0x2198b4): the
first sixteen message words `W_0..W_15` of the pair block written big-endian at `sp + 64`.
-/
import Harness.Sha2.ThashPair16Pro1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashPair16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- Four bytes, most significant first, as a word. -/
def cat4 (a b c d : BitVec 8) : BitVec 32 := a ++ b ++ c ++ d

theorem cat4_getLsbD (a b c d : BitVec 8) (i : Nat) :
    (cat4 a b c d).getLsbD i =
      if i < 8 then d.getLsbD i else if i - 8 < 8 then c.getLsbD (i - 8)
      else if i - 8 - 8 < 8 then b.getLsbD (i - 8 - 8) else a.getLsbD (i - 8 - 8 - 8) := by
  simp only [cat4, BitVec.getLsbD_append]

theorem cat4_getElem (a b c d : BitVec 8) (i : Nat) (h : i < 32) :
    (cat4 a b c d)[i] =
      if i < 8 then d.getLsbD i else if i - 8 < 8 then c.getLsbD (i - 8)
      else if i - 8 - 8 < 8 then b.getLsbD (i - 8 - 8) else a.getLsbD (i - 8 - 8 - 8) := by
  rw [← BitVec.getLsbD_eq_getElem h, cat4_getLsbD]

theorem gl_app_32_32 (x : BitVec 32) (y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 64 (x ++ y) i = if i < 32 then y.getLsbD i else x.getLsbD (i - 32) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_32_32 (x : BitVec 32) (y : BitVec 32) (i : Nat) (h : i < 64) :
    @GetElem.getElem (BitVec 64) Nat Bool (fun _ i => i < 64) _ (x ++ y) i h =
      if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_64_32 (x : BitVec 64) (y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 96 (x ++ y) i = if i < 32 then y.getLsbD i else x.getLsbD (i - 32) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_64_32 (x : BitVec 64) (y : BitVec 32) (i : Nat) (h : i < 96) :
    @GetElem.getElem (BitVec 96) Nat Bool (fun _ i => i < 96) _ (x ++ y) i h =
      if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_96_32 (x : BitVec 96) (y : BitVec 32) (i : Nat) :
    @BitVec.getLsbD 128 (x ++ y) i = if i < 32 then y.getLsbD i else x.getLsbD (i - 32) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_96_32 (x : BitVec 96) (y : BitVec 32) (i : Nat) (h : i < 128) :
    @GetElem.getElem (BitVec 128) Nat Bool (fun _ i => i < 128) _ (x ++ y) i h =
      if i < 32 then y.getLsbD i else x.getLsbD (i - 32) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_64_64 (x : BitVec 64) (y : BitVec 64) (i : Nat) :
    @BitVec.getLsbD 128 (x ++ y) i = if i < 64 then y.getLsbD i else x.getLsbD (i - 64) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_64_64 (x : BitVec 64) (y : BitVec 64) (i : Nat) (h : i < 128) :
    @GetElem.getElem (BitVec 128) Nat Bool (fun _ i => i < 128) _ (x ++ y) i h =
      if i < 64 then y.getLsbD i else x.getLsbD (i - 64) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_32_64 (x : BitVec 32) (y : BitVec 64) (i : Nat) :
    @BitVec.getLsbD 96 (x ++ y) i = if i < 64 then y.getLsbD i else x.getLsbD (i - 64) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_32_64 (x : BitVec 32) (y : BitVec 64) (i : Nat) (h : i < 96) :
    @GetElem.getElem (BitVec 96) Nat Bool (fun _ i => i < 96) _ (x ++ y) i h =
      if i < 64 then y.getLsbD i else x.getLsbD (i - 64) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_32_96 (x : BitVec 32) (y : BitVec 96) (i : Nat) :
    @BitVec.getLsbD 128 (x ++ y) i = if i < 96 then y.getLsbD i else x.getLsbD (i - 96) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_32_96 (x : BitVec 32) (y : BitVec 96) (i : Nat) (h : i < 128) :
    @GetElem.getElem (BitVec 128) Nat Bool (fun _ i => i < 128) _ (x ++ y) i h =
      if i < 96 then y.getLsbD i else x.getLsbD (i - 96) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_8_8 (x : BitVec 8) (y : BitVec 8) (i : Nat) :
    @BitVec.getLsbD 16 (x ++ y) i = if i < 8 then y.getLsbD i else x.getLsbD (i - 8) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_8_8 (x : BitVec 8) (y : BitVec 8) (i : Nat) (h : i < 16) :
    @GetElem.getElem (BitVec 16) Nat Bool (fun _ i => i < 16) _ (x ++ y) i h =
      if i < 8 then y.getLsbD i else x.getLsbD (i - 8) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_16_8 (x : BitVec 16) (y : BitVec 8) (i : Nat) :
    @BitVec.getLsbD 24 (x ++ y) i = if i < 8 then y.getLsbD i else x.getLsbD (i - 8) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_16_8 (x : BitVec 16) (y : BitVec 8) (i : Nat) (h : i < 24) :
    @GetElem.getElem (BitVec 24) Nat Bool (fun _ i => i < 24) _ (x ++ y) i h =
      if i < 8 then y.getLsbD i else x.getLsbD (i - 8) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_24_8 (x : BitVec 24) (y : BitVec 8) (i : Nat) :
    @BitVec.getLsbD 32 (x ++ y) i = if i < 8 then y.getLsbD i else x.getLsbD (i - 8) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_24_8 (x : BitVec 24) (y : BitVec 8) (i : Nat) (h : i < 32) :
    @GetElem.getElem (BitVec 32) Nat Bool (fun _ i => i < 32) _ (x ++ y) i h =
      if i < 8 then y.getLsbD i else x.getLsbD (i - 8) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_16_16 (x : BitVec 16) (y : BitVec 16) (i : Nat) :
    @BitVec.getLsbD 32 (x ++ y) i = if i < 16 then y.getLsbD i else x.getLsbD (i - 16) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_16_16 (x : BitVec 16) (y : BitVec 16) (i : Nat) (h : i < 32) :
    @GetElem.getElem (BitVec 32) Nat Bool (fun _ i => i < 32) _ (x ++ y) i h =
      if i < 16 then y.getLsbD i else x.getLsbD (i - 16) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_8_24 (x : BitVec 8) (y : BitVec 24) (i : Nat) :
    @BitVec.getLsbD 32 (x ++ y) i = if i < 24 then y.getLsbD i else x.getLsbD (i - 24) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_8_24 (x : BitVec 8) (y : BitVec 24) (i : Nat) (h : i < 32) :
    @GetElem.getElem (BitVec 32) Nat Bool (fun _ i => i < 32) _ (x ++ y) i h =
      if i < 24 then y.getLsbD i else x.getLsbD (i - 24) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_56_8 (x : BitVec 56) (y : BitVec 8) (i : Nat) :
    @BitVec.getLsbD 64 (x ++ y) i = if i < 8 then y.getLsbD i else x.getLsbD (i - 8) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_56_8 (x : BitVec 56) (y : BitVec 8) (i : Nat) (h : i < 64) :
    @GetElem.getElem (BitVec 64) Nat Bool (fun _ i => i < 64) _ (x ++ y) i h =
      if i < 8 then y.getLsbD i else x.getLsbD (i - 8) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_48_16 (x : BitVec 48) (y : BitVec 16) (i : Nat) :
    @BitVec.getLsbD 64 (x ++ y) i = if i < 16 then y.getLsbD i else x.getLsbD (i - 16) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_48_16 (x : BitVec 48) (y : BitVec 16) (i : Nat) (h : i < 64) :
    @GetElem.getElem (BitVec 64) Nat Bool (fun _ i => i < 64) _ (x ++ y) i h =
      if i < 16 then y.getLsbD i else x.getLsbD (i - 16) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem gl_app_40_24 (x : BitVec 40) (y : BitVec 24) (i : Nat) :
    @BitVec.getLsbD 64 (x ++ y) i = if i < 24 then y.getLsbD i else x.getLsbD (i - 24) :=
  BitVec.getLsbD_append (x := x) (y := y) (i := i)

theorem ge_app_40_24 (x : BitVec 40) (y : BitVec 24) (i : Nat) (h : i < 64) :
    @GetElem.getElem (BitVec 64) Nat Bool (fun _ i => i < 64) _ (x ++ y) i h =
      if i < 24 then y.getLsbD i else x.getLsbD (i - 24) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact BitVec.getLsbD_append (x := x) (y := y) (i := i)

set_option hygiene false in
macro "tp_cell" : tactic => `(tactic| (
  try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
    pure_bind, Harness.Adrs.id_pure, Harness.Adrs.id_bind, List.range_succ, List.range_zero, List.foldl_append,
    List.nil_append, List.cons_append]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [gl_app_32_32, ge_app_32_32, gl_app_64_32, ge_app_64_32, gl_app_96_32, ge_app_96_32, gl_app_64_64, ge_app_64_64, gl_app_32_64, ge_app_32_64, gl_app_32_96, ge_app_32_96, gl_app_8_8, ge_app_8_8, gl_app_16_8, ge_app_16_8, gl_app_24_8, ge_app_24_8, gl_app_16_16, ge_app_16_16, gl_app_8_24, ge_app_8_24, gl_app_56_8, ge_app_56_8, gl_app_48_16, ge_app_48_16, gl_app_40_24, ge_app_40_24, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, Harness.Adrs.rev32_64_getLsbD, Harness.Adrs.rev64_getLsbD, cat4_getLsbD]
  iterate 32 (rcases i with _ | i; · simp [gl_app_32_32, ge_app_32_32, gl_app_64_32, ge_app_64_32, gl_app_96_32, ge_app_96_32, gl_app_64_64, ge_app_64_64, gl_app_32_64, ge_app_32_64, gl_app_32_96, ge_app_32_96, gl_app_8_8, ge_app_8_8, gl_app_16_8, ge_app_16_8, gl_app_24_8, ge_app_24_8, gl_app_16_16, ge_app_16_16, gl_app_8_24, ge_app_8_24, gl_app_56_8, ge_app_56_8, gl_app_48_16, ge_app_48_16, gl_app_40_24, ge_app_40_24, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, Harness.Adrs.rev32_64_getLsbD, Harness.Adrs.rev64_getLsbD,
    Harness.Adrs.getElem_append', Harness.Adrs.getElem_extractLsb'',
    Harness.Adrs.rev32_64_getElem, Harness.Adrs.rev64_getElem, cat4_getLsbD, cat4_getElem])
  omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem pro2 (s : State) (lp rp tree : BitVec 64) (L : BitVec 8)
    (typ kp wd2 wd3 : BitVec 32) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : BitVec 8)
    (qa0 qa1 qb0 qb1 : BitVec 64)
    (v24 v25 v26 v27 t08 t0c t10 t14 t18 t1c : BitVec 32)
    (hv24 : v24 = cat4 (wd3.extractLsb' 0 8) (wd3.extractLsb' 8 8) (wd3.extractLsb' 16 8) (wd3.extractLsb' 24 8))
    (hv25 : v25 = cat4 (wd2.extractLsb' 16 8) (wd2.extractLsb' 24 8) (kp.extractLsb' 0 8) (kp.extractLsb' 8 8))
    (hv26 : v26 = cat4 (kp.extractLsb' 16 8) (kp.extractLsb' 24 8) (typ.extractLsb' 0 8) (tree.extractLsb' 0 8))
    (hv27 : v27 = cat4 (wd3.extractLsb' 16 8) (wd3.extractLsb' 24 8) (wd2.extractLsb' 0 8) (wd2.extractLsb' 8 8))
    (ht08 : t08 = cat4 (tree.extractLsb' 8 8) (tree.extractLsb' 16 8) (tree.extractLsb' 24 8) (tree.extractLsb' 32 8))
    (ht0c : t0c = cat4 (tree.extractLsb' 40 8) (tree.extractLsb' 48 8) (tree.extractLsb' 56 8) (L))
    (ht10 : t10 = cat4 (r1) (r0) (l15) (l14))
    (ht14 : t14 = cat4 (l13) (l12) (l11) (l10))
    (ht18 : t18 = cat4 (r13) (r12) (r11) (r10))
    (ht1c : t1c = cat4 (0#8) (0#8) (r15) (r14)) (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219778#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = rp) (hx23 : s.readReg64 (.gpr 23#5) = lp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 v24)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v25)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 v26)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 v27)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 l1) (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 l0)
    (hnext : ∀ (s1 : State) (qa0' qa1' qb0' qb1' : BitVec 64) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : BitVec 32),
      m0 = L ++ tree.extractLsb' 56 8 ++ tree.extractLsb' 48 8 ++ tree.extractLsb' 40 8 →
      m1 = tree.extractLsb' 32 8 ++ tree.extractLsb' 24 8 ++ tree.extractLsb' 16 8 ++ tree.extractLsb' 8 8 →
      m2 = tree.extractLsb' 0 8 ++ typ.extractLsb' 0 8 ++ kp.extractLsb' 24 8 ++ kp.extractLsb' 16 8 →
      m3 = kp.extractLsb' 8 8 ++ kp.extractLsb' 0 8 ++ wd2.extractLsb' 24 8 ++ wd2.extractLsb' 16 8 →
      m4 = wd2.extractLsb' 8 8 ++ wd2.extractLsb' 0 8 ++ wd3.extractLsb' 24 8 ++ wd3.extractLsb' 16 8 →
      m5 = wd3.extractLsb' 8 8 ++ wd3.extractLsb' 0 8 ++ l0 ++ l1 →
      m6 = l2 ++ l3 ++ l4 ++ l5 →
      m7 = l6 ++ l7 ++ l8 ++ l9 →
      m8 = l10 ++ l11 ++ l12 ++ l13 →
      m9 = l14 ++ l15 ++ r0 ++ r1 →
      m10 = r2 ++ r3 ++ r4 ++ r5 →
      m11 = r6 ++ r7 ++ r8 ++ r9 →
      m12 = r10 ++ r11 ++ r12 ++ r13 →
      m13 = r14 ++ r15 ++ 0x80#8 ++ 0#8 →
      m14 = 0#32 →
      m15 = 0x3b0#32 →
      s1.pc = 0x2198b4#64 → s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) →
      s1.readReg64 (.gpr 8#5) = 48#64 →
      calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 8#64) ↦₃₂ t08) ∗
         ((s.sp + 12#64) ↦₃₂ t0c) ∗
         ((s.sp + 16#64) ↦₃₂ t10) ∗
         ((s.sp + 20#64) ↦₃₂ t14) ∗
         ((s.sp + 24#64) ↦₃₂ t18) ∗
         ((s.sp + 28#64) ↦₃₂ t1c) ∗
         ((s.sp + 32#64) ↦₆₄ qa0') ∗ ((s.sp + 40#64) ↦₆₄ qa1') ∗
         ((s.sp + 48#64) ↦₆₄ qb0') ∗ ((s.sp + 56#64) ↦₆₄ qb1') ∗
         ((s.sp + 64#64) ↦₃₂ m0) ∗
         ((s.sp + 68#64) ↦₃₂ m1) ∗
         ((s.sp + 72#64) ↦₃₂ m2) ∗
         ((s.sp + 76#64) ↦₃₂ m3) ∗
         ((s.sp + 80#64) ↦₃₂ m4) ∗
         ((s.sp + 84#64) ↦₃₂ m5) ∗
         ((s.sp + 88#64) ↦₃₂ m6) ∗
         ((s.sp + 92#64) ↦₃₂ m7) ∗
         ((s.sp + 96#64) ↦₃₂ m8) ∗
         ((s.sp + 100#64) ↦₃₂ m9) ∗
         ((s.sp + 104#64) ↦₃₂ m10) ∗
         ((s.sp + 108#64) ↦₃₂ m11) ∗
         ((s.sp + 112#64) ↦₃₂ m12) ∗
         ((s.sp + 116#64) ↦₃₂ m13) ∗
         ((s.sp + 120#64) ↦₃₂ m14) ∗
         ((s.sp + 124#64) ↦₃₂ m15) ∗
         ((lp + 2#64) ↦₈ l2) ∗
         ((lp + 3#64) ↦₈ l3) ∗
         ((lp + 4#64) ↦₈ l4) ∗
         ((lp + 5#64) ↦₈ l5) ∗
         ((lp + 6#64) ↦₈ l6) ∗
         ((lp + 7#64) ↦₈ l7) ∗
         ((lp + 8#64) ↦₈ l8) ∗
         ((lp + 9#64) ↦₈ l9) ∗
         ((rp + 2#64) ↦₈ r2) ∗
         ((rp + 3#64) ↦₈ r3) ∗
         ((rp + 4#64) ↦₈ r4) ∗
         ((rp + 5#64) ↦₈ r5) ∗
         ((rp + 6#64) ↦₈ r6) ∗
         ((rp + 7#64) ↦₈ r7) ∗
         ((rp + 8#64) ↦₈ r8) ∗
         ((rp + 9#64) ↦₈ r9) ∗
         (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₃₂ t08) ∗
         ((s.sp + 12#64) ↦₃₂ t0c) ∗
         ((s.sp + 16#64) ↦₃₂ t10) ∗
         ((s.sp + 20#64) ↦₃₂ t14) ∗
         ((s.sp + 24#64) ↦₃₂ t18) ∗
         ((s.sp + 28#64) ↦₃₂ t1c) ∗
         ((s.sp + 32#64) ↦₆₄ qa0) ∗ ((s.sp + 40#64) ↦₆₄ qa1) ∗
         ((s.sp + 48#64) ↦₆₄ qb0) ∗ ((s.sp + 56#64) ↦₆₄ qb1) ∗
         ((s.sp + 64#64) ↦₃₂ e0) ∗
         ((s.sp + 68#64) ↦₃₂ e1) ∗
         ((s.sp + 72#64) ↦₃₂ e2) ∗
         ((s.sp + 76#64) ↦₃₂ e3) ∗
         ((s.sp + 80#64) ↦₃₂ e4) ∗
         ((s.sp + 84#64) ↦₃₂ e5) ∗
         ((s.sp + 88#64) ↦₃₂ e6) ∗
         ((s.sp + 92#64) ↦₃₂ e7) ∗
         ((s.sp + 96#64) ↦₃₂ e8) ∗
         ((s.sp + 100#64) ↦₃₂ e9) ∗
         ((s.sp + 104#64) ↦₃₂ e10) ∗
         ((s.sp + 108#64) ↦₃₂ e11) ∗
         ((s.sp + 112#64) ↦₃₂ e12) ∗
         ((s.sp + 116#64) ↦₃₂ e13) ∗
         ((s.sp + 120#64) ↦₃₂ e14) ∗
         ((s.sp + 124#64) ↦₃₂ e15) ∗
         ((lp + 2#64) ↦₈ l2) ∗
         ((lp + 3#64) ↦₈ l3) ∗
         ((lp + 4#64) ↦₈ l4) ∗
         ((lp + 5#64) ↦₈ l5) ∗
         ((lp + 6#64) ↦₈ l6) ∗
         ((lp + 7#64) ↦₈ l7) ∗
         ((lp + 8#64) ↦₈ l8) ∗
         ((lp + 9#64) ↦₈ l9) ∗
         ((rp + 2#64) ↦₈ r2) ∗
         ((rp + 3#64) ↦₈ r3) ∗
         ((rp + 4#64) ↦₈ r4) ∗
         ((rp + 5#64) ↦₈ r5) ∗
         ((rp + 6#64) ↦₈ r6) ∗
         ((rp + 7#64) ↦₈ r7) ∗
         ((rp + 8#64) ↦₈ r8) ∗
         ((rp + 9#64) ↦₈ r9) ∗
         (0x2001d0#64 ↦₆₄ᵣ 0x000003b000000000#64) ∗
         F) post := by
  have hcode := tp_hasCode
  wp_sym_steps 31
  wp_step
  wp_sym_steps 30
  wp_step
  wp_sym_steps 16
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try (simp only [wp_norm]; done)
  all_goals try (simp [wp_norm, hrun]; done)
  all_goals try (unfold State.spAligned at *; simpa [wp_norm] using hal)
  all_goals (subst hv24 hv25 hv26 hv27 ht08 ht0c ht10 ht14 ht18 ht1c; tp_cell)

end Harness.Sha2.ThashPair16

