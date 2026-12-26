/-
Glue: the abstract run, the final ret and the state/block layout, composed into the headline
theorem about program.
-/
import Sha256X86.Sound

namespace Sha256X86
open Spec Spec.SHA256
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The final ret -/

theorem decode_ret : decode (window 834) = some (.ret 0, 1) := by decide +kernel

/-- ret at offset 834. -/
theorem step_ret (s : Janus.Amd64.State) (a v : Nat) (hrsp : s.regs 4 = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hacc : s.mem.accessible a 8 false = true) (hv : s.mem.readLE a 8 = v)
    (hv47 : v < 2 ^ 47) :
    Janus.Amd64.step (window 834) s =
      .ok ((s.setReg 4 (s.regs 4 + 8)).setRip (BitVec.ofNat 64 v)) := by
  rw [step_of_decode decode_ret]
  have hlt : (BitVec.ofNat 64 v).toNat < 2 ^ 47 := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv47
  simp only [Janus.Amd64.exec, hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Janus.Amd64.load,
    hacc, ite_true, hv, branchTo]
  rw [ite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; exact hv47)]
  rfl

theorem notExit {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) :
    (BitVec.ofNat 64 (base + pc)).toNat ≠ (program.withExit ret).exitAddr := by
  rw [rip_toNat hpc, Program.exitAddr_withExit]; unfold OutCode at hret; omega

theorem single_at {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) {s s' : Janus.Amd64.State}
    (hrip : s.rip = BitVec.ofNat 64 (base + pc)) (hst : Janus.Amd64.step (window pc) s = .ok s') :
    Program.Steps (program.withExit ret) s 1 s' :=
  Program.Steps.single (by rw [hrip]; exact notExit hret hpc) (stubAt_none ret _)
    (by rw [hrip, rip_toNat hpc]; exact fetch_at ret pc hpc) hst

/-! ## The kernel check -/

set_option maxRecDepth 100000 in
theorem res_check : res.map check = some true := by decide +kernel

theorem res_spec : ∃ A, res = some A ∧
    A.d0 = ⟨.oa 3, .oa 2, .oa 1, .oa 0⟩ ∧ A.d1 = ⟨.oe 3, .oe 2, .oe 1, .oe 0⟩ := by
  have h := res_check
  cases hr : res with
  | none => rw [hr] at h; cases h
  | some A =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq, check, decide_eq_true_eq] at h
    exact ⟨A, rfl, h⟩

/-! ## .rodata -/

set_option maxRecDepth 20000 in
theorem rodata_len : rodata.length = 272 := by rfl

theorem data_facts {m : Janus.Arm64.Memory} (h : program.DataLoaded m) :
    (∃ r ∈ m.regions, r.base ≤ rodataBase ∧ rodataBase + 272 ≤ r.base + r.size ∧
      r.base + r.size ≤ 2 ^ 48 ∧ r.writable = false) ∧
    ∀ i, i < 272 → (m.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by
  obtain ⟨hr, hb⟩ := h { name := ".rodata", base := rodataBase, bytes := rodata } (by simp [program])
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
    obtain ⟨r, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    rw [rodata_len] at h2
    exact ⟨r, hm, h1, h2, h3, h4⟩
  · rw [hb i (by rw [rodata_len]; exact hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [rodata_len]; exact hi)]
    rfl

/-! ## Layout -/

/-- The eight state words at D, as the specification sees them (little-endian words). -/
def stAt (m : Janus.Arm64.Memory) (D : Nat) : List Word :=
  (List.range 8).map fun j => BitVec.ofNat 32 (m.readLE (D + 4 * j) 4)

/-- The 64 bytes of the block at B. -/
def blockAt (m : Janus.Arm64.Memory) (B : Nat) : Bytes :=
  (List.range 64).map fun i => m.bytes (B + i)

theorem stAt_length (m : Janus.Arm64.Memory) (D : Nat) : (stAt m D).length = 8 := by simp [stAt]

theorem stAt_get (m : Janus.Arm64.Memory) (D : Nat) {j : Nat} (hj : j < 8) :
    (stAt m D)[j]! = BitVec.ofNat 32 (m.readLE (D + 4 * j) 4) := by
  rw [getElem!_pos _ _ (by rw [stAt_length]; exact hj)]
  simp [stAt]

theorem blockAt_get (m : Janus.Arm64.Memory) (B : Nat) {i : Nat} (hi : i < 64) :
    (blockAt m B)[i]! = m.bytes (B + i) := by
  rw [getElem!_pos _ _ (by simp [blockAt]; exact hi)]
  simp [blockAt]

theorem app_toNat {m : Nat} (x : BitVec m) (y : BitVec 8) : (x ++ y).toNat = x.toNat * 256 + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem word4 (x0 x1 x2 x3 : BitVec 8) :
    (x0 ++ x1 ++ x2 ++ x3).toNat = x0.toNat * 2 ^ 24 + x1.toNat * 2 ^ 16 + x2.toNat * 2 ^ 8 + x3.toNat := by
  rw [app_toNat, app_toNat, app_toNat]; omega

theorem word_blockAt (m : Janus.Arm64.Memory) (B : Nat) {i : Nat} (hi : i < 16) :
    bswap32 (m.readLE (B + 4 * i) 4) = (word (blockAt m B) (4 * i)).toNat := by
  simp only [word]
  rw [blockAt_get _ _ (by omega), blockAt_get _ _ (by omega), blockAt_get _ _ (by omega),
    blockAt_get _ _ (by omega), word4]
  simp only [← Nat.add_assoc]
  have e : m.readLE (B + 4 * i) 4 = (m.bytes (B + 4 * i)).toNat + 2 ^ 8 * (m.bytes (B + 4 * i + 1)).toNat +
      2 ^ 16 * (m.bytes (B + 4 * i + 2)).toNat + 2 ^ 24 * (m.bytes (B + 4 * i + 3)).toNat := by
    simp only [readLE_succ, show m.readLE (B + 4 * i + 1 + 1 + 1 + 1) 0 = 0 from rfl,
      show B + 4 * i + 1 + 1 = B + 4 * i + 2 by omega, show B + 4 * i + 2 + 1 = B + 4 * i + 3 by omega]
    omega
  rw [e, bswap32_bytes _ _ _ _ (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)]
  omega

/-- What the caller provides: a writable 32-byte state buffer at D, a readable 64-byte block at
B not overlapping it, a readable return address at SP outside the buffer, and .rodata loaded. -/
structure Setup (D B SP : Nat) (m0 : Janus.Arm64.Memory) : Prop where
  acD : m0.accessible D 32 true = true
  acB : m0.accessible B 64 false = true
  disj : B + 64 ≤ D ∨ D + 32 ≤ B
  stack : m0.accessible SP 8 false = true
  sdisj : SP + 8 ≤ D ∨ D + 32 ≤ SP
  data : program.DataLoaded m0

def ctxOf (D B : Nat) (s0 : Janus.Amd64.State) : Ctx :=
  { D := D, B := B, m0 := s0.mem, st := stAt s0.mem D, blk := blockAt s0.mem B, R := s0.regs }

theorem Setup.wf {D B SP : Nat} {s0 : Janus.Amd64.State} (h : Setup D B SP s0.mem)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 D) (hrsi : s0.regs 6 = BitVec.ofNat 64 B) :
    WF (ctxOf D B s0) := by
  obtain ⟨⟨r, hm, hb1, hb2, hb3, hw⟩, hrod⟩ := data_facts h.data
  have hD := ((accessible_iff s0.mem D 32 true).1 h.acD).2 rfl r hm
  rw [hw] at hD
  simp only [Bool.false_eq_true, false_or] at hD
  refine ⟨h.acD, h.acB, h.disj, ?_, ?_, hrod, hrdi, hrsi, fun j hj => ?_, fun i hi => ?_⟩
  · exact (accessible_iff s0.mem _ 272 false).2
      ⟨⟨r, hm, hb1, hb2, hb3, Or.inl rfl⟩, fun h => absurd h (by decide)⟩
  · show D + 32 ≤ rodataBase ∨ rodataBase + 272 ≤ D
    omega
  · show s0.mem.readLE (D + 4 * j) 4 = ((stAt s0.mem D)[j]!).toNat
    rw [stAt_get _ _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := readLE_lt s0.mem (D + 4 * j) 4; simpa using this)]
  · exact word_blockAt _ _ hi

theorem rep0 {D B : Nat} {s0 : Janus.Amd64.State} (hw : WF (ctxOf D B s0)) :
    Rep (ctxOf D B s0) A0 s0 := by
  refine ⟨rfl, fun n => VSat_junk _ _, ?_, ?_, fun a _ => rfl, rfl⟩
  · intro j hj
    right
    rw [elem_readLE_32 _ (by omega)]
    have := hw.stv j (by omega)
    match j, hj with
    | 0, _ => simp only [V.get, A0, val, aV, ctxOf] at this ⊢; simpa using this
    | 1, _ => simp only [V.get, A0, val, aV, ctxOf] at this ⊢; simpa using this
    | 2, _ => simp only [V.get, A0, val, aV, ctxOf] at this ⊢; simpa using this
    | 3, _ => simp only [V.get, A0, val, aV, ctxOf] at this ⊢; simpa using this
  · intro j hj
    right
    rw [elem_readLE_32 _ (by omega)]
    have := hw.stv (4 + j) (by omega)
    simp only [ctxOf] at this ⊢
    rw [show D + 4 * (4 + j) = D + 16 + 4 * j by omega] at this
    match j, hj with
    | 0, _ => simp only [V.get, A0, val, eV, ctxOf] at this ⊢; simpa using this
    | 1, _ => simp only [V.get, A0, val, eV, ctxOf] at this ⊢; simpa using this
    | 2, _ => simp only [V.get, A0, val, eV, ctxOf] at this ⊢; simpa using this
    | 3, _ => simp only [V.get, A0, val, eV, ctxOf] at this ⊢; simpa using this

theorem get_oa {j : Nat} (hj : j < 4) : (⟨.oa 3, .oa 2, .oa 1, .oa 0⟩ : V).get j = .oa (3 - j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem get_oe {j : Nat} (hj : j < 4) : (⟨.oe 3, .oe 2, .oe 1, .oe 0⟩ : V).get j = .oe (3 - j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem ofNat_word {x : Nat} {w : Word} (h : x = w.toNat) : BitVec.ofNat 32 x = w := by
  subst h; simp

theorem list8_ext {l1 l2 : List Word} (h1 : l1.length = 8) (h2 : l2.length = 8)
    (h : ∀ j, j < 8 → l1[j]! = l2[j]!) : l1 = l2 := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have := h i (h1 ▸ hi1)
  rwa [getElem!_pos l1 i hi1, getElem!_pos l2 i hi2] at this

theorem compress_length (st : List Word) (b : Bytes) : (compress st b).length = 8 := by
  rw [compress_eq]; rfl

/-! ## The headline theorem -/

/-- **rust_pq_sha256_compress computes the SHA-256 compression function.**

Called (rip at the symbol, rdi = D, rsi = B, return address ret at [rsp] = SP) with .rodata
loaded, a writable 32-byte state buffer at D, a readable 64-byte block at B not overlapping it
and the return address outside the buffer, the function returns to ret (any address outside its
own code and below 2^47) without faulting. On return the buffer holds Spec.SHA256.compress of
its old contents (eight little-endian words) and the block (64 bytes), rsp is popped past the
return address, every other general-purpose register is unchanged, and no byte outside the
buffer has changed. -/
theorem compress_correct (s0 : Janus.Amd64.State) (D B SP : Nat) (hS : Setup D B SP s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 D) (hrsi : s0.regs 6 = BitVec.ofNat 64 B)
    (hret : OutCode (s0.mem.readLE SP 8)) (hret47 : s0.mem.readLE SP 8 < 2 ^ 47) :
    ∃ n s', (program.withExit (s0.mem.readLE SP 8)).run n s0 = .ok (.returned s') ∧
      stAt s'.mem D = compress (stAt s0.mem D) (blockAt s0.mem B) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE SP 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ r, r ≠ 4 → s'.regs r = s0.regs r) ∧
      (∀ a, (a < D ∨ D + 32 ≤ a) → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions := by
  have hSPb := accessible_bound s0.mem hS.stack
  have hwf := hS.wf hrdi hrsi
  obtain ⟨A, hres, hd0, hd1⟩ := res_spec
  obtain ⟨k1, s1, hst1, hr1, hrip1⟩ :=
    runA_sound hwf hret 200 0 A0 A s0 (by unfold res at hres; exact hres) (rep0 hwf)
      (by rw [hrip]; rfl)
  have hsp1 : s1.regs 4 = BitVec.ofNat 64 SP := by rw [hr1.regs]; exact hrsp
  have hacc : s1.mem.accessible SP 8 false = true := by
    rw [accessible_congr hr1.regions]; exact hS.stack
  have hv : s1.mem.readLE SP 8 = s0.mem.readLE SP 8 := by
    apply readLE_congr
    intro i hi
    apply hr1.out
    have := hS.sdisj
    simp only [ctxOf]
    omega
  have hst4 := step_ret s1 SP _ hsp1 (by omega) hacc hv hret47
  have hsteps := hst1.trans (single_at hret (by decide) hrip1 hst4)
  refine ⟨_, _, Program.run_steps_exit hsteps ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [State.setRip, Program.exitAddr_withExit, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · show stAt s1.mem D = _
    apply list8_ext (stAt_length _ _) (compress_length _ _)
    intro j hj
    rw [stAt_get _ _ hj]
    by_cases h4 : j < 4
    · have l := hr1.d0 j h4
      rw [hd0, get_oa h4] at l
      have l' := l.eq T.noConfusion
      rw [elem_readLE_32 _ (by omega)] at l'
      simp only [val, ctxOf] at l'
      have := compress_a (stAt s0.mem D) (blockAt s0.mem B) (i := 3 - j) (by omega)
      rw [show 3 - (3 - j) = j by omega] at this
      rw [this]; exact ofNat_word l'
    · have l := hr1.d1 (j - 4) (by omega)
      rw [hd1, get_oe (by omega)] at l
      have l' := l.eq T.noConfusion
      simp only [val, ctxOf] at l'
      rw [elem_readLE_32 _ (by omega), show D + 16 + 4 * (j - 4) = D + 4 * j by omega] at l'
      have := compress_e (stAt s0.mem D) (blockAt s0.mem B) (i := 3 - (j - 4)) (by omega)
      rw [show 7 - (3 - (j - 4)) = j by omega] at this
      rw [this]; exact ofNat_word l'
  · simp only [State.setRip, State.setReg, ↓reduceIte]
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    have h8 : (8 : Janus.Amd64.W64).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
    omega
  · intro r hr
    simp only [State.setRip, State.setReg, hr, ↓reduceIte]
    rw [hr1.regs]; rfl
  · intro a ha
    exact hr1.out a ha
  · exact hr1.regions

end Sha256X86
