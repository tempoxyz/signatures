/-
From the ELF entry through harness_main's two read sites (the second
iteration gets EOF). A full input buffer instead takes the status-3 exit.
-/
import HarnessX86.Process

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem start (s : State) (hpc : s.rip = BitVec.ofNat 64 entry)
    (hsp : 256 ≤ (s.regs 4).toNat) (hup : (s.regs 4).toNat < 2 ^ 47)
    (ha : s.mem.accessible ((s.regs 4).toNat - 256) 256 true) :
    ReachesRet (front.link rest) (0x204530#64) s fun t =>
      t.regs 0 = 0 ∧ t.regs 7 = 0 ∧ t.regs 2 = 0x100000 ∧ t.regs 6 = 0x1228db8 ∧
      t.regs 10 = 0 ∧ t.regs 4 = s.regs 4 - 224 ∧ t.mem.regions = s.mem.regions ∧
      ∀ a, a < (s.regs 4).toNat - 256 → t.mem.bytes a = s.mem.bytes a := by
  janus64_run until [0x204530]
  intro a h
  simp only [Janus.Arm64.Memory.writeLE]
  repeat' first | rfl | split | omega

theorem again (s : State) (hpc : s.rip = 0x204532#64) (n : Nat)
    (h1 : 0 < n) (h2 : n < 0x100000) (h0 : s.regs 0 = BitVec.ofNat 64 n) (h10 : s.regs 10 = 0) :
    ReachesRet (front.link rest) (0x204530#64) s fun t =>
      t.regs 0 = 0 ∧ t.regs 7 = 0 ∧ (t.regs 2).toNat = 0x100000 - n ∧
      (t.regs 6).toNat = 0x1228db8 + n ∧ t.regs 10 = BitVec.ofNat 64 n ∧
      t.regs 4 = s.regs 4 ∧ t.mem = s.mem := by
  janus64_run until [0x204530, 0x204553, 0x204557, 0x204ac1, 0x2045f6]
  all_goals simp only [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat] at *
  all_goals bv_omega

theorem eof (s : State) (hpc : s.rip = 0x204532#64) (h0 : s.regs 0 = 0) :
    ReachesRet (front.link rest) (0x204557#64) s fun t =>
      t.regs 10 = s.regs 10 ∧ t.regs 4 = s.regs 4 ∧ t.mem = s.mem := by
  janus64_run until [0x204557, 0x204ac1, 0x204510, 0x204553]
  all_goals simp_all [BitVec.msb_eq_decide]

theorem full (s : State) (hpc : s.rip = 0x204532#64) (h0 : s.regs 0 = 0x100000)
    (h10 : s.regs 10 = 0) :
    ReachesRet (front.link rest) (0x204553#64) s fun t =>
      t.regs 0 = 60 ∧ t.regs 7 = 3 := by
  janus64_run until [0x204553, 0x204ac1, 0x204510, 0x204557]
  all_goals simp_all [BitVec.msb_eq_decide]

theorem stack_access (b : Boot) (h : b.Valid) :
    (load b).mem.accessible ((b.raw.regs 4).toNat - 256) 256 true = true := by
  obtain ⟨hlo,hhi,_⟩ := h
  simp only [load, Janus.Arm64.Memory.accessible, regions, List.any_cons, List.all_cons,
    List.any_nil, List.all_nil, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.and_true,
    Bool.false_or, Bool.or_false, true_and]
  unfold stackSize bssEnd inputBase inputSize at *
  omega

theorem input_access (m : Memory) (sp n : Nat) (hr : m.regions = regions sp)
    (hn : n ≤ inputSize) :
    m.accessible (inputBase + n) (inputSize - n) true = true := by
  simp [Janus.Arm64.Memory.accessible, hr, regions, inputBase, inputSize, bssBase]
  unfold inputSize at hn
  omega

theorem read_site {s : State} (hpc : s.rip = 0x204530#64) : isSyscall image s :=
  syscallAt hpc (by decide +kernel)


/-- The true entry to operation/set dispatch, with the whole request in
the zero-initialised input allocation and the rest of static memory unchanged. -/
structure Ready (b : Boot) (i : Bytes) (s : State) : Prop where
  pc : s.rip = 0x204557#64
  count : s.regs 10 = BitVec.ofNat 64 i.length
  sp : s.regs 4 = b.raw.regs 4 - 224
  regs : s.mem.regions = regions (b.raw.regs 4).toNat
  data : ∀ a, a < bssEnd → s.mem.bytes a = (putBytes (load b).mem inputBase i).bytes a

theorem bootRead (b : Boot) (h : b.Valid) (i out : Bytes) (status : Nat)
    (k : ∀ (s : State) (c : Clobber), s.rip = 0x204530#64 → s.regs 10 = 0 →
      s.regs 4 = b.raw.regs 4 - 224 → s.mem.regions = regions (b.raw.regs 4).toNat →
      (∀ a, a < bssEnd → s.mem.bytes a = (load b).mem.bytes a) →
      Runs image (resume s c (i.take inputSize).length (putBytes s.mem inputBase (i.take inputSize)))
        (i.drop inputSize) out status) : Runs image (load b) i out status := by
  have hlo := h.1
  have hsp : 256 ≤ ((load b).regs 4).toNat := by
    change 256 ≤ (b.raw.regs 4).toNat
    unfold stackSize at hlo; omega
  refine via (start (load b) rfl hsp h.2.1 (stack_access b h)) ?_
  rintro s pc ⟨r0,r7,r2,r6,r10,r4,hr,hb⟩
  refine Runs.read (a := inputBase) (n := inputSize) (read_site pc)
    ⟨r0, r7, by rw [r6]; rfl, by rw [r2]; rfl⟩ (by decide)
    (input_access s.mem _ 0 hr (Nat.zero_le _)) ?_
  intro c
  refine k s c pc r10 r4 hr ?_
  intro a ha
  apply hb
  change a < (b.raw.regs 4).toNat - 256
  unfold stackSize at hlo; omega

/-- Every request below the size limit reaches the real dispatch with the
precise count, stack pointer and loaded buffer. -/
theorem enter (b : Boot) (h : b.Valid) (i out : Bytes) (status : Nat)
    (hi : i.length < inputSize)
    (k : ∀ s, Ready b i s → Runs image s [] out status) : Runs image (load b) i out status := by
  refine bootRead b h i out status ?_
  intro s c pc r10 r4 hr hb
  rw [List.take_of_length_le (Nat.le_of_lt hi), List.drop_eq_nil_of_le (Nat.le_of_lt hi)]
  have he : ∀ a, a < bssEnd → (putBytes s.mem inputBase i).bytes a =
      (putBytes (load b).mem inputBase i).bytes a := by
    intro a ha; simp only [putBytes, hb a ha]
  by_cases hempty : i.length = 0
  · rw [hempty]
    refine via (eof (resume s c 0 (putBytes s.mem inputBase i)) (by rw [resume, pc]; rfl) rfl) ?_
    rintro t pt ⟨t10,t4,mt⟩
    refine k t ⟨pt, ?_, t4.trans r4, ?_, ?_⟩
    · rw [t10, hempty]; exact r10
    · rw [mt]; exact hr
    · rw [mt]; exact he
  have hc : 0 < i.length := by omega
  refine via (again (resume s c i.length (putBytes s.mem inputBase i))
      (by rw [resume, pc]; rfl) i.length hc hi rfl r10) ?_
  rintro t pt ⟨t0,t7,t2,t6,t10,t4,mt⟩
  have htreg : t.mem.regions = regions (b.raw.regs 4).toNat := by rw [mt]; exact hr
  refine Runs.read (a := inputBase + i.length) (n := inputSize - i.length)
    (read_site pt) ⟨t0,t7,t6,t2⟩ (by unfold inputSize; omega)
    (input_access t.mem _ _ htreg (Nat.le_of_lt hi)) ?_
  intro c'
  simp only [List.take_nil, List.length_nil, List.drop_nil]
  refine via (eof (resume t c' 0 (putBytes t.mem (inputBase + i.length) []))
    (by rw [resume, pt]; rfl) rfl) ?_
  rintro u pu ⟨u10,u4,mu⟩
  refine k u ⟨pu, u10.trans t10, u4.trans (t4.trans r4), ?_, ?_⟩
  · rw [mu]; exact htreg
  · intro a ha
    rw [mu]
    change (putBytes t.mem (inputBase + i.length) []).bytes a = _
    rw [show (putBytes t.mem (inputBase + i.length) []).bytes a = t.mem.bytes a by simp [putBytes]; omega]
    rw [mt]; exact he a ha

/-- Reaching the 1 MiB capacity is an error even on an exact fit. -/
theorem full_input (i : Bytes) (hi : inputSize ≤ i.length) : ElfCorrect i [] 3 := by
  intro b hb
  refine bootRead b hb i [] 3 ?_
  intro s c pc r10 _ _ _
  rw [List.length_take, Nat.min_eq_left hi]
  refine via (full (resume s c inputSize (putBytes s.mem inputBase (i.take inputSize)))
    (by rw [resume, pc]; rfl) rfl r10) ?_
  rintro t pt ⟨t0,t7⟩
  exact Runs.exit (syscallAt pt (by decide +kernel)) t0 t7 (by decide)

end HarnessX86.Process
