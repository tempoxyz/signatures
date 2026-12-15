/- The length checks and indirect branch through the loaded jump table. -/
import HarnessX86.Start

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem emptyExit (s : State) (pc : s.rip = 0x204557#64) (h : s.regs 10 = 0) :
    ReachesRet (front.link rest) (0x204ad9#64) s fun t => t.regs 0 = 60 ∧ t.regs 7 = 2 := by
  janus64_run until [0x204ad9]

theorem oneExit (s : State) (pc : s.rip = 0x204557#64) (h : s.regs 10 = 1) :
    ReachesRet (front.link rest) (0x204ae7#64) s fun t => t.regs 0 = 60 ∧ t.regs 7 = 2 := by
  janus64_run until [0x204ae7]

theorem empty_input : ElfCorrect [] [] 2 := by
  intro b hb
  refine enter b hb [] [] 2 (by decide) ?_
  intro s r
  refine via (emptyExit s r.pc r.count) ?_
  rintro t pt ⟨t0,t7⟩
  exact Runs.exit (syscallAt pt (by decide +kernel)) t0 t7 (by decide)

theorem short_input (op : BitVec 8) : ElfCorrect [op] [] 2 := by
  intro b hb
  refine enter b hb _ _ _ (by simp [inputSize]) ?_
  intro s r
  refine via (oneExit s r.pc r.count) ?_
  rintro t pt ⟨t0,t7⟩
  exact Runs.exit (syscallAt pt (by decide +kernel)) t0 t7 (by decide)

theorem badSet (s : State) (pc : s.rip = 0x204557#64) (n : Nat)
    (hn : 2 ≤ n) (hu : n < 0x100000) (h : s.regs 10 = BitVec.ofNat 64 n)
    (ha : s.mem.accessible 0x1228db9 1 false)
    (hs : 11 < (s.mem.bytes 0x1228db9).toNat) :
    ReachesRet (front.link rest) (0x204af5#64) s fun t => t.regs 0 = 60 ∧ t.regs 7 = 2 := by
  janus64_run until [0x204af5, 0x20457b, 0x204ad9, 0x204ae7]
  all_goals
    simp only [Janus.Arm64.Memory.readLE, Nat.mul_zero, Nat.add_zero] at *
    bv_omega

theorem head (s : State) (pc : s.rip = 0x204557#64) (n : Nat)
    (hn : 2 ≤ n) (hu : n < 0x100000) (h : s.regs 10 = BitVec.ofNat 64 n)
    (ha : s.mem.accessible 0x1228db9 1 false)
    (hb : s.mem.accessible 0x1228db8 1 false)
    (hs : (s.mem.bytes 0x1228db9).toNat < 12) :
    ReachesRet (front.link rest) (0x204586#64) s fun t =>
      t.regs 0 = (s.mem.bytes 0x1228db8).setWidth 64 ∧
      t.regs 1 = BitVec.ofNat 64 (n - 2) ∧
      t.regs 2 = (s.mem.bytes 0x1228db9).setWidth 64 ∧
      t.regs 4 = s.regs 4 ∧ t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  janus64_run until [0x204af5, 0x204586, 0x204ad9, 0x204ae7]
  all_goals
    simp only [Janus.Arm64.Memory.readLE, Nat.mul_zero, Nat.add_zero] at *
    bv_omega

theorem indirect (s : State) (pc : s.rip = 0x204586#64) (idx dst : Nat)
    (hi : idx < 12) (hd : dst < 2 ^ 47) (h : s.regs 2 = BitVec.ofNat 64 idx)
    (ha : s.mem.accessible (idx * 8 + 0x200200) 8 false)
    (hj : s.mem.readLE (idx * 8 + 0x200200) 8 = dst) :
    ReachesRet (front.link rest) (BitVec.ofNat 64 dst) s fun t =>
      t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_step
  exact ReachesRet.done rfl ⟨rfl,rfl⟩


theorem Ready.header {b : Boot} {op set : BitVec 8} {tail : Bytes} {s : State}
    (r : Ready b (op :: set :: tail) s) :
    s.mem.bytes 0x1228db8 = op ∧ s.mem.bytes 0x1228db9 = set ∧
    s.mem.accessible 0x1228db8 1 false = true ∧ s.mem.accessible 0x1228db9 1 false = true := by
  rw [r.data _ (by decide), r.data _ (by decide)]
  simp [putBytes, inputBase, Janus.Arm64.Memory.accessible, r.regs, regions, bssBase]
  omega

/-- All 244 unsupported selectors, regardless of operation and payload. -/
theorem unknown_set (op set : BitVec 8) (tail : Bytes)
    (hi : tail.length + 2 < inputSize) (hs : 12 ≤ set.toNat) :
    ElfCorrect (op :: set :: tail) [] 2 := by
  intro b hb
  refine enter b hb _ _ _ hi ?_
  intro s r
  obtain ⟨_,es,_,a⟩ := r.header
  refine via (badSet s r.pc _ (by omega) hi r.count a (by rw [es]; omega)) ?_
  rintro t pt ⟨t0,t7⟩
  exact Runs.exit (syscallAt pt (by decide +kernel)) t0 t7 (by decide)

/-- Destination at byte offset 8*i in the actual .rodata jump table. -/
def target (i : Nat) : Nat :=
  ([0x20458d, 0x204890, 0x204755, 0x2047be, 0x20467a, 0x2048f9,
    0x20496b, 0x204827, 0x204a42, 0x2046ec, 0x2049d4, 0x204608] : List Nat)[i]?.getD 0

theorem target_lt (i : Nat) (hi : i < 12) : target i < 2 ^ 47 := by
  have : ∀ j : Fin 12, target j.val < 2 ^ 47 := by decide +kernel
  exact this ⟨i,hi⟩

theorem jumpWords : ∀ j : Fin 12,
    (⟨tableBytes, []⟩ : Memory).readLE (j.val * 8 + 0x200200) 8 = target j.val := by
  decide +kernel

theorem le_eq (m m' : Memory) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → m.bytes x = m'.bytes x) :
    m.readLE a n = m'.readLE a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Janus.Arm64.Memory.readLE, Janus.Arm64.Memory.readLE, h a (by omega) (by omega),
      ih (a + 1) (by intro x h1 h2; apply h <;> omega)]

theorem readAccess (m : Memory) (r : Region) (a n : Nat) (hr : r ∈ m.regions)
    (hlo : r.base ≤ a) (hhi : a + n ≤ r.base + r.size) (hu : r.base + r.size ≤ 2 ^ 48) :
    m.accessible a n false = true := by
  simp only [Janus.Arm64.Memory.accessible, Bool.not_false, Bool.true_or, Bool.and_true,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨r,hr,⟨hlo,hhi⟩,hu⟩

theorem readyJumpAccess {b : Boot} {i : Bytes} {s : State} (r : Ready b i s)
    (j : Nat) (hj : j < 12) :
    s.mem.accessible (j * 8 + 0x200200) 8 false = true := by
  refine readAccess _ ⟨0x200000,0x34ec,false⟩ _ _ ?_ ?_ ?_ (by decide)
  · rw [r.regs]; simp [regions]
  · change 0x200000 ≤ _; omega
  · change _ ≤ 0x200000 + 0x34ec; omega

theorem readyJumpByte {b : Boot} {i : Bytes} {s : State} (r : Ready b i s)
    (a : Nat) (lo : 0x200200 ≤ a) (hi : a < 0x200260) :
    s.mem.bytes a = tableBytes a := by
  have h1 : a < bssEnd := by unfold bssEnd inputBase inputSize; omega
  have h2 : ¬ inputBase ≤ a := by unfold inputBase; omega
  exact (r.data a h1).trans ((ite_eq_right (fun h => h2 h.1) :
    (putBytes (load b).mem inputBase i).bytes a = mappedByte b a).trans (table_byte b a ⟨lo,hi⟩))

theorem lookupJump (m : Memory) (j : Nat) (hj : j < 12)
    (h : ∀ a, 0x200200 ≤ a → a < 0x200260 → m.bytes a = tableBytes a) :
    m.readLE (j * 8 + 0x200200) 8 = target j := by
  have eq := le_eq m (⟨tableBytes, []⟩ : Memory) (j * 8 + 0x200200) 8
    (fun a h1 h2 => h a (by omega) (by omega))
  exact eq.trans (jumpWords ⟨j,hj⟩)

theorem Ready.jump {b : Boot} {i : Bytes} {s : State} (r : Ready b i s)
    (j : Nat) (hj : j < 12) :
    s.mem.accessible (j * 8 + 0x200200) 8 false = true ∧
    s.mem.readLE (j * 8 + 0x200200) 8 = target j :=
  ⟨readyJumpAccess r j hj, lookupJump s.mem j hj (readyJumpByte r)⟩

structure AtSet (b : Boot) (op set : BitVec 8) (tail : Bytes) (s : State) : Prop where
  pc : s.rip = BitVec.ofNat 64 (target set.toNat)
  opReg : s.regs 0 = op.setWidth 64
  lenReg : s.regs 1 = BitVec.ofNat 64 tail.length
  setReg : s.regs 2 = set.setWidth 64
  count : s.regs 10 = BitVec.ofNat 64 (tail.length + 2)
  sp : s.regs 4 = b.raw.regs 4 - 224
  regs : s.mem.regions = regions (b.raw.regs 4).toNat
  data : ∀ a, a < bssEnd → s.mem.bytes a =
    (putBytes (load b).mem inputBase (op :: set :: tail)).bytes a

/-- All twelve selectors, not just an example taken branch. The indirect
target is read through Janus memory in the state produced by the ELF. -/
theorem dispatch (b : Boot) (hb : b.Valid) (op set : BitVec 8) (tail out : Bytes) (status : Nat)
    (hi : tail.length + 2 < inputSize) (hs : set.toNat < 12)
    (k : ∀ s, AtSet b op set tail s → Runs image s [] out status) :
    Runs image (load b) (op :: set :: tail) out status := by
  refine enter b hb _ _ _ hi ?_
  intro s r
  obtain ⟨eo,es,ha,hb'⟩ := r.header
  refine via (head s r.pc _ (by omega) hi r.count hb' ha (by rw [es]; exact hs)) ?_
  rintro t pt ⟨t0,t1,t2,t4,t10,mt⟩
  obtain ⟨a,j⟩ := r.jump set.toNat hs
  have t2' : t.regs 2 = BitVec.ofNat 64 set.toNat := by
    rw [t2,es]; apply BitVec.eq_of_toNat_eq; simp
  refine via (indirect t pt _ _ hs (target_lt _ hs) t2' (mt ▸ a) (mt ▸ j)) ?_
  rintro u pu ⟨ru,mu⟩
  apply k u
  refine ⟨pu, by rw [ru,t0,eo], ?_, by rw [ru,t2,es], ?_, ?_, ?_, ?_⟩
  · rw [ru,t1,Nat.add_sub_cancel]
  · rw [ru,t10]; exact r.count
  · rw [ru,t4]; exact r.sp
  · rw [mu,mt]; exact r.regs
  · rw [mu,mt]; exact r.data

end HarnessX86.Process
