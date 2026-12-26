/-
Glue: the three abstract runs, the loop counter, the round-constant table and the return,
composed into the headline theorem about \`program\`.
-/
import KeccakX86.Sound
import KeccakX86.Segments

namespace KeccakX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Reading a concrete state through \`Agen\`'s variables -/

/-- Variables of \`Agen\`: registers \`0..15\`, slots \`16..46\`, the round constant \`47\` (given),
buffer lanes \`48..72\`. -/
def envOf (F P : Nat) (s : State) (w47 : W) (n : Nat) : W :=
  if n < 16 then s.regs n
  else if n < 47 then BitVec.ofNat 64 (s.mem.readLE (F + 8 * (n - 16)) 8)
  else if n = 47 then w47
  else BitVec.ofNat 64 (s.mem.readLE (P + 8 * (n - 48)) 8)

def slotV (F : Nat) (s : State) (j : Nat) : W := BitVec.ofNat 64 (s.mem.readLE (F + 8 * j) 8)

def locVal (F : Nat) (s : State) : Wh → W
  | .r n => s.regs n
  | .s j => slotV F s j

theorem rep_gen {F P : Nat} {m0 : Memory} {s : State} (w : W) {sp : Nat} (hsp : sp ≤ 31)
    (hrsp : s.regs 4 = BitVec.ofNat 64 (F + 8 * sp))
    (hout : ∀ a, ¬ ((F ≤ a ∧ a < F + 248) ∨ (P ≤ a ∧ a < P + 200)) → s.mem.bytes a = m0.bytes a)
    (hreg : s.mem.regions = m0.regions) :
    Rep { F := F, P := P, m0 := m0, env := envOf F P s w, ra := ra } { Agen with sp := sp } s := by
  refine ⟨fun r hr => ?_, hrsp, hsp, fun j hj => ?_, fun i hi => ?_, hout, hreg⟩
  · simp only [Agen, E.eval, envOf, if_pos hr.1]
  · simp only [Agen, E.eval, envOf]
    rw [if_neg (by omega), if_pos (by omega)]; congr 3; omega
  · simp only [Agen, E.eval, envOf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 3; omega

theorem locVal_of_rep {c : Ctx} {A : Abs} {s : State} (hr : Rep c A s) {w : Wh} (h : w.okB = true) :
    locVal c.F s w = (w.get A).eval c.env := by
  cases w with
  | r n =>
    simp only [Wh.okB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact hr.reg n ⟨h.1, h.2⟩
  | s j =>
    simp only [Wh.okB, decide_eq_true_eq] at h
    exact hr.slot j h

theorem envOf_var {F P : Nat} {s : State} {w47 : W} {w : Wh} (h : w.okB = true) :
    envOf F P s w47 w.var = locVal F s w := by
  cases w with
  | r n =>
    simp only [Wh.okB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    simp [envOf, Wh.var, locVal, h.1]
  | s j =>
    simp only [Wh.okB, decide_eq_true_eq] at h
    show envOf F P s w47 (16 + j) = slotV F s j
    unfold envOf slotV
    rw [if_neg (by omega), if_pos (by omega)]; congr 3; omega

theorem lanes_ok (i : Nat) (hi : i < 25) : (lw i).okB = true := by
  have := checkAll_ok
  simp only [checkAll, Bool.and_eq_true] at this
  exact List.all_eq_true.1 this.1.1.1 i (List.mem_range.2 hi)

theorem lanes_ne_r1 (i : Nat) (hi : i < 25) : lw i ≠ .r 1 := by
  have : (List.range 25).all (fun i => lw i != .r 1) = true := by decide
  have := List.all_eq_true.1 this i (List.mem_range.2 hi)
  simpa using this


/-! ## The three instructions outside the abstract runs -/

theorem decode_add : decode (window 1161) = some (.alu .add 64 (.reg 1) (.imm 8), 4) := by decide +kernel
theorem decode_jne : decode (window 1165) = some (.jcc 5 18446744073709550669, 6) := by decide +kernel
theorem decode_ret : decode (window 1381) = some (.ret 0, 1) := by decide +kernel

/-- \`add rcx, 8\` at offset 1161. -/
theorem step_add (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1161)) :
    Janus.Amd64.step (window 1161) s =
      .ok (((s.setReg 1 (s.regs 1 + 8)).setFlags (addFlags (s.regs 1) (8 : W) false).2).setRip
        (BitVec.ofNat 64 (base + 1165))) := by
  rw [step_of_decode decode_add]
  simp only [exec, execAlu, readSrc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, addFlags_false_fst, hrip, rip_toNat (show 1161 < codeLen by decide)]
  simp only [BitVec.ofNat_eq_ofNat, if_true, true_or]
  rfl

/-- \`jne\` at offset 1165, back to offset 224 while \`ZF\` is clear. -/
theorem step_jne (s : State) (z : Bool) (hrip : s.rip = BitVec.ofNat 64 (base + 1165))
    (hz : s.flags.zf = some z) :
    Janus.Amd64.step (window 1165) s =
      .ok (s.setRip (BitVec.ofNat 64 (base + if z then 1171 else 224))) := by
  rw [step_of_decode decode_jne]
  cases z with
  | true =>
    simp only [exec, condition, hz, hrip, rip_toNat (show 1165 < codeLen by decide)]
    simp only [Option.map_some, Bool.not_true, if_true]
    rfl
  | false =>
    simp only [exec, condition, hz, hrip, rip_toNat (show 1165 < codeLen by decide)]
    simp only [Option.map_some, Bool.not_false, if_true]
    have ht : BitVec.ofNat 64 (((BitVec.ofNat 64 ((base + 1165 + 6) % 2 ^ 64)).toNat +
        18446744073709550669) % 2 ^ 64) = BitVec.ofNat 64 (base + 224) := by
      unfold base; decide +kernel
    rw [ht]
    have hb : (BitVec.ofNat 64 (base + 224)).toNat < 2 ^ 47 := by unfold base; decide +kernel
    simp only [branchTo, hb, if_true, Bool.false_eq_true, if_false]

/-- \`ret\` at offset 1381. -/
theorem step_ret (s : State) (a v : Nat) (hrsp : s.regs 4 = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hacc : s.mem.accessible a 8 false = true) (hv : s.mem.readLE a 8 = v)
    (hv47 : v < 2 ^ 47) :
    Janus.Amd64.step (window 1381) s =
      .ok ((s.setReg 4 (s.regs 4 + 8)).setRip (BitVec.ofNat 64 v)) := by
  rw [step_of_decode decode_ret]
  have hlt : (BitVec.ofNat 64 v).toNat < 2 ^ 47 := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv47
  simp only [exec, hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, load, hacc, if_true, hv,
    branchTo]
  rw [if_pos (by rw [Nat.mod_eq_of_lt (by omega)]; exact hv47)]
  rfl

/-! ## Facts extracted from the kernel check -/

theorem resP_spec : ∃ A, resP = some A ∧ checkP A = true := by
  have h := checkAll_ok
  unfold checkAll at h
  revert h
  cases resP with
  | none => simp
  | some A => intro h; simp only [Bool.and_eq_true] at h; exact ⟨A, rfl, h.1.1.2⟩

theorem resL_spec : ∃ A, resL = some A ∧ checkL A = true := by
  have h := checkAll_ok
  unfold checkAll at h
  revert h
  cases resL with
  | none => simp
  | some A => intro h; simp only [Bool.and_eq_true] at h; exact ⟨A, rfl, h.1.2⟩

theorem resE_spec : ∃ A, resE = some A ∧ checkE A = true := by
  have h := checkAll_ok
  unfold checkAll at h
  revert h
  cases resE with
  | none => simp
  | some A => intro h; simp only [Bool.and_eq_true] at h; exact ⟨A, rfl, h.2⟩

/-- Where the prologue saves the callee-saved registers and the return address
(slots 24..30): \`rbx r12 r13 r14 r15 rbp\`, then the return address (variable 46 = slot 30). -/
def savVar (t : Nat) : Nat := [3, 12, 13, 14, 15, 5, 46].getD t 0

theorem checkP_spec {A : Abs} (h : checkP A = true) :
    A.sp = 16 ∧ (∀ i, i < 25 → (lw i).get A = .var (48 + i)) ∧ A.R 1 = .lit (2 ^ 64 - 192) ∧
      A.S 19 = .var 7 ∧ (∀ t, t < 7 → A.S (24 + t) = .var (savVar t)) := by
  simp only [checkP, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  match t, ht with
  | 0, _ => exact h5
  | 1, _ => exact h6
  | 2, _ => exact h7
  | 3, _ => exact h8
  | 4, _ => exact h9
  | 5, _ => exact h10
  | 6, _ => exact h11
  | t + 7, h => exact absurd h (by omega)

theorem checkL_spec {A : Abs} (h : checkL A = true) :
    A.sp = 16 ∧ A.R 1 = .var 1 ∧ A.S 19 = .var 35 ∧ (∀ t, t < 7 → A.S (24 + t) = .var (40 + t)) ∧
      (∀ i, i < 25 → E.norm ((lw i).get A) = E.norm (roundE L (.var 47) i)) := by
  simp only [checkL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem checkE_spec {A : Abs} (h : checkE A = true) :
    A.sp = 30 ∧ (∀ i, i < 25 → A.B i = .var (lw i).var) ∧ A.R 3 = .var 40 ∧ A.R 12 = .var 41 ∧
      A.R 13 = .var 42 ∧ A.R 14 = .var 43 ∧ A.R 15 = .var 44 ∧ A.R 5 = .var 45 ∧ A.S 30 = .var 46 := by
  simp only [checkE, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## The round-constant table in memory -/

def rdL (l : List Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => l.getD o 0 + 256 * rdL l (o + 1) n

theorem readLE_rdL {m : Memory} {l : List Nat} {b : Nat} : ∀ n o,
    (∀ i, o ≤ i → i < o + n → (m.bytes (b + i)).toNat = l.getD i 0) → m.readLE (b + o) n = rdL l o n
  | 0, o, _ => rfl
  | n + 1, o, h => by
    rw [readLE_succ, rdL, h o (Nat.le_refl _) (by omega), show b + o + 1 = b + (o + 1) by omega,
      readLE_rdL n (o + 1) (fun i h1 h2 => h i (by omega) (by omega))]

set_option maxRecDepth 20000 in
theorem rodata_len : rodata.length = 192 := by rfl

set_option maxRecDepth 20000 in
theorem rc_table : ∀ k, k < 24 → BitVec.ofNat 64 (rdL rodata (8 * k) 8) = Spec.Keccak.rc[k]! := by
  decide +kernel

theorem data_facts {m : Memory} (h : program.DataLoaded m) :
    (∃ r ∈ m.regions, r.base ≤ rodataBase ∧ rodataBase + 192 ≤ r.base + r.size ∧
      r.base + r.size ≤ 2 ^ 48 ∧ r.writable = false) ∧
    ∀ i, i < 192 → (m.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by
  obtain ⟨hr, hb⟩ := h { name := ".rodata", base := rodataBase, bytes := rodata } (by simp [program])
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
    obtain ⟨r, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    rw [rodata_len] at h2
    exact ⟨r, hm, h1, h2, h3, h4⟩
  · rw [hb i (by rw [rodata_len]; exact hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [rodata_len]; exact hi)]
    rfl

theorem rc_word {m : Memory} (h : program.DataLoaded m) {k : Nat} (hk : k < 24) :
    BitVec.ofNat 64 (m.readLE (rodataBase + 8 * k) 8) = Spec.Keccak.rc[k]! := by
  rw [readLE_rdL 8 (8 * k) (fun i h1 h2 => (data_facts h).2 i (by omega))]
  exact rc_table k hk

/-! ## The specification, round by round -/

/-- The state after the first \`k\` rounds. -/
def iter (k : Nat) (a : Spec.Keccak.State) : Spec.Keccak.State :=
  (Spec.Keccak.rc.toList.take k).foldl Spec.Keccak.round a

theorem round_size (a : Spec.Keccak.State) (c : W) : (Spec.Keccak.round a c).size = 25 := by
  rw [round_eq]; simp

theorem foldl_round_size (l : List W) : ∀ (a : Spec.Keccak.State), a.size = 25 →
    (l.foldl Spec.Keccak.round a).size = 25 := by
  induction l with
  | nil => intro a h; exact h
  | cons c l ih => intro a _; rw [List.foldl_cons]; exact ih _ (round_size a c)

theorem iter_size {a : Spec.Keccak.State} (h : a.size = 25) (k : Nat) : (iter k a).size = 25 :=
  foldl_round_size _ _ h

theorem rc_len : Spec.Keccak.rc.toList.length = 24 := by rfl

theorem iter_succ (a : Spec.Keccak.State) {k : Nat} (hk : k < 24) :
    iter (k + 1) a = Spec.Keccak.round (iter k a) Spec.Keccak.rc[k]! := by
  unfold iter
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem (by rw [rc_len]; exact hk)]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, Array.getElem_toList]
  rw [getElem!_pos Spec.Keccak.rc k (by rw [← Array.length_toList, rc_len]; exact hk)]

theorem iter_24 (a : Spec.Keccak.State) : iter 24 a = Spec.Keccak.permute a := by
  unfold iter Spec.Keccak.permute
  rw [List.take_of_length_le (by rw [rc_len]; exact Nat.le_refl _), Array.foldl_toList]

/-! ## The round loop -/

/-- What the caller provides: a writable frame \`[F, F + 248)\` (the return address is its last
slot) and a writable 200-byte buffer at \`P\`, disjoint, with the round-constant table loaded. -/
structure Setup (F P : Nat) (m0 : Memory) : Prop where
  fr : m0.accessible F 248 true = true
  bu : m0.accessible P 200 true = true
  disj : F + 248 ≤ P ∨ P + 200 ≤ F
  data : program.DataLoaded m0

/-- The state at the top of round \`k\` (offset 224). -/
structure Inv (F P : Nat) (m0 : Memory) (sav : Nat → W) (a0 : Spec.Keccak.State) (k : Nat)
    (s : State) : Prop where
  rsp : s.regs 4 = BitVec.ofNat 64 (F + 8 * 16)
  rcx : s.regs 1 = BitVec.ofNat 64 (2 ^ 64 - 192 + 8 * k)
  p19 : slotV F s 19 = BitVec.ofNat 64 P
  sav : ∀ t, t < 7 → slotV F s (24 + t) = sav t
  lanes : ∀ i, i < 25 → locVal F s (lw i) = (iter k a0)[i]!
  out : ∀ a, ¬ ((F ≤ a ∧ a < F + 248) ∨ (P ≤ a ∧ a < P + 200)) → s.mem.bytes a = m0.bytes a
  regions : s.mem.regions = m0.regions

theorem Setup.wf {F P : Nat} {m0 : Memory} (h : Setup F P m0) {cfg : Cfg} {env : Nat → W} {ra : Nat}
    (hpv : env cfg.pv = BitVec.ofNat 64 P) (hrc : cfg.rcOn = false) :
    WF cfg { F := F, P := P, m0 := m0, env := env, ra := ra } :=
  ⟨h.fr, h.bu, h.disj, hpv, fun h' => absurd (hrc.symm.trans h') (by decide)⟩

theorem Setup.wfL {F P : Nat} {m0 : Memory} (h : Setup F P m0) {env : Nat → W} {k : Nat}
    (hk : k < 24) (hpv : env 35 = BitVec.ofNat 64 P)
    (h1 : env 1 = BitVec.ofNat 64 (2 ^ 64 - 192 + 8 * k))
    (h47 : env 47 = BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8)) :
    WF cfgL { F := F, P := P, m0 := m0, env := env, ra := rodataBase + 8 * k } := by
  obtain ⟨r, hm, hb1, hb2, hb3, hw⟩ := (data_facts h.data).1
  have hF := ((accessible_iff m0 F 248 true).1 h.fr).2 rfl r hm
  have hP := ((accessible_iff m0 P 200 true).1 h.bu).2 rfl r hm
  rw [hw] at hF hP
  simp only [Bool.false_eq_true, false_or] at hF hP
  refine ⟨h.fr, h.bu, h.disj, hpv, fun _ => ⟨?_, ?_, ?_, ?_, h47⟩⟩
  · show ((env 1).toNat + 0x200288) % 2 ^ 64 = rodataBase + 8 * k
    rw [h1, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold rodataBase; omega
  · show m0.accessible (rodataBase + 8 * k) 8 false = true
    exact (accessible_iff m0 _ 8 false).2
      ⟨⟨r, hm, by omega, by omega, hb3, Or.inl rfl⟩, fun h => absurd h (by decide)⟩
  · show rodataBase + 8 * k + 8 ≤ F ∨ F + 248 ≤ rodataBase + 8 * k; omega
  · show rodataBase + 8 * k + 8 ≤ P ∨ P + 200 ≤ rodataBase + 8 * k; omega

def ctxOf (F P : Nat) (m0 : Memory) (s : State) (w : W) (ra : Nat) : Ctx :=
  { F := F, P := P, m0 := m0, env := envOf F P s w, ra := ra }

theorem rcx_next {k : Nat} (hk : k < 24) :
    BitVec.ofNat 64 (2 ^ 64 - 192 + 8 * k) + 8 = BitVec.ofNat 64 (2 ^ 64 - 192 + 8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (8 : W).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, h8]
  omega

theorem rcx_zero {k : Nat} (hk : k < 24) :
    (BitVec.ofNat 64 (2 ^ 64 - 192 + 8 * (k + 1)) = 0) ↔ k + 1 = 24 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    have h0 : (0 : W).toNat = 0 := rfl
    simp only [BitVec.toNat_ofNat, Nat.reducePow, h0] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h0 : (0 : W).toNat = 0 := rfl
    simp only [BitVec.toNat_ofNat, Nat.reducePow, h0]
    omega

theorem addFlags_zf (x y : W) : (addFlags x y false).2.zf = some (decide ((addFlags x y false).1 = 0)) :=
  rfl

theorem notExit {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) :
    (BitVec.ofNat 64 (base + pc)).toNat ≠ (program.withExit ret).exitAddr := by
  rw [rip_toNat hpc, Program.exitAddr_withExit]; unfold OutCode at hret; omega

theorem single_at {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen) {s s' : State}
    (hrip : s.rip = BitVec.ofNat 64 (base + pc)) (hst : Janus.Amd64.step (window pc) s = .ok s') :
    Program.Steps (program.withExit ret) s 1 s' :=
  Program.Steps.single (by rw [hrip]; exact notExit hret hpc) (stubAt_none ret _)
    (by rw [hrip, rip_toNat hpc]; exact fetch_at ret pc hpc) hst

theorem envOf_47 {F P : Nat} {s : State} {w : W} : envOf F P s w 47 = w := by
  simp [envOf]

theorem locVal_of_rep' {F P : Nat} {m0 : Memory} {env : Nat → W} {ra : Nat} {A : Abs} {s : State}
    (hr : Rep { F := F, P := P, m0 := m0, env := env, ra := ra } A s) {w : Wh} (h : w.okB = true) :
    locVal F s w = (w.get A).eval env :=
  locVal_of_rep hr h

/-- One round on the lanes: the abstract run's lane expressions are the specification round. -/
theorem lane_step {F P : Nat} {m0 : Memory} {env : Nat → W} {ra : Nat} {AL : Abs} {s1 : State}
    {a : Spec.Keccak.State} {cv : W} (ha : a.size = 25)
    (hrep1 : Rep { F := F, P := P, m0 := m0, env := env, ra := ra } AL s1)
    (hln : ∀ i, i < 25 → E.norm ((lw i).get AL) = E.norm (roundE L (.var 47) i))
    (hL : ∀ j, j < 25 → env (lw j).var = a[j]!) (hc : env 47 = cv) :
    ∀ i, i < 25 → locVal F s1 (lw i) = (Spec.Keccak.round a cv)[i]! := by
  intro i hi
  rw [locVal_of_rep' hrep1 (lanes_ok i hi), ← E.norm_eval, hln i hi, E.norm_eval]
  refine eval_roundE (c := .var 47) (fun j => ?_) hc i hi
  unfold L
  split
  · rename_i hj; exact hL j hj
  · rename_i hj
    rw [getElem!_neg _ _ (by rw [ha]; omega)]; rfl

theorem body {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (ha0 : a0.size = 25) (hret : OutCode ret) {k : Nat} (hk : k < 24)
    {s : State} (hI : Inv F P m0 sav a0 k s) (hrip : s.rip = BitVec.ofNat 64 (base + 224)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ Inv F P m0 sav a0 (k + 1) s' ∧
      s'.rip = BitVec.ofNat 64 (base + if k + 1 = 24 then 1171 else 224) := by
  obtain ⟨AL, hres, hchk⟩ := resL_spec
  obtain ⟨hsp, hr1, hs19, hsv, hln⟩ := checkL_spec hchk
  have hrep : Rep (ctxOf F P m0 s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8))
      (rodataBase + 8 * k)) Agen s :=
    rep_gen (sp := 16) _ (by decide) hI.rsp hI.out hI.regions
  have e35 : envOf F P s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8)) 35 = BitVec.ofNat 64 P :=
    (envOf_var (w := .s 19) rfl).trans hI.p19
  have e1 : envOf F P s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8)) 1 = s.regs 1 :=
    envOf_var (w := .r 1) rfl
  have hwf := hS.wfL hk e35 (e1.trans hI.rcx) rfl
  obtain ⟨k1, s1, hst1, hrep1, hrip1⟩ :=
    runA_sound hwf hret 400 224 Agen AL s (by unfold resL at hres; exact hres) hrep hrip
  have hr1v : s1.regs 1 = s.regs 1 := by
    rw [hrep1.reg 1 (by decide), hr1]; exact e1
  -- \`add rcx, 8\`
  have hst2 := step_add s1 hrip1
  -- \`jne\`
  have hz : (((s1.setReg 1 (s1.regs 1 + 8)).setFlags (addFlags (s1.regs 1) (8 : W) false).2).setRip
      (BitVec.ofNat 64 (base + 1165))).flags.zf = some (decide (k + 1 = 24)) := by
    show (addFlags (s1.regs 1) (8 : W) false).2.zf = _
    rw [addFlags_zf, addFlags_false_fst, hr1v, hI.rcx, rcx_next hk]
    simp only [rcx_zero hk]
  have hst3 := step_jne _ _ rfl hz
  refine ⟨k1 + 1 + 1, _, (hst1.trans (single_at hret (by decide) hrip1 hst2)).trans
    (single_at hret (by decide) rfl hst3), ?_, ?_⟩
  · have hreg : ∀ n, n ≠ 1 → ((((s1.setReg 1 (s1.regs 1 + 8)).setFlags
        (addFlags (s1.regs 1) (8 : W) false).2).setRip (BitVec.ofNat 64 (base + 1165))).setRip
        (BitVec.ofNat 64 (base + if decide (k + 1 = 24) = true then 1171 else 224))).regs n =
        s1.regs n := by
      intro n hn; simp only [State.setRip, State.setFlags, State.setReg, if_neg hn]
    have hloc : ∀ w, w ≠ .r 1 → locVal F ((((s1.setReg 1 (s1.regs 1 + 8)).setFlags
        (addFlags (s1.regs 1) (8 : W) false).2).setRip (BitVec.ofNat 64 (base + 1165))).setRip
        (BitVec.ofNat 64 (base + if decide (k + 1 = 24) = true then 1171 else 224))) w =
        locVal F s1 w := by
      intro w hw
      cases w with
      | r n => exact hreg n (fun h => hw (by rw [h]))
      | s j => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, hrep1.out, hrep1.regions⟩
    · rw [hreg 4 (by decide), hrep1.rsp, hsp]
    · simp only [State.setRip, State.setFlags, State.setReg, ↓reduceIte]
      rw [hr1v, hI.rcx, rcx_next hk]
    · show slotV F s1 19 = _
      have := hrep1.slot 19 (by decide)
      simp only at this
      rw [slotV, this, hs19]; exact e35
    · intro t ht
      show slotV F s1 (24 + t) = _
      have := hrep1.slot (24 + t) (by omega)
      simp only at this
      rw [slotV, this, hsv t ht, ← hI.sav t ht]
      have hv : 40 + t = (Wh.s (24 + t)).var := by simp only [Wh.var]; omega
      show envOf F P s _ (40 + t) = _
      rw [hv, envOf_var (by simp only [Wh.okB, decide_eq_true_eq]; omega)]
      rfl
    · intro i hi
      rw [hloc _ (lanes_ne_r1 i hi), iter_succ a0 hk]
      exact lane_step (iter_size ha0 k) hrep1 hln
        (fun j hj => (envOf_var (lanes_ok j hj)).trans (hI.lanes j hj))
        (envOf_47.trans (rc_word hS.data hk)) i hi
  · simp only [decide_eq_true_eq]; rfl

theorem loop {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (ha0 : a0.size = 25) (hret : OutCode ret) :
    ∀ n k s, k + n = 23 → Inv F P m0 sav a0 k s → s.rip = BitVec.ofNat 64 (base + 224) →
      ∃ j s', Program.Steps (program.withExit ret) s j s' ∧ Inv F P m0 sav a0 24 s' ∧
        s'.rip = BitVec.ofNat 64 (base + 1171) := by
  intro n
  induction n with
  | zero =>
    intro k s hk hI hrip
    obtain ⟨j, s', h1, h2, h3⟩ := body hS ha0 hret (by omega) hI hrip
    have hk' : k + 1 = 24 := by omega
    rw [hk'] at h2
    rw [if_pos hk'] at h3
    exact ⟨j, s', h1, h2, h3⟩
  | succ n ih =>
    intro k s hk hI hrip
    obtain ⟨j, s', h1, h2, h3⟩ := body hS ha0 hret (by omega) hI hrip
    rw [if_neg (by omega)] at h3
    obtain ⟨j2, s2, g1, g2, g3⟩ := ih (k + 1) s' (by omega) h2 h3
    exact ⟨j + j2, s2, h1.trans g1, g2, g3⟩

/-! ## Prologue and epilogue -/

/-- The 25 little-endian lanes of the buffer at \`P\`. -/
def lanesAt (m : Memory) (P : Nat) : Spec.Keccak.State :=
  Array.ofFn (n := 25) fun i => BitVec.ofNat 64 (m.readLE (P + 8 * i.val) 8)

theorem lanesAt_size (m : Memory) (P : Nat) : (lanesAt m P).size = 25 := by simp [lanesAt]

theorem lanesAt_get (m : Memory) (P : Nat) {i : Nat} (hi : i < 25) :
    (lanesAt m P)[i]! = BitVec.ofNat 64 (m.readLE (P + 8 * i) 8) := by
  rw [getElem!_pos _ _ (by rw [lanesAt_size]; exact hi)]
  simp [lanesAt]

theorem envOf_buf {F P : Nat} {s : State} {w : W} (i : Nat) :
    envOf F P s w (48 + i) = BitVec.ofNat 64 (s.mem.readLE (P + 8 * i) 8) := by
  unfold envOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 3; omega

theorem prologue {F P : Nat} {ret : Nat} {s0 : State} (hS : Setup F P s0.mem) (hret : OutCode ret)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 240))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 P) :
    ∃ j s', Program.Steps (program.withExit ret) s0 j s' ∧
      Inv F P s0.mem (fun t => envOf F P s0 0 (savVar t)) (lanesAt s0.mem P) 0 s' ∧
      s'.rip = BitVec.ofNat 64 (base + 224) := by
  obtain ⟨AP, hres, hchk⟩ := resP_spec
  obtain ⟨hsp, hln, hr1, hs19, hsv⟩ := checkP_spec hchk
  have hrep : Rep (ctxOf F P s0.mem s0 0 0) Aentry s0 :=
    rep_gen (sp := 30) _ (by decide) hrsp (fun _ _ => rfl) rfl
  have e7 : envOf F P s0 0 7 = BitVec.ofNat 64 P := (envOf_var (w := .r 7) rfl).trans hrdi
  have hwf : WF cfgP { F := F, P := P, m0 := s0.mem, env := envOf F P s0 0, ra := 0 } :=
    hS.wf e7 rfl
  obtain ⟨k1, s1, hst1, hrep1, hrip1⟩ :=
    runA_sound hwf hret 400 0 Aentry AP s0 (by unfold resP at hres; exact hres) hrep
      (by rw [hrip]; rfl)
  refine ⟨k1, s1, hst1, ⟨?_, ?_, ?_, ?_, ?_, hrep1.out, hrep1.regions⟩, hrip1⟩
  · rw [hrep1.rsp, hsp]
  · rw [hrep1.reg 1 (by decide), hr1]; rfl
  · have := hrep1.slot 19 (by decide)
    simp only at this
    rw [slotV, this, hs19]; exact e7
  · intro t ht
    have := hrep1.slot (24 + t) (by omega)
    simp only at this
    rw [slotV, this, hsv t ht]; rfl
  · intro i hi
    rw [locVal_of_rep' hrep1 (lanes_ok i hi), hln i hi]
    show envOf F P s0 0 (48 + i) = (lanesAt s0.mem P)[i]!
    rw [envOf_buf, lanesAt_get _ _ hi]

theorem epilogue {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (hret : OutCode ret) {s : State} (hI : Inv F P m0 sav a0 24 s)
    (hrip : s.rip = BitVec.ofNat 64 (base + 1171)) :
    ∃ j s', Program.Steps (program.withExit ret) s j s' ∧
      s'.rip = BitVec.ofNat 64 (base + 1381) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 8 * 30) ∧
      (∀ i, i < 25 → BitVec.ofNat 64 (s'.mem.readLE (P + 8 * i) 8) = (iter 24 a0)[i]!) ∧
      s'.regs 3 = sav 0 ∧ s'.regs 12 = sav 1 ∧ s'.regs 13 = sav 2 ∧ s'.regs 14 = sav 3 ∧
      s'.regs 15 = sav 4 ∧ s'.regs 5 = sav 5 ∧ slotV F s' 30 = sav 6 ∧
      (∀ a, ¬ ((F ≤ a ∧ a < F + 248) ∨ (P ≤ a ∧ a < P + 200)) → s'.mem.bytes a = m0.bytes a) ∧
      s'.mem.regions = m0.regions := by
  obtain ⟨AE, hres, hchk⟩ := resE_spec
  obtain ⟨hsp, hB, h3, h12, h13, h14, h15, h5, h30⟩ := checkE_spec hchk
  have hrep : Rep (ctxOf F P m0 s 0 0) Agen s :=
    rep_gen (sp := 16) _ (by decide) hI.rsp hI.out hI.regions
  have e35 : envOf F P s 0 35 = BitVec.ofNat 64 P := (envOf_var (w := .s 19) rfl).trans hI.p19
  have hwf : WF cfgE { F := F, P := P, m0 := m0, env := envOf F P s 0, ra := 0 } := hS.wf e35 rfl
  obtain ⟨k1, s1, hst1, hrep1, hrip1⟩ :=
    runA_sound hwf hret 400 1171 Agen AE s (by unfold resE at hres; exact hres) hrep hrip
  have es : ∀ t, t < 7 → envOf F P s 0 (40 + t) = sav t := by
    intro t ht
    have hv : 40 + t = (Wh.s (24 + t)).var := by simp only [Wh.var]; omega
    rw [hv, envOf_var (by simp only [Wh.okB, decide_eq_true_eq]; omega)]
    exact hI.sav t ht
  refine ⟨k1, s1, hst1, hrip1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrep1.out, hrep1.regions⟩
  · rw [hrep1.rsp, hsp]
  · intro i hi
    have := hrep1.buf i hi
    simp only at this
    rw [this, hB i hi]
    show envOf F P s 0 (lw i).var = _
    rw [envOf_var (lanes_ok i hi)]; exact hI.lanes i hi
  · rw [hrep1.reg 3 (by decide), h3]; exact es 0 (by decide)
  · rw [hrep1.reg 12 (by decide), h12]; exact es 1 (by decide)
  · rw [hrep1.reg 13 (by decide), h13]; exact es 2 (by decide)
  · rw [hrep1.reg 14 (by decide), h14]; exact es 3 (by decide)
  · rw [hrep1.reg 15 (by decide), h15]; exact es 4 (by decide)
  · rw [hrep1.reg 5 (by decide), h5]; exact es 5 (by decide)
  · have := hrep1.slot 30 (by decide)
    simp only at this
    rw [slotV, this, h30]; exact es 6 (by decide)

/-! ## The headline theorem -/

theorem arr_eq {a b : Array W} (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ i, i < 25 → a[i]! = b[i]!) : a = b := by
  apply Array.ext (ha.trans hb.symm)
  intro i h1 h2
  have := h i (ha ▸ h1)
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- **\`slhdsa::shake256::permute\` computes Keccak-f[1600].**

Called (\`rip\` at the symbol, \`rdi\` = \`P\`, return address \`ret\` at \`[rsp]\`, \`rsp = F + 240\`) with
the round-constant table loaded, a writable 248-byte stack window \`[F, F + 248)\` (the 240 bytes
below the return address and the return address itself) and a writable 200-byte buffer at \`P\`
disjoint from it, the function returns to \`ret\` (any address outside its own code and below
\`2^47\`) without faulting. On return the buffer holds \`Spec.Keccak.permute\` of its old contents,
\`rsp\` is popped past the return address, \`rbx rbp r12 r13 r14 r15\` are preserved, and no byte
outside the stack window and the buffer has changed. -/
theorem permute_correct (s0 : State) (F P : Nat) (hS : Setup F P s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 240))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 P)
    (hret : OutCode (s0.mem.readLE (F + 240) 8)) (hret47 : s0.mem.readLE (F + 240) 8 < 2 ^ 47) :
    ∃ n s', (program.withExit (s0.mem.readLE (F + 240) 8)).run n s0 = .ok (.returned s') ∧
      lanesAt s'.mem P = Spec.Keccak.permute (lanesAt s0.mem P) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE (F + 240) 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 248) ∧
      (∀ r, r ∈ [3, 5, 12, 13, 14, 15] → s'.regs r = s0.regs r) ∧
      (∀ a, ¬ ((F ≤ a ∧ a < F + 248) ∨ (P ≤ a ∧ a < P + 200)) → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions := by
  have hFb := accessible_bound s0.mem hS.fr
  obtain ⟨j1, s1, p1, I1, r1⟩ := prologue hS hret hrip hrsp hrdi
  obtain ⟨j2, s2, p2, I2, r2⟩ := loop hS (lanesAt_size _ _) hret 23 0 s1 rfl I1 r1
  obtain ⟨j3, s3, p3, r3, sp3, buf3, g3, g12, g13, g14, g15, g5, g30, out3, reg3⟩ :=
    epilogue hS hret I2 r2
  have hsp3 : s3.regs 4 = BitVec.ofNat 64 (F + 240) := by rw [sp3]
  have hacc : s3.mem.accessible (F + 240) 8 false = true := by
    rw [accessible_congr reg3]
    exact accessible_mono _ (accessible_read_of_write _ hS.fr) (by omega) (by omega)
  have hv : s3.mem.readLE (F + 240) 8 = s0.mem.readLE (F + 240) 8 := by
    have h1 : slotV F s3 30 = BitVec.ofNat 64 (s0.mem.readLE (F + 240) 8) := by
      rw [g30]; simp only [envOf, savVar]; rfl
    have h2 := congrArg BitVec.toNat h1
    have l1 := readLE_lt s3.mem (F + 240) 8
    have l2 := readLE_lt s0.mem (F + 240) 8
    simp only [slotV, BitVec.toNat_ofNat, show F + 8 * 30 = F + 240 by omega] at h2
    rw [Nat.mod_eq_of_lt (by simpa using l1), Nat.mod_eq_of_lt (by simpa using l2)] at h2
    exact h2
  have hst4 := step_ret s3 (F + 240) _ hsp3 (by omega) hacc hv hret47
  have hsteps := p1.trans (p2.trans (p3.trans (single_at hret (by decide) r3 hst4)))
  have hsav : ∀ t, t < 6 → envOf F P s0 0 (savVar t) = s0.regs (savVar t) := by
    intro t ht
    have : savVar t < 16 := by
      match t, ht with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    simp [envOf, this]
  refine ⟨_, _, Program.run_steps_exit hsteps ?_, ?_, rfl, ?_, ?_, out3, reg3⟩
  · simp only [State.setRip, Program.exitAddr_withExit, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [← iter_24]
    refine arr_eq (lanesAt_size _ _) (iter_size (lanesAt_size _ _) 24) (fun i hi => ?_)
    rw [lanesAt_get _ _ hi]
    exact buf3 i hi
  · simp only [State.setRip, State.setReg, ↓reduceIte]
    rw [hsp3]
    apply BitVec.eq_of_toNat_eq
    have h8 : (8 : W).toNat = 8 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
    omega
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g3.trans (hsav 0 (by decide))
    · exact g5.trans (hsav 5 (by decide))
    · exact g12.trans (hsav 1 (by decide))
    · exact g13.trans (hsav 2 (by decide))
    · exact g14.trans (hsav 3 (by decide))
    · exact g15.trans (hsav 4 (by decide))

end KeccakX86
