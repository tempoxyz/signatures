/- Proof of the harness's own x86-64 memcpy, including the 208-byte sponge copies. -/
import HarnessX86.Dispatch

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def copyMem (m : Memory) (d a n : Nat) : Memory :=
  { m with bytes := fun x => if d ≤ x ∧ x < d+n then m.bytes (a + (x-d)) else m.bytes x }

def saved (s t : State) : Prop := t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15

theorem mem_ext {m m' : Memory} (hr : m.regions = m'.regions)
    (hb : ∀ a, m.bytes a = m'.bytes a) : m = m' := by
  cases m; cases m'; simp; exact ⟨funext hb,hr⟩

theorem copy4 (s : State) (pc : s.rip = 0x2059b0#64) (d a n i : Nat)
    (h0 : s.regs 0 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h7 : s.regs 7 = BitVec.ofNat 64 i) (h2 : s.regs 2 = BitVec.ofNat 64 n)
    (h1 : s.regs 1 = 0) (hi : i + 4 ≤ n)
    (hd : d + n ≤ 2^47) (ha : a + n ≤ 2^47) (hne : d+n ≤ a ∨ a+n ≤ d)
    (hw : s.mem.accessible d n true) (hr : s.mem.accessible a n false) :
    ReachesRet image (0x2059e1#64) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 1 = 0 ∧ t.regs 2 = s.regs 2 ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = BitVec.ofNat 64 (i+4) ∧
      t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.flags.zf = some (decide (i + 4 = n)) ∧
      t.mem = copyMem s.mem (d+i) (a+i) 4 := by
  janus64_run until [0x2059e1]
  refine ⟨by bv_omega, by simp [saved, setRegF], ?_, ?_⟩
  · simp; omega
  · refine mem_ext rfl ?_
    intro x
    simp only [Janus.Arm64.Memory.writeLE, Janus.Arm64.Memory.readLE_one, copyMem]
    split
    · rw [ite_eq_left (by omega), show x = d + (i + 3) by omega]
      simp; congr 1 <;> omega
    split
    · rw [ite_eq_left (by omega), show x = d + (i + 2) by omega]
      simp; congr 1 <;> omega
    split
    · rw [ite_eq_left (by omega), show x = d + (i + 1) by omega]
      simp; congr 1 <;> omega
    split
    · rw [ite_eq_left (by omega), show x = d + i by omega]; simp
    · rw [ite_eq_right (by omega)]

theorem chain {p : Program} {s : State} {mid dest : W64} {P Q : State → Prop}
    (h : ReachesRet p mid s P)
    (k : ∀ t, t.rip = mid → P t → ReachesRet p dest t Q) : ReachesRet p dest s Q := by
  obtain ⟨a,t,ht,hp,hq⟩ := h
  obtain ⟨b,u,hu,hr,hf⟩ := k t hp hq
  exact ⟨a+b,u,ht.trans hu,hr,hf⟩

theorem saved.trans {s t u : State} (h : saved s t) (g : saved t u) : saved s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,
    g.2.2.2.1.trans h.2.2.2.1,g.2.2.2.2.1.trans h.2.2.2.2.1,g.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem copyMore (m : Memory) (d a n k : Nat) (h : d+n+k ≤ a ∨ a+n+k ≤ d) :
    copyMem (copyMem m d a n) (d+n) (a+n) k = copyMem m d a (n+k) := by
  refine mem_ext rfl ?_
  intro x
  simp only [copyMem]
  split
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]

theorem cagain (s : State) (pc : s.rip = 0x2059e1#64) (h : s.flags.zf = some false) :
    ReachesRet image 0x2059b0 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x2059b0]

theorem cdone (s : State) (pc : s.rip = 0x2059e1#64) (h : s.flags.zf = some true) (hc : s.regs 1 = 0) :
    ReachesRet image 0x205a01 s fun t => t.regs = s.regs ∧ t.mem = s.mem := by
  janus64_run [h] until [0x205a01]

theorem copy208Head (s : State) (pc : s.rip = 0x205990#64) (hn : s.regs 2 = 208) :
    ReachesRet image 0x2059b0 s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 1 = 0 ∧ t.regs 2 = 208 ∧
      t.regs 6 = s.regs 6 ∧ t.regs 7 = 0 ∧ t.regs 4 = s.regs 4 ∧
      saved s t ∧ t.mem = s.mem := by
  janus64_run until [0x2059b0]
  simp [saved, setRegF]

theorem copyRet (s : State) (pc : s.rip = 0x205a01#64)
    (hu : s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47)
    (ha : s.mem.accessible (s.regs 4).toNat 8 false) :
    ReachesRet image (retAddrOf s) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 4 = s.regs 4 + 8 ∧ saved s t ∧ t.mem = s.mem := by
  janus64_run
  simp [saved, setRegF]


theorem copyLoop (d a n : Nat) (hd : d + n ≤ 2^47) (ha : a + n ≤ 2^47)
    (hne : d+n ≤ a ∨ a+n ≤ d) (k : Nat) :
    ∀ (s : State) (i : Nat), i + 4 * (k+1) = n →
    s.rip = 0x2059b0#64 → s.regs 0 = BitVec.ofNat 64 d → s.regs 6 = BitVec.ofNat 64 a →
    s.regs 7 = BitVec.ofNat 64 i → s.regs 2 = BitVec.ofNat 64 n → s.regs 1 = 0 →
    s.mem.accessible d n true → s.mem.accessible a n false →
    ReachesRet image 0x205a01 s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 4 = s.regs 4 ∧ saved s t ∧
      t.mem = copyMem s.mem (d+i) (a+i) (4 * (k+1)) := by
  induction k with
  | zero =>
    intro s i hi hp h0 h6 h7 h2 h1 hw hr
    refine chain (copy4 s hp d a n i h0 h6 h7 h2 h1 (by omega) hd ha hne hw hr) ?_
    rintro t pt ⟨r0,r1,r2,r6,r7,r4,rs,zf,hm⟩
    have z : t.flags.zf = some true := by rw [zf, decide_eq_true (by omega)]
    refine chain (cdone t pt z r1) ?_
    rintro u pu ⟨ru,mu⟩
    refine ReachesRet.done pu ⟨by rw [ru,r0], by rw [ru,r4], ?_, mu.trans hm⟩
    simpa only [saved, ru] using rs
  | succ k ih =>
    intro s i hi hp h0 h6 h7 h2 h1 hw hr
    refine chain (copy4 s hp d a n i h0 h6 h7 h2 h1 (by omega) hd ha hne hw hr) ?_
    rintro t pt ⟨r0,r1,r2,r6,r7,r4,rs,zf,hm⟩
    have z : t.flags.zf = some false := by rw [zf, decide_eq_false (by omega)]
    refine chain (cagain t pt z) ?_
    rintro u pu ⟨ru,mu⟩
    have su : saved s u := by unfold saved; rw [ru]; exact rs
    refine chain (ih u (i+4) (by omega) pu (by rw [ru,r0,h0]) (by rw [ru,r6,h6])
      (by rw [ru,r7]) (by rw [ru,r2,h2]) (by rw [ru,r1]) (by rw [mu,hm]; exact hw)
      (by rw [mu,hm]; exact hr)) ?_
    rintro v pv ⟨v0,v4,vs,vm⟩
    refine ReachesRet.done pv ⟨by rw [v0,ru,r0], by rw [v4,ru,r4], su.trans vs, ?_⟩
    rw [vm,mu,hm, ← Nat.add_assoc d i, ← Nat.add_assoc a i, copyMore _ _ _ _ _ (by omega),
        show 4 + 4 * (k+1) = 4 * (k+1+1) by omega]

/-- Exact memory transformer, return register, callee-saved registers and
return slot for the 208-byte copies used by the SHAKE routines. -/
theorem copy208 (s : State) (pc : s.rip = 0x205990#64) (d a : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (h2 : s.regs 2 = 208)
    (hd : d + 208 ≤ 2^47) (ha : a + 208 ≤ 2^47) (hne : d+208 ≤ a ∨ a+208 ≤ d)
    (hw : s.mem.accessible d 208 true) (hr : s.mem.accessible a 208 false)
    (hdsp : d+208 ≤ (s.regs 4).toNat ∨ (s.regs 4).toNat+8 ≤ d)
    (hu : s.mem.readLE (s.regs 4).toNat 8 < 2 ^ 47)
    (hsp : s.mem.accessible (s.regs 4).toNat 8 false) :
    ReachesRet image (retAddrOf s) s fun t =>
      t.regs 0 = s.regs 7 ∧ t.regs 4 = s.regs 4 + 8 ∧ saved s t ∧
      t.mem = copyMem s.mem d a 208 := by
  refine chain (copy208Head s pc h2) ?_
  rintro t pt ⟨t0,t1,t2,t6,t7,t4,st,mt⟩
  refine chain (copyLoop d a 208 hd ha hne 51 t 0 rfl pt (t0.trans h7) (t6.trans h6)
    t7 t2 t1 (by rw [mt]; exact hw) (by rw [mt]; exact hr)) ?_
  rintro u pu ⟨u0,u4,su,mu⟩
  have em : u.mem = copyMem s.mem d a 208 := by rw [mu,mt]; rfl
  have er : u.mem.readLE (u.regs 4).toNat 8 = s.mem.readLE (s.regs 4).toNat 8 := by
    rw [u4,t4,em]
    apply le_eq
    intro x hx1 hx2; unfold copyMem
    exact ite_eq_right (by omega)
  have eq : retAddrOf s = retAddrOf u := by unfold retAddrOf; rw [er]
  rw [eq]
  refine (copyRet u pu (by rw [er]; exact hu) (by rw [u4,t4,em]; exact hsp)).mono ?_
  rintro v ⟨v0,v4,sv,mv⟩
  exact ⟨v0.trans (u0.trans t0), by rw [v4,u4,t4], st.trans (su.trans sv), mv.trans em⟩

end HarnessX86.Process
