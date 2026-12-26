/- Composition at the process boundary. Unlike an external summary for
write_all, this proof executes its push, tests, loop exit and pop/ret. -/
import HarnessX86.Write
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem writeAll (s : State) (sp d n ret : Nat) (bs rest : Bytes) (exit : Nat)
    (pc : s.rip = 0x205900) (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 n)
    (hn : 0 < n) (hu : n ≤ 0x7ffff000) (lo : 16 ≤ sp) (hi : sp ≤ 2^47)
    (hw : s.mem.accessible (sp-16) 16 true) (ra : s.mem.readLE (sp-8) 8 = ret)
    (hr : ret < 2^47) (hd : d+n ≤ 2^47) (sep : d+n ≤ sp-16 ∨ sp ≤ d)
    (ha : s.mem.accessible d n false) (msg : outBytes s.mem d n = bs)
    (k : ∀ t : State, t.rip = BitVec.ofNat 64 ret → t.regs 4 = BitVec.ofNat 64 sp →
      saved s t → MemFrame s.mem t.mem [(sp-16,sp-8)] → Runs image t [] rest exit) :
    Runs image s [] (bs ++ rest) exit := by
  refine via (writeHead s sp pc h4 d n h7 h6 hn hu lo hi (accessible_mono _ hw (by omega) (by omega))) ?_
  rintro t pt ⟨t0,t7,t6,t2,t4,st,mt⟩
  have f : MemFrame s.mem t.mem [(sp-16,sp-8)] := by
    rw [mt];exact (memFrame_writeLE' _ _ _ _).mono (by simp;intros;omega)
  have out : getBytes t.mem d n = bs := (bytes_frame f d n (by simp;omega)).trans msg
  rw [← out]
  refine Runs.write (syscallAt pt (by decide +kernel))
    ⟨t0,t7,addrVal t6 (by omega),addrVal t2 (by omega)⟩ hu
    ((f.accessible _ _ _).trans ha) ?_
  intro c
  have sc : saved t (resume t c n t.mem) := by unfold saved;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine via (writeTail (resume t c n t.mem) sp n ret (by change t.rip+2 = _;rw [pt];rfl)
    t4 rfl t2 hn hu lo hi ((f.accessible _ _ _).trans hw)
    ((f.readLE _ _ (by simp <;> omega)).trans ra) hr) ?_
  rintro u pu ⟨u4,su,mu⟩
  exact k u pu u4 ((st.trans sc).trans su) (by rw [mu];exact f)

theorem finalCall (s : State) (sp : Nat) (pc : s.rip = 0x204aa3)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (lo : 16 ≤ sp) (hi : sp ≤ 2^47)
    (hw : s.mem.accessible (sp-16) 16 true) :
    ReachesRet image 0x205900 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = s.regs 7 ∧ t.regs 6 = s.regs 6 ∧
      t.mem = s.mem.writeLE (sp-8) 8 0x204aa8 := by
  janus64_run until [0x205900]
  all_goals bv_omega

theorem lastWrite (s : State) (sp d n : Nat) (bs : Bytes)
    (pc : s.rip = 0x204aa3) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 n)
    (hn : 0 < n) (hu : n ≤ 0x7ffff000) (lo : 16 ≤ sp) (hi : sp ≤ 2^47)
    (hw : s.mem.accessible (sp-16) 16 true) (hd : d+n ≤ 2^47) (sep : d+n ≤ sp-16 ∨ sp ≤ d)
    (ha : s.mem.accessible d n false) (msg : outBytes s.mem d n = bs) :
    Runs image s [] bs 0 := by
  refine via (finalCall s sp pc h4 lo hi hw) ?_
  rintro t pt ⟨t4,t7,t6,mt⟩
  rw [← List.append_nil bs]
  exact writeAll t sp d n 0x204aa8 bs [] 0 pt t4 (t7.trans h7) (t6.trans h6) hn hu lo hi
    (by rw [mt];exact hw) (by rw [mt,readLE_writeLE_self]) (by decide) hd sep
    (by rw [mt];exact ha) (by rw [mt,out_stable _ _ _ _ _ _ (by omega),msg])
    (fun t pt _ _ _ => halt0 t pt)

end HarnessX86.Process
