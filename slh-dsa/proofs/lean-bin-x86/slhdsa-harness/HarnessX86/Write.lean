/- Linux write_all: one positive full transfer followed by the actual
loop exit and RET. RCX, R11 and flags are not assumed preserved. -/
import HarnessX86.Frame
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem writeHead (s : State) (sp : Nat) (pc : s.rip = 0x205900)
    (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8)) (d n : Nat)
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 n)
    (hn : 0 < n) (hu : n ≤ 0x7ffff000) (lo : 16 ≤ sp) (hi : sp ≤ 2^47)
    (hw : s.mem.accessible (sp-16) 8 true) :
    ReachesRet image 0x205925 s fun t =>
      t.regs 0 = 1 ∧ t.regs 7 = 1 ∧ t.regs 6 = BitVec.ofNat 64 d ∧ t.regs 2 = BitVec.ofNat 64 n ∧
      t.regs 4 = BitVec.ofNat 64 (sp-16) ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-16) 8 (s.regs 0).toNat := by
  janus64_run until [0x205925,0x205939]
  all_goals first | bv_omega | (simp [saved,setRegF,Nat.sub_sub] <;> bv_omega)

theorem writeTail (s : State) (sp n ret : Nat) (pc : s.rip = 0x205927)
    (h4 : s.regs 4 = BitVec.ofNat 64 (sp-16)) (h0 : s.regs 0 = BitVec.ofNat 64 n)
    (h2 : s.regs 2 = BitVec.ofNat 64 n) (hn : 0 < n) (hu : n ≤ 0x7ffff000)
    (lo : 16 ≤ sp) (hi : sp ≤ 2^47) (hw : s.mem.accessible (sp-16) 16 true)
    (hra : s.mem.readLE (sp-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ t.mem = s.mem := by
  have ra : s.mem.readLE (sp-16+8) 8 = ret := by rw [show sp-16+8 = sp-8 by omega,hra]
  janus64_run until [0x205946,0x20593b,0x205920]
  all_goals first | (exfalso; simp [BitVec.msb_eq_decide] at hbr; omega) | (simp [saved,setRegF] <;> bv_omega)

theorem halt0 (s : State) (pc : s.rip = 0x204aa8) : Runs image s [] [] 0 := by
  have h : ReachesRet image 0x204aaf s fun t => t.regs 0 = 60 ∧ t.regs 7 = 0 := by
    janus64_run until [0x204aaf]
    all_goals exact ReachesRet.done rfl ⟨rfl,rfl⟩
  refine via h ?_
  rintro t pt ⟨a,b⟩
  exact Runs.exit (by unfold isSyscall;rw [pt];decide +kernel) a b (by decide)

end HarnessX86.Process
