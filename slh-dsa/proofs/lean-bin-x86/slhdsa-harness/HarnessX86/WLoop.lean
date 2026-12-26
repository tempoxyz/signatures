/- The branch at the end of each inlined SHAKE chain implements Algorithm 5.
Induct on the number of completed steps, not on an unrolled execution trace. -/
import HarnessX86.WChain
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

variable {p : Spec.Params}

theorem Step.loop (h : Step w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.body) (h12 : s.regs 12 = 0)
    (hi : i < 256) (pw : PreWords w z s.mem)
    (fam : p.family = .shake) (hn : p.n = w.n) (j : Nat) (hj : j ≤ 15) :
    ReachesRet image (BitVec.ofNat 64 (if j=15 then w.done else w.body)) s fun t =>
      Core w z t i ∧ t.regs 12 = BitVec.ofNat 64 j ∧ MemFrame s.mem t.mem (w.work z.base) ∧
      outBytes t.mem (z.base+w.x) w.n =
        Spec.chain p (outBytes s.mem (z.base+w.x) w.n) 0 j
          (outBytes s.mem z.seed w.n) {z.addr with word2 := i} := by
  induction j with
  | zero => exact ReachesRet.done pc ⟨c,h12,MemFrame.refl _ _,rfl⟩
  | succ j ih =>
    refine bind (ih (by omega)) ?_
    rintro t pt rt ⟨ct,t12,ft,et⟩
    rw [ite_eq_right (by omega : j ≠ 15)] at pt
    refine (h.run (e.workPass rt ft) ct pt t12 hi (by omega) (pw.pass h.shape ft)).mono ?_
    rintro u ⟨ku,fu,eu⟩
    refine ⟨ct.next ku,ku.2.2.2.1,ft.trans fu (fun _ _ f => ⟨f,f⟩),?_⟩
    have hf : w.frame = w.acc+264 := rfl
    have ex : w.x+w.n ≤ 96 := h.shape.good.2.2.2.1
    have pk := e.pkLo
    rw [eu,chainMsg,et,bytes_frame ft _ _ (by simp [work];omega)]
    simp only [Spec.chain, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Spec.F, fam, hn, Nat.zero_add, messageAddr]

end W
end HarnessX86.Process
