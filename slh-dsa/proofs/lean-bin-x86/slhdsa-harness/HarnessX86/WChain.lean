/- One complete WOTS+ chain hash, including the loop-index update. -/
import HarnessX86.WDeliver
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


def Emit (w : W) : Prop :=
  ∀ (s : State) (sp j : Nat), s.rip = BitVec.ofNat 64 w.result →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 12 = BitVec.ofNat 64 j →
    j < 15 → sp%16 = 0 → sp+w.acc ≤ 2^47 → s.mem.accessible sp w.acc true →
    ReachesRet image (BitVec.ofNat 64 (if j+1=15 then w.done else w.body)) s fun t =>
      regsNext s t j ∧ MemFrame s.mem t.mem (w.work sp) ∧
      outBytes t.mem (sp+w.x) w.n = outBytes s.mem (sp+w.a) w.n

theorem emit16 : Emit w16 := by
  intro s sp j pc h4 h12 hj hal hs hw
  refine (update16 s sp j pc h4 h12 hj hal hs hw).mono ?_
  rintro t ⟨k,mt⟩
  rw [mt,copy_out]
  exact ⟨k,(copy_frame _ _ _ _).mono (fun _ _ h => ⟨h.2.1,trivial⟩),rfl⟩

theorem emit_step {head stop dst : Nat}
    (setup : ∀ s : State, s.rip = BitVec.ofNat 64 w.result →
      ReachesRet image (BitVec.ofNat 64 head) s fun t =>
        t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ kept s t ∧ t.mem = s.mem)
    (step : PullBodyAt head stop dst w.a w.n w.acc) (finish : Update w stop dst)
    (sep : dst+w.n ≤ w.a ∨ w.a+w.n ≤ dst) (lo : 96 ≤ dst) (hi : dst+w.n ≤ w.acc)
    (hn : 0 < w.n) : Emit w := by
  intro s sp j pc h4 h12 hj hal hs hw
  refine Process.chain (setup s pc) ?_
  rintro t pt ⟨t0,t15,kt,mt⟩
  refine Process.chain (pull_loop_at step sep sp hs w.n t 0 (Nat.zero_add _)
    (by rw [ite_eq_right (by omega : 0 ≠ w.n)];exact pt) (kt.2.1.trans h4) t0 t15
    (by rw [mt];exact hw)) ?_
  rintro u pu ⟨u4,u3,u5,u13,u12,u14,mu⟩
  rw [mt] at mu
  have ku : kept s u := kt.trans ⟨u3,u4.trans (kt.2.1.trans h4).symm,u5,u12,u13,u14⟩
  refine (finish u sp j pu u4 (ku.idx.trans h12) hj hal hs (by rw [mu];exact hw)).mono ?_
  rintro v ⟨k,mv⟩
  rw [mv,copy_out,mu]
  refine ⟨regsNext.prev ku k,?_,copy_out _ _ _ _⟩
  exact (copy_frame _ _ _ _).trans (copy_frame _ _ _ _) (by simp [work];intros;omega)

theorem emit24 : Emit w24 :=
  emit_step wSetup24 wPull24 update24 (by decide) (by decide) (by decide) (by decide)

theorem emit32 : Emit w32 :=
  emit_step wSetup32 wPull32 update32 (by decide) (by decide) (by decide) (by decide)

structure Step (w : W) : Prop extends Middle w where
  zero : Zero w
  pad : Pad w
  emit : Emit w

theorem step16 : Step w16 := ⟨mid16,zero16,pad16,emit16⟩
theorem step24 : Step w24 := ⟨mid24,zero24,pad24,emit24⟩
theorem step32 : Step w32 := ⟨mid32,zero32,pad32,emit32⟩

theorem Step.tail (h : Step w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.copied)
    (hm : s.mem.readLE (z.base+w.a+200) 8 = w.n+32+w.n) :
    ReachesRet image (BitVec.ofNat 64 w.result) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (w.live z.base) ∧
      lanesAt t.mem (z.base+w.a) = Spec.Keccak.finalize (sponge s.mem (z.base+w.a)) := by
  obtain ⟨_,hu,_,_,a,ab,be,_,_,_,_,_,_,ro,hr,_⟩ := h.shape.good
  have lo := e.lo
  have hf : w.frame = w.acc+264 := rfl
  have hi := e.top
  refine bind (h.zero s z.base pc c.r4 e.al (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t pt rt ⟨tr,ft,et⟩
  have e' := e.livePass rt ft
  have tp : t.mem.readLE (z.base+w.a+200) 8 = w.n+32+w.n := (congrArg Prod.snd et).trans hm
  refine Process.chain (h.pad t z.base pt (by rw [tr,c.r4]) (by rw [tr,c.r13]) (by omega) (by omega)
    (e'.wr (by omega) (by omega)) tp) ?_
  rintro u pu ⟨u4,u7,su,mu⟩
  refine (pad_call t u z.base (z.base+w.a) _ w.result pu u4 u7 mu hr (Or.inr ro)
    (by omega) (by omega) (by omega) (e'.wr (by omega) (by omega))
    (e'.wr (by omega) (by omega)) e'.const.data (by omega) tp).mono ?_
  rintro v ⟨v4,sv,fv,ev⟩
  have kv := kept.ofSaved (su.trans sv) (v4.trans (by rw [tr,c.r4]))
  rw [ev,et]
  exact ⟨by unfold kept at kv;rw [tr] at kv;exact kv,ft.trans fv (by simp [live];intros;omega),rfl⟩

theorem Step.run (h : Step w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.body) (h12 : s.regs 12 = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (pw : PreWords w z s.mem) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=15 then w.done else w.body)) s fun t =>
      regsNext s t j ∧ MemFrame s.mem t.mem (w.work z.base) ∧
      outBytes t.mem (z.base+w.x) w.n = Spec.shake256 (w.chainMsg z i j s.mem) w.n := by
  have lo := e.lo
  have top := e.top
  have hf : w.frame = w.acc+264 := rfl
  refine bind (h.toMiddle.ready e c pc h12 hi hj pw) ?_
  rintro t pt rt ⟨kt,ft,tp,et⟩
  refine Process.chain (h.tail (e.livePass rt ft) (c.pass kt) pt tp) ?_
  rintro u pu ⟨ku,fu,eu⟩
  have su := kt.trans ku
  have f := ft.trans (rs'':=w.live z.base) fu (fun _ _ h => ⟨h,h⟩)
  refine (h.emit u z.base j pu (su.2.1.trans c.r4) (su.idx.trans h12) hj e.al
    (by omega) (by rw [f.accessible];exact e.wr (by omega) (by omega))).mono ?_
  rintro v ⟨k,fv,ev⟩
  refine ⟨regsNext.prev su k,(sub_work f).trans fv (fun _ _ h => ⟨h,h⟩),?_⟩
  have hn := h.shape.good.2.1
  rw [ev,Spec.shake256,← show sponge t.mem (z.base+w.a) = (w.chainMsg z i j s.mem).foldl
    Spec.Keccak.feed Spec.Keccak.initial from et,← eu,squeeze_get _ _ _ _ (by omega),Nat.add_zero]

end W
end HarnessX86.Process
