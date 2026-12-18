import HarnessX86.WClone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


theorem Env.livePass {m m' : Memory} (e : Env w z m) (reg : m'.regions = m.regions)
    (f : MemFrame m m' (w.live z.base)) : Env w z m' :=
  e.pass f reg (by have := e.lo; simp [live];omega)

theorem Env.workPass {m m' : Memory} (e : Env w z m) (reg : m'.regions = m.regions)
    (f : MemFrame m m' (w.work z.base)) : Env w z m' :=
  e.pass f reg (by have := e.lo; simp [work];omega)

theorem Middle.msg (h : Middle w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.cloned) (p : s.mem.readLE (z.base+w.b+200) 8 = w.n+32) :
    ReachesRet image (BitVec.ofNat 64 w.third.done) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (w.live z.base) ∧
      t.mem.readLE (z.base+w.b+200) 8 = w.n+32+w.n ∧
      sponge t.mem (z.base+w.b) = (outBytes s.mem (z.base+w.x) w.n).foldl Spec.Keccak.feed
        (sponge s.mem (z.base+w.b)) := by
  obtain ⟨hn,hu,_,hx,a,ab,be,_⟩ := h.shape.good
  have top := e.top
  have hf : w.frame = w.acc+264 := rfl
  have hw : s.mem.accessible (z.base+w.b) 208 true := e.wr (by omega) (by omega)
  refine Process.chain (h.enter s z.base pc c.r4 (by omega) hw) ?_
  rintro t pt ⟨t0,t15,kt,mt⟩
  have v := c.pass kt
  rw [p] at t0
  refine (shortLoop w.three h.third h.thirdL (by simp [three]) (by simp [three]) (by simp [three]) hn
    t z.base z.base (w.n+32) pt v.r4 v.r4 t15 t0 (by simp [three];omega) (by simp [three];omega)
    (by simp [three];omega) (by simp [three];omega)
    (by rw [mt];exact hw)
    (by rw [mt]; exact e.rd (by simp [three] <;> omega) (by simp [three] <;> omega))
    (by rw [mt];exact p)).mono ?_
  rintro u ⟨_,_,ku,fu,up,eu⟩
  simp only [three,mt] at ku fu up eu
  exact ⟨kt.trans (kept.ofHeld ku),fu.mono (by simp [live];intros;omega),up,eu⟩

def chainMsg (w : W) (z : Args) (i j : Nat) (m : Memory) : Bytes :=
  outBytes m z.seed w.n ++ (messageAddr z i j).bytes ++ outBytes m (z.base+w.x) w.n

theorem Middle.ready (h : Middle w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.body) (h12 : s.regs 12 = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (pw : PreWords w z s.mem) :
    ReachesRet image (BitVec.ofNat 64 w.copied) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (w.live z.base) ∧
      t.mem.readLE (z.base+w.a+200) 8 = w.n+32+w.n ∧
      sponge t.mem (z.base+w.a) = mix (w.chainMsg z i j s.mem) := by
  obtain ⟨_,_,_,hx,a,ab,be,_,_,_,_,cr,br,_⟩ := h.shape.good
  refine bind (h.toFirst.absorb e c pc h12 hi hj pw) ?_
  rintro t pt rt ⟨kt,ft,tp,et⟩
  have v := c.pass kt
  refine bind (h.forward.run (e.livePass rt ft) pt v.r4 w.b w.a v.r3 v.r13 cr
    (by omega) be (by omega) (by omega)) ?_
  rintro u pu ru ⟨ku,fu,eu⟩
  have su := kt.trans ku
  have f := ft.trans (rs'':=w.live z.base) fu (fun _ _ h => ⟨h,h⟩)
  have e' := e.livePass (ru.trans rt) f
  refine bind (h.msg e' (c.pass su) pu ((congrArg Prod.snd eu).trans tp)) ?_
  rintro w' pv rv ⟨kv,fv,vp,ev⟩
  have vv := (c.pass su).pass kv
  refine (h.back.run (e'.livePass rv fv) pv vv.r4 w.a w.b vv.r13 vv.r3 br
    a (by omega) be (by omega)).mono ?_
  rintro w'' ⟨kw,fw,ew⟩
  have f' := fv.trans (rs'':=w.live z.base) fw (fun _ _ h => ⟨h,h⟩)
  refine ⟨su.trans (kv.trans kw),f.trans f' (fun _ _ h => ⟨h,h⟩),(congrArg Prod.snd ew).trans vp,?_⟩
  rw [ew,ev,eu,et,bytes_frame f _ _ (by simp [live];omega)]
  simp only [chainMsg,mix,List.foldl_append]

end W
end HarnessX86.Process
