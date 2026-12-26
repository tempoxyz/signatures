import HarnessX86.WAddr
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


structure Shape (w : W) : Prop where
  good : w.Good
  dynamic : w.kpBE+12 ≤ w.x ∧ w.treeBE+8 ≤ 96 ∧ (w.x+w.n ≤ w.treeBE ∨ w.treeBE+8 ≤ w.x)
  layout : w.lSlot+4 ≤ w.x ∧ w.kSlot+4 ≤ w.x ∧
    w.tSlot+8 ≤ 96 ∧ w.skSlot+8 ≤ 96 ∧ w.dSlot+8 ≤ 96 ∧ w.iSlot+8 ≤ 96
  avoid : (w.tSlot+8 ≤ w.x ∨ w.x+w.n ≤ w.tSlot) ∧ (w.skSlot+8 ≤ w.x ∨ w.x+w.n ≤ w.skSlot) ∧
    (w.dSlot+8 ≤ w.x ∨ w.x+w.n ≤ w.dSlot) ∧ (w.iSlot+8 ≤ w.x ∨ w.x+w.n ≤ w.iSlot)
  separate : w.lSlot+4 ≤ w.iSlot ∧ w.kSlot+4 ≤ w.iSlot ∧ w.kpBE+12 ≤ w.iSlot ∧
    w.tSlot+8 ≤ w.iSlot ∧ w.skSlot+8 ≤ w.iSlot ∧ w.dSlot+8 ≤ w.iSlot ∧ w.iSlot+8 ≤ w.treeBE

theorem shape16 : Shape w16 := ⟨by decide,by decide,by decide,by decide,by decide⟩
theorem shape24 : Shape w24 := ⟨by decide,by decide,by decide,by decide,by decide⟩
theorem shape32 : Shape w32 := ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem Env.top {m : Memory} (h : Env w z m) : z.base + w.frame ≤ 2^47 :=
  Nat.le_trans h.dLo (Nat.le_trans (Nat.le_add_right _ _) h.dHi)

theorem Env.wr {m : Memory} (h : Env w z m) {b k : Nat}
    (h1 : z.base-832 ≤ b) (h2 : b+k ≤ z.base+w.frame) :
    m.accessible b k true :=
  accessible_mono _ h.stack h1 (by have := h.lo <;> omega)

theorem Env.rd {m : Memory} (h : Env w z m) {b k : Nat}
    (h1 : z.base-832 ≤ b) (h2 : b+k ≤ z.base+w.frame) :
    m.accessible b k false :=
  accessible_read_of_write _ (h.wr h1 h2)

theorem PreWords.pass {m m' : Memory} (d : Shape w)
    (h : PreWords w z m) (f : MemFrame m m' (w.work z.base)) : PreWords w z m' := by
  obtain ⟨a,b,c⟩ := d.dynamic
  have x : w.x+w.n ≤ 96 := d.good.2.2.2.1
  constructor
  · rw [f.readLE _ _ (by simp [work,lBE] <;> omega),h.l]
  · rw [f.readLE _ _ (by simp [work] <;> omega),h.t]
  · rw [f.readLE _ _ (by simp [work] <;> omega),h.k]
  · rw [f.readLE _ _ (by simp [work,typBE] <;> omega),h.typ]

theorem sub_work {m t : Memory} {sp : Nat} (f : MemFrame m t (w.live sp)) :
    MemFrame m t (w.work sp) :=
  f.mono (fun _ _ h => ⟨h.1,h.2.2⟩)

structure First (w : W) : Prop where
  shape : Shape w
  clear : Clear w
  ser : Serialize w
  first : Body w.one
  firstL : Latch w.one
  second : Body w.two
  secondL : Latch w.two

theorem First.seed (h : First w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.body) :
    ReachesRet image (BitVec.ofNat 64 w.first.done) s fun t =>
      kept s t ∧ t.regs 0 = BitVec.ofNat 64 w.n ∧
      MemFrame s.mem t.mem [(z.base+w.a,z.base+w.a+208)] ∧
      t.mem.readLE (z.base+w.a+200) 8 = w.n ∧
      sponge t.mem (z.base+w.a) = mix (outBytes s.mem z.seed w.n) := by
  obtain ⟨hn,hu,_,_,_,ab,be,_⟩ := h.shape.good
  have hz := e.top
  have hf : w.frame = w.acc+264 := rfl
  have hlo := e.pkLo
  have hw : s.mem.accessible (z.base+w.a) 208 true := e.wr (by omega) (by omega)
  refine Process.chain (h.clear s z.base pc c.r4 e.al (by omega) hw) ?_
  rintro t pt ⟨kt,t0,t15,mt⟩
  rw [zeroBlocks_ok] at mt
  have v := c.pass kt
  have f : MemFrame s.mem t.mem [(z.base+w.a,z.base+w.a+208)] := by
    rw [mt];exact memFrame_writeLE' _ _ _ _
  have q : sponge t.mem (z.base+w.a) = Spec.Keccak.initial := by rw [mt];exact init_sponge _ _
  have p : t.mem.readLE (z.base+w.a+200) 8 = 0 := congrArg Prod.snd q
  refine (shortLoop w.one h.first h.firstL (by simp [one]) (by simp [one]) (by simp [one]) hn
    t z.base z.seed 0 pt v.r4 v.r14 t15 t0 (by simp [one] <;> omega) (by simp [one] <;> omega)
    e.pkHi (by simp [one] <;> omega) (by rw [f.accessible];exact hw)
    (by rw [f.accessible];exact e.pkRead) p).mono ?_
  rintro u ⟨u0,_,ku,fu,up,eu⟩
  simp only [one,Nat.add_zero,Nat.zero_add] at u0 ku fu up eu
  refine ⟨kt.trans (kept.ofHeld ku),u0,f.trans fu (fun _ _ h => ⟨h,h⟩),up,?_⟩
  rw [eu,q,bytes_frame f _ _ (by simp <;> omega)]
  rfl

theorem First.absorb (h : First w) (e : Env w z s.mem) (c : Core w z s i)
    (pc : s.rip = BitVec.ofNat 64 w.body) (h12 : s.regs 12 = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (pw : PreWords w z s.mem) :
    ReachesRet image (BitVec.ofNat 64 w.second.done) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (w.live z.base) ∧
      t.mem.readLE (z.base+w.a+200) 8 = w.n+32 ∧
      sponge t.mem (z.base+w.a) = mix (outBytes s.mem z.seed w.n ++ (messageAddr z i j).bytes) := by
  obtain ⟨_,hu,_,_,a,ab,be,_⟩ := h.shape.good
  have hz := e.top
  have hf : w.frame = w.acc+264 := rfl
  refine Process.chain (h.seed e c pc) ?_
  rintro t pt ⟨kt,t0,ft,tp,et⟩
  have v := c.pass kt
  have tf : MemFrame s.mem t.mem (w.live z.base) := ft.mono (by simp [live];intros <;> omega)
  refine Process.chain (h.ser t z i j pt v.r4 v.r5 (kt.idx.trans h12) hi hj (by omega)
    (by rw [ft.accessible];exact e.wr (by omega) (by omega))
    (pw.pass h.shape (sub_work tf))) ?_
  rintro u pu ⟨ku,u0,u15,mu⟩
  have v' := v.pass ku
  have fu : MemFrame t.mem u.mem [(z.base+w.b,z.base+w.b+32)] := by
    rw [mu]; exact addrWords_frame _ _ _ _ _
  have f : MemFrame s.mem u.mem (w.live z.base) := tf.trans fu (by simp [live];intros <;> omega)
  have hp : u.mem.readLE (z.base+w.a+200) 8 = w.n := (fu.readLE _ _ (by simp <;> omega)).trans tp
  have qa : outBytes u.mem (z.base+w.b) 32 = (messageAddr z i j).bytes := by
    rw [mu,addrWords_ok _ _ _ _ _ hi e.tree]
  refine (shortLoop w.two h.second h.secondL (by simp [two]) (by simp [two]) (by simp [two]) (by simp [two])
    u z.base z.base w.n pu v'.r4 v'.r4 u15 (u0.trans t0) (by simp [two] <;> omega) (by simp [two] <;> omega)
    (by simp [two] <;> omega) (by simp [two] <;> omega)
    (by rw [f.accessible];exact e.wr (by simp [two] <;> omega) (by simp [two] <;> omega))
    (by rw [f.accessible];exact e.rd (by simp [two] <;> omega) (by simp [two] <;> omega)) hp).mono ?_
  rintro v ⟨_,_,kv,fv,vp,ev⟩
  simp only [two] at kv fv vp ev
  refine ⟨kt.trans (ku.trans (kept.ofHeld kv)),f.trans fv (by simp [live];intros <;> omega),vp,?_⟩
  rw [ev,qa,sponge_frame fu _ (by simp <;> omega),et]
  unfold mix
  rw [List.foldl_append]

end W
end HarnessX86.Process
