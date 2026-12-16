/- Machine-level composition for F, PRF and H in all SHAKE parameter sets. -/
import HarnessX86.HashFinish
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


namespace Hash

/-- Addresses refer to the caller. Inputs may alias one another, and
only the return buffer must be above the frame. -/
structure Args (c : Hash) (s : State) (sp d seed a x y : Nat) : Prop where
  pc : s.rip = BitVec.ofNat 64 c.entry
  r4 : s.regs 4 = BitVec.ofNat 64 (sp+c.frame-8)
  r7 : s.regs 7 = BitVec.ofNat 64 d
  r6 : s.regs 6 = BitVec.ofNat 64 seed
  r2 : s.regs 2 = BitVec.ofNat 64 a
  r1 : s.regs 1 = BitVec.ofNat 64 x
  r8 : c.two = true → s.regs 8 = BitVec.ofNat 64 y
  low : 0x230000 ≤ sp
  align : sp%16=0
  dest : sp+c.frame ≤ d
  hi : d+c.n ≤ 2^47
  stack : s.mem.accessible (sp-296) (296+c.frame) true
  write : s.mem.accessible d c.n true
  const : Tables s.mem
  seedMax : seed + c.n ≤ 2^47
  adrMax : a + 28 ≤ 2^47
  xMax : x + c.n ≤ 2^47
  yMax : y + c.n ≤ 2^47
  seedApart : seed+c.n ≤ sp-296 ∨ sp+c.frame ≤ seed
  adrApart : a+28 ≤ sp-296 ∨ sp+c.frame ≤ a
  xApart : x+c.n ≤ sp-296 ∨ sp+c.frame ≤ x
  yApart : y+c.n ≤ sp-296 ∨ sp+c.frame ≤ y
  seedRead : s.mem.accessible seed c.n false
  adrRead : s.mem.accessible a 28 false
  xRead : s.mem.accessible x c.n false
  yRead : s.mem.accessible y c.n false

def message (c : Hash) (m : Memory) (seed a x y : Nat) : Bytes :=
  outBytes m seed c.n ++ (adrs m a).bytes ++ c.extra m x y

variable {c : Hash} {s : State} {sp d seed a x y : Nat}

theorem Code.seeded (h : c.Code) (r : c.Args s sp d seed a x y) :
    ReachesRet image (BitVec.ofNat 64 c.seeded) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = BitVec.ofNat 64 d ∧
      u.regs 5 = s.regs 5 ∧ u.regs 13 = s.regs 13 ∧
      u.regs 14 = BitVec.ofNat 64 (if c.two then y else x) ∧
      (c.two = true → u.regs 15 = BitVec.ofNat 64 x) ∧
      slots s u.mem (sp+(c.dst+416)) c.rs ∧ MemFrame s.mem u.mem [(sp-296,sp+c.frame-8)] ∧
      u.mem.readLE (sp+c.dst+200) 8 = c.n+32 ∧
      sponge u.mem (sp+c.dst) = mix (outBytes s.mem seed c.n ++ (adrs s.mem a).bytes) := by
  obtain ⟨_,_,_,_,eq,_,hr,_⟩ := h.good
  have hd := r.dest
  have hl := r.low
  have hh := r.hi
  refine chain (h.enter s sp r.pc r.r4 (by omega) (by omega)
    (accessible_mono _ r.stack (by omega) (by omega))) ?_
  rintro t pt ⟨t4,t7,t6,t2,t3,t5,t13,t14,t15,mt⟩
  have f : MemFrame (spill s (sp+(c.dst+416)) c.rs) t.mem [(sp-8,sp)] := by
    rw [mt]
    exact (memFrame_writeLE' _ _ _ _).mono (by simp;intros;omega)
  have ft : MemFrame s.mem t.mem [(sp-8,sp+c.frame-8)] :=
    (spill_frame _ _ _).trans f (by simp;intros;omega)
  have rt : t.mem.readLE (sp-8) 8 = c.seeded := by
    rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have hc := r.const.copy.frame ft (by simp;omega)
  have tsa := r.seedApart
  have taa := r.adrApart
  refine (h.seed t sp (sp+c.dst) seed a c.seeded pt t4 t7 (t6.trans r.r6) (t2.trans r.r2)
    rt hr hl (by omega) r.align (by omega) (by omega) r.seedMax r.adrMax (by omega) (by omega)
    (by rw [ft.accessible];exact accessible_mono _ r.stack (by omega) (by omega))
    (by rw [ft.accessible];exact accessible_mono _ r.stack (by omega) (by omega))
    (by rw [ft.accessible];exact r.seedRead) (by rw [ft.accessible];exact r.adrRead) hc).mono ?_
  rintro u ⟨u4,su,fu,up,eu⟩
  refine ⟨u4,su.r3.trans (t3.trans r.r7),su.r5.trans t5,su.r13.trans t13,
    su.r14.trans (t14.trans ?_),fun he => su.r15.trans ((t15 he).trans r.r1),
    ((spill_ok _ _ _).frame f (by simp <;> omega)).frame fu (by simp <;> omega),
    ft.trans fu (by simp;intros;omega),up,?_⟩
  · split
    next h => exact r.r8 h
    · exact r.r1
  · rw [eu,bytes_frame ft seed _ (by simp;omega),adrs_frame ft _ (by simp;omega)]

theorem Code.absorbed (h : c.Code) (r : c.Args s sp d seed a x y) :
    ReachesRet image (BitVec.ofNat 64 c.clone) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = BitVec.ofNat 64 d ∧ t.regs 5 = s.regs 5 ∧
      (c.two = false → t.regs 13 = s.regs 13) ∧
      slots s t.mem (sp+(c.dst+416)) c.rs ∧ MemFrame s.mem t.mem [(sp-296,sp+c.frame-8)] ∧
      t.mem.readLE (sp+c.dst+200) 8 = c.pos ∧
      sponge t.mem (sp+c.dst) = mix (c.message s.mem seed a x y) := by
  have eq := h.good.2.2.2.2.1
  have hd := r.dest
  have hl := r.low
  have hh := r.hi
  have hx := r.xApart
  have hy := r.yApart
  refine chain (h.seeded r) ?_
  rintro t pt ⟨t4,t3,t5,t13,t14,t15,st,ft,ht,et⟩
  refine (h.input t sp x y pt t4 t14 t15 (by omega) r.xMax r.yMax (by omega) (by omega)
    (by rw [ft.accessible];exact accessible_mono _ r.stack (by omega) (by omega))
    (by rw [ft.accessible];exact r.xRead) (by rw [ft.accessible];exact r.yRead) ht).mono ?_
  rintro u ⟨u4,u3,u5,u13,fu,hp,eu⟩
  refine ⟨u4,u3.trans t3,u5.trans t5,fun e => (u13 e).trans t13,
    st.frame fu (by simp;omega),ft.trans fu (by simp;intros;omega),hp,?_⟩
  rw [eu,et,message]
  unfold extra mix
  rw [bytes_frame ft x _ (by simp;omega),bytes_frame ft y _ (by simp;omega)]
  simp only [List.foldl_append]

theorem Code.correct (h : c.Code) (r : c.Args s sp d seed a x y)
    (ret : Nat) (ra : s.mem.readLE (sp+c.frame-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+c.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp-296,sp+c.frame-8),(d,d+c.n)] ∧
      outBytes t.mem d c.n = Spec.shake256 (c.message s.mem seed a x y) c.n := by
  have eq := h.good.2.2.2.2.1
  have hd := r.dest
  have hl := r.low
  have hh := r.hi
  refine bind (h.absorbed r) ?_
  rintro t pt rt ⟨t4,t3,t5,t13,st,ft,ht,et⟩
  have g := r.const.frame ft rt (by simp;omega)
  refine Process.chain (h.finish t sp d pt t4 t3 hl r.align (by omega) hh
    (by rw [ft.accessible];exact accessible_mono _ r.stack (by omega) (by omega))
    (by rw [ft.accessible];exact r.write) g ht) ?_
  rintro u pu ⟨u4,u5,u13,fu,eu⟩
  have f : MemFrame s.mem u.mem [(sp-296,sp+c.frame-8),(d,d+c.n)] :=
    ft.trans fu (by simp;intros;omega)
  have rr : u.mem.readLE (sp+c.frame-8) 8 = ret := (f.readLE _ _ (by simp;omega)).trans ra
  refine (h.ret s u sp ret pu u4 (by omega) hr
    (by rw [f.accessible];exact accessible_mono _ r.stack (by omega) (by omega)) rr
    (st.frame fu (by simp;omega)) (fun ne => (u5 ne).trans t5) (fun ne => u13.trans (t13 ne))).mono ?_
  rintro v ⟨v4,sv,mv⟩
  rw [mv,eu,et]
  exact ⟨v4,sv,f,rfl⟩

end Hash
end HarnessX86.Process
