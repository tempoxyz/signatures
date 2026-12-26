/- Fold the message after the seed and address have been absorbed. -/
import HarnessX86.HashCode
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


def TakePos (start head off idx : Nat) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 start → s.regs 4 = BitVec.ofNat 64 sp →
    sp+off+208 ≤ 2^47 → s.mem.accessible (sp+off) 208 true →
    ReachesRet image (BitVec.ofNat 64 head) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+off+200) 8) ∧
      t.regs idx = 0 ∧ held idx s t ∧ t.mem = s.mem

def NextPos (start head : Nat) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 start → s.regs 4 = BitVec.ofNat 64 sp →
    sp ≤ 2^47 →
    ReachesRet image (BitVec.ofNat 64 head) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs 12 = 0 ∧ t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 3 ∧
      t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.mem = s.mem

theorem take_one {start head latch done off n : Nat}
    (h0 : 0 < n) (h1 : n ≤ 32) (init : TakePos start head off 12)
    (body : Body ⟨head,latch,done,12,14,0,off,n⟩)
    (back : Latch ⟨head,latch,done,12,14,0,off,n⟩)
    (s : State) (sp a : Nat) (pc : s.rip = BitVec.ofNat 64 start)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h14 : s.regs 14 = BitVec.ofNat 64 a)
    (hs : sp+off+208 ≤ 2^47) (ha : a+n ≤ 2^47) (he : a+n ≤ sp ∨ sp+off+208 ≤ a)
    (hw : s.mem.accessible (sp+off) 208 true) (hr : s.mem.accessible a n false)
    (hm : s.mem.readLE (sp+off+200) 8 = n+32) :
    ReachesRet image (BitVec.ofNat 64 done) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
      (false = false → t.regs 13 = s.regs 13) ∧
      MemFrame s.mem t.mem [(sp+off, sp+off+208)] ∧
      t.mem.readLE (sp+off+200) 8 = n+32+n ∧
      sponge t.mem (sp+off) = (outBytes s.mem a n).foldl Spec.Keccak.feed (sponge s.mem (sp+off)) := by
  refine chain (init s sp pc h4 hs hw) ?_
  rintro u pu ⟨u0,u12,su,mu⟩
  rw [hm] at u0
  refine (shortLoop _ body back (by simp) (by simp) (by simp) h0
    u sp a (n+32) pu ((su 4 (by decide) (by decide)).trans h4) ((su 14 (by decide) (by decide)).trans h14)
    u12 u0 (by simp;omega) hs ha (by simp;omega) (by rw [mu];exact hw)
    (by rw [mu];exact hr) (by rw [mu];exact hm)).mono ?_
  rintro v ⟨_,_,sv,f,hp,e⟩
  have k := su.trans sv
  rw [mu] at e f
  exact ⟨(k 4 (by decide) (by decide)).trans h4,k 3 (by decide) (by decide),k 5 (by decide) (by decide),
    fun _ => k 13 (by decide) (by decide),f,hp,e⟩

theorem take_two {start head latch mid head' latch' done off n : Nat}
    (h0 : 0 < n) (h1 : n ≤ 32) (init : TakePos start head off 13)
    (body : Body ⟨head,latch,mid,13,15,0,off,n⟩)
    (back : Latch ⟨head,latch,mid,13,15,0,off,n⟩)
    (next : NextPos mid head')
    (body' : Body ⟨head',latch',done,12,14,0,off,n⟩)
    (back' : Latch ⟨head',latch',done,12,14,0,off,n⟩)
    (s : State) (sp a b : Nat) (pc : s.rip = BitVec.ofNat 64 start)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h14 : s.regs 14 = BitVec.ofNat 64 b)
    (h15 : s.regs 15 = BitVec.ofNat 64 a)
    (hs : sp+off+208 ≤ 2^47) (ha : a+n ≤ 2^47) (hb : b+n ≤ 2^47)
    (he : a+n ≤ sp ∨ sp+off+208 ≤ a) (hd : b+n ≤ sp ∨ sp+off+208 ≤ b)
    (hw : s.mem.accessible (sp+off) 208 true) (hr : s.mem.accessible a n false)
    (hr' : s.mem.accessible b n false) (hm : s.mem.readLE (sp+off+200) 8 = n+32) :
    ReachesRet image (BitVec.ofNat 64 done) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
      (true = false → t.regs 13 = s.regs 13) ∧
      MemFrame s.mem t.mem [(sp+off,sp+off+208)] ∧
      t.mem.readLE (sp+off+200) 8 = n+32+n+n ∧
      sponge t.mem (sp+off) = (outBytes s.mem a n ++ outBytes s.mem b n).foldl Spec.Keccak.feed
        (sponge s.mem (sp+off)) := by
  refine chain (init s sp pc h4 hs hw) ?_
  rintro t pt ⟨t0,t13,st,mt⟩
  rw [hm] at t0
  refine chain (shortLoop _ body back (by simp) (by simp) (by simp) h0
    t sp a (n+32) pt ((st 4 (by decide) (by decide)).trans h4)
    ((st 15 (by decide) (by decide)).trans h15)
    t13 t0 (by simp;omega) hs ha (by simp;omega) (by rw [mt];exact hw)
    (by rw [mt];exact hr) (by rw [mt];exact hm)) ?_
  rintro u pu ⟨u0,_,su,fu,up,eu⟩
  have k := st.trans su
  rw [mt] at eu fu
  have u4 := (k 4 (by decide) (by decide)).trans h4
  refine chain (next u sp pu u4 (by omega)) ?_
  rintro v pv ⟨v0,v12,v4,v3,v5,v14,mv⟩
  refine (shortLoop _ body' back' (by simp) (by simp) (by simp) h0
    v sp b (n+32+n) pv (v4.trans u4) (v14.trans ((k 14 (by decide) (by decide)).trans h14))
    v12 (v0.trans u0) (by simp;omega) hs hb (by simp;omega) (by rw [mv,fu.accessible];exact hw)
    (by rw [mv,fu.accessible];exact hr') (by rw [mv];exact up)).mono ?_
  rintro w ⟨_,_,sw,fw,wp,ew⟩
  rw [mv] at ew fw
  refine ⟨(sw 4 (by simp) (by simp)).trans (v4.trans u4),
    (sw 3 (by simp) (by simp)).trans (v3.trans (k 3 (by simp) (by simp))),
    (sw 5 (by simp) (by simp)).trans (v5.trans (k 5 (by simp) (by simp))),
    by simp,fu.trans fw (fun _ _ h => ⟨h,h⟩),wp,?_⟩
  simp only [Nat.add_zero] at ew eu
  rw [ew,eu,bytes_frame fu b n (by simp;omega),List.foldl_append]

end HarnessX86.Process
