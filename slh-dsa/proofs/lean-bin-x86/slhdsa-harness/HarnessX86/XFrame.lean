/- Frame arithmetic and the depth-decreasing resource invariant. -/
import HarnessX86.XConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {m m' : Memory} {rs : List (Nat × Nat)}

theorem fits.lt (f : fits i h) : i < 2^32 := by
  have := Nat.le_mul_of_pos_right (i+1) (Nat.pow_pos (by decide : 0 < 2) (n := h))
  unfold fits at f;omega

theorem fits.children (f : fits i (h+1)) : fits (2*i) h ∧ fits (2*i+1) h := by
  have r : (2*i+1+1)*2^h = (i+1)*2^(h+1) := by
    rw [show 2*i+1+1 = (i+1)*2 by omega, Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2]
  have b : fits (2*i+1) h := by unfold fits;rw [r];exact f
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right (2^h) (Nat.le_succ (2*i+1))) b,b⟩

theorem Env.top (e : Env x z h m) (l : Layout x) : z.sp+x.frame+4 ≤ 2^47 := by
  have := e.dest;have := e.hi;have := l.min;omega

theorem Env.wr (e : Env x z h m) {b k : Nat} (lo : z.sp-room h ≤ b) (hi : b+k ≤ z.sp+x.frame+4) :
    m.accessible b k true :=
  accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Env.rd (e : Env x z h m) {b k : Nat} (lo : z.sp-room h ≤ b) (hi : b+k ≤ z.sp+x.frame+4) :
    m.accessible b k false := accessible_read_of_write _ (e.wr lo hi)

theorem Env.pass (e : Env x z h m) (r : m'.regions = m.regions) (f : MemFrame m m' rs)
    (c : Outside 0x200000 0x27db0 rs) : Env x z h m' :=
  ⟨e.lo,e.al,e.dest,e.hi,e.pkLo,e.pkHi,e.skAway,e.skHi,e.layer,e.tree,
    (f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.write,
    (f.accessible _ _ _).trans e.pkRead,(f.accessible _ _ _).trans e.skRead,
    e.const.frame f r c⟩

theorem Env.inside (e : Env x z h m) (r : m'.regions = m.regions)
    (f : MemFrame m m' (x.subframe z h)) : Env x z h m' :=
  e.pass r f (by have := e.lo; simp [subframe];omega)

theorem Env.seeds (e : Env x z h m) (f : MemFrame m m' (x.subframe z h)) :
    outBytes m' z.sk x.n = outBytes m z.sk x.n ∧ outBytes m' z.seed x.n = outBytes m z.seed x.n := by
  have a := e.skAway
  have b := e.pkLo
  have eq : x.frame = x.localSize+56 := by unfold frame localSize;omega
  exact ⟨bytes_frame f _ _ (by simp [subframe];omega),bytes_frame f _ _ (by simp [subframe];omega)⟩

theorem Env.down (e : Env x z (h+1) m) (l : Layout x) (k : Nat) (hk : k ≤ 1) :
    Env x (x.child z k) h m := by
  have nu := l.max
  have rl : room (h+1) = room h+176 := by unfold room;omega
  have eq : x.frame = 112+2*x.n := rfl
  have lo := e.lo
  have al := e.al
  have fm := l.mod16
  have p := e.pkLo
  have sk := e.skAway
  have top := e.top l
  have kn := Nat.mul_le_mul_right x.n hk
  refine ⟨?_,?_,?_,?_,?_,e.pkHi,?_,e.skHi,e.layer,e.tree,e.wr ?_ ?_,e.wr ?_ ?_,e.pkRead,e.skRead,e.const⟩ <;>
    simp only [child] <;> omega

theorem Tmp.pass (r : Tmp z s i h) (k : saved s t) : Tmp z t i h :=
  ⟨k.r3.trans r.r3,k.r5.trans r.r5,k.r12.trans r.r12,k.r13.trans r.r13,
   k.r14.trans r.r14,k.r15.trans r.r15⟩

def fromChildren (x : X) (z : Args) (h : Nat) (m : Memory) (p : Spec.Params) (i : Nat) :=
  Spec.xmssNode p (outBytes m z.sk x.n) i h (outBytes m z.seed x.n) z.addr

def exitWrites (x : X) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+x.localSize),(z.d,z.d+x.n)]

def Result (x : X) (p : Spec.Params) (z : Args) (i h : Nat) (s t : State) : Prop :=
  t.regs 4 = BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (x.exitWrites z h) ∧
  outBytes t.mem z.d x.n = x.fromChildren z h s.mem p i

def Correct (x : X) (p : Spec.Params) (h : Nat) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat), Call x z s i h →
    ∀ ret : Nat, s.mem.readLE (z.sp+x.frame-8) 8 = ret → ret < 2^47 →
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp+x.frame) ∧ saved s t ∧ MemFrame s.mem t.mem (x.writes z h) ∧
      outBytes t.mem z.d x.n = x.fromChildren z h s.mem p i

end X
end HarnessX86.Process
