/-
Machine-independent invariants for the compiler's SHAKE feed loops. Each
instantiation below runs the actual instructions at its own PC.
-/
import HarnessX86.Copy
import HarnessX86.FinishProof

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def xorAt (m : Memory) (p pos : Nat) (b : BitVec 8) : Memory :=
  let a := p + 8 * (pos / 8)
  m.writeLE a 8 ((BitVec.ofNat 64 (m.readLE a 8)) ^^^
    (b.zeroExtend 64 <<< (8 * (pos % 8)))).toNat

def feedAt (m : Memory) (p pos : Nat) (b : BitVec 8) : Memory :=
  (xorAt m p pos b).writeLE (p + 200) 8 (pos + 1)

def sponge (m : Memory) (p : Nat) : Spec.Keccak.State × Nat :=
  (lanesAt m p, m.readLE (p + 200) 8)

theorem lanes_xorAt (m : Memory) (p pos : Nat) (b : BitVec 8) (hp : pos < 200) :
    lanesAt (xorAt m p pos b) p = Spec.Keccak.xorByte (lanesAt m p) pos b := by
  unfold xorAt Spec.Keccak.xorByte
  rw [lanesAt_write8 _ _ _ _ (by omega), lanesAt_get m p (show pos/8 < 25 by omega)]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem feedAt_ok (m : Memory) (p pos : Nat) (b : BitVec 8)
    (hp : pos < 135) (hm : m.readLE (p + 200) 8 = pos) :
    sponge (feedAt m p pos b) p = Spec.Keccak.feed (sponge m p) b := by
  simp only [sponge, feedAt, lanesAt_write_apart _ _ _ _ _ (Or.inr (Nat.le_refl _)),
    lanes_xorAt _ _ _ _ (by omega : pos < 200), readLE_writeLE_self, Spec.Keccak.feed, hm,
    show pos+1 ≠ 136 by omega, ite_false, Nat.mod_eq_of_lt (by omega : pos+1 < 256 ^ 8)]

theorem feedAt_frame (m : Memory) (p pos : Nat) (b : BitVec 8) (hp : pos < 200) :
    MemFrame m (feedAt m p pos b) [(p,p+208)] := by
  unfold feedAt xorAt
  apply memFrame_write_in _ _ _ _ (by simp; intros; omega)
  apply memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp; intros; omega)

structure ByteLoop where
  head : Nat
  latch : Nat
  done : Nat
  idx : Nat
  src : Nat
  disp : Nat
  dst : Nat
  len : Nat

def held (idx : Nat) (s t : State) : Prop :=
  ∀ r, 3 ≤ r → r ≠ idx → t.regs r = s.regs r

def Body (l : ByteLoop) : Prop :=
  ∀ (s : State) (sp src i pos : Nat),
    s.rip = BitVec.ofNat 64 l.head → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs l.src = BitVec.ofNat 64 src → s.regs l.idx = BitVec.ofNat 64 i →
    s.regs 0 = BitVec.ofNat 64 pos → i < l.len → pos < 135 →
    sp + l.dst + 208 ≤ 2 ^ 47 → src + l.disp + l.len ≤ 2 ^ 47 →
    s.mem.accessible (sp+l.dst) 208 true → s.mem.accessible (src+l.disp) l.len false →
    s.mem.readLE (sp+l.dst+200) 8 = pos →
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (pos+1) ∧ t.regs l.idx = s.regs l.idx ∧
      held l.idx s t ∧ t.mem = feedAt s.mem (sp+l.dst) pos (s.mem.bytes (src+l.disp+i))

def Latch (l : ByteLoop) : Prop :=
  ∀ (s : State) (i : Nat),
    s.rip = BitVec.ofNat 64 l.latch → s.regs l.idx = BitVec.ofNat 64 i → i < l.len →
    ReachesRet image (BitVec.ofNat 64 (if i+1 = l.len then l.done else l.head)) s fun t =>
      t.regs 0 = s.regs 0 ∧ t.regs l.idx = BitVec.ofNat 64 (i+1) ∧
      held l.idx s t ∧ t.mem = s.mem

theorem zextFeed (m : Memory) (a : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (m.readLE a 1))) =
      (m.bytes a).zeroExtend 64 := by
  rw [ofNat_readLE_one]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]


theorem out_cons (m : Memory) (a k : Nat) :
    outBytes m a (k + 1) = m.bytes a :: outBytes m (a + 1) k := by
  simp only [outBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [Nat.add_comm j 1, Nat.add_assoc]

theorem held.trans {k : Nat} {s t u : State} (h : held k s t) (g : held k t u) : held k s u :=
  fun r hr h' => (g r hr h').trans (h r hr h')

/-- The common induction for a run of input bytes wholly within a rate block.
The loop counter has to reach its own decoded exit test. -/
theorem shortFrom (l : ByteLoop) (body : Body l) (latch : Latch l)
    (hri : l.idx ≠ 4) (hrc : 3 ≤ l.src) (hrs : l.src ≠ l.idx)
    (sp src : Nat) (hs : sp + l.dst + 208 ≤ 2^47) (ha : src + l.disp + l.len ≤ 2^47)
    (hne : sp+l.dst+208 ≤ src+l.disp ∨ src+l.disp+l.len ≤ sp+l.dst) (n : Nat) :
    ∀ (s : State) (i pos : Nat), i+n = l.len → pos+n < 136 →
    s.rip = BitVec.ofNat 64 (if i = l.len then l.done else l.head) →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs l.src = BitVec.ofNat 64 src →
    s.regs l.idx = BitVec.ofNat 64 i → s.regs 0 = BitVec.ofNat 64 pos →
    s.mem.accessible (sp+l.dst) 208 true → s.mem.accessible (src+l.disp) l.len false →
    s.mem.readLE (sp+l.dst+200) 8 = pos →
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (pos+n) ∧ t.regs l.idx = BitVec.ofNat 64 l.len ∧
      held l.idx s t ∧ MemFrame s.mem t.mem [(sp+l.dst,sp+l.dst+208)] ∧
      t.mem.readLE (sp+l.dst+200) 8 = pos+n ∧
      sponge t.mem (sp+l.dst) = (outBytes s.mem (src+l.disp+i) n).foldl Spec.Keccak.feed
        (sponge s.mem (sp+l.dst)) := by
  induction n with
  | zero =>
    intro s i pos hi hp pc r4 rs ri r0 hw hr hm
    have hi' : i = l.len := by omega
    rw [ite_eq_left hi'] at pc
    exact ReachesRet.done pc ⟨r0, by rw [ri,hi'],fun _ _ _ => rfl, MemFrame.refl _ _,hm,rfl⟩
  | succ n ih =>
    intro s i pos hi hp pc r4 rs ri r0 hw hr hm
    rw [ite_eq_right (by omega : i ≠ l.len)] at pc
    refine chain (body s sp src i pos pc r4 rs ri r0 (by omega) (by omega) hs ha hw hr hm) ?_
    rintro t pt ⟨t0,ti,ht,mt⟩
    refine chain (latch t i pt (ti.trans ri) (by omega)) ?_
    rintro u pu ⟨u0,ui,hu,mu⟩
    have hsu := ht.trans hu
    have hfr : MemFrame s.mem u.mem [(sp+l.dst, sp+l.dst+208)] := by
      rw [mu,mt]; exact feedAt_frame _ _ _ _ (by omega)
    have hpos : u.mem.readLE (sp+l.dst+200) 8 = pos+1 := by
      rw [mu,mt,feedAt,readLE_writeLE_self, Nat.mod_eq_of_lt (by omega)]
    refine (ih u (i+1) (pos+1) (by omega) (by omega) pu ((hsu 4 (by decide) (Ne.symm hri)).trans r4)
      ((hsu l.src hrc hrs).trans rs) ui (u0.trans t0) (by rw [hfr.accessible]; exact hw)
      (by rw [hfr.accessible]; exact hr) hpos).mono ?_
    rintro v ⟨v0,vi,hv,hfrv,vp,q⟩
    have eo : outBytes u.mem (src+l.disp+(i+1)) n = outBytes s.mem (src+l.disp+i+1) n := by
      rw [← Nat.add_assoc]
      exact outBytes_congr (fun j hj => bytes_of_frame hfr ⟨by omega,trivial⟩)
    rw [show pos+n.succ = pos+1+n by omega]
    refine ⟨v0,vi,hsu.trans hv,hfr.trans hfrv (fun _ _ h => ⟨h,h⟩),vp,?_⟩
    rw [q, eo, mu, mt, feedAt_ok _ _ _ _ (by omega) hm, out_cons, List.foldl_cons]

theorem shortLoop (l : ByteLoop) (body : Body l) (latch : Latch l)
    (hi : l.idx ≠ 4) (hc : 3 ≤ l.src) (hrs : l.src ≠ l.idx) (hl : 0 < l.len)
    (s : State) (sp src pos : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (rs : s.regs l.src = BitVec.ofNat 64 src) (ri : s.regs l.idx = 0) (r0 : s.regs 0 = BitVec.ofNat 64 pos)
    (hp : pos+l.len < 136) (hs : sp + l.dst + 208 ≤ 2^47) (ha : src + l.disp + l.len ≤ 2^47)
    (hne : sp+l.dst+208 ≤ src+l.disp ∨ src+l.disp+l.len ≤ sp+l.dst)
    (hw : s.mem.accessible (sp+l.dst) 208 true) (hr : s.mem.accessible (src+l.disp) l.len false)
    (hm : s.mem.readLE (sp+l.dst+200) 8 = pos) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (pos+l.len) ∧ t.regs l.idx = BitVec.ofNat 64 l.len ∧
      held l.idx s t ∧ MemFrame s.mem t.mem [(sp+l.dst,sp+l.dst+208)] ∧
      t.mem.readLE (sp+l.dst+200) 8 = pos+l.len ∧
      sponge t.mem (sp+l.dst) = (outBytes s.mem (src+l.disp) l.len).foldl Spec.Keccak.feed
        (sponge s.mem (sp+l.dst)) :=
  shortFrom l body latch hi hc hrs sp src hs ha hne l.len s 0 pos (Nat.zero_add _) hp
    (by rw [ite_eq_right (by omega : 0 ≠ l.len)]; exact pc) r4 rs ri r0 hw hr hm

end HarnessX86.Process
