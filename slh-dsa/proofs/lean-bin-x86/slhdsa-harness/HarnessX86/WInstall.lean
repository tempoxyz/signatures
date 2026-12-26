/- The address seeded by the first call has type WOTS_PK and both terminal
words cleared. Initially only two spill slots of the static record are live. -/
import HarnessX86.WEnter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Early (w : W) (z : Args) (m : Memory) : Prop where
  dst : m.readLE (z.base+w.dSlot) 8 = z.d
  layer : w.n = 16 → m.readLE (z.base+w.lSlot) 4 = z.layer
  sk : w.n ≠ 16 → m.readLE (z.base+w.skSlot) 8 = z.sk

theorem Early.pass {m m' : Memory} {rs : List (Nat × Nat)} (k : Early w z m) (d : Shape w)
    (f : MemFrame m m' rs) (out : Outside z.base 96 rs) : Early w z m' := by
  have l := d.layout
  have x := d.good.2.2.2.1
  exact ⟨(f.readLE _ _ (out.of_sub (by omega) (by omega))).trans k.dst,
    fun hn => (f.readLE _ _ (out.of_sub (by omega) (by omega))).trans (k.layer hn),
    fun hn => (f.readLE _ _ (out.of_sub (by omega) (by omega))).trans (k.sk hn)⟩

theorem pkAddr_ok (m : Memory) (a : Nat) (z : Args)
    (hl : z.layer < 2^32) (hk : z.kp < 2^32) (ht : z.tree < 2^64) :
    adrs (pkAddr m a z) a = Spec.wotsPkAdrs z.addr := by
  unfold adrs pkAddr
  simp only
  repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hk]
  repeat rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
  simp only [Nat.zero_div,Nat.zero_mod]
  rfl

theorem pkAddr_frame (m : Memory) (a : Nat) (z : Args) :
    MemFrame m (pkAddr m a z) [(a,a+28)] := by
  unfold pkAddr
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

structure Pro (w : W) : Prop where
  shape : Shape w
  enter : Enter w
  seed : SeedCorrect w.hash.seed w.n
  apart : (w.n = 16 → w.lSlot+4 ≤ w.dSlot) ∧ (w.n ≠ 16 → w.skSlot+8 ≤ w.dSlot)

theorem pro16 : Pro w16 := ⟨shape16,enter16,start16_correct,by decide⟩
theorem pro24 : Pro w24 := ⟨shape24,enter24,start24_correct,by decide⟩
theorem pro32 : Pro w32 := ⟨shape32,enter32,start32_correct,by decide⟩

theorem Pro.initial (h : Pro w) (m : Memory) (hz : Bounds w z) :
    Early w z (w.storeArgs m z) ∧ MemFrame m (w.storeArgs m z) [(z.base,z.base+96)] := by
  have layout := h.shape.layout
  have x := h.shape.good.2.2.2.1
  have lo := hz.dHi
  have hi := hz.skHi
  have lay := hz.layer
  unfold storeArgs
  split
  next eq =>
    have := h.apart.1 eq
    refine ⟨⟨?_,fun _ => ?_,fun ne => False.elim (ne eq)⟩,?_⟩
    · rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
    · rw [readLE_writeLE_self,Nat.mod_eq_of_lt lay]
    · exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  next ne =>
    have := h.apart.2 ne
    refine ⟨⟨?_,fun eq => False.elim (ne eq),fun _ => ?_⟩,?_⟩
    · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
    · rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
    · exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)

def inFrame (w : W) (sp : Nat) := [(sp-832,sp+w.frame-8)]

theorem Pro.installed (h : Pro w) (s : State) (hz : Bounds w z) :
    Early w z (w.setupM s z) ∧ slots s (w.setupM s z) (z.base+w.acc+208) pushes ∧
    MemFrame s.mem (w.setupM s z) (w.inFrame z.base) ∧
    adrs (w.setupM s z) (z.base+w.a) = Spec.wotsPkAdrs z.addr ∧
    (w.setupM s z).readLE (z.base-8) 8 = w.seeded := by
  have lo := hz.lo
  obtain ⟨_,_,_,_,a,b,g,_,_,hr,_⟩ := h.shape.good
  let m := spill s (z.base+w.acc+208) pushes
  obtain ⟨early,f⟩ := h.initial m hz
  have f' : MemFrame (w.storeArgs m z) (w.setupM s z) [(z.base-8,z.base),(z.base+w.a,z.base+w.a+28)] :=
    (pkAddr_frame _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  have st : slots s m (z.base+w.acc+208) pushes := spill_ok _ _ _
  refine ⟨early.pass h.shape f' (by simp;omega),
    (st.frame f (by simp [pushes];omega)).frame f' (by simp [pushes];omega),
    ((spill_frame s (z.base+w.acc+208) pushes).trans (rs'' := w.inFrame z.base) f
      (by simp [pushes,inFrame,frame];intros;omega)).trans f' (by simp [inFrame,frame];intros;omega),?_,?_⟩
  · unfold setupM
    rw [adrs_frame (memFrame_writeLE' _ _ _ _) _ (by simp;omega),pkAddr_ok _ _ _ hz.layer hz.kp hz.tree]
  · unfold setupM
    rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

end W
end HarnessX86.Process
