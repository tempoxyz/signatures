/- Successful whole-process theorems from the ELF entry, for arbitrary
correct-length seed triples. The observable result is the concatenation of
the two writes, not merely a relation on a crypto subroutine's registers. -/
import HarnessX86.KPack
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- FIPS 205, Algorithm 18, under the harness's wire protocol. -/
def KeygenCorrect (id : Nat) (p : Spec.Params) : Prop :=
  ∀ sk prf pk : Bytes, sk.length = p.n → prf.length = p.n → pk.length = p.n →
    let keys := Spec.slhKeygenInternal p sk prf pk
    ElfCorrect (0 :: BitVec.ofNat 8 id :: (sk ++ prf ++ pk)) (keys.1 ++ keys.2) 0

namespace K

theorem Code.elf {r : Row} (c : Code r) : KeygenCorrect r.id r.p := by
  intro sk prf pk a b d keys boot hb
  have sz := c.shape.size
  have len : r.p.n = r.k.n := c.row.good.hn
  have id := c.row.id
  have sel : (BitVec.ofNat 8 r.id).toNat = r.id := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine dispatch boot hb 0 (BitVec.ofNat 8 r.id) (sk ++ prf ++ pk) _ 0
    (by simp [a,b,d,inputSize];omega) (by rw [sel];exact id) ?_
  intro s h
  obtain ⟨sp,e,s4⟩ := space c.shape hb h
  have data := inputs c.shape sk prf pk (a.trans len) (b.trans len) (d.trans len) h
  have lo : 16 ≤ sp+r.k.gap := by have := e.lo;omega
  have hi := e.hi
  have wh := c.shape.live.2.2
  refine Process.via (c.toWrite e data (by rw [← sel];exact h.pc) h.opReg
    (by rw [h.lenReg,List.length_append,List.length_append,a,b,d,len,
      show r.k.n+r.k.n+r.k.n=3*r.k.n by omega]) s4) ?_
  rintro t pt ⟨t4,t7,t6,t14,ra,⟨key,pub⟩,stack⟩
  rw [len] at key pub
  refine writeAll t (sp+r.k.gap) _ _ _ _ _ 0 pt t4 t7 t6 (by omega) (by omega) lo (by omega)
    (accessible_mono _ stack (by omega) (by omega)) ra wh (by omega) (by omega)
    (accessible_read_of_write _ (accessible_mono _ stack (by omega) (by omega))) key ?_
  intro u pu u4 sv f
  refine Process.via (c.publicKey u _ pu u4 (sv.r14.trans t14)) ?_
  rintro v pv ⟨v4,v7,v6,mv⟩
  have h' := (f.accessible _ _ _).trans stack
  exact lastWrite v _ _ _ _ pv v4 v7 v6 (by omega) (by omega) lo (by omega)
    (by rw [mv];exact accessible_mono _ h' (by omega) (by omega)) (by omega) (by omega)
    (by rw [mv];exact accessible_read_of_write _ (accessible_mono _ h' (by omega) (by omega)))
    (by rw [mv,bytes_frame f _ _ (by simp <;> omega)];exact pub)

end K

theorem keygen_shake_128s : KeygenCorrect 6 Spec.shake_128s := K.code6.elf

theorem keygen_shake_128f : KeygenCorrect 7 Spec.shake_128f := K.code7.elf

theorem keygen_shake_192s : KeygenCorrect 8 Spec.shake_192s := K.code8.elf

theorem keygen_shake_192f : KeygenCorrect 9 Spec.shake_192f := K.code9.elf

theorem keygen_shake_256s : KeygenCorrect 10 Spec.shake_256s := K.code10.elf

theorem keygen_shake_256f : KeygenCorrect 11 Spec.shake_256f := K.code11.elf

end HarnessX86.Process
