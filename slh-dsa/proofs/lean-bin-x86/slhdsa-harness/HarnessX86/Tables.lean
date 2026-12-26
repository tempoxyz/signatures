/- Read-only tables linked into the process image. -/
import HarnessX86.Clone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


structure Tables (m : Memory) : Prop where
  copy : HasCopy m
  data : program.DataLoaded m

theorem Tables.frame {m t : Memory} {rs : List (Nat × Nat)} (h : Tables m) (f : MemFrame m t rs)
    (hr : t.regions = m.regions) (ho : Outside 0x200000 0x27db0 rs) : Tables t := by
  refine ⟨h.copy.frame f (ho.of_sub (by decide) (by decide)),?_⟩
  intro d hd
  obtain ⟨hr',hb⟩ := h.data d hd
  have e : d = ⟨".rodata",rodataBase,rodata⟩ := List.mem_singleton.mp hd
  refine ⟨by rw [hr];exact hr',fun i hi => ?_⟩
  subst d
  change i < rodata.length at hi
  rw [rodata_len] at hi
  rw [bytes_of_frame f (ho.of_sub (by change 0x200000 ≤ 0x200b20 + i;omega) (by change 0x200b20+i+1 ≤ _;omega))]
  exact hb _ hi

theorem Tables.move {s t : State} {k : Nat} {rs : List (Nat × Nat)}
    (g : Tables s.mem) (cpu : Program.Steps image s k t)
    (f : MemFrame s.mem t.mem rs) (ho : Outside 0x200000 0x27db0 rs) : Tables t.mem :=
  g.frame f cpu.regions ho

theorem AtSet.const {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State} (h : AtSet b op set xs s)
    (a : Nat) (ha : a < 0x228db0) : s.mem.bytes a = mappedByte b a := by
  rw [h.data _ (by unfold bssEnd inputBase inputSize;omega)]
  exact ite_eq_right (by unfold inputBase;omega)

theorem rc_pinned : (roTail.drop 0x8c0).take 192 = rodata := by decide +kernel

theorem rc_small : ∀ i : Fin 192, (rodata[i.val]?.getD 0) < 256 := by decide +kernel

theorem AtSet.rc {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State} (h : AtSet b op set xs s)
    (i : Nat) (hi : i < 192) :
    (s.mem.bytes (0x200b20+i)).toNat = rodata[i]'(by rw [rodata_len];exact hi) := by
  rw [h.const _ (by omega)]
  have eq : mappedByte b (0x200b20+i) = BitVec.ofNat 8 (roTail[0x8c0+i]?.getD 0) := by
    unfold mappedByte
    rw [ite_eq_right (by omega)]
    change (if 0x200b20+i < 0x200000 then _ else if 0x200b20+i < 0x200200 then _
      else if 0x200b20+i < 0x2034ec then BitVec.ofNat 8 (roTail[0x200b20+i-0x200260]?.getD 0)
      else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        show 0x200b20+i-0x200260 = 0x8c0+i by omega]
  have el := congrArg (fun l : List Nat => l[i]?) rc_pinned
  simp only [List.getElem?_take_of_lt hi, List.getElem?_drop] at el
  rw [eq,el,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (rc_small ⟨i,hi⟩),
     List.getElem?_eq_getElem (by rw [rodata_len];exact hi)]
  rfl

theorem AtSet.tables {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State} (h : AtSet b op set xs s) :
    Tables s.mem := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact readAccess _ ⟨0x227da0,0x260,false⟩ _ _ (by rw [h.regs];simp [regions])
      (by decide) (by decide) (by decide)
  · let gotMem : Memory := ⟨fun a => BitVec.ofNat 8 (got[a-0x227da0]?.getD 0), []⟩
    refine (le_eq s.mem gotMem 0x227da0 8 ?_).trans (by unfold gotMem; decide +kernel)
    intro a hlo hhi
    rw [h.const _ (by omega),mappedByte,ite_eq_right (by omega)]
    change (if a < 0x200000 then _ else if a < 0x200200 then _
      else if a < 0x2034ec then _ else if a < 0x226d9d then _
      else if a < 0x227db0 then BitVec.ofNat 8 (got[a-0x227da0]?.getD 0) else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]
  · intro d hd
    have e : d = ⟨".rodata",rodataBase,rodata⟩ := List.mem_singleton.mp hd
    subst d
    refine ⟨?_,fun i hi => h.rc i hi⟩
    rw [h.regs]
    simp [regions,rodataBase,rodata_len]

end HarnessX86.Process
