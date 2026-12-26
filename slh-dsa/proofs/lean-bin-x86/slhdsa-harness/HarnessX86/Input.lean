/- Reusable loader-to-caller bridge. Slots are proved accessible from the
ELF region map, not assumed for each operation. -/
import HarnessX86.KConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {b : Boot} {op set : BitVec 8} {xs : Bytes} {s : State}

/-- No aliasing of writable stack slots with any read-only segment. -/
theorem stack_range (m : Memory) (sp : Nat) (h : m.regions = regions sp)
    (lo : bssEnd+stackSize ≤ sp) (hi : sp < 2^47) : m.accessible (sp-stackSize) stackSize true := by
  simp [accessible,h,regions,stackSize,bssBase]
  unfold bssEnd inputBase inputSize stackSize at lo
  omega

theorem AtSet.payload (h : AtSet b op set xs s) (len : xs.length+2 < inputSize) :
    outBytes s.mem K.src xs.length = xs := by
  refine List.ext_getElem (out_len _ _ _) ?_
  intro i _ hi
  rw [out_get _ _ _ _ hi,h.data _ (by unfold K.src bssEnd inputBase;omega)]
  unfold putBytes
  simp only [List.length_cons]
  rw [ite_eq_left (by unfold K.src inputBase;omega),
      show K.src+i-inputBase = i+2 by unfold K.src inputBase;omega]
  simp [hi]

theorem AtSet.buffer (h : AtSet b op set xs s) :
    s.mem.accessible K.src (inputSize-2) false := by
  have w := input_access s.mem _ 2 h.regs (by decide)
  exact accessible_read_of_write _ w

namespace K
variable {k : K} {sp : Nat} {m m' : Memory} {rs : List (Nat × Nat)}

theorem Space.wr (e : Space k sp m) {a n : Nat}
    (lo : sp-4096 ≤ a) (hi : a+n ≤ sp+k.gap+192) : m.accessible a n true :=
  accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Space.pass (e : Space k sp m) (r : m'.regions = m.regions) (f : MemFrame m m' rs)
    (sep : Outside 0x200000 0x27db0 rs) : Space k sp m' :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.input,
    e.const.frame f r sep⟩

theorem space (d : Shape k) (hb : b.Valid) (r : AtSet b op set xs s) :
    ∃ sp, Space k sp s.mem ∧ s.regs 4 = BitVec.ofNat 64 (sp+k.gap) := by
  let a := (b.raw.regs 4).toNat
  obtain ⟨lo,hi,al⟩ := hb
  obtain ⟨_,gap,ag⟩ := d.gap
  have stk := stack_range s.mem a r.regs lo hi
  change bssEnd+stackSize ≤ a at lo
  change a < 2^47 at hi
  change a%16 = 0 at al
  unfold stackSize at lo
  let sp := a-224-k.gap
  have add : sp+k.gap = a-224 := Nat.sub_add_cancel (by omega)
  refine ⟨sp,⟨by omega,by omega,by omega,accessible_mono _ stk (by unfold stackSize;omega)
    (by unfold stackSize;omega),accessible_mono _ r.buffer (by omega) (by decide),r.tables⟩,?_⟩
  rw [r.sp,add]
  unfold a
  bv_omega

theorem inputs (d : Shape k) (sk prf pk : Bytes) (h1 : sk.length = k.n) (h2 : prf.length = k.n)
    (h3 : pk.length = k.n) (r : AtSet b op set (sk ++ prf ++ pk) s) : Data k s.mem sk prf pk := by
  have up := d.size.2
  have e := r.payload (by simp [h1,h2,h3,inputSize];omega)
  simp only [List.length_append,h1,h2,h3] at e
  rw [out_join _ src (k.n+k.n) k.n,out_join _ src k.n k.n] at e
  have eq (a b c d : Bytes) (ha : a.length = c.length) (he : a++b=c++d) :
      a = c ∧ b = d := List.append_inj he ha
  obtain ⟨left,right⟩ := eq _ _ _ _ (by simp [h1,h2,out_len]) e
  obtain ⟨l,r⟩ := eq _ _ _ _ (by rw [out_len,h1]) left
  exact ⟨l,r,by rw [Nat.two_mul];exact right⟩

end K
end HarnessX86.Process
