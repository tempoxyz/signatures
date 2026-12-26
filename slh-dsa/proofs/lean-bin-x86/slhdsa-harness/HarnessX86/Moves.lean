/- SIMD and scalar moves used for fixed-size strings throughout the image. -/
import HarnessX86.Pull
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


theorem out_get (m : Memory) (a n i : Nat) (h : i < n) :
    (outBytes m a n)[i]'(by rw [out_len];exact h) = m.bytes (a+i) := by
  simp [outBytes]

theorem as_copy {m m' : Memory} {d a n : Nat}
    (h : MemFrame m m' [(d,d+n)]) (e : outBytes m' d n = outBytes m a n)
    (hr : m'.regions = m.regions) : m' = copyMem m d a n := by
  refine mem_ext hr (fun x => ?_)
  simp only [copyMem]
  split
  next hx =>
    have i : x-d < n := by omega
    have eq := congrArg (fun bs : Bytes => bs[x-d]?) e
    have eqo (q : Memory) (p : Nat) : (outBytes q p n)[x-d]? = some (q.bytes (p+(x-d))) := by
      rw [List.getElem?_eq_getElem (by rw [out_len];exact i),out_get _ _ _ _ i]
    simp only [eqo,Option.some.injEq] at eq
    rwa [show d+(x-d)=x by omega] at eq
  · exact bytes_of_frame h ⟨by omega,trivial⟩

theorem move_one (m : Memory) (a d n : Nat) :
    m.writeLE d n (m.readLE a n) = copyMem m d a n :=
  as_copy (memFrame_writeLE' _ _ _ _) (by rw [out_store,out_read]) rfl

theorem move_parts (m : Memory) (a d k : Nat) :
    (m.writeLE (d+16) k (m.readLE (a+16) k)).writeLE d 16 (m.readLE a 16) = copyMem m d a (16+k) :=
  as_copy (emit_halves m a d k).1 (emit_halves m a d k).2 rfl

theorem store16 (m : Memory) (a d : Nat) :
    m.writeLE d 16 (m.readLE a 16) = copyMem m d a 16 := move_one _ _ _ _

theorem store24 (m : Memory) (a d : Nat) :
    (m.writeLE (d+16) 8 (m.readLE (a+16) 8)).writeLE d 16 (m.readLE a 16) = copyMem m d a 24 :=
  move_parts _ _ _ _

theorem store32 (m : Memory) (a d : Nat) :
    (m.writeLE (d+16) 16 (m.readLE (a+16) 16)).writeLE d 16 (m.readLE a 16) = copyMem m d a 32 :=
  move_parts _ _ _ _

end HarnessX86.Process
