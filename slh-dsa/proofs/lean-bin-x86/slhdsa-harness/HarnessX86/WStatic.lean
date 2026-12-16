import HarnessX86.WPrecompute
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def Prepared (w : W) : Prop :=
  ∀ (m : Memory) (z : Args), Early w z m → Bounds w z → Static w z (w.prepareM m z)

macro "w_static" : tactic => `(tactic| (
  intro m z d e
  obtain ⟨dst,lay,sk⟩ := d
  have hl := e.layer
  have ht := e.tree
  have hk := e.kp
  have hs : z.sk < 2^64 := by have := e.skHi;omega
  have hly : revBytesNat 4 z.layer < 256^4 := rev_bound _ _
  have htree : revBytesNat 8 z.tree < 256^8 := rev_bound _ _
  have hkp : revBytesNat 4 z.kp < 256^4 := rev_bound _ _
  simp [n] at lay sk dst
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals
    simp [prepareM,lBE,kpBE,typBE,n]
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem prep16 : Prepared w16 := by w_static
theorem prep24 : Prepared w24 := by w_static
theorem prep32 : Prepared w32 := by w_static

end W
end HarnessX86.Process
