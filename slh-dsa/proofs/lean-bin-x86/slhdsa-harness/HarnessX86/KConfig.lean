/- Rust's public API copies the secret seed onto its stack, then calls the
family-specific keygen, which creates a stack copy of the public seed. Both
copies and both return PCs are part of the machine contract. -/
import HarnessX86.Xmss
import HarnessX86.Stdout
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

structure K where
  x : X
  frame : Nat
  gap : Nat
  root : Nat
  seed : Nat
  entry : Nat
  nodeRet : Nat
  storesEnd : Nat
  wrapRet : Nat
  written : Nat

abbrev kg16 : K := ⟨x16,80,112,16,32,0x223c00,0x223c3c,0x223c79,0x223fed,0x204f07⟩
abbrev kg24 : K := ⟨x24,96,128,8,32,0x223c90,0x223cd8,0x223d50,0x224069,0x204ffb⟩
abbrev kg32 : K := ⟨x32,112,160,16,48,0x223d60,0x223da8,0x223e25,0x2240d9,0x204f81⟩

namespace K

structure Row where
  k : K
  p : Spec.Params
  id : Nat
  apiRet : Nat

abbrev r6 : Row := ⟨kg16,Spec.shake_128s,6,0x204efa⟩
abbrev r7 : Row := ⟨kg16,Spec.shake_128f,7,0x204da5⟩
abbrev r8 : Row := ⟨kg24,Spec.shake_192s,8,0x204fee⟩
abbrev r9 : Row := ⟨kg24,Spec.shake_192f,9,0x204c76⟩
abbrev r10 : Row := ⟨kg32,Spec.shake_256s,10,0x204f74⟩
abbrev r11 : Row := ⟨kg32,Spec.shake_256f,11,0x204bac⟩

abbrev src : Nat := 0x1228dba

def n (k : K) := k.x.n
def top (k : K) (sp : Nat) := sp+k.gap
def node (k : K) (sp : Nat) (p : Spec.Params) : X.Args :=
  ⟨sp-k.x.frame,sp+k.root,sp+k.frame,sp+k.seed,p.d-1,0⟩

structure Shape (k : K) : Prop where
  size : 16 ≤ k.n ∧ k.n ≤ 32
  live : k.nodeRet < 2^47 ∧ k.wrapRet < 2^47 ∧ k.written < 2^47
  gap : k.frame+k.n+8 ≤ k.gap ∧ k.gap ≤ 160 ∧ k.gap%16 = 0
  slots : 4 ≤ k.root ∧ k.root+k.n ≤ k.seed ∧ k.seed+k.n+32 ≤ k.frame

structure ShapeRow (r : Row) : Prop where
  good : r.k.x.Match r.p
  id : r.id < 12
  pc : r.apiRet < 2^47
  layers : 1 ≤ r.p.d ∧ r.p.d ≤ 22
  hp : r.p.hp ≤ 9
  fit : X.fits 0 r.p.hp

theorem shape16 : Shape kg16 := by constructor <;> decide
theorem shape24 : Shape kg24 := by constructor <;> decide
theorem shape32 : Shape kg32 := by constructor <;> decide

macro "row_shape" : tactic => `(tactic| (
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide,by decide,?_⟩
  unfold X.fits;decide))

theorem shape6 : ShapeRow r6 := by row_shape
theorem shape7 : ShapeRow r7 := by row_shape
theorem shape8 : ShapeRow r8 := by row_shape
theorem shape9 : ShapeRow r9 := by row_shape
theorem shape10 : ShapeRow r10 := by row_shape
theorem shape11 : ShapeRow r11 := by row_shape

structure Space (k : K) (sp : Nat) (m : Memory) : Prop where
  lo : bssEnd+4096 ≤ sp
  hi : sp+k.gap+192 ≤ 2^47
  al : sp%16 = 0
  stack : m.accessible (sp-4096) (4096+k.gap+192) true
  input : m.accessible src 96 false
  const : Tables m

structure Data (k : K) (m : Memory) (sk prf pk : Bytes) : Prop where
  first : outBytes m src k.n = sk
  second : outBytes m (src+k.n) k.n = prf
  third : outBytes m (src+2*k.n) k.n = pk

end K
end HarnessX86.Process
