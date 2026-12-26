/-
`elf-run ELF STDIN`: load ELF with arm64-semantics' trusted loader (`loadElf`) and run it under
`Program.pureMem` until it exits. Prints stdout as hex and the exit code. This is a test runner
for the harness binary, not part of any proof.
-/
import Arm64
import ProofLib
open Arm64 Arm64.Process

def toBits (b : ByteArray) : List (BitVec 8) := b.toList.map fun x => BitVec.ofNat 8 x.toNat

partial def runLoop (s : State) (n : Nat) (limit : Nat) : State × Nat :=
  if n ≥ limit then (s, n) else
  match ProofLib.stepState Program.pureMem s with
  | some s' => runLoop s' (n + 1) limit
  | none => (s, n)

def hex (bs : List (BitVec 8)) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.mk [d[b.toNat / 16]!, d[b.toNat % 16]!])

def main (args : List String) : IO UInt32 := do
  let elf ← IO.FS.readBinFile args[0]!
  let inp ← IO.FS.readBinFile args[1]!
  let limit := (args[2]? >>= String.toNat?).getD 2000000000
  match loadElf (toBits elf) { stdin := toBits inp } with
  | .error e => IO.eprintln s!"load failed: {e}"; return 2
  | .ok s0 =>
    let (sf, n) := runLoop s0 0 limit
    IO.eprintln s!"steps: {n}"
    match sf.status with
    | .Exited code =>
      IO.println (hex (ProcessOutcome.traceStreamBytes .stdout sf.trace))
      IO.eprintln s!"exit: {code.toNat}"
      return 0
    | st =>
      IO.eprintln s!"stopped at pc {sf.pc.toHex}: {repr st}"
      return 1
