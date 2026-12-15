/-
The three straight-line pieces of the function, run once through the abstract interpreter.
Each \`*_ok\` theorem is a closed Boolean check evaluated by the kernel (\`decide +kernel\`).
-/
import KeccakX86.Machine

namespace KeccakX86

/-- Where a lane lives during the round loop: a register or a frame slot. -/
inductive Wh where
  | r (n : Nat)
  | s (j : Nat)
deriving Repr, DecidableEq

/-- The location of lane \`i\` (row order \`x + 5y\`) at the top of the round loop. -/
def laneWh : List Wh := [.r 8, .s 12, .s 10, .s 6, .s 11, .r 7, .r 11, .s 7, .s 9, .s 8, .r 15,
  .r 13, .r 9, .r 0, .s 0, .s 2, .r 10, .s 5, .r 14, .s 4, .r 6, .s 1, .r 2, .r 3, .s 3]

def lw (i : Nat) : Wh := laneWh.getD i (.r 0)

/-- The environment variable that names the content of a location in \`Agen\`. -/
def Wh.var : Wh → Nat
  | .r n => n
  | .s j => 16 + j

def Wh.get (A : Abs) : Wh → E
  | .r n => A.R n
  | .s j => A.S j

def Wh.okB : Wh → Bool
  | .r n => n < 16 && n != 4
  | .s j => j < 31

/-- The 25 input lanes of a round, as expressions over \`Agen\`'s variables. -/
def L (i : Nat) : E := if i < 25 then .var (lw i).var else .lit 0

/-- The generic abstract state: every register, slot and buffer lane is its own variable. -/
def Agen : Abs := { R := fun n => .var n, S := fun j => .var (16 + j), B := fun i => .var (48 + i), sp := 16 }

/-- The state at entry (\`rsp\` at slot 30, the return address). -/
def Aentry : Abs := { Agen with sp := 30 }

/-- Prologue: the buffer pointer is \`rdi\` (variable 7). -/
def cfgP : Cfg := { pv := 7, rcOn := false, rcv := 0, rcDisp := 0, rcVar := 47 }
/-- Round body: \`[rcx + 0x200288]\` is the round constant (variable 47). -/
def cfgL : Cfg := { pv := 35, rcOn := true, rcv := 1, rcDisp := 0x200288, rcVar := 47 }
/-- Epilogue: the buffer pointer is reloaded from slot 19 (variable 35). -/
def cfgE : Cfg := { pv := 35, rcOn := false, rcv := 0, rcDisp := 0, rcVar := 47 }

def resP : Option Abs := runA cfgP 224 400 0 Aentry
def resL : Option Abs := runA cfgL 1161 400 224 Agen
def resE : Option Abs := runA cfgE 1381 400 1171 Agen

def checkP (A : Abs) : Bool :=
  A.sp == 16 && (List.range 25).all (fun i => (lw i).get A == .var (48 + i)) &&
  A.R 1 == .lit (2 ^ 64 - 192) && A.S 19 == .var 7 &&
  A.S 24 == .var 3 && A.S 25 == .var 12 && A.S 26 == .var 13 && A.S 27 == .var 14 &&
  A.S 28 == .var 15 && A.S 29 == .var 5 && A.S 30 == .var 46

def checkL (A : Abs) : Bool :=
  A.sp == 16 && A.R 1 == .var 1 && A.S 19 == .var 35 &&
  (List.range 7).all (fun t => A.S (24 + t) == .var (40 + t)) &&
  (List.range 25).all (fun i => E.norm ((lw i).get A) == E.norm (roundE L (.var 47) i))

def checkE (A : Abs) : Bool :=
  A.sp == 30 && (List.range 25).all (fun i => A.B i == .var (lw i).var) &&
  A.R 3 == .var 40 && A.R 12 == .var 41 && A.R 13 == .var 42 && A.R 14 == .var 43 &&
  A.R 15 == .var 44 && A.R 5 == .var 45 && A.S 30 == .var 46

def checkAll : Bool :=
  (List.range 25).all (fun i => (lw i).okB) &&
  (match resP with | some A => checkP A | none => false) &&
  (match resL with | some A => checkL A | none => false) &&
  (match resE with | some A => checkE A | none => false)


set_option maxRecDepth 100000 in
theorem checkAll_ok : checkAll = true := by decide +kernel

end KeccakX86

