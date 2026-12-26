import Bridge.Sim
import Bridge.Words

/-!
# Differential test: hand model vs. Sail Arm model, word by word

For every instruction word of the verified functions that the hand model decodes, run
'RpqBinary.exec' and the Sail 'bridge_step' from the same (related) random states and compare
every hand-visible register, the flags, the PC, the SIMD registers, and memory.

Usage: 'difftest [states-per-word] [seed]'.  Exit code 1 on any mismatch.
-/

open RpqBinary

namespace Bridge

/-- xorshift64* -/
def rnd (x : UInt64) : UInt64 :=
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  x ^^^ (x >>> 27)

structure Gen where
  s : UInt64

def Gen.next (g : Gen) : UInt64 × Gen :=
  let s := rnd g.s
  (s * 0x2545F4914F6CDD1D, ⟨s⟩)

def Gen.below (g : Gen) (n : Nat) : Nat × Gen :=
  let (x, g) := g.next
  (x.toNat % n, g)

def edges : List Nat :=
  [0, 1, 2, 0x7f, 0x80, 0xff, 0xfff, 0x1000, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
   0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xfffffffffffffffe, 0x123456789abcdef0]

/-- A 64-bit value: edge case, small, random, or sign-boundary-ish. -/
def Gen.val (g : Gen) : Nat × Gen :=
  let (k, g) := g.below 4
  match k with
  | 0 => let (i, g) := g.below edges.length; (edges.getD i 0, g)
  | 1 => let (x, g) := g.next; (x.toNat % 0x10000, g)
  | 2 => let (x, g) := g.next; let (y, g) := g.below 64; ((x.toNat >>> y), g)
  | _ => let (x, g) := g.next; (x.toNat, g)

/-- An address-like value in [2^12, 2^46) with random alignment. -/
def Gen.addr (g : Gen) (align16 : Bool) : Nat × Gen :=
  let (x, g) := g.next
  let a := 0x1000 + x.toNat % (2 ^ 46)
  let (k, g) := g.below 4
  if align16 then (a - a % 16, g)
  else (if k == 0 then (a, g) else if k == 1 then (a - a % 8, g) else (a - a % 16, g))

/-- Hand memory: a fixed hash of the address. -/
def memHash (a : BitVec 64) : BitVec 8 :=
  let x := a.toNat
  BitVec.ofNat 8 ((x * 2654435761 + (x >>> 8) * 40503 + (x >>> 29)) % 251 + x % 5)

def baseReg : Instr → Option Nat
  | .ldp _ _ _ rn _ | .stp _ _ _ rn _ | .ldrImm _ _ rn _ | .strImm _ _ rn _ | .ldrReg _ _ rn _ _ => some rn
  | _ => none

def className : Instr → String
  | .addSubImm sf sub setf .. => s!"addSubImm(sf={sf},sub={sub},S={setf})"
  | .addSubReg sf sub setf _ _ _ sh _ => s!"addSubReg(sf={sf},sub={sub},S={setf},{repr sh})"
  | .logReg sf op inv _ _ _ sh _ => s!"logReg(sf={sf},{repr op},inv={inv},{repr sh})"
  | .extr sf .. => s!"extr(sf={sf})"
  | .rev32 .. => "rev32"
  | .adrp .. => "adrp"
  | .movi2d .. => "movi2d"
  | .ldp size .. => s!"ldp({size})"
  | .stp size .. => s!"stp({size})"
  | .ldrImm sf .. => s!"ldrImm(sf={sf})"
  | .strImm sf .. => s!"strImm(sf={sf})"
  | .ldrReg sf _ _ _ sc => s!"ldrReg(sf={sf},scaled={sc})"
  | .bcond .. => "bcond"
  | .bl .. => "bl"
  | .ret .. => "ret"

/-- Byte addresses the hand model writes (only stores write memory). -/
def handWrites (i : Instr) (s : S) : List Nat :=
  let b (rn : Nat) := if rn = 31 then s.sp else s.r rn
  match i with
  | .stp size _ _ rn off =>
      let a := (b rn + BitVec.ofInt 64 off).toNat
      (List.range (2 * size)).map (a + ·)
  | .strImm sf _ rn off =>
      let a := (b rn + BitVec.ofNat 64 off).toNat
      (List.range (if sf then 8 else 4)).map (a + ·)
  | _ => []

def genState (g : Gen) (i : Instr) (addr : Nat) : S × Gen := Id.run do
  let mut g := g
  let mut rs : Array Nat := #[]
  for _ in List.range 31 do
    let (v, g') := g.val; g := g'; rs := rs.push v
  let mut qs : Array Nat := #[]
  for _ in List.range 32 do
    let (lo, g') := g.next; let (hi, g'') := g'.next; g := g''
    qs := qs.push (hi.toNat * 2 ^ 64 + lo.toNat)
  let (fl, g') := g.below 16; g := g'
  -- SP: mostly 16-aligned address, sometimes misaligned (checks SP alignment fault <-> none)
  let (k, g') := g.below 8; g := g'
  let (spv, g') := g.addr (k != 0); g := g'
  let (pck, g') := g.below 2; g := g'
  let (pcr, g') := g.next; g := g'
  let pc := if pck == 0 then addr else (pcr.toNat % 2 ^ 48) - (pcr.toNat % 4)
  match baseReg i with
  | some rn =>
    if rn != 31 then
      let (a, g') := g.addr false; g := g'
      rs := rs.set! rn a
    match i with
    | .ldrReg _ _ rn rm _ =>
      let (x, g') := g.below 0x10000; g := g'
      if rm != rn then rs := rs.set! rm x
      else if rn != 31 then
        let (a, g') := g.below (2 ^ 40); g := g'
        rs := rs.set! rn (0x1000 + a)
    | _ => pure ()
  | none => pure ()
  let s : S := { r := fun j => BitVec.ofNat 64 (rs.getD j 0), sp := BitVec.ofNat 64 spv,
                 pc := BitVec.ofNat 64 pc, n := fl &&& 8 != 0, z := fl &&& 4 != 0, c := fl &&& 2 != 0,
                 v := fl &&& 1 != 0, q := fun j => BitVec.ofNat 128 (qs.getD j 0), mem := memHash }
  return (s, g)

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Compare one word on one state; 'none' = agree. -/
def check1 (base : St) (i : Instr) (w : BitVec 32) (s : S) (wSail : BitVec 32 := w) : Option String :=
  match exec i s, runStep base s wSail with
  | none, .error _ => none
  | none, .ok _ => some "hand: none (fault), Sail: completed"
  | some _, .error e => some s!"hand: some, Sail threw {e}"
  | some s', .ok (o, st, filled) =>
    let ho := observeHand s'
    if ho != o then
      some s!"register mismatch:\n  hand {repr ho}\n  sail {repr o}"
    else
      let keys := (filled ++ handWrites i s).eraseDups
      let bad := keys.filter (fun k => st.mem[k]? != some (s'.mem (BitVec.ofNat 64 k)))
      if !bad.isEmpty then
        some s!"memory mismatch at {bad.map hex}"
      else if st.mem.size != keys.length then
        some s!"Sail touched {st.mem.size} bytes, expected {keys.length}"
      else none

def wordLimit : Nat := 4

def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "64").toNat!
  let seed := (args.getD 1 "88172645463325252").toNat!
  let base ← match configured with
    | .ok st => pure st
    | .error e => do IO.eprintln s!"configuration failed: {e}"; return 2
  -- The branch proofs (StepSimC) assume 'Cfg' (Bridge/Branch.lean); 'load' leaves these
  -- registers alone, so checking the configured base state covers every run.
  let cfgOk := base.regs.get? Armv9Bridge.Register.FeatureImpl == some featureVec &&
    base.regs.get? Armv9Bridge.Register.SCR_EL3 == some (bit 0 ||| bit 10) &&
    base.regs.get? Armv9Bridge.Register.TCR_EL1 == some 0#64 &&
    (match base.regs.get? Armv9Bridge.Register.PSTATE with | some ps => ps.nRW == 0#1 | none => false)
  if !cfgOk then
    IO.eprintln "configured state does not satisfy Cfg"; return 2
  if args.getD 2 "" == "mutate" then
    -- Sensitivity self-test: run the hand model on the decode of 'w ^^^ 1' (a neighbouring
    -- encoding: other Rd/Rt, other condition, ...) against Sail on 'w'; every such mutant
    -- should be caught.
    let mut g : Gen := ⟨seed.toUInt64⟩
    let mut seen : List Nat := []
    let mut tried := 0
    let mut caught := 0
    for (addr, word, asm) in words do
      if seen.contains word then continue
      seen := word :: seen
      let w := BitVec.ofNat 32 word
      match decode w, decode (w ^^^ 1#32) with
      | some _, some i' =>
        tried := tried + 1
        let mut hit := false
        for _ in List.range n do
          let (s, g') := genState g i' addr; g := g'
          if (check1 base i' (w ^^^ 1#32) s w).isSome then hit := true
        if hit then caught := caught + 1
        else IO.println s!"mutant not caught: {hex addr}: {hex word} {asm} vs {repr i'}"
      | _, _ => pure ()
    IO.println s!"mutation self-test: {caught}/{tried} mutants caught"
    return (if caught == tried then 0 else 1)
  let mut g : Gen := ⟨seed.toUInt64⟩
  let mut seen : List Nat := []
  let mut fails := 0
  let mut runs := 0
  let mut faults := 0
  let mut classes : List (String × Nat) := []
  let mut skipped : List String := []
  for (addr, word, asm) in words do
    if seen.contains word then continue
    seen := word :: seen
    let w := BitVec.ofNat 32 word
    match decode w with
    | none => skipped := s!"{hex addr}: {hex word} {asm}" :: skipped
    | some i =>
      let cls := className i
      classes := match classes.find? (·.1 == cls) with
        | some _ => classes.map (fun (c, k) => if c == cls then (c, k + 1) else (c, k))
        | none => classes ++ [(cls, 1)]
      let mut wfails := 0
      for _ in List.range n do
        let (s, g') := genState g i addr; g := g'
        runs := runs + 1
        if (exec i s).isNone then faults := faults + 1
        match check1 base i w s with
        | none => pure ()
        | some msg =>
          fails := fails + 1; wfails := wfails + 1
          if wfails ≤ wordLimit then
            IO.println s!"MISMATCH {hex addr}: {hex word} {asm} [{cls}] pc={hex s.pc.toNat} sp={hex s.sp.toNat}\n  {msg}"
  IO.println s!"difftest: {seen.length} distinct words, {runs} runs ({faults} expected faults), {fails} mismatches"
  for (c, k) in classes do
    IO.println s!"  class {c}: {k} words"
  for sk in skipped.reverse do
    IO.println s!"  not in hand subset (hand decode = none, skipped): {sk}"
  return (if fails == 0 then 0 else 1)

end Bridge

def main (args : List String) : IO UInt32 := Bridge.main args
