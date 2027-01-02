import Janus.Amd64.Run

open Janus.Amd64

namespace X86Oracle

/-- Virtual address of `mldsa_shoup_butterfly_avx512`. -/
def base : Nat := 0x204e80

/-- Exact 111-byte machine code of `mldsa_shoup_butterfly_avx512` from the compiled ELF. -/
def code : List Nat := [
  0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07,
  0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x0e,
  0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd2,
  0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd9,
  0x62, 0xf2, 0xf5, 0x48, 0x28, 0xe3,
  0x62, 0xf1, 0xd5, 0x48, 0x73, 0xd1, 0x20,
  0x62, 0xf2, 0xd5, 0x48, 0x28, 0xdb,
  0x62, 0xf1, 0xdd, 0x48, 0x73, 0xd4, 0x20,
  0x62, 0xf3, 0xe5, 0x58, 0x25, 0x25, 0x33, 0xb6, 0xff, 0xff, 0xf8,
  0x62, 0xf2, 0x6d, 0x48, 0x40, 0xc9,
  0x62, 0xf2, 0x5d, 0x58, 0x40, 0x15, 0xef, 0xb2, 0xff, 0xff,
  0x62, 0xf1, 0x6d, 0x48, 0xfe, 0xc9,
  0x62, 0xf1, 0x75, 0x48, 0xfe, 0xd0,
  0x62, 0xf1, 0x7d, 0x48, 0xfa, 0xc1,
  0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x17,
  0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x06,
  0xc5, 0xf8, 0x77,
  0xc3
]

def roBase : Nat := 0x200180
def roLen : Nat := 11264

/-- RIP-relative `.rodata` constants referenced by `mldsa_shoup_butterfly_avx512`:
- `0x2001bc` (4B): `-Q = -8380417` (`0xff801fff` LE)
- `0x2004f0` (8B): odd-lane mask (`0xffffffff00000000` LE) -/
def roNegQAddr : Nat := 0x2001bc
def roNegQBytes : ByteArray := ByteArray.mk #[0xff, 0x1f, 0x80, 0xff]

def roMaskAddr : Nat := 0x2004f0
def roMaskBytes : ByteArray := ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff]

/-- The two constant byte ranges are disjoint and fit inside the read-only mapping. -/
theorem butterfly_rodata_layout :
    roBase ≤ roNegQAddr ∧ roNegQAddr + roNegQBytes.size ≤ roMaskAddr ∧
    roMaskAddr + roMaskBytes.size ≤ roBase + roLen := by decide

def butterflyProgram : Program := {
  segments := [{ name := "mldsa_shoup_butterfly_avx512", base := base, bytes := code }]
  stubs := []
  exitAddr := 0
}

def probeBase : Nat := 0x300000

def bcastqProgram : Program := {
  segments := [{
    name := "probe_vpbroadcastq"
    base := probeBase
    bytes := [
      0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xc7,
      0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x06,
      0xc5, 0xf8, 0x77,
      0xc3
    ]
  }]
  stubs := []
  exitAddr := 0
}

def ternlogdProgram : Program := {
  segments := [{
    name := "probe_vpternlogd"
    base := probeBase
    bytes := [
      0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07,
      0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x0e,
      0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x12,
      0x62, 0xf3, 0x75, 0x48, 0x25, 0xc2, 0xf8,
      0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x07,
      0xc5, 0xf8, 0x77,
      0xc3
    ]
  }]
  stubs := []
  exitAddr := 0
}

def paAddr : Nat := 0x100000
def pbAddr : Nat := 0x100100
def pcAddr : Nat := 0x100200
def spAddr : Nat := 0x100300

def parseHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option Nat :=
  s.toList.foldlM (fun acc c => do
    let d ← parseHexDigit c
    pure (acc * 16 + d)) 0

def u32ArrayToBytes (arr : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (arr.size * 4)
  for w in arr do
    out := out.push (w &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
  return out

def readU32LE (m : Memory) (addr : Nat) : UInt32 :=
  let b0 := (m.bytes addr).toNat.toUInt32
  let b1 := (m.bytes (addr + 1)).toNat.toUInt32
  let b2 := (m.bytes (addr + 2)).toNat.toUInt32
  let b3 := (m.bytes (addr + 3)).toNat.toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def readU64LE (m : Memory) (addr : Nat) : UInt64 :=
  let lo := (readU32LE m addr).toUInt64
  let hi := (readU32LE m (addr + 4)).toUInt64
  lo ||| (hi <<< 32)

def mkButterflyState (z zbar : UInt32) (a b : Array UInt32) : State :=
  let aBytes := u32ArrayToBytes a
  let bBytes := u32ArrayToBytes b
  let memBytes : Nat → Byte := fun addr =>
    if roNegQAddr ≤ addr && addr < roNegQAddr + 4 then
      BitVec.ofNat 8 (roNegQBytes.get! (addr - roNegQAddr)).toNat
    else if roMaskAddr ≤ addr && addr < roMaskAddr + 8 then
      BitVec.ofNat 8 (roMaskBytes.get! (addr - roMaskAddr)).toNat
    else if paAddr ≤ addr && addr < paAddr + 64 then
      BitVec.ofNat 8 (aBytes.get! (addr - paAddr)).toNat
    else if pbAddr ≤ addr && addr < pbAddr + 64 then
      BitVec.ofNat 8 (bBytes.get! (addr - pbAddr)).toNat
    else
      0#8
  let mem : Memory := {
    bytes := memBytes
    regions := [
      { base := roBase, size := roLen, writable := false },
      { base := paAddr, size := 64, writable := true },
      { base := pbAddr, size := 64, writable := true },
      { base := spAddr, size := 8, writable := true }
    ]
  }
  {
    regs := fun r =>
      if r == 7 then BitVec.ofNat 64 paAddr
      else if r == 6 then BitVec.ofNat 64 pbAddr
      else if r == 2 then BitVec.ofNat 64 z.toNat
      else if r == 1 then BitVec.ofNat 64 zbar.toNat
      else if r == 4 then BitVec.ofNat 64 spAddr
      else 0#64
    rip := BitVec.ofNat 64 base
    flags := ⟨none, none, none, none, none, none⟩
    xmm := fun _ => 0
    mem := mem
  }

def checkButterflyLine (idx : Nat) (line : String) : IO Bool := do
  let toks := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") |>.toArray
  if toks.size ≠ 66 then
    IO.eprintln s!"[butterfly #{idx}] malformed line: expected 66 tokens, got {toks.size}"
    return false
  let mut vals : Array UInt32 := Array.mkEmpty 66
  for t in toks do
    match parseHex t with
    | none =>
      IO.eprintln s!"[butterfly #{idx}] invalid hex token: {t}"
      return false
    | some n => vals := vals.push n.toUInt32
  let z := vals[0]!
  let zbar := vals[1]!
  let a := vals.extract 2 18
  let b := vals.extract 18 34
  let expR1 := vals.extract 34 50
  let expR2 := vals.extract 50 66
  let s0 := mkButterflyState z zbar a b
  match butterflyProgram.run 32 s0 with
  | .error e =>
    IO.eprintln s!"[butterfly #{idx}] Janus fault: {repr e}"
    return false
  | .ok (.stub name _ _) =>
    IO.eprintln s!"[butterfly #{idx}] unexpected stub: {name}"
    return false
  | .ok (.returned sFinal) =>
    for j in [:16] do
      let gotR1 := readU32LE sFinal.mem (paAddr + 4 * j)
      let gotR2 := readU32LE sFinal.mem (pbAddr + 4 * j)
      if gotR1 ≠ expR1[j]! then
        IO.eprintln s!"[butterfly #{idx}] r1 lane {j} mismatch: silicon={expR1[j]!} janus={gotR1} (z={z}, zbar={zbar}, a={a[j]!}, b={b[j]!})"
        return false
      if gotR2 ≠ expR2[j]! then
        IO.eprintln s!"[butterfly #{idx}] r2 lane {j} mismatch: silicon={expR2[j]!} janus={gotR2} (z={z}, zbar={zbar}, a={a[j]!}, b={b[j]!})"
        return false
    return true

def checkProbeLine (idx : Nat) (line : String) : IO Bool := do
  let toks := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") |>.toArray
  if toks.size == 0 then return true
  if toks[0]! == "BCASTQ" then
    if toks.size ≠ 10 then
      IO.eprintln s!"[probe #{idx}] malformed BCASTQ line"
      return false
    let some v := parseHex toks[1]! | return false
    let mut exp : Array UInt64 := Array.mkEmpty 8
    for j in [:8] do
      let some w := parseHex toks[2 + j]! | return false
      exp := exp.push w.toUInt64
    let mem : Memory := {
      bytes := fun _ => 0#8
      regions := [
        { base := pbAddr, size := 64, writable := true },
        { base := spAddr, size := 8, writable := true }
      ]
    }
    let s0 : State := {
      regs := fun r =>
        if r == 7 then BitVec.ofNat 64 v
        else if r == 6 then BitVec.ofNat 64 pbAddr
        else if r == 4 then BitVec.ofNat 64 spAddr
        else 0#64
      rip := BitVec.ofNat 64 probeBase
      flags := ⟨none, none, none, none, none, none⟩
      xmm := fun _ => 0
      mem := mem
    }
    match bcastqProgram.run 16 s0 with
    | .ok (.returned sFinal) =>
      for j in [:8] do
        let got := readU64LE sFinal.mem (pbAddr + 8 * j)
        if got ≠ exp[j]! then
          IO.eprintln s!"[probe BCASTQ #{idx}] lane {j} mismatch: silicon={exp[j]!} janus={got}"
          return false
      return true
    | _ =>
      IO.eprintln s!"[probe BCASTQ #{idx}] Janus error"
      return false
  else if toks[0]! == "TERNLOGD" then
    if toks.size ≠ 65 then
      IO.eprintln s!"[probe #{idx}] malformed TERNLOGD line"
      return false
    let mut vals : Array UInt32 := Array.mkEmpty 64
    for j in [:64] do
      let some w := parseHex toks[1 + j]! | return false
      vals := vals.push w.toUInt32
    let aBytes := u32ArrayToBytes (vals.extract 0 16)
    let bBytes := u32ArrayToBytes (vals.extract 16 32)
    let cBytes := u32ArrayToBytes (vals.extract 32 48)
    let exp := vals.extract 48 64
    let mem : Memory := {
      bytes := fun addr =>
        if paAddr ≤ addr && addr < paAddr + 64 then BitVec.ofNat 8 (aBytes.get! (addr - paAddr)).toNat
        else if pbAddr ≤ addr && addr < pbAddr + 64 then BitVec.ofNat 8 (bBytes.get! (addr - pbAddr)).toNat
        else if pcAddr ≤ addr && addr < pcAddr + 64 then BitVec.ofNat 8 (cBytes.get! (addr - pcAddr)).toNat
        else 0#8
      regions := [
        { base := paAddr, size := 64, writable := true },
        { base := pbAddr, size := 64, writable := false },
        { base := pcAddr, size := 64, writable := false },
        { base := spAddr, size := 8, writable := true }
      ]
    }
    let s0 : State := {
      regs := fun r =>
        if r == 7 then BitVec.ofNat 64 paAddr
        else if r == 6 then BitVec.ofNat 64 pbAddr
        else if r == 2 then BitVec.ofNat 64 pcAddr
        else if r == 4 then BitVec.ofNat 64 spAddr
        else 0#64
      rip := BitVec.ofNat 64 probeBase
      flags := ⟨none, none, none, none, none, none⟩
      xmm := fun _ => 0
      mem := mem
    }
    match ternlogdProgram.run 16 s0 with
    | .ok (.returned sFinal) =>
      for j in [:16] do
        let got := readU32LE sFinal.mem (paAddr + 4 * j)
        if got ≠ exp[j]! then
          IO.eprintln s!"[probe TERNLOGD #{idx}] lane {j} mismatch: silicon={exp[j]!} janus={got}"
          return false
      return true
    | _ =>
      IO.eprintln s!"[probe TERNLOGD #{idx}] Janus error"
      return false
  else
    IO.eprintln s!"[probe #{idx}] unknown probe type: {toks[0]!}"
    return false

end X86Oracle

def main (args : List String) : IO UInt32 := do
  match args with
  | [bfPath, prPath] =>
    let bfContent ← IO.FS.readFile bfPath
    let bfLines := bfContent.splitOn "\n" |>.filter (fun l => !l.trimAscii.toString.isEmpty)
    let mut bfPassed : Nat := 0
    for (line, idx) in bfLines.zipIdx do
      let ok ← X86Oracle.checkButterflyLine idx line
      if !ok then return 1
      bfPassed := bfPassed + 1

    let prContent ← IO.FS.readFile prPath
    let prLines := prContent.splitOn "\n" |>.filter (fun l => !l.trimAscii.toString.isEmpty)
    let mut prPassed : Nat := 0
    for (line, idx) in prLines.zipIdx do
      let ok ← X86Oracle.checkProbeLine idx line
      if !ok then return 1
      prPassed := prPassed + 1

    if bfPassed < 1500 then
      IO.eprintln s!"FAIL: insufficient butterfly vectors checked ({bfPassed} < 1500)"
      return 1
    if prPassed < 128 then
      IO.eprintln s!"FAIL: insufficient EVEX micro-probe vectors checked ({prPassed} < 128)"
      return 1

    IO.println s!"PASS: {bfPassed} butterfly 512-bit vectors (x2 outputs = {bfPassed * 32} i32 lanes) + {prPassed} EVEX micro-probe vectors matched bit-for-bit against Janus ExecEVEX"
    return 0
  | _ =>
    IO.eprintln "Usage: x86_oracle <butterfly_vectors.txt> <probes_vectors.txt>"
    return 2
