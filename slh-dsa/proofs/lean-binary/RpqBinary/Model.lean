/-!
# A fail-closed AArch64 integer-subset model

The machine model the binary proof runs on: exactly the A64 encodings that
appear in the verified functions, decoded from raw 32-bit words, with every
other word (and every reserved or unpredictable field combination we do not
need) decoding to \`none\`, which stops execution.

Execution environment this models (see \`lean-binary/README.md\`): AArch64
state at EL0 with SP_EL0, little-endian data accesses, flat Normal memory
with no translation faults and no alignment checking for data accesses
(\`SCTLR_EL1.A = 0\`), SP alignment checking on (\`SCTLR_EL1.SA0 = 1\`), and
Advanced SIMD enabled. Instructions are fetched from \`code\`, the
loader-mapped text, not from data memory.
-/

namespace RpqBinary

abbrev W64 := BitVec 64
abbrev W32 := BitVec 32
abbrev Mem := W64 → BitVec 8

/-- Architectural state used by the subset. \`r i\` is \`X i\` for \`i < 31\`. -/
structure S where
  r : Nat → W64
  sp : W64
  pc : W64
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  q : Nat → BitVec 128
  mem : Mem

def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else f j

/-! ## Memory (little-endian bytes) -/

def write8 (m : Mem) (a : W64) (b : BitVec 8) : Mem := fun x => if x = a then b else m x

def read32 (m : Mem) (a : W64) : W32 := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a
def write32 (m : Mem) (a : W64) (v : W32) : Mem :=
  write8 (write8 (write8 (write8 m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8))
    (a + 2) (v.extractLsb' 16 8)) (a + 3) (v.extractLsb' 24 8)

def read64 (m : Mem) (a : W64) : W64 := read32 m (a + 4) ++ read32 m a
def write64 (m : Mem) (a : W64) (v : W64) : Mem :=
  write32 (write32 m a (v.extractLsb' 0 32)) (a + 4) (v.extractLsb' 32 32)

def read128 (m : Mem) (a : W64) : BitVec 128 := read64 m (a + 8) ++ read64 m a
def write128 (m : Mem) (a : W64) (v : BitVec 128) : Mem :=
  write64 (write64 m a (v.extractLsb' 0 64)) (a + 8) (v.extractLsb' 64 64)

/-! ## Instructions -/

inductive Shift | lsl | lsr | asr | ror
  deriving DecidableEq, Repr

inductive LogOp | and | orr | eor
  deriving DecidableEq, Repr

inductive Instr where
  /-- ADD/ADDS/SUB/SUBS (immediate); \`imm\` already shifted. -/
  | addSubImm (sf sub setf : Bool) (rd rn imm : Nat)
  /-- ADD/ADDS/SUB/SUBS (shifted register). -/
  | addSubReg (sf sub setf : Bool) (rd rn rm : Nat) (sh : Shift) (amt : Nat)
  /-- AND/ORR/EOR and their inverted forms BIC/ORN/EON (shifted register). -/
  | logReg (sf : Bool) (op : LogOp) (inv : Bool) (rd rn rm : Nat) (sh : Shift) (amt : Nat)
  /-- EXTR (ROR (immediate) when \`rn = rm\`). -/
  | extr (sf : Bool) (rd rn rm lsb : Nat)
  /-- REV (32-bit). -/
  | rev32 (rd rn : Nat)
  /-- ADRP; \`off\` is the signed page offset in bytes. -/
  | adrp (rd : Nat) (off : Int)
  /-- MOVI Vd.2D, #imm. -/
  | movi2d (vd : Nat) (imm : W64)
  /-- LDP/STP (signed offset, no writeback) of W, X (\`size\` 4, 8) or Q (16) registers. -/
  | ldp (size : Nat) (rt rt2 rn : Nat) (off : Int)
  | stp (size : Nat) (rt rt2 rn : Nat) (off : Int)
  /-- LDR/STR W or X (unsigned offset). -/
  | ldrImm (sf : Bool) (rt rn off : Nat)
  | strImm (sf : Bool) (rt rn off : Nat)
  /-- LDR W or X (register offset, LSL #0 or #size). -/
  | ldrReg (sf : Bool) (rt rn rm : Nat) (scaled : Bool)
  /-- B.cond. -/
  | bcond (cond : Nat) (off : Int)
  /-- BL. -/
  | bl (off : Int)
  /-- RET Xn. -/
  | ret (rn : Nat)
  deriving DecidableEq, Repr

/-! ## Decoding (fail-closed) -/

/-- Bits \`[lo, lo + len)\` of an instruction word. -/
def fld (w : Nat) (lo len : Nat) : Nat := (w >>> lo) % 2 ^ len

def sx (bits : Nat) (x : Nat) : Int :=
  if x < 2 ^ (bits - 1) then (x : Int) else (x : Int) - 2 ^ bits

def decShift (s : Nat) : Shift :=
  match s with
  | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror

def moviImm (imm8 : Nat) : W64 :=
  BitVec.ofNat 64 ((List.range 8).foldl
    (fun acc i => if fld imm8 i 1 = 1 then acc + 255 * 2 ^ (8 * i) else acc) 0)

def decode (word : W32) : Option Instr :=
  let w := word.toNat
  let rd := fld w 0 5
  let rn := fld w 5 5
  let rm := fld w 16 5
  let sf := fld w 31 1 = 1
  -- ADD/SUB (immediate): sf op S 100010 sh imm12 Rn Rd
  if fld w 23 6 = 0b100010 then
    let imm := fld w 10 12 * (if fld w 22 1 = 1 then 4096 else 1)
    some (.addSubImm sf (fld w 30 1 = 1) (fld w 29 1 = 1) rd rn imm)
  -- ADD/SUB (shifted register): sf op S 01011 shift 0 Rm imm6 Rn Rd
  else if fld w 24 5 = 0b01011 ∧ fld w 21 1 = 0 then
    let sh := fld w 22 2
    let amt := fld w 10 6
    if sh = 3 ∨ (¬ sf ∧ amt ≥ 32) then none
    else some (.addSubReg sf (fld w 30 1 = 1) (fld w 29 1 = 1) rd rn rm (decShift sh) amt)
  -- Logical (shifted register): sf opc 01010 shift N Rm imm6 Rn Rd (not ANDS/BICS)
  else if fld w 24 5 = 0b01010 then
    let opc := fld w 29 2
    let amt := fld w 10 6
    if opc = 3 ∨ (¬ sf ∧ amt ≥ 32) then none
    else
      let op := if opc = 0 then LogOp.and else if opc = 1 then LogOp.orr else LogOp.eor
      some (.logReg sf op (fld w 21 1 = 1) rd rn rm (decShift (fld w 22 2)) amt)
  -- EXTR: sf 00 100111 N 0 Rm imms Rn Rd
  else if fld w 23 8 = 0b00100111 ∧ fld w 21 1 = 0 then
    let nbit := fld w 22 1 = 1
    let imms := fld w 10 6
    if nbit ≠ sf ∨ (¬ sf ∧ imms ≥ 32) then none
    else some (.extr sf rd rn rm imms)
  -- REV (32-bit): 0 1 0 11010110 00000 000010 Rn Rd
  else if fld w 10 22 = 0b0101101011000000000010 then
    some (.rev32 rd rn)
  -- ADRP: 1 immlo 10000 immhi Rd
  else if fld w 31 1 = 1 ∧ fld w 24 5 = 0b10000 then
    let imm := fld w 5 19 * 4 + fld w 29 2
    some (.adrp rd (sx 21 imm * 4096))
  -- MOVI Vd.2D: 0 1 1 0111100000 a b c 1110 0 1 d e f g h Rd
  else if fld w 19 13 = 0b0110111100000 ∧ fld w 10 6 = 0b111001 then
    some (.movi2d rd (moviImm (fld w 16 3 * 32 + fld w 5 5)))
  -- LDP/STP (signed offset): opc 101 V 010 L imm7 Rt2 Rn Rt
  else if fld w 27 3 = 0b101 ∧ fld w 23 3 = 0b010 then
    let opc := fld w 30 2
    let vbit := fld w 26 1
    let size : Nat := if vbit = 0 then (if opc = 0 then 4 else if opc = 2 then 8 else 0)
                else (if opc = 2 then 16 else 0)
    let rt2 := fld w 10 5
    let off := sx 7 (fld w 15 7) * (size : Int)
    if size = 0 then none
    else if fld w 22 1 = 1 then
      if rd = rt2 then none else some (.ldp size rd rt2 rn off)
    else some (.stp size rd rt2 rn off)
  -- LDR/STR (unsigned offset): size 111 0 01 opc imm12 Rn Rt, W/X only
  else if fld w 24 6 = 0b111001 ∧ fld w 31 1 = 1 ∧ fld w 22 2 ≤ 1 then
    let x := fld w 30 1 = 1
    let off := fld w 10 12 * (if x then 8 else 4)
    if fld w 22 2 = 1 then some (.ldrImm x rd rn off) else some (.strImm x rd rn off)
  -- LDR (register): size 111 0 00 01 1 Rm 011 S 10 Rn Rt, W/X only
  else if fld w 21 9 = 0b111000011 ∧ fld w 31 1 = 1 ∧ fld w 13 3 = 0b011 ∧ fld w 10 2 = 0b10 then
    some (.ldrReg (fld w 30 1 = 1) rd rn rm (fld w 12 1 = 1))
  -- B.cond: 0101010 0 imm19 0 cond
  else if fld w 24 8 = 0b01010100 ∧ fld w 4 1 = 0 then
    some (.bcond (fld w 0 4) (sx 19 (fld w 5 19) * 4))
  -- BL: 100101 imm26
  else if fld w 26 6 = 0b100101 then
    some (.bl (sx 26 (fld w 0 26) * 4))
  -- RET: 1101011 0 0 10 11111 000000 Rn 00000
  else if fld w 10 22 = 0b1101011001011111000000 ∧ rd = 0 then
    some (.ret rn)
  else none

/-! ## Execution -/

def X (s : S) (i : Nat) : W64 := if i = 31 then 0 else s.r i
def XSP (s : S) (i : Nat) : W64 := if i = 31 then s.sp else s.r i
def setX (s : S) (i : Nat) (x : W64) : S := if i = 31 then s else { s with r := upd s.r i x }
def setXSP (s : S) (i : Nat) (x : W64) : S := if i = 31 then { s with sp := x } else { s with r := upd s.r i x }

/-- Register value at the operation's width, zero-extended back to 64 bits. -/
def zw (sf : Bool) (x : W64) : W64 := if sf then x else (x.setWidth 32).setWidth 64

def shiftBy {w : Nat} (x : BitVec w) (sh : Shift) (amt : Nat) : BitVec w :=
  match sh with
  | .lsl => x <<< amt
  | .lsr => x >>> amt
  | .asr => x.sshiftRight amt
  | .ror => x.rotateRight amt

/-- AArch64 \`AddWithCarry\`: result and \`(N, Z, C, V)\`. -/
def awc {w : Nat} (x y : BitVec w) (cin : Bool) : BitVec w × Bool × Bool × Bool × Bool :=
  let c := if cin then 1 else 0
  let res := BitVec.ofNat w (x.toNat + y.toNat + c)
  (res, res.msb, res = 0#w, decide (x.toNat + y.toNat + c ≥ 2 ^ w),
   decide (res.toInt ≠ x.toInt + y.toInt + c))

def addSubW {w : Nat} (x y : BitVec w) (sub : Bool) : BitVec w × Bool × Bool × Bool × Bool :=
  if sub then awc x (~~~y) true else awc x y false

def condHolds (s : S) (cond : Nat) : Bool :=
  let r := match cond / 2 with
    | 0 => s.z
    | 1 => s.c
    | 2 => s.n
    | 3 => s.v
    | 4 => s.c && !s.z
    | 5 => s.n == s.v
    | 6 => s.n == s.v && !s.z
    | _ => true
  if cond % 2 = 1 && cond ≠ 15 then !r else r

def setFlags (s : S) (f : Bool × Bool × Bool × Bool) : S :=
  { s with n := f.1, z := f.2.1, c := f.2.2.1, v := f.2.2.2 }

def logOp {w : Nat} (op : LogOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .and => x &&& y
  | .orr => x ||| y
  | .eor => x ^^^ y

/-- Base address for a load/store; faults (\`none\`) when SP is the base and is
not 16-byte aligned (SP alignment checking). -/
def base (s : S) (rn : Nat) : Option W64 :=
  if rn = 31 then (if s.sp.toNat % 16 = 0 then some s.sp else none) else some (s.r rn)

def next (s : S) : S := { s with pc := s.pc + 4 }

def exec (i : Instr) (s : S) : Option S :=
  match i with
  | .addSubImm sf sub setf rd rn imm =>
    let x := XSP s rn
    if sf then
      let (res, nf, zf, cf, vf) := addSubW x (BitVec.ofNat 64 imm) sub
      let s' := if setf then setFlags (setX s rd res) (nf, zf, cf, vf) else setXSP s rd res
      some (next s')
    else
      let (res, nf, zf, cf, vf) := addSubW (x.setWidth 32) (BitVec.ofNat 32 imm) sub
      let s' := if setf then setFlags (setX s rd (res.setWidth 64)) (nf, zf, cf, vf)
                else setXSP s rd (res.setWidth 64)
      some (next s')
  | .addSubReg sf sub setf rd rn rm sh amt =>
    if sf then
      let (res, nf, zf, cf, vf) := addSubW (X s rn) (shiftBy (X s rm) sh amt) sub
      let s' := setX s rd res
      some (next (if setf then setFlags s' (nf, zf, cf, vf) else s'))
    else
      let (res, nf, zf, cf, vf) :=
        addSubW ((X s rn).setWidth 32) (shiftBy ((X s rm).setWidth 32) sh amt) sub
      let s' := setX s rd (res.setWidth 64)
      some (next (if setf then setFlags s' (nf, zf, cf, vf) else s'))
  | .logReg sf op inv rd rn rm sh amt =>
    if sf then
      let y := shiftBy (X s rm) sh amt
      some (next (setX s rd (logOp op (X s rn) (if inv then ~~~y else y))))
    else
      let y := shiftBy ((X s rm).setWidth 32) sh amt
      some (next (setX s rd ((logOp op ((X s rn).setWidth 32) (if inv then ~~~y else y)).setWidth 64)))
  | .extr sf rd rn rm lsb =>
    if sf then
      some (next (setX s rd ((X s rn ++ X s rm).extractLsb' lsb 64)))
    else
      some (next (setX s rd ((((X s rn).setWidth 32 ++ (X s rm).setWidth 32).extractLsb' lsb 32).setWidth 64)))
  | .rev32 rd rn =>
    let x := (X s rn).setWidth 32
    let y : W32 := x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
    some (next (setX s rd (y.setWidth 64)))
  | .adrp rd off =>
    let page := s.pc &&& ~~~(0xfff#64)
    some (next (setX s rd (page + BitVec.ofInt 64 off)))
  | .movi2d vd imm =>
    some (next { s with q := upd s.q vd (imm ++ imm) })
  | .ldp size rt rt2 rn off =>
    match base s rn with
    | none => none
    | some b =>
      let a := b + BitVec.ofInt 64 off
      let a2 := a + BitVec.ofNat 64 size
      if size = 4 then
        some (next (setX (setX s rt ((read32 s.mem a).setWidth 64)) rt2 ((read32 s.mem a2).setWidth 64)))
      else if size = 8 then
        some (next (setX (setX s rt (read64 s.mem a)) rt2 (read64 s.mem a2)))
      else
        some (next { s with q := upd (upd s.q rt (read128 s.mem a)) rt2 (read128 s.mem a2) })
  | .stp size rt rt2 rn off =>
    match base s rn with
    | none => none
    | some b =>
      let a := b + BitVec.ofInt 64 off
      let a2 := a + BitVec.ofNat 64 size
      if size = 4 then
        some (next { s with mem := write32 (write32 s.mem a ((X s rt).setWidth 32)) a2 ((X s rt2).setWidth 32) })
      else if size = 8 then
        some (next { s with mem := write64 (write64 s.mem a (X s rt)) a2 (X s rt2) })
      else
        some (next { s with mem := write128 (write128 s.mem a (s.q rt)) a2 (s.q rt2) })
  | .ldrImm sf rt rn off =>
    match base s rn with
    | none => none
    | some b =>
      let a := b + BitVec.ofNat 64 off
      some (next (setX s rt (if sf then read64 s.mem a else (read32 s.mem a).setWidth 64)))
  | .strImm sf rt rn off =>
    match base s rn with
    | none => none
    | some b =>
      let a := b + BitVec.ofNat 64 off
      some (next { s with mem := if sf then write64 s.mem a (X s rt) else write32 s.mem a ((X s rt).setWidth 32) })
  | .ldrReg sf rt rn rm scaled =>
    match base s rn with
    | none => none
    | some b =>
      let a := b + (if scaled then X s rm <<< (if sf then 3 else 2) else X s rm)
      some (next (setX s rt (if sf then read64 s.mem a else (read32 s.mem a).setWidth 64)))
  | .bcond cond off =>
    if condHolds s cond then some { s with pc := s.pc + BitVec.ofInt 64 off } else some (next s)
  | .bl off =>
    some { s with r := upd s.r 30 (s.pc + 4), pc := s.pc + BitVec.ofInt 64 off }
  | .ret rn =>
    some { s with pc := X s rn }

/-- One step: fetch from the loader-mapped text \`code\` (absolute address ↦ word),
decode, execute. Anything not fetched or not decoded stops the machine. -/
def step (code : W64 → Option W32) (s : S) : Option S :=
  match code s.pc with
  | none => none
  | some w =>
    match decode w with
    | none => none
    | some i => exec i s

def run (code : W64 → Option W32) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => match step code s with
    | none => none
    | some s' => run code n s'

end RpqBinary

