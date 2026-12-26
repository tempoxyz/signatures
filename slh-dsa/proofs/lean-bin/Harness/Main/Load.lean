/-
The harness ELF parses (`harness_parse`) to `harnessElf`.

The two file-backed segments are slices of `Harness.elfBytes`; the zero-filled `.bss` segment
(17 MiB) is a `List.replicate`. `fastParse` cannot be evaluated by the kernel here: its final
`WellFormed` check walks the 17 MiB `.bss` list. So the kernel evaluates `fastParseC` (a copy of
`fastParse` with that check abstracted), and `WellFormed` is proved symbolically.
-/
import Harness.Elf
import ProofLib.Process
import ProofLib.ProgramReflection

namespace Harness.Main
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection

/-- Segment 0: read-only data (`.rodata`), file offset 0, 3 pages. -/
noncomputable def roSeg : Snapshot.Region :=
  { start := 0x200000#64, perm := { r := true, w := false, x := false },
    bytes := (Harness.elfBytes.drop 0).take 12288, nonAnonLen := 12288 }

/-- Segment 1: code (`.text`), file offset 0x2000, 35 pages. -/
noncomputable def rxSeg : Snapshot.Region :=
  { start := 0x212000#64, perm := { r := true, w := false, x := true },
    bytes := (Harness.elfBytes.drop 0x2000).take 143360, nonAnonLen := 143360 }

/-- Segment 2: `.bss` (heap arena and input buffer), zero-filled. -/
def bssSeg : Snapshot.Region :=
  { start := 0x244000#64, perm := { r := true, w := true, x := false },
    bytes := List.replicate 17829888 0#8, nonAnonLen := 0 }

noncomputable def harnessElf : ElfImage where
  entry := 0x212de0#64
  phdrVaddr := 0x200040#64
  phent := 56
  phnum := 6
  segments := [roSeg, rxSeg, bssSeg]
  brkStart := 0x1345000#64
  symbols := []

/-- `fastParse` with its final `fastWellFormed` check replaced by `check` (body copied verbatim). -/
def fastParseC (check : ElfImage → Bool) (bytes : List (BitVec 8)) : Except String ElfImage :=
  withForcedNat (fastFileSize bytes (listReadU64LE bytes 40)) fun fileSize => do
    if fileSize < 64 then
      .error "ElfImage.parse: file shorter than 64-byte ELF64 header"
    if listGetByte bytes 0 != 0x7f || listGetByte bytes 1 != 0x45 ||
       listGetByte bytes 2 != 0x4c || listGetByte bytes 3 != 0x46 then
      .error "ElfImage.parse: bad ELF magic"
    if listGetByte bytes 4 != 2 then
      .error "ElfImage.parse: expected ELFCLASS64 (2)"
    if listGetByte bytes 5 != 1 then
      .error "ElfImage.parse: expected ELFDATA2LSB (1, little-endian)"
    if listGetByte bytes 6 != 1 then
      .error "ElfImage.parse: expected EV_CURRENT (1)"
    let eType      := listReadU16LE bytes 16
    let eMachine   := listReadU16LE bytes 18
    let eEntry     := listReadU64LE bytes 24
    let ePhoff     := listReadU64LE bytes 32
    let eShoff     := listReadU64LE bytes 40
    let ePhentsize := listReadU16LE bytes 54
    let ePhnum     := listReadU16LE bytes 56
    let eShentsize := listReadU16LE bytes 58
    let eShnum     := listReadU16LE bytes 60
    if eType != 2 then
      .error s!"ElfImage.parse: expected static ET_EXEC (2), got e_type={eType}"
    if eMachine != 183 then
      .error s!"ElfImage.parse: expected EM_AARCH64 (183), got e_machine={eMachine}"
    if ePhentsize != 56 then
      .error s!"ElfImage.parse: expected e_phentsize=56, got {ePhentsize}"
    if ePhnum == 0 then
      .error "ElfImage.parse: e_phnum is 0"
    let ePhBytes := ePhnum * 56
    if ePhoff + ePhBytes > fileSize then
      .error "ElfImage.parse: program header table exceeds file size"
    let (regions, phdrVaddr, maxEnd) ←
      withForcedList (fastDrop ePhoff bytes) fun phTable =>
        fastParseProgramHeaders bytes fileSize ePhoff ePhBytes ePhnum phTable [] 0#64 0
    let symbols ← fastParseSymtab bytes fileSize eShoff eShentsize eShnum
    let img : ElfImage :=
      { entry     := BitVec.ofNat 64 eEntry
        phdrVaddr := phdrVaddr
        phent     := 56
        phnum     := ePhnum
        segments  := regions
        brkStart  := BitVec.ofNat 64 maxEnd
        symbols   := symbols }
    if !check img then
      .error "ElfImage.parse: resulting segment layout failed WellFormed check (overlapping segments or invalid entry)"
    pure img

theorem fastParse_eq_C (bytes : List (BitVec 8)) : fastParse bytes = fastParseC fastWellFormed bytes :=
  rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem fastParseC_elf (check : ElfImage → Bool) : fastParseC check Harness.elfBytes =
    if !check harnessElf then
      .error "ElfImage.parse: resulting segment layout failed WellFormed check (overlapping segments or invalid entry)"
    else pure harnessElf := by
  rfl_kernel

set_option maxRecDepth 100000 in
theorem elfBytes_length : Harness.elfBytes.length = 169336 := by
  rw [← fastLen_eq_length]; decide +kernel

theorem roSeg_len : roSeg.bytes.length = 12288 := by
  unfold roSeg; dsimp only
  rw [List.length_take, List.length_drop, elfBytes_length]; decide

theorem rxSeg_len : rxSeg.bytes.length = 143360 := by
  unfold rxSeg; dsimp only
  rw [List.length_take, List.length_drop, elfBytes_length]; decide

theorem bssSeg_len : bssSeg.bytes.length = 17829888 := by
  show (List.replicate 17829888 (0#8)).length = 17829888
  exact List.length_replicate ..

theorem harnessElf_segs_len :
    harnessElf.segments.map (fun r => (r, r.bytes.length)) =
      [(roSeg, 12288), (rxSeg, 143360), (bssSeg, 17829888)] := by
  rw [show harnessElf.segments = [roSeg, rxSeg, bssSeg] from rfl]
  simp only [List.map_cons, List.map_nil, roSeg_len, rxSeg_len, bssSeg_len]

theorem harnessElf_wf : harnessElf.WellFormed = true := by
  rw [← fastWellFormed_eq]
  unfold fastWellFormed
  simp only [mapRegionsWithLen_eq, harnessElf_segs_len]
  decide

theorem harness_parse : ElfImage.parse Harness.elfBytes = .ok harnessElf := by
  apply ElfImage.parse_of_fastParse
  rw [fastParse_eq_C, fastParseC_elf, fastWellFormed_eq, harnessElf_wf]
  rfl

end Harness.Main

#print axioms Harness.Main.harness_parse
