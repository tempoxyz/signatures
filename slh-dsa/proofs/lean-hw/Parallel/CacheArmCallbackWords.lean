import Parallel.CacheArmCopyStores

namespace ParallelCached.CopyProgram

/-- The normal path from callback entry through RET. Each store site is
    an image address and a part index for a scalar or paired instruction. -/
structure CallbackWords where
  entry : Nat
  words : List Nat

abbrev DecodedCopy (width : Nat) := List (Transfer width) × List (StoreSite × Nat)

private def lanes (width off len : Nat) : Option (List (Fin width)) :=
  (List.range len).mapM fun j => if h : off+j < width then some ⟨off+j,h⟩ else none

private def decodeBody (width src dst : Nat) (pc : Nat) (srcLive : Bool) :
    List Nat → Option (DecodedCopy width)
  | [0xa8c17bfd, 0xd65f03c0] => some ([],[])
  | w :: tail => do
    let rn := w / 32 % 32
    let rt := w % 32
    let op := w &&& 0xffe00c00
    if op == 0x3cc00000 || op == 0xf8400000 then
      let vector := op == 0x3cc00000
      let imm := w / 4096 % 512
      -- LDUR relative to the option tag, one byte before the input.
      guard (srcLive && rn == src && 0 < imm && imm < 256)
      guard (vector || (rt < 18 && rt != dst))
      let input ← lanes width (imm-1) (if vector then 16 else 8)
      let (rest,sites) ← decodeBody width src dst (pc+4) (srcLive && (vector || rt != src)) tail
      return (.load (if vector then 32+rt else rt) input :: rest,sites)
    else
      guard (rn == dst)
      let (off,len) ← armStoreRow w 0
      let dest ← lanes width off len
      let vector := len == 16
      guard (vector || rt != 31)
      let first := Transfer.store (if vector then 32+rt else rt) dest
      let (rest,sites) ← decodeBody width src dst (pc+4) srcLive tail
      match armStoreRow w 1 with
      | none => return (first :: rest, ((pc,0),w) :: sites)
      | some (off2,len2) =>
        let dest2 ← lanes width off2 len2
        return (first :: .store (32 + w / 1024 % 32) dest2 :: rest, ((pc,0),w) :: ((pc,1),w) :: sites)
  | [] => none

/-- Decode the captured option and payload pointers, the two presence
    guards, and each instruction through stack restoration and return.
    Both exceptional exits jump past the normal RET. -/
def CallbackWords.decode (body : CallbackWords) (width : Nat) : Option (DecodedCopy width) := do
  let 0xa9bf7bfd :: 0x910003fd :: 0xf940000a :: pair :: 0xf900015f :: cbz ::
      tag :: clearTag :: tbz :: tail := body.words | none
  guard (body.entry % 4 == 0 && body.words.all (· < 2^32))
  guard (body.words.length-5 < 2^13 && body.entry + 4*(body.words.length+3) < 2^64)
  let (src,dst) ← if pair == 0xa9402548 then some (8,9)
    else if pair == 0xa9402149 then some (9,8) else none
  guard (cbz == 0xb4000000 + (body.words.length-5)*32 + src)
  guard (tag == 0x3940000a + 32*src && clearTag == 0x3900001f + 32*src)
  guard (tbz == 0x3600000a + (body.words.length-5)*32)
  decodeBody width src dst (body.entry+36) true tail

def CallbackWords.wordAt (body : CallbackWords) (pc : Nat) : Option Nat :=
  if body.entry ≤ pc && (pc-body.entry) % 4 == 0 then body.words[(pc-body.entry)/4]? else none

def CallbackWords.storeSites (body : CallbackWords) (width : Nat) :=
  ((body.decode width).getD ([],[])).2

def CallbackWords.check (body : CallbackWords) (width : Nat) : Bool :=
  (body.decode width).any fun (code,sites) => accepts code && armSites code sites && sites.all fun (site,w) => body.wordAt site.1 == some w

theorem CallbackWords.checked {body : CallbackWords} (ok : body.check width = true) :
    ∃ code sites, body.decode width = some (code,sites) ∧ accepts code = true ∧ armSites code sites = true := by
  cases h : body.decode width with
  | none => simp [check,h] at ok
  | some pair =>
    obtain ⟨code,sites⟩ := pair
    have checks := (Bool.and_eq_true_iff.mp (by simpa only [check,h,Option.any] using ok)).1
    exact ⟨code,sites,rfl,Bool.and_eq_true_iff.mp checks⟩

theorem CallbackWords.store_word {body : CallbackWords} (ok : body.check width = true)
    (member : (site,w) ∈ body.storeSites width) : body.wordAt site.1 = some w := by
  obtain ⟨code,sites,decoded,_,_⟩ := body.checked ok
  have occurs : (site,w) ∈ sites := by simpa [storeSites,decoded] using member
  have valid := (Bool.and_eq_true_iff.mp (by simpa only [check,decoded,Option.any] using ok)).2
  exact of_decide_eq_true (by simpa using List.all_eq_true.mp valid (site,w) occurs)

/-- A byte observed in the concrete register store at this row. Arbitrary
    initial registers are allowed, including registers unrelated to the copy. -/
def Emits (code : List (Transfer width)) (input : Fin width → α) (index : Nat)
    (lane : Fin width) (value : α) : Prop :=
  ∃ regs writes row, transfers input code regs = some writes ∧ writes[index]? = some row ∧ (lane,value) ∈ row

theorem Emits.lane {lane : Fin width} {code : List (Transfer width)} {input : Fin width → α}
    (ok : accepts code = true) (emitted : Emits code input index lane value) :
    value = input lane ∧ ∃ row, (decodedOperands code)[index]? = some row ∧ (lane,lane) ∈ row := by
  obtain ⟨regs,writes,concrete,run,atRow,member⟩ := emitted
  rw [accepted_stores ok input regs] at run
  cases run
  cases h : (decodedOperands code)[index]? with
  | none => simp [mapWrites,List.getElem?_map,h] at atRow
  | some row =>
    simp [mapWrites,List.getElem?_map,h] at atRow
    subst concrete
    obtain ⟨⟨dest,src⟩,inside,eq⟩ := List.mem_map.mp member
    have same := (operands_sound (accepted ok).2).2 row (List.mem_of_getElem? h) dest src inside
    cases eq
    subst src
    exact ⟨rfl,row,rfl,inside⟩

end ParallelCached.CopyProgram
