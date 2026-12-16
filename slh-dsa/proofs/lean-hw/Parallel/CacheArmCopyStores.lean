import Parallel.CacheCopyRegisters

namespace ParallelCached.CopyProgram

/-- Byte displacement and length relative to the callback's payload pointer.
    STR uses a scaled unsigned immediate. STP Q uses a signed 7-bit immediate;
    these callbacks use its nonnegative range and offset addressing mode. -/
def armStoreRow (word part : Nat) : Option (Nat × Nat) :=
  let opcode := word / 2^22
  let imm12 := word / 2^10 % 4096
  if opcode = 0x3d800000 / 2^22 && part = 0 then some (16*imm12,16)
  else if opcode = 0xf9000000 / 2^22 && part = 0 then some (8*imm12,8)
  else if opcode = 0xad000000 / 2^22 && part < 2 && word / 2^15 % 128 < 64 then
    some (16*(word / 2^15 % 128 + part),16)
  else none

def armSites (code : List (Transfer width)) (rows : List (StoreSite × Nat)) : Bool :=
  let ops := decodedOperands code
  checkSites (rows.map Prod.fst) ops && (rows.zip ops).all fun ((site,word),lanes) =>
    match armStoreRow word site.2 with
    | none => false
    | some (offset,len) => lanes.map (fun pair => pair.1.val) == (List.range len).map (offset + ·)

theorem armSites_sound {width : Nat} {code : List (Transfer width)} {rows : List (StoreSite × Nat)} (ok : armSites code rows = true) :
    checkSites (rows.map Prod.fst) (decodedOperands code) = true ∧
      ∀ entry ∈ rows.zip (decodedOperands code),
        ∃ offset len, armStoreRow entry.1.2 entry.1.1.2 = some (offset,len) ∧
          entry.2.map (fun pair => pair.1.val) = (List.range len).map (offset + ·) := by
  obtain ⟨sites,lanes⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨sites,?_⟩
  rintro ⟨⟨site,word⟩,ops⟩ member
  have checked := List.all_eq_true.mp lanes _ member
  cases h : armStoreRow word site.2 with
  | none => simp [h] at checked
  | some pair =>
    obtain ⟨off,len⟩ := pair
    exact ⟨off,len,rfl,by simpa [h] using checked⟩

end ParallelCached.CopyProgram
