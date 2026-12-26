import Parallel.CacheArmCallbackWords

namespace ParallelCached.CopyProgram

/-- The backend's FnMut dispatch. X21 holds the vtable, X20 the
    initializer's closure. The four instructions load the method, set
    the OnceState and closure arguments, then call through X8. -/
def callbackTarget (text ptr : Nat → Option Nat) (pc table : Nat) : Option Nat := do
  guard (pc % 4 == 0 && pc + 16 ≤ 2^64 && table % 8 == 0 && table + 40 ≤ 2^64)
  guard ([0,4,8,12].map (fun offset => text (pc+offset)) ==
    [some 0xf94012a8,some 0x910063e1,some 0xaa1403e0,some 0xd63f0100])
  ptr (table+32)

/-- Read the method named by the actual indirect call, including every
    instruction through the normal RET. Missing text rejects the body. -/
def fetchCallback (text ptr : Nat → Option Nat) (pc table count : Nat) : Option CallbackWords :=
  (callbackTarget text ptr pc table).bind fun entry =>
  if (List.range count).all (fun i => (text (entry+4*i)).isSome) then
    some ⟨entry,(List.range count).map fun i => (text (entry+4*i)).getD 0⟩
  else none

theorem fetchCallback.word {text ptr : Nat → Option Nat} {word : Nat}
    (ok : fetchCallback text ptr pc table count = some body) (atWord : body.wordAt addr = some word) :
    text addr = some word := by
  cases target : callbackTarget text ptr pc table with
  | none => simp [fetchCallback,target] at ok
  | some entry =>
    simp only [fetchCallback,target,Option.bind_some] at ok
    split at ok
    next present =>
      cases ok
      unfold CallbackWords.wordAt at atWord
      simp only at atWord
      split at atWord
      next aligned =>
        simp at aligned
        let i := (addr-entry)/4
        change ((List.range count).map _)[i]? = some word at atWord
        have bound : i < count := by
          by_cases h : i < count
          · exact h
          · have missing : (List.range count)[i]? = none :=
              List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)
            simp [List.getElem?_map,missing] at atWord
        rw [List.getElem?_map,List.getElem?_range bound] at atWord
        have equal : entry+4*i = addr := by dsimp [i]; omega
        have valid := List.all_eq_true.mp present i (List.mem_range.mpr bound)
        change (text (entry+4*i)).isSome = true at valid
        rw [equal] at valid
        cases h : text addr with
        | none => simp [h] at valid
        | some w =>
          have same : w = word := by simpa [equal,h] using atWord
          exact congrArg some same
      next => contradiction
    next => contradiction

end ParallelCached.CopyProgram
