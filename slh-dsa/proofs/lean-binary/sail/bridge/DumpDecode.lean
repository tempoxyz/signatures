import Bridge.Words
import RpqBinary.Model
/-! Dump the hand decoder over the objdump words, one line per distinct word:
'<word as decimal>|<repr of RpqBinary.decode word, or none>'.  Input to sail/gen_proofs.py:
  lake env lean DumpDecode.lean > /tmp/dec.txt -/
open RpqBinary

#eval show IO Unit from do
  let mut seen : List Nat := []
  for (_, w, _) in Bridge.words do
    if seen.contains w then continue
    seen := w :: seen
    let r := match decode (BitVec.ofNat 32 w) with
      | some i => (reprStr i).replace "\n" " "
      | none => "none"
    IO.println s!"{w}|{r}"
