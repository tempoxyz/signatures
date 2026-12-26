import Kavx2.Funs
open Aeneas Aeneas.Std Result
namespace slhdsa.Kavx2
abbrev V := Kavx2Rust.shake256.parallel.avx2.V
instance : Inhabited V := ⟨⟨fun _ => 0,fun _ => 0⟩⟩
abbrev Rows := Array V 25#usize
def writeRows (a : Rows) (rc : U64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : V) := Id.run do
  let a1 := a.set 0#usize v0
  let a2 := a1.set 1#usize v1
  let a3 := a2.set 2#usize v2
  let a4 := a3.set 3#usize v3
  let a5 := a4.set 4#usize v4
  let a6 := a5.set 5#usize v5
  let a7 := a6.set 6#usize v6
  let a8 := a7.set 7#usize v7
  let a9 := a8.set 8#usize v8
  let a10 := a9.set 9#usize v9
  let a11 := a10.set 10#usize v10
  let a12 := a11.set 11#usize v11
  let a13 := a12.set 12#usize v12
  let a14 := a13.set 13#usize v13
  let a15 := a14.set 14#usize v14
  let a16 := a15.set 15#usize v15
  let a17 := a16.set 16#usize v16
  let a18 := a17.set 17#usize v17
  let a19 := a18.set 18#usize v18
  let a20 := a19.set 19#usize v19
  let a21 := a20.set 20#usize v20
  let a22 := a21.set 21#usize v21
  let a23 := a22.set 22#usize v22
  let a24 := a23.set 23#usize v23
  let a25 := a24.set 24#usize v24
  let w := a25.val[0]!
  return a25.set 0#usize ⟨fun j => w.lo j ^^^ rc.bv,fun j => w.hi j ^^^ rc.bv⟩

end slhdsa.Kavx2
