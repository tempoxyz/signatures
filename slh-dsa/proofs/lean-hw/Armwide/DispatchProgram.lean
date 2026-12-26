import Armwide.NativeWots
open Aeneas Aeneas.Std Result ControlFlow Error
namespace slhdsa.Armwide.Public.Dispatcher

class Cpu where
  wide : Bool

def sha256.arm_wide.available [cpu : Cpu] : Result Bool := ok cpu.wide

section
variable [Cpu]
def backend.sha2_wots_sign
  {N : Std.Usize} (m : Array Std.U8 N) (sk_seed : Array Std.U8 N)
  (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ←
    match N.val with
    | 16 => ok true
    | 24 => ok true
    | 32 => ok true
    | _ => ok false
  if b
  then
    let b1 ← sha256.arm_wide.available
    if b1
    then let v ← wots.arm.sign m sk_seed seed adrs
         ok (some v)
    else ok none
  else ok none

@[rust_loop_body]
def wots.wots_sign_loop.body
  (N : Std.Usize) (iter : core.slice.iter.Iter (Array Std.U8 64#usize))
  (sig : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.slice.iter.Iter (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done sig)
  | some blk =>
    let s ← lift (Array.to_slice blk)
    let i ← 22#usize + N
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        s { start := 22#usize, «end» := i }
    let s1 ← core.option.Option.expect o1 (toStr "22 + N <= 64")
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s1
    ok (cont (iter1, sig1))

@[rust_loop]
def wots.wots_sign_loop
  (N : Std.Usize) (iter : core.slice.iter.Iter (Array Std.U8 64#usize))
  (sig : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sig1) => wots.wots_sign_loop.body N iter1 sig1)
    (iter, sig)

def wots.wots_sign
  {N : Std.Usize} (m : Array Std.U8 N) (sk_seed : Array Std.U8 N)
  (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← backend.sha2_wots_sign m sk_seed seed adrs
  match o with
  | none =>
    let i ← 2#usize * N
    let len ← i + params.LEN2
    let msg ← wots.wots_digits m
    let blocks ← wots.sk_blocks sk_seed seed adrs
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks)
    let (o1, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U8 64#usize)) s { start := 0#usize, «end» := len }
    let (s1, expect_back) ←
      core.option.Option.expect_mut o1 (toStr "len <= LEN_MAX")
    let a := Array.repeat 67#usize 0#u32
    let s2 ← lift (Array.to_slice a)
    let s3 := alloc.vec.Vec.deref msg
    let s4 ← hash.chain_blocks N seed.state s1 s2 s3
    let o2 := expect_back s4
    let s5 := get_mut_back o2
    let blocks1 := to_slice_mut_back s5
    let s6 ← lift (Array.to_slice blocks1)
    let o3 ←
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) s6 { start := 0#usize, «end» := len }
    let s7 ← core.option.Option.expect o3 (toStr "len <= LEN_MAX")
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        s7
    wots.wots_sign_loop N iter (alloc.vec.Vec.new Std.U8)
  | some sig => ok sig
end

end slhdsa.Armwide.Public.Dispatcher
