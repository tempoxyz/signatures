import Armplatform.Parents
open Aeneas Aeneas.Std Result ControlFlow Error
open slhdsa PlatformParent.Driver

namespace slhdsa.PlatformFors.Program

@[rust_loop_body]
def fors.fors_batch_loop2.body (target : Target)
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize) (i1 : Std.U32)
  (i2 : Std.U64) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (blocks : Array (Array Std.U8 64#usize) 128#usize)
  (start : Array Std.U32 128#usize) («end» : Array Std.U32 128#usize)
  (vals : Array (Array Std.U8 N) 128#usize) (lvl : Std.U32) (cnt : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U8 64#usize) 128#usize) × (Array
    Std.U32 128#usize) × (Array Std.U32 128#usize) × (Array (Array Std.U8 N)
    128#usize) × Std.U32 × Std.Usize) (Array (Array Std.U8 N) 128#usize))
  := do
  if lvl <= z
  then
    if N = 16#usize
    then
      let (blocks1, start1, end1) ←
        fors.fors_batch_loop2_loop0 i z i1 i2 i3 i4 i5 i6 blocks start «end»
          vals lvl cnt 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := cnt }
      let (s1, expect_back) ←
        core.option.Option.expect_mut o (toStr "cnt <= BATCH")
      let s2 ← lift (Array.to_slice start1)
      let s3 ← lift (Array.to_slice end1)
      let s4 ← hash.chain_blocks N a1 s1 s2 s3
      let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut vals)
      let o1 := expect_back s4
      let s6 := get_mut_back o1
      let blocks2 := to_slice_mut_back s6
      let s7 ← lift (Array.to_slice blocks2)
      let s8 ← fors.values_into s5 s7 cnt
      let cnt1 ← cnt >>> 1#i32
      let lvl1 ← lvl + 1#u32
      let vals1 := to_slice_mut_back1 s8
      ok (cont (blocks2, start1, end1, vals1, lvl1, cnt1))
    else
      let adrs : address.Adrs := { layer := i1, tree := i2, typ := i3, keypair := i4, word2 := i5, word3 := i6 }
      let a3 ← address.Adrs.with_word2 adrs lvl
      let shift ← z - lvl
      let first ← i <<< shift
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut vals)
      let (j, s1) ← parents target a2 a3 first s cnt
      let vals1 := to_slice_mut_back s1
      let vals2 ←
        fors.fors_batch_loop2_loop1 i z a a1 a2 i1 i2 i3 i4 i5 i6 vals1 lvl cnt j
      let cnt1 ← cnt >>> 1#i32
      let lvl1 ← lvl + 1#u32
      ok (cont (blocks, start, «end», vals2, lvl1, cnt1))
  else ok (done vals)

@[rust_loop]
def fors.fors_batch_loop2 (target : Target)
  {N : Std.Usize} (i : Std.U32) (z : Std.U32) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize) (i1 : Std.U32)
  (i2 : Std.U64) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (blocks : Array (Array Std.U8 64#usize) 128#usize)
  (start : Array Std.U32 128#usize) («end» : Array Std.U32 128#usize)
  (vals : Array (Array Std.U8 N) 128#usize) (lvl : Std.U32) (cnt : Std.Usize) :
  Result (Array (Array Std.U8 N) 128#usize)
  := do
  loop
    (fun (blocks1, start1, end1, vals1, lvl1, cnt1) =>
      fors.fors_batch_loop2.body target i z a a1 a2 i1 i2 i3 i4 i5 i6 blocks1 start1
      end1 vals1 lvl1 cnt1)
    (blocks, start, «end», vals, lvl, cnt)

@[rust_loop_body]
def fors.fors_pk_from_sig_loop1.body (target : Target)
  {N : Std.Usize} (sig : Slice Std.U8) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize)
  (adrs : address.Adrs) (log_t : Std.U32) (k : Std.Usize) (stride : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 35#usize)
  (idx : Array Std.U32 35#usize) («end» : Array Std.U32 35#usize)
  (vals : Array (Array Std.U8 N) 35#usize) (height : Std.U32) :
  Result (ControlFlow ((Array (Array Std.U8 64#usize) 35#usize) × (Array
    Std.U32 35#usize) × (Array Std.U32 35#usize) × (Array (Array Std.U8 N)
    35#usize) × Std.U32) (Array (Array Std.U8 N) 35#usize))
  := do
  if height < log_t
  then
    if N = 16#usize
    then
      let (blocks1, idx1, end1) ←
        fors.fors_pk_from_sig_loop1_loop0 sig adrs k stride blocks idx «end»
          vals height 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.U8 64#usize)) s { start := 0#usize, «end» := k }
      let (s1, expect_back) ←
        core.option.Option.expect_mut o (toStr "k <= K_MAX")
      let s2 ← lift (Array.to_slice idx1)
      let s3 ← lift (Array.to_slice end1)
      let s4 ← hash.chain_blocks N a1 s1 s2 s3
      let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut vals)
      let o1 := expect_back s4
      let s6 := get_mut_back o1
      let blocks2 := to_slice_mut_back s6
      let s7 ← lift (Array.to_slice blocks2)
      let s8 ← fors.values_into s5 s7 k
      let height1 ← height + 1#u32
      let vals1 := to_slice_mut_back1 s8
      ok (cont (blocks2, idx1, end1, vals1, height1))
    else
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut vals)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U8 N)) s { «end» := k }
      let (vs, expect_back) ← core.option.Option.expect_mut o (toStr "k <= K_MAX")
      let o1 ← lift (U32.checked_add height 1#u32)
      let i1 ← core.option.Option.expect o1 (toStr "FORS height fits in u32")
      let a3 ← address.Adrs.with_word2 adrs i1
      let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut idx)
      let i2 ← lift (UScalar.cast .Usize log_t)
      let i3 ← lift (UScalar.cast .Usize height)
      let (i4, vs1, s2) ←
        PlatformFors.pathParents target a2 a3 vs s1 sig i2 i3
      let idx1 := to_slice_mut_back1 s2
      let vals1 := to_slice_mut_back (get_mut_back (expect_back vs1))
      let (idx2, vals2) ←
        fors.fors_pk_from_sig_loop1_loop1 sig a a1 a2 adrs k stride idx1 vals1
          height i4
      let height1 ← height + 1#u32
      ok (cont (blocks, idx2, «end», vals2, height1))
  else ok (done vals)

def fors.fors_pk_from_sig_loop1 (target : Target)
  {N : Std.Usize} (sig : Slice Std.U8) (a : Array Std.U8 N)
  (a1 : Array Std.U32 8#usize) (a2 : Array Std.U64 8#usize)
  (adrs : address.Adrs) (log_t : Std.U32) (k : Std.Usize) (stride : Std.Usize)
  (blocks : Array (Array Std.U8 64#usize) 35#usize)
  (idx : Array Std.U32 35#usize) («end» : Array Std.U32 35#usize)
  (vals : Array (Array Std.U8 N) 35#usize) (height : Std.U32) :
  Result (Array (Array Std.U8 N) 35#usize)
  := do
  loop
    (fun (blocks1, idx1, end1, vals1, height1) =>
      fors.fors_pk_from_sig_loop1.body target sig a a1 a2 adrs log_t k stride blocks1
      idx1 end1 vals1 height1)
    (blocks, idx, «end», vals, height)
end slhdsa.PlatformFors.Program
