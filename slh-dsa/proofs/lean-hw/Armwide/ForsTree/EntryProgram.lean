import Armwide.ForsTree.Top
import Armwide.KeyDispatch
import Armplatform.Internal
open Aeneas Aeneas.Std Result ControlFlow Error
namespace slhdsa.ArmForsTree.Entry
open Armwide.Public.Dispatcher (Cpu)
open Armwide.Keygen (Features)
noncomputable section
variable [cpu : Cpu] [features : Features]

abbrev sha256.arm_wide.available [c : Cpu] := @Armwide.Public.Dispatcher.sha256.arm_wide.available c
abbrev fors.arm.subtree [f : Features] {N : Usize} := @ArmForsTree.fors.arm.subtree f.sha512 N
abbrev fors.fors_batch_loop0 {N : Usize} := @slhdsa.fors.fors_batch_loop0 N
abbrev fors.fors_batch_loop1 := slhdsa.fors.fors_batch_loop1
abbrev fors.fors_batch_loop2 {N : Usize} := @PlatformFors.armTreeLoop N
abbrev fors.fors_batch_loop3 {N : Usize} := @slhdsa.fors.fors_batch_loop0 N
abbrev fors.fors_batch_loop4 := slhdsa.fors.fors_batch_loop1
abbrev fors.fors_batch_loop5 {N : Usize} := @PlatformFors.armTreeLoop N

def fors.fors_batch
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (i : Std.U32) (z : Std.U32)
  (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (Array Std.U8 N)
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
    then fors.arm.subtree sk_seed i z seed adrs
    else
      let n ← 1#usize <<< z
      let a ← address.Adrs.with_type adrs address.FORS_PRF
      let prf_adrs ← address.Adrs.with_keypair a adrs.keypair
      let a1 := Array.repeat 64#usize 0#u8
      let blocks := Array.repeat 128#usize a1
      let start := Array.repeat 128#usize 0#u32
      let «end» := Array.repeat 128#usize 0#u32
      let (blocks1, start1, end1) ←
        fors.fors_batch_loop0 sk_seed i z n prf_adrs blocks start «end» 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
      let (o, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
          Std.U8 64#usize)) s { start := 0#usize, «end» := n }
      let (s1, expect_back) ←
        core.option.Option.expect_mut o (toStr "n <= BATCH")
      let s2 ← lift (Array.to_slice start1)
      let s3 ← lift (Array.to_slice end1)
      let s4 ← hash.chain_blocks N seed.state s1 s2 s3
      let a2 ← lift (core.num.U32.to_be_bytes adrs.typ)
      let typ ← Array.index_usize a2 3#usize
      let o1 := expect_back s4
      let s5 := get_mut_back o1
      let a3 := to_slice_mut_back s5
      let blocks2 ← fors.fors_batch_loop1 n a3 typ 0#usize
      let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut blocks2)
      let (o2, get_mut_back1) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
          Std.U8 64#usize)) s6 { start := 0#usize, «end» := n }
      let (s7, expect_back1) ←
        core.option.Option.expect_mut o2 (toStr "n <= BATCH")
      let s8 ← lift (Array.to_slice start1)
      let s9 ← lift (Array.to_slice end1)
      let s10 ← hash.chain_blocks N seed.state s7 s8 s9
      let a4 := Array.repeat N 0#u8
      let vals := Array.repeat 128#usize a4
      let (s11, to_slice_mut_back2) ← lift (Array.to_slice_mut vals)
      let o3 := expect_back1 s10
      let s12 := get_mut_back1 o3
      let blocks3 := to_slice_mut_back1 s12
      let s13 ← lift (Array.to_slice blocks3)
      let s14 ← fors.values_into s11 s13 n
      let cnt ← n >>> 1#i32
      let vals1 := to_slice_mut_back2 s14
      let vals2 ←
        fors.fors_batch_loop2 i z seed.pk_seed seed.state seed.state512 adrs.layer
          adrs.tree adrs.typ adrs.keypair adrs.word2 adrs.word3 blocks3 start1 end1
          vals1 1#u32 cnt
      Array.index_usize vals2 0#usize
  else
    let n ← 1#usize <<< z
    let a ← address.Adrs.with_type adrs address.FORS_PRF
    let prf_adrs ← address.Adrs.with_keypair a adrs.keypair
    let a1 := Array.repeat 64#usize 0#u8
    let blocks := Array.repeat 128#usize a1
    let start := Array.repeat 128#usize 0#u32
    let «end» := Array.repeat 128#usize 0#u32
    let (blocks1, start1, end1) ←
      fors.fors_batch_loop0 sk_seed i z n prf_adrs blocks start «end» 0#usize
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut blocks1)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) s { start := 0#usize, «end» := n }
    let (s1, expect_back) ←
      core.option.Option.expect_mut o (toStr "n <= BATCH")
    let s2 ← lift (Array.to_slice start1)
    let s3 ← lift (Array.to_slice end1)
    let s4 ← hash.chain_blocks N seed.state s1 s2 s3
    let a2 ← lift (core.num.U32.to_be_bytes adrs.typ)
    let typ ← Array.index_usize a2 3#usize
    let o1 := expect_back s4
    let s5 := get_mut_back o1
    let a3 := to_slice_mut_back s5
    let blocks2 ← fors.fors_batch_loop1 n a3 typ 0#usize
    let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut blocks2)
    let (o2, get_mut_back1) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) s6 { start := 0#usize, «end» := n }
    let (s7, expect_back1) ←
      core.option.Option.expect_mut o2 (toStr "n <= BATCH")
    let s8 ← lift (Array.to_slice start1)
    let s9 ← lift (Array.to_slice end1)
    let s10 ← hash.chain_blocks N seed.state s7 s8 s9
    let a4 := Array.repeat N 0#u8
    let vals := Array.repeat 128#usize a4
    let (s11, to_slice_mut_back2) ← lift (Array.to_slice_mut vals)
    let o3 := expect_back1 s10
    let s12 := get_mut_back1 o3
    let blocks3 := to_slice_mut_back1 s12
    let s13 ← lift (Array.to_slice blocks3)
    let s14 ← fors.values_into s11 s13 n
    let cnt ← n >>> 1#i32
    let vals1 := to_slice_mut_back2 s14
    let vals2 ←
      fors.fors_batch_loop2 i z seed.pk_seed seed.state seed.state512 adrs.layer
        adrs.tree adrs.typ adrs.keypair adrs.word2 adrs.word3 blocks3 start1 end1
        vals1 1#u32 cnt
    Array.index_usize vals2 0#usize
def fors.fors_node
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (i : Std.U32) (z : Std.U32)
  (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (Array Std.U8 N)
  := do
  if z <= fors.BATCH_HEIGHT
  then fors.fors_batch sk_seed i z seed adrs
  else
    let i1 ← 2#u32 * i
    let i2 ← z - 1#u32
    let lnode ← fors.fors_node sk_seed i1 i2 seed adrs
    let i3 ← i1 + 1#u32
    let rnode ← fors.fors_node sk_seed i3 i2 seed adrs
    let a ← address.Adrs.with_word2 adrs z
    let a1 ← address.Adrs.with_word3 a i
    xmss.hash2 seed a1 lnode rnode
partial_fixpoint

@[rust_loop_body]
def fors.fors_sign_loop0_loop0.body
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (seed : hash.Seed N)
  (adrs : address.Adrs) (log_t : Std.U32) (i : Std.U32) (idx : Std.U32)
  (sig : alloc.vec.Vec Std.U8) (j : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if j < log_t
  then
    let i1 ← idx >>> j
    let sib ← lift (i1 ^^^ 1#u32)
    let i2 ← log_t - j
    let i3 ← i <<< i2
    let o ← lift (U32.checked_add i3 sib)
    let i4 ←
      core.option.Option.expect o (toStr "FORS node index fits in u32")
    let node ← fors.fors_node sk_seed i4 j seed adrs
    let s ← lift (Array.to_slice node)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s
    let j1 ← j + 1#u32
    ok (cont (sig1, j1))
  else ok (done sig)

@[rust_loop]
def fors.fors_sign_loop0_loop0
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (seed : hash.Seed N)
  (adrs : address.Adrs) (log_t : Std.U32) (sig : alloc.vec.Vec Std.U8)
  (i : Std.U32) (idx : Std.U32) (j : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, j1) => fors.fors_sign_loop0_loop0.body sk_seed seed adrs log_t
      i idx sig1 j1)
    (sig, j)

@[rust_loop_body]
def fors.fors_sign_loop0.body
  {N : Std.Usize} (i : Std.U32) (sk_seed : Array Std.U8 N) (seed : hash.Seed N)
  (adrs : address.Adrs) (log_t : Std.U32) (indices : alloc.vec.Vec Std.U32)
  (sig : alloc.vec.Vec Std.U8) (i1 : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if i1 < i
  then
    let s := alloc.vec.Vec.deref indices
    let i2 ← lift (UScalar.cast .Usize i1)
    let o_idx ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) s i2
    let idx ← core.option.Option.expect o_idx (toStr "i < indices.len()")
    let i3 ← i1 <<< log_t
    let o ← lift (U32.checked_add i3 idx)
    let i4 ←
      core.option.Option.expect o (toStr "FORS leaf index fits in u32")
    let sk ← fors.fors_sk_gen sk_seed seed adrs i4
    let s1 ← lift (Array.to_slice sk)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s1
    let sig2 ←
      fors.fors_sign_loop0_loop0 sk_seed seed adrs log_t sig1 i1 idx 0#u32
    let i5 ← i1 + 1#u32
    ok (cont (sig2, i5))
  else ok (done sig)

@[rust_loop]
def fors.fors_sign_loop0
  {N : Std.Usize} (i : Std.U32) (sk_seed : Array Std.U8 N) (seed : hash.Seed N)
  (adrs : address.Adrs) (log_t : Std.U32) (indices : alloc.vec.Vec Std.U32)
  (sig : alloc.vec.Vec Std.U8) (i1 : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, i2) => fors.fors_sign_loop0.body i sk_seed seed adrs log_t
      indices sig1 i2)
    (sig, i1)

def fors.fors_sign
  {N : Std.Usize} (p : params.Params) (md : Slice Std.U8)
  (sk_seed : Array Std.U8 N) (seed : hash.Seed N) (adrs : address.Adrs) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .Usize p.k)
  let indices ← util.base_2b md p.a i
  fors.fors_sign_loop0 p.k sk_seed seed adrs p.a indices (alloc.vec.Vec.new
    Std.U8) 0#u32

end
end slhdsa.ArmForsTree.Entry
