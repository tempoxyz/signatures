-- Pure transparent Lean 4 definitions for external stdlib, ctutils, sponge_cursor, and AVX2 intrinsics.
module
public import Aeneas
public import MlDsaExtracted.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option linter.style.nameCheck false

open ml_dsa_extract_harness

-- ============================================================================
-- Bit-accurate AVX2 lane helpers (Intel SDM semantics on BitVec 256)
-- ============================================================================

def getLane32 (v : BitVec 256) (i : Nat) : BitVec 32 :=
  (v >>> (i * 32)).truncate 32

def getLane64 (v : BitVec 256) (i : Nat) : BitVec 64 :=
  (v >>> (i * 64)).truncate 64

def ofLanes32 (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 32) : BitVec 256 :=
  (((((((l7 ++ l6) ++ l5) ++ l4) ++ l3) ++ l2) ++ l1) ++ l0)

def ofLanes64 (l0 l1 l2 l3 : BitVec 64) : BitVec 256 :=
  (((l3 ++ l2) ++ l1) ++ l0)

noncomputable def core.core_arch.x86.avx2._mm256_sub_epi32
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (getLane32 a.bits 0 - getLane32 b.bits 0)
    (getLane32 a.bits 1 - getLane32 b.bits 1)
    (getLane32 a.bits 2 - getLane32 b.bits 2)
    (getLane32 a.bits 3 - getLane32 b.bits 3)
    (getLane32 a.bits 4 - getLane32 b.bits 4)
    (getLane32 a.bits 5 - getLane32 b.bits 5)
    (getLane32 a.bits 6 - getLane32 b.bits 6)
    (getLane32 a.bits 7 - getLane32 b.bits 7)⟩

noncomputable def core.core_arch.x86.avx2._mm256_sub_epi64
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes64
    (getLane64 a.bits 0 - getLane64 b.bits 0)
    (getLane64 a.bits 1 - getLane64 b.bits 1)
    (getLane64 a.bits 2 - getLane64 b.bits 2)
    (getLane64 a.bits 3 - getLane64 b.bits 3)⟩

noncomputable def core.core_arch.x86.avx2._mm256_mul_epi32
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  let mulLane : Nat → BitVec 64 := fun i =>
    BitVec.signExtend 64 (getLane32 a.bits i) * BitVec.signExtend 64 (getLane32 b.bits i)
  ok ⟨ofLanes64 (mulLane 0) (mulLane 2) (mulLane 4) (mulLane 6)⟩

noncomputable def core.core_arch.x86.avx2._mm256_srai_epi32
    (a : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (BitVec.sshiftRight (getLane32 a.bits 0) 31)
    (BitVec.sshiftRight (getLane32 a.bits 1) 31)
    (BitVec.sshiftRight (getLane32 a.bits 2) 31)
    (BitVec.sshiftRight (getLane32 a.bits 3) 31)
    (BitVec.sshiftRight (getLane32 a.bits 4) 31)
    (BitVec.sshiftRight (getLane32 a.bits 5) 31)
    (BitVec.sshiftRight (getLane32 a.bits 6) 31)
    (BitVec.sshiftRight (getLane32 a.bits 7) 31)⟩

noncomputable def core.core_arch.x86.avx2._mm256_srai_epi32_1
    (a : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (BitVec.sshiftRight (getLane32 a.bits 0) 23)
    (BitVec.sshiftRight (getLane32 a.bits 1) 23)
    (BitVec.sshiftRight (getLane32 a.bits 2) 23)
    (BitVec.sshiftRight (getLane32 a.bits 3) 23)
    (BitVec.sshiftRight (getLane32 a.bits 4) 23)
    (BitVec.sshiftRight (getLane32 a.bits 5) 23)
    (BitVec.sshiftRight (getLane32 a.bits 6) 23)
    (BitVec.sshiftRight (getLane32 a.bits 7) 23)⟩

-- imm8 = 170 = 0b10101010: even lanes from a, odd lanes from b
noncomputable def core.core_arch.x86.avx2._mm256_blend_epi32
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (getLane32 a.bits 0) (getLane32 b.bits 1)
    (getLane32 a.bits 2) (getLane32 b.bits 3)
    (getLane32 a.bits 4) (getLane32 b.bits 5)
    (getLane32 a.bits 6) (getLane32 b.bits 7)⟩

noncomputable def core.core_arch.x86.avx2._mm256_unpacklo_epi32
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (getLane32 a.bits 0) (getLane32 b.bits 0)
    (getLane32 a.bits 1) (getLane32 b.bits 1)
    (getLane32 a.bits 4) (getLane32 b.bits 4)
    (getLane32 a.bits 5) (getLane32 b.bits 5)⟩

noncomputable def core.core_arch.x86.avx2._mm256_unpackhi_epi32
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes32
    (getLane32 a.bits 2) (getLane32 b.bits 2)
    (getLane32 a.bits 3) (getLane32 b.bits 3)
    (getLane32 a.bits 6) (getLane32 b.bits 6)
    (getLane32 a.bits 7) (getLane32 b.bits 7)⟩

noncomputable def core.core_arch.x86.avx2._mm256_unpacklo_epi64
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes64
    (getLane64 a.bits 0) (getLane64 b.bits 0)
    (getLane64 a.bits 2) (getLane64 b.bits 2)⟩

noncomputable def core.core_arch.x86.avx2._mm256_unpackhi_epi64
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes64
    (getLane64 a.bits 1) (getLane64 b.bits 1)
    (getLane64 a.bits 3) (getLane64 b.bits 3)⟩

-- imm8 = 32 = 0x20: low 128 of a, low 128 of b
noncomputable def core.core_arch.x86.avx2._mm256_permute2x128_si256
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes64
    (getLane64 a.bits 0) (getLane64 a.bits 1)
    (getLane64 b.bits 0) (getLane64 b.bits 1)⟩

-- imm8 = 49 = 0x31: high 128 of a, high 128 of b
noncomputable def core.core_arch.x86.avx2._mm256_permute2x128_si256_1
    (a b : CoreArch.core.core_arch.x86.__m256i) :
    Result CoreArch.core.core_arch.x86.__m256i := do
  TargetFeature.require ["avx2"]
  ok ⟨ofLanes64
    (getLane64 a.bits 2) (getLane64 a.bits 3)
    (getLane64 b.bits 2) (getLane64 b.bits 3)⟩

-- Runtime CPUID probe (abstract target feature flag from Aeneas.Std.TargetFeature)
noncomputable def ml_dsa.ntt.avx2_cpuid.init_get : Result Bool :=
  ok (target_feature_enabled "avx2")

noncomputable def ml_dsa.ntt.avx2_cpuid.get : Result Bool :=
  ok (target_feature_enabled "avx2")

-- ============================================================================
-- Standard library arithmetic, bit-ops, and ctutils primitives
-- ============================================================================

def natTrailingZerosAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then 0 else 1 + natTrailingZerosAux fuel (n / 2)

def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok ⟨BitVec.ofNat 64 x.val⟩

def I32.Insts.CoreOpsArithAddI32.add (a b : Std.I32) : Result Std.I32 := a + b
def I32.Insts.CoreOpsArithSubI32.sub (a b : Std.I32) : Result Std.I32 := a - b
def I32.Insts.CoreOpsBitBitAndI32.bitand (a b : Std.I32) : Result Std.I32 := ok ⟨a.bv &&& b.bv⟩

def U64.Insts.CoreOpsBitNot.not (x : Std.U64) : Result Std.U64 := ok ⟨~~~x.bv⟩
def U64.Insts.CoreOpsBitBitAndU64.bitand (x y : Std.U64) : Result Std.U64 := ok ⟨x.bv &&& y.bv⟩
def U64.Insts.CoreOpsBitBitXorU64.bitxor (x y : Std.U64) : Result Std.U64 := ok ⟨x.bv ^^^ y.bv⟩

def core.num.U32.trailing_zeros (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 (if x.val = 0 then 32 else natTrailingZerosAux 32 x.val)⟩

def core.num.Usize.trailing_zeros (x : Std.Usize) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 (if x.val = 0 then System.Platform.numBits else natTrailingZerosAux System.Platform.numBits x.val)⟩

def core.num.U32.ilog2 (x : Std.U32) : Result Std.U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat 32 (Nat.log2 x.val)⟩

def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 :=
  ok (Std.U32.wrapping_sub 0#u32 x)

def core.num.U8.reverse_bits (x : Std.U8) : Result Std.U8 :=
  let v := x.val
  let r :=
    ((v % 2) * 128) + (((v / 2) % 2) * 64) + (((v / 4) % 2) * 32) + (((v / 8) % 2) * 16) +
    (((v / 16) % 2) * 8) + (((v / 32) % 2) * 4) + (((v / 64) % 2) * 2) + ((v / 128) % 2)
  ok ⟨BitVec.ofNat 8 r⟩

def core.panicking.panic_const.panic_const_shr_overflow : Result Never :=
  fail .panic

def ctutils.choice.Choice.select_u32
    (c : ctutils.choice.Choice) (a b : Std.U32) : Result Std.U32 :=
  ok (if c.val then b else a)

def ctutils.choice.Choice.to_u8 (c : ctutils.choice.Choice) : Result Std.U8 :=
  ok (if c.val then 1#u8 else 0#u8)

def U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq
    (a b : Std.U32) : Result ctutils.choice.Choice :=
  ok ⟨decide (a = b)⟩

def U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    (a b : Std.U32) : Result ctutils.choice.Choice :=
  ok ⟨decide (a.val > b.val)⟩

def core.hint.black_box {T : Type} (x : T) : Result (T × (T → T)) := ok (x, fun y => y)
def core.hint.black_box_1 {T : Type} (x : T) : Result (T × (T → T)) := ok (x, fun y => y)
def core.hint.black_box_2 {T : Type} (x : T) : Result (T × (T → T)) := ok (x, fun y => y)
def core.hint.black_box_3 {T : Type} (x : T) : Result (T × (T → T)) := ok (x, fun y => y)

def SliceU8.Insts.CoreConvertAsMutSliceU8.as_mut
    (s : Slice Std.U8) : Result ((Slice Std.U8) × (Slice Std.U8 → Slice Std.U8)) :=
  ok (s, fun s' => s')

def signature.error.Error.new : Result signature.error.Error := ok ()

-- ============================================================================
-- Iterators (Iter, IterMut, ChunksExactMut, Take, Zip, Enumerate, IntoIter)
-- ============================================================================

def Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array CoreArch.core.core_arch.x86.__m256i 8#usize) : Result core.array.iter.IntoIter :=
  ok { rem := a.val }

def ArraySharedArrayU86405.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array (Array Std.U8 640#usize) 5#usize) : Result core.array.iter.IntoIter_1 :=
  ok { rem := a.val }

def SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array Std.U64 24#usize) : Result (core.slice.iter.Iter Std.U64) :=
  ok ⟨Array.to_slice a, 0⟩

def SharedSliceSharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (s : Slice (Slice Std.U8)) : Result (core.slice.iter.Iter (Slice Std.U8)) :=
  ok ⟨s, 0⟩

def MutArrayI32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array Std.I32 256#usize) :
    Result ((core.slice.iter.IterMut Std.I32) ×
      (core.slice.iter.IterMut Std.I32 → Array Std.I32 256#usize)) :=
  ok (⟨Array.to_slice a, 0⟩, fun it =>
    if h : it.slice.val.length = (256#usize).val then Array.from it.slice.val h else a)

def MutArrayU32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array Std.U32 256#usize) :
    Result ((core.slice.iter.IterMut Std.U32) ×
      (core.slice.iter.IterMut Std.U32 → Array Std.U32 256#usize)) :=
  ok (⟨Array.to_slice a, 0⟩, fun it =>
    if h : it.slice.val.length = (256#usize).val then Array.from it.slice.val h else a)

def MutArray__m256i32.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    (a : Array CoreArch.core.core_arch.x86.__m256i 32#usize) :
    Result ((core.slice.iter.IterMut CoreArch.core.core_arch.x86.__m256i) ×
      (core.slice.iter.IterMut CoreArch.core.core_arch.x86.__m256i →
        Array CoreArch.core.core_arch.x86.__m256i 32#usize)) :=
  ok (⟨Array.to_slice a, 0⟩, fun it =>
    if h : it.slice.val.length = (32#usize).val then Array.from it.slice.val h else a)

namespace Aeneas.Std

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (it : core.slice.iter.Iter T) : Result ((Option T) × (core.slice.iter.Iter T)) :=
  if h : it.i < it.slice.val.length then
    ok (some it.slice.val[it.i], { it with i := it.i + 1 })
  else
    ok (none, it)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1
    {T : Type} (it : core.slice.iter.Iter T) : Result ((Option T) × (core.slice.iter.Iter T)) :=
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next it

def core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (it : core.slice.iter.IterMut T) :
    Result ((Option T) × (core.slice.iter.IterMut T) ×
      (core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T)) :=
  core.slice.iter.IteratorIterMut.next it

def core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1
    {T : Type} (it : core.slice.iter.IterMut T) :
    Result ((Option T) × (core.slice.iter.IterMut T) ×
      (core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T)) :=
  core.slice.iter.IteratorIterMut.next it

def core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    {I : Type} (t : core.iter.adapters.take.Take I) :
    Result (core.iter.adapters.take.Take I ×
      (core.iter.adapters.take.Take I → core.iter.adapters.take.Take I)) :=
  ok (t, fun t' => t')

def core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (t : core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T)) :
    Result ((Option (Slice T)) ×
      core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T) ×
      (core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T) →
        Option (Slice T) →
        core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T))) :=
  if t.n.val = 0 then
    ok (none, t, fun t' _ => t')
  else
    let cem := t.iter
    let start := cem.i
    let stop := cem.i + cem.chunk_size
    if stop ≤ cem.slice.val.length then
      let chunk : Slice T := Slice.from ((cem.slice.val.drop start).take cem.chunk_size) (by
        have h1 : ((cem.slice.val.drop start).take cem.chunk_size).length ≤ cem.slice.val.length := by
          simp
        exact Nat.le_trans h1 cem.slice.property)
      let t1 : core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T) :=
        { iter := { cem with i := stop }, n := ⟨BitVec.ofNat System.Platform.numBits (t.n.val - 1)⟩ }
      let back (t' : core.iter.adapters.take.Take (core.slice.iter.ChunksExactMut T)) (o : Option (Slice T)) :=
        match o with
        | none => t'
        | some s' =>
          let cur := t'.iter.slice.val
          let updated := cur.take start ++ s'.val ++ cur.drop stop
          if hlen : updated.length ≤ Usize.max then
            { t' with iter := { t'.iter with slice := Slice.from updated hlen } }
          else t'
      ok (some chunk, t1, back)
    else
      ok (none, t, fun t' _ => t')

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    {A B : Type} (z : core.iter.adapters.zip.Zip A B) :
    Result (core.iter.adapters.zip.Zip A B ×
      (core.iter.adapters.zip.Zip A B → core.iter.adapters.zip.Zip A B) ×
      (core.iter.adapters.zip.Zip A B → core.iter.adapters.zip.Zip A B)) :=
  ok (z, fun z' => z', fun z' => z')

def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next
    {A B : Type} (z : core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B)) :
    Result ((Option (A × B)) ×
      core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B) ×
      (core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B) →
        Option (A × B) →
        core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B)) ×
      (core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B) →
        Option (A × B) →
        core.iter.adapters.zip.Zip (core.slice.iter.IterMut A) (core.slice.iter.IterMut B))) := do
  let (oa, fa, ba) ← core.slice.iter.IteratorIterMut.next z.fst
  let (ob, fb, bb) ← core.slice.iter.IteratorIterMut.next z.snd
  match oa, ob with
  | some a, some b =>
    ok (some (a, b), { fst := fa, snd := fb },
      fun z' o => { z' with fst := ba z'.fst (o.map Prod.fst) },
      fun z' o => { z' with snd := bb z'.snd (o.map Prod.snd) })
  | _, _ =>
    ok (none, z, fun z' _ => z', fun z' _ => z')

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter
    {I : Type} (e : core.iter.adapters.enumerate.Enumerate I) :
    Result (core.iter.adapters.enumerate.Enumerate I ×
      (core.iter.adapters.enumerate.Enumerate I → core.iter.adapters.enumerate.Enumerate I)) :=
  ok (e, fun e' => e')

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1
    {I : Type} (e : core.iter.adapters.enumerate.Enumerate I) :
    Result (core.iter.adapters.enumerate.Enumerate I) :=
  ok e

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1
    (e : core.iter.adapters.enumerate.Enumerate ml_dsa_extract_harness.core.array.iter.IntoIter) :
    Result ((Option (Std.Usize × CoreArch.core.core_arch.x86.__m256i)) ×
      core.iter.adapters.enumerate.Enumerate ml_dsa_extract_harness.core.array.iter.IntoIter) :=
  match e.iter.rem with
  | [] => ok (none, e)
  | x :: xs =>
    ok (some (e.count, x), { iter := { rem := xs }, count := ⟨BitVec.ofNat System.Platform.numBits (e.count.val + 1)⟩ })

def core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (e : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T)) :
    Result ((Option (Std.Usize × Slice T)) ×
      core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T) ×
      (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T) →
        Option (Std.Usize × Slice T) →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T))) :=
  let cem := e.iter
  let start := cem.i
  let stop := cem.i + cem.chunk_size
  if stop ≤ cem.slice.val.length then
    let chunk : Slice T := Slice.from ((cem.slice.val.drop start).take cem.chunk_size) (by
      have h1 : ((cem.slice.val.drop start).take cem.chunk_size).length ≤ cem.slice.val.length := by
        simp
      exact Nat.le_trans h1 cem.slice.property)
    let e1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T) :=
      { iter := { cem with i := stop }, count := ⟨BitVec.ofNat System.Platform.numBits (e.count.val + 1)⟩ }
    let back (e' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut T))
        (o : Option (Std.Usize × Slice T)) :=
      match o with
      | none => e'
      | some (_, s') =>
        let cur := e'.iter.slice.val
        let updated := cur.take start ++ s'.val ++ cur.drop stop
        if hlen : updated.length ≤ Usize.max then
          { e' with iter := { e'.iter with slice := Slice.from updated hlen } }
        else e'
    ok (some (e.count, chunk), e1, back)
  else
    ok (none, e, fun e' _ => e')

end Aeneas.Std

-- ============================================================================
-- hybrid_array helpers
-- ============================================================================

def ArrayU81952.Insts.CoreConvertTryFromSharedSliceU8.try_from
    (s : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 1952#usize) core.array.TryFromSliceError) :=
  if h : s.val.length = (1952#usize).val then
    ok (.Ok (Array.from s.val h))
  else
    ok (.Err ())

def hybrid_array.from_fn.Array_16MaybeBox_6NttVector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1UInt_9UInt_10UInt_5UTermB1B1B0.from_fn
    (_f : ml_dsa.sampling.expand_a.closure) :
    Result (ml_dsa.algebra.NttMatrix_1 × ml_dsa.sampling.expand_a.closure) :=
  ok (Array.repeat 6#usize ⟨Array.repeat 5#usize (Array.repeat 256#usize 0#u32)⟩, ())

def hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn_1
    (c : module_lattice.montgomery.canonicalize.closure_1) :
    Result (Array module_lattice.algebra.Elem 256#usize) :=
  let (f, masks, q) := c
  let l := (List.zip f.val masks.val).map (fun (fi, mi) => ⟨fi.bv + (mi.bv &&& q.bv)⟩)
  ok (Array.from l (by simp [l, f.property, masks.property]))

def hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn
    (c : ml_dsa.ntt.avx2.store.closure) :
    Result (Array module_lattice.algebra.Elem 256#usize) :=
  let l := c.val.map (fun x => ⟨x.bv⟩)
  ok (Array.from l (by simp [l, c.property]))

def ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
    (s : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 3309#usize) core.array.TryFromSliceError) :=
  if h : s.val.length = (3309#usize).val then
    ok (.Ok (Array.from s.val h))
  else
    ok (.Err ())

def haSplitRef {N M K : Usize} (a : Array Std.U8 N) (hsum : M.val + K.val = N.val) :
    Result ((Array Std.U8 M) × (Array Std.U8 K)) :=
  have hlen : a.val.length = N.val := a.property
  have hM : (a.val.take M.val).length = M.val := by
    rw [List.length_take, hlen]; omega
  have hK : (a.val.drop M.val).length = K.val := by
    rw [List.length_drop, hlen]; omega
  ok (Array.from (a.val.take M.val) hM, Array.from (a.val.drop M.val) hK)

def hybrid_array.Array_23U8UInt_67UInt_68UInt_46UInt_15UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref
    (y : Array Std.U8 61#usize) : Result ((Array Std.U8 55#usize) × (Array Std.U8 6#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_4U8UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
    (y : Array Std.U8 3309#usize) : Result ((Array Std.U8 3248#usize) × (Array Std.U8 61#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_24U8UInt_70UInt_71UInt_72UInt_73UInt_74UInt_75UInt_66UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    (y : Array Std.U8 3248#usize) : Result ((Array Std.U8 48#usize) × (Array Std.U8 3200#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_25U8UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_66UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    (y : Array Std.U8 3248#usize) : Result ((Array Std.U8 48#usize) × (Array Std.U8 3200#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_25U8UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref
    (y : Array Std.U8 61#usize) : Result ((Array Std.U8 55#usize) × (Array Std.U8 6#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_5U8UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
    (y : Array Std.U8 3309#usize) : Result ((Array Std.U8 3248#usize) × (Array Std.U8 61#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_27U8UInt_86UInt_87UInt_88UInt_89UInt_90UInt_91UInt_79UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    (y : Array Std.U8 3248#usize) : Result ((Array Std.U8 48#usize) × (Array Std.U8 3200#usize)) :=
  haSplitRef y (by decide)

def hybrid_array.Array_3U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
    (y : Array Std.U8 1952#usize) : Result ((Array Std.U8 32#usize) × (Array Std.U8 1920#usize)) :=
  haSplitRef y (by decide)

instance : Aeneas.Std.Mono.MonoFromFn (Array Std.I32 256#usize) Std.I32 256#usize where
  from_fn f :=
    let l := f.val.map (fun x => ⟨BitVec.sshiftRight x.bv 31⟩)
    ok (Array.from l (by simp [l, f.property]))

instance : Aeneas.Std.Mono.MonoFromFn
    (Slice CoreArch.core.core_arch.x86.__m256i)
    CoreArch.core.core_arch.x86.__m256i 8#usize where
  from_fn block :=
    let l := (List.range 8).map (fun i => block.val.getD i ⟨0#256⟩)
    ok (Array.from l (by simp [l]))

instance : Aeneas.Std.Mono.MonoFromFn
    (Array CoreArch.core.core_arch.x86.__m256i 32#usize × Std.Usize)
    CoreArch.core.core_arch.x86.__m256i 8#usize where
  from_fn p :=
    let (v, offset) := p
    let l := (List.range 8).map (fun i => v.val.getD (4 * i + offset.val) ⟨0#256⟩)
    ok (Array.from l (by simp [l]))

instance : Aeneas.Std.Mono.MonoFromFn
    (module_lattice.algebra.NttPolynomial × Std.Usize)
    Std.I32 8#usize where
  from_fn p :=
    let (f, i) := p
    let l := (List.range 8).map (fun j =>
      let x := f.val.getD (8 * i.val + j) 0#u32
      ⟨x.bv⟩)
    ok (Array.from l (by simp [l]))

instance : Aeneas.Std.Mono.MonoFromFn (Array module_lattice.algebra.Elem 256#usize) Std.I32 256#usize where
  from_fn input :=
    let l := input.val.map (fun x => ⟨x.bv⟩)
    ok (Array.from l (by simp [l, input.property]))

def hybrid_array.from_fn.Array_5ElemBaseFieldUInt_12UInt_13UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn_1
    (c : module_lattice.montgomery.canonicalize.closure_1) :
    Result (Array module_lattice.algebra.Elem 256#usize) :=
  let (f, masks, q) := c
  let l := (List.zip f.val masks.val).map (fun (fi, mi) => ⟨fi.bv + (mi.bv &&& q.bv)⟩)
  ok (Array.from l (by simp [l, f.property, masks.property]))

def hybrid_array.from_fn.Array_5ElemBaseFieldUInt_12UInt_13UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn
    (c : ml_dsa.ntt.avx2.store.closure) :
    Result (Array module_lattice.algebra.Elem 256#usize) :=
  let l := c.val.map (fun x => ⟨x.bv⟩)
  ok (Array.from l (by simp [l, c.property]))

def ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref
    (a : Array module_lattice.algebra.Elem 256#usize) :
    Result (Array module_lattice.algebra.Elem 256#usize) :=
  ok a

-- ============================================================================
-- Exact FIPS 202 SpongeCursor<136> (SHAKE256 rate = 136 bytes = 17 × u64 LE)
-- ============================================================================

def spongeXorByte (state : Array Std.U64 25#usize) (pos : Nat) (b : Std.U8) : Array Std.U64 25#usize :=
  let wordIdx := pos / 8
  let byteShift := (pos % 8) * 8
  let mask : BitVec 64 := BitVec.ofNat 64 (b.val <<< byteShift)
  let newVal := state.val.mapIdx fun i w => if i = wordIdx then ⟨w.bv ^^^ mask⟩ else w
  Array.from newVal (by simp [newVal, state.property])

def spongeGetByte (state : Array Std.U64 25#usize) (pos : Nat) : Std.U8 :=
  let wordIdx := pos / 8
  let byteShift := (pos % 8) * 8
  let w := state.val.getD wordIdx 0#u64
  ⟨BitVec.ofNat 8 ((w.val >>> byteShift) % 256)⟩

def spongeAbsorbAux (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    Nat → Array Std.U64 25#usize → List Std.U8 →
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize)
  | pos, st, [] => ok ({ pos := pos }, st)
  | pos, st, b :: bs => do
    let st1 := spongeXorByte st pos b
    let pos1 := pos + 1
    if pos1 = 136 then
      let st2 ← perm st1
      spongeAbsorbAux perm 0 st2 bs
    else
      spongeAbsorbAux perm pos1 st1 bs

def sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default :
    Result sponge_cursor.SpongeCursor :=
  ok { pos := 0 }

def sponge_cursor.SpongeCursor.Insts.CoreCloneClone.clone
    (cur : sponge_cursor.SpongeCursor) : Result sponge_cursor.SpongeCursor :=
  ok cur

def sponge_cursor.SpongeCursor136.absorb_u64_le
    (cur : sponge_cursor.SpongeCursor)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (input : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize) :=
  spongeAbsorbAux perm cur.pos state input.val

def spongeSqueezeVec (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    (n : Nat) → Nat → Array Std.U64 25#usize →
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize × { l : List Std.U8 // l.length = n })
  | 0, pos, st => ok ({ pos := pos }, st, ⟨[], rfl⟩)
  | n + 1, pos, st => do
    let st' ← if pos = 0 then perm st else ok st
    let b := spongeGetByte st' pos
    let nextPos := if pos + 1 = 136 then 0 else pos + 1
    let (cur'', st'', restSub) ← spongeSqueezeVec perm n nextPos st'
    ok (cur'', st'', ⟨b :: restSub.val, by simp [restSub.property]⟩)

def sponge_cursor.SpongeCursor136.squeeze_read_u64_le
    (cur : sponge_cursor.SpongeCursor)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (out : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor × Array Std.U64 25#usize × Slice Std.U8) := do
  let (cur', st', bytesSub) ← spongeSqueezeVec perm out.val.length cur.pos state
  ok (cur', st', Slice.from bytesSub.val (by rw [bytesSub.property]; exact out.property))

def sponge_cursor.SpongeCursor136.pos (cur : sponge_cursor.SpongeCursor) : Result Std.Usize :=
  ok ⟨BitVec.ofNat System.Platform.numBits cur.pos⟩

-- Exact FIPS 202 SpongeCursor<168> (SHAKE128 rate = 168 bytes = 21 × u64 LE)
def spongeAbsorbAux168 (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    Nat → Array Std.U64 25#usize → List Std.U8 →
    Result (sponge_cursor.SpongeCursor_1 × Array Std.U64 25#usize)
  | pos, st, [] => ok ({ pos := pos }, st)
  | pos, st, b :: bs => do
    let st1 := spongeXorByte st pos b
    let pos1 := pos + 1
    if pos1 = 168 then
      let st2 ← perm st1
      spongeAbsorbAux168 perm 0 st2 bs
    else
      spongeAbsorbAux168 perm pos1 st1 bs

def sponge_cursor.SpongeCursor_1.Insts.CoreDefaultDefault.default :
    Result sponge_cursor.SpongeCursor_1 :=
  ok { pos := 0 }

def sponge_cursor.SpongeCursor_1.Insts.CoreCloneClone.clone
    (cur : sponge_cursor.SpongeCursor_1) : Result sponge_cursor.SpongeCursor_1 :=
  ok cur

def sponge_cursor.SpongeCursor_1168.absorb_u64_le
    (cur : sponge_cursor.SpongeCursor_1)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (input : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor_1 × Array Std.U64 25#usize) :=
  spongeAbsorbAux168 perm cur.pos state input.val

def spongeSqueezeVec168 (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize)) :
    (n : Nat) → Nat → Array Std.U64 25#usize →
    Result (sponge_cursor.SpongeCursor_1 × Array Std.U64 25#usize × { l : List Std.U8 // l.length = n })
  | 0, pos, st => ok ({ pos := pos }, st, ⟨[], rfl⟩)
  | n + 1, pos, st => do
    let st' ← if pos = 0 then perm st else ok st
    let b := spongeGetByte st' pos
    let nextPos := if pos + 1 = 168 then 0 else pos + 1
    let (cur'', st'', restSub) ← spongeSqueezeVec168 perm n nextPos st'
    ok (cur'', st'', ⟨b :: restSub.val, by simp [restSub.property]⟩)

def sponge_cursor.SpongeCursor_1168.squeeze_read_u64_le
    (cur : sponge_cursor.SpongeCursor_1)
    (state : Array Std.U64 25#usize)
    (perm : Array Std.U64 25#usize → Result (Array Std.U64 25#usize))
    (out : Slice Std.U8) :
    Result (sponge_cursor.SpongeCursor_1 × Array Std.U64 25#usize × Slice Std.U8) := do
  let (cur', st', bytesSub) ← spongeSqueezeVec168 perm out.val.length cur.pos state
  ok (cur', st', Slice.from bytesSub.val (by rw [bytesSub.property]; exact out.property))

def sponge_cursor.SpongeCursor_1168.pos (cur : sponge_cursor.SpongeCursor_1) : Result Std.Usize :=
  ok ⟨BitVec.ofNat System.Platform.numBits cur.pos⟩
