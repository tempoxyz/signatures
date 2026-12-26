import Slhdsa.Types
import Ct.Model
import Slhdsa.FunsExternal

/-!
# The leakage model, build-specific part: the six-set crate built with `hw-sha2` (TRUSTED)

The union of two existing tables, and (since 2026-11-22) the ten SHA-512 wrappers:

* the eighteen intrinsic wrappers of `sha256::hw::arm`, the `Clone` of `uint32x4_t` and
  `massert`: the single-set tree's `lean-hw/Ct/ModelBuild.lean` (git `26aa3d8`), COPIED (not linked, because
  both files define `Ct.Build.modelConsts`) with every definition and event unchanged. This
  tree's `hw-sha2` translation calls the same eighteen wrappers, defined by the same
  `Slhdsa/FunsExternal.lean` (the single-set tree's file, unchanged); the kernel
  generic in `N` uses no other wrapper. `diff` against the single-set tree's file shows, below the
  documentation, only the added `Slice.index_mut` block and its entry in `modelConsts`;
* `core.slice.index.Slice.index_mut`, `core.result.Result.expect` and
  `core.option.Option.expect`: this tree's portable `../lean/Ct/ModelBuild.lean`, copied
  unchanged (mutable sub-slices of slices emit the range, as `Slice.index`; an `expect` is a
  match that panics, recorded as a branch).

* the ten wrappers of `sha512::hw::arm` (new; last sections), on the same rules: `available`
  and the register-only wrappers (`add`, `ext1`, `sha512h`, `sha512h2`, `sha512su0`,
  `sha512su1`) and `store_words` (two vectors into an array of its own) emit nothing; the loads
  `load_words w at` and `load_be b at` emit `range at (at + 2) w.length` and
  `range at (at + 16) b.length`. The assumption about the processor below covers in addition
  `SHA512H`, `SHA512H2`, `SHA512SU0`, `SHA512SU1` and the 64-bit `ADD`, `EXT`, `ST1`, which Arm
  also lists as data-independent in time under `PSTATE.DIT`.

The single-set tree's description of the wrappers' events, quoted:

| wrapper                                      | event emitted                                   |
|----------------------------------------------|-------------------------------------------------|
| `available`                                  | none                                            |
| `zero`, `pair`, `add`, `or`, `and`, `shr16`, `shl16`, `ext2`, `ext3`, `sha256h`, `sha256h2`, `sha256su0`, `sha256su1`, `store_words` | none (see the assumption below) |
| `load_words w at`                            | `range at (at + 4) w.length`                    |
| `load_be b at`                               | `range at (at + 16) b.length`                   |
| `store_be b at v`                            | `range at (at + 16) b.length`                   |
| `uint32x4_t`'s `clone`                       | none                                            |
| `massert c` (Aeneas's `assert!`)             | `branch (decide c)`                             |
| `core.slice.index.Slice.index_mut inst s r`  | `inst`'s event on `s` (`range`/`index`)         |
| `core.result.Result.expect inst r msg`       | `branch` (whether `r` is `Ok`)                  |
| `core.option.Option.expect o msg`            | `branch o.isSome`                               |

* `available` (`is_aarch64_feature_detected!`) emits nothing of its own. The `if` on its result
  is recorded as a branch like any other `if` of the program: whether the processor has the
  instructions is public.
* **Assumption about the processor.** The register-only wrappers, and `store_words` (which
  writes the two vectors into an array of its own, at fixed positions), emit nothing. These are
  fixed-latency vector instructions (`DUP`, `INS`, `ADD`, `ORR`, `AND`, `USHR`, `SHL`, `EXT`,
  `SHA256H`, `SHA256H2`, `SHA256SU0`, `SHA256SU1`, `ST1`), which Arm lists as data-independent
  in time when the data-independent-timing mode (`PSTATE.DIT`) is on. The crate does not set
  that mode itself; the application has to.
* The memory accesses `load_words`, `load_be` and `store_be` emit the range they touch and the
  length of the slice, as a sub-slice does in `Ct/Model.lean`.
* A run that fails (out of bounds, or an instruction without the feature: every wrapper but
  `available` is `fail .undef` when `Arm.haveSha2 = false`) has no trace, as elsewhere in the
  library: `Leak.prim` of a failing computation fails.
* `massert` is Aeneas's translation of `assert!`, an `if` that panics, and is recorded as a
  branch.

`Ct/Check.lean` accepts exactly the names of `Ct.Build.modelConsts` below in addition to the
model of `Ct/Model.lean`; in particular the un-instrumented `slhdsa.sha256.hw.arm.*` and
`Aeneas.Std.core.slice.index.Slice.index_mut` are rejected (`Ct/CheckTestBuild.lean`).
-/

open Aeneas Aeneas.Std

set_option linter.dupNamespace false

namespace slhdsa_leak

open Ct

/-- The vector type of the wrappers. -/
abbrev V := core.core_arch.arm_shared.neon.uint32x4_t

/-! ## The feature test -/

abbrev sha256.hw.arm.available : Ct.Leak Bool :=
  Leak.prim [] slhdsa.sha256.hw.arm.available

/-! ## Register-only wrappers (no event: assumption about the processor, see above) -/

abbrev sha256.hw.arm.zero : Ct.Leak V :=
  Leak.prim [] slhdsa.sha256.hw.arm.zero

abbrev sha256.hw.arm.pair (a b : U32) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.pair a b)

abbrev sha256.hw.arm.add (a b : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.add a b)

abbrev sha256.hw.arm.or (a b : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.or a b)

abbrev sha256.hw.arm.and (a b : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.and a b)

abbrev sha256.hw.arm.shr16 (a : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.shr16 a)

abbrev sha256.hw.arm.shl16 (a : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.shl16 a)

abbrev sha256.hw.arm.ext2 (a b : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.ext2 a b)

abbrev sha256.hw.arm.ext3 (a b : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.ext3 a b)

abbrev sha256.hw.arm.sha256h (abcd efgh wk : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.sha256h abcd efgh wk)

abbrev sha256.hw.arm.sha256h2 (efgh abcd wk : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.sha256h2 efgh abcd wk)

abbrev sha256.hw.arm.sha256su0 (w0_3 w4_7 : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.sha256su0 w0_3 w4_7)

abbrev sha256.hw.arm.sha256su1 (tw0_3 w8_11 w12_15 : V) : Ct.Leak V :=
  Leak.prim [] (slhdsa.sha256.hw.arm.sha256su1 tw0_3 w8_11 w12_15)

/-- Writes an array of its own (fixed positions): no event. -/
abbrev sha256.hw.arm.store_words (a e : V) : Ct.Leak (Aeneas.Std.Array U32 8#usize) :=
  Leak.prim [] (slhdsa.sha256.hw.arm.store_words a e)

/-! ## Memory accesses -/

abbrev sha256.hw.arm.load_words (w : Aeneas.Std.Slice U32) (at' : Usize) : Ct.Leak V :=
  Leak.prim [.range at'.val (at'.val + 4) w.length] (slhdsa.sha256.hw.arm.load_words w at')

abbrev sha256.hw.arm.load_be (b : Aeneas.Std.Slice U8) (at' : Usize) : Ct.Leak V :=
  Leak.prim [.range at'.val (at'.val + 16) b.length] (slhdsa.sha256.hw.arm.load_be b at')

abbrev sha256.hw.arm.store_be (b : Aeneas.Std.Slice U8) (at' : Usize) (v : V) :
    Ct.Leak (Aeneas.Std.Slice U8) :=
  Leak.prim [.range at'.val (at'.val + 16) b.length] (slhdsa.sha256.hw.arm.store_be b at' v)

/-! ## `Clone` of the vector type, and `assert!` -/

abbrev core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone (v : V) :
    Ct.Leak V :=
  Leak.prim [] (slhdsa.core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone v)

/-- `assert!(c)`: an `if` that panics; the outcome is recorded as a branch. -/
abbrev massert (c : Prop) [Decidable c] : Ct.Leak Unit :=
  Leak.prim [.branch (decide c)] (Aeneas.Std.massert c)

/-! ## Mutable sub-slices of slices (this tree's portable `Ct/ModelBuild.lean`, unchanged) -/

abbrev core.slice.index.Slice.index_mut {T I Output : Type _}
    (inst : LSliceIndex I (Aeneas.Std.Slice T) Output) (s : Aeneas.Std.Slice T) (i : I) :
    Ct.Leak (Output × (Output → Aeneas.Std.Slice T)) :=
  Leak.prim (inst.ev i s) (Aeneas.Std.core.slice.index.Slice.index_mut inst.base s i)


/-! ## `expect` (this tree's portable `Ct/ModelBuild.lean`, unchanged) -/

/-- `r.expect(msg)`: panics on `Err`; whether `r` is `Ok` is recorded as a branch. -/
abbrev core.result.Result.expect {T E : Type} (inst : Aeneas.Std.core.fmt.Debug E)
    (r : Aeneas.Std.core.result.Result T E) (msg : Aeneas.Std.Str) : Ct.Leak T :=
  Leak.prim [.branch (match r with | .Ok _ => true | .Err _ => false)]
    (Aeneas.Std.core.result.Result.expect inst r msg)

/-- `o.expect(msg)`: panics on `None`; whether `o` is `Some` is recorded as a branch. -/
abbrev core.option.Option.expect {T : Type} (o : Option T) (msg : Aeneas.Std.Str) : Ct.Leak T :=
  Leak.prim [.branch o.isSome] (Aeneas.Std.core.option.Option.expect o msg)

abbrev core.option.Option.expect_mut {T : Type} (o : Option T) (msg : Aeneas.Std.Str) :
    Ct.Leak (T × (T → Option T)) :=
  Leak.prim [.branch o.isSome] (Aeneas.Std.core.option.Option.expect_mut o msg)

/-! ## The SHA-512 wrappers (`sha512::hw::arm`) -/

/-- The vector type of the SHA-512 wrappers. -/
abbrev V2 := core.core_arch.arm_shared.neon.uint64x2_t

abbrev sha512.hw.arm.available : Ct.Leak Bool :=
  Leak.prim [] slhdsa.sha512.hw.arm.available

abbrev sha512.hw.arm.add (a b : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.add a b)

abbrev sha512.hw.arm.ext1 (a b : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.ext1 a b)

abbrev sha512.hw.arm.sha512h (a b c : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.sha512h a b c)

abbrev sha512.hw.arm.sha512h2 (a b c : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.sha512h2 a b c)

abbrev sha512.hw.arm.sha512su0 (a b : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.sha512su0 a b)

abbrev sha512.hw.arm.sha512su1 (a b c : V2) : Ct.Leak V2 :=
  Leak.prim [] (slhdsa.sha512.hw.arm.sha512su1 a b c)

/-- Writes an array of its own (fixed positions): no event. -/
abbrev sha512.hw.arm.store_words (a b : V2) : Ct.Leak (Aeneas.Std.Array U64 4#usize) :=
  Leak.prim [] (slhdsa.sha512.hw.arm.store_words a b)

abbrev sha512.hw.arm.load_words (w : Aeneas.Std.Slice U64) (at' : Usize) : Ct.Leak V2 :=
  Leak.prim [.range at'.val (at'.val + 2) w.length] (slhdsa.sha512.hw.arm.load_words w at')

abbrev sha512.hw.arm.load_be (b : Aeneas.Std.Slice U8) (at' : Usize) : Ct.Leak V2 :=
  Leak.prim [.range at'.val (at'.val + 16) b.length] (slhdsa.sha512.hw.arm.load_be b at')


/-- Leak-valued mirrors of the 6 `family` trait dictionaries (no events of their own;
every call goes through a method that is itself instrumented). -/
structure family.Family (Self : Type _) (Self_Seed : Type _) (N : Std.Usize) where
  seed_ctx : Aeneas.Std.Array Std.U8 N → Ct.Leak Self_Seed
  thash_pair : Self_Seed → slhdsa.address.Adrs → Aeneas.Std.Array Std.U8 N →
    Aeneas.Std.Array Std.U8 N → Ct.Leak (Aeneas.Std.Array Std.U8 N)
  wots_pk_gen : Aeneas.Std.Array Std.U8 N → Self_Seed → slhdsa.address.Adrs →
    Ct.Leak (Aeneas.Std.Array Std.U8 N)
  wots_sign : Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N → Self_Seed →
    slhdsa.address.Adrs → Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)
  wots_pk_from_sig : Aeneas.Std.Slice Std.U8 → Aeneas.Std.Array Std.U8 N → Self_Seed →
    slhdsa.address.Adrs → Ct.Leak (Aeneas.Std.Array Std.U8 N)
  fors_sign : slhdsa.params.Params → Aeneas.Std.Slice Std.U8 → Aeneas.Std.Array Std.U8 N →
    Self_Seed → slhdsa.address.Adrs → Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)
  fors_pk_from_sig : slhdsa.params.Params → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Slice Std.U8 → Self_Seed → slhdsa.address.Adrs →
    Ct.Leak (Aeneas.Std.Array Std.U8 N)
  prf_msg : Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N →
    Aeneas.Std.Slice Std.U8 → Ct.Leak (Aeneas.Std.Array Std.U8 N)
  h_msg : slhdsa.params.Params → Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N →
    Aeneas.Std.Array Std.U8 N → Aeneas.Std.Slice Std.U8 →
    Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)

def family.Family.erase {Self Self_Seed : Type _} {N : Std.Usize}
    (inst : family.Family Self Self_Seed N) : slhdsa.family.Family Self Self_Seed N :=
  { seed_ctx := fun a => (inst.seed_ctx a).erase
    thash_pair := fun a b c d => (inst.thash_pair a b c d).erase
    wots_pk_gen := fun a b c => (inst.wots_pk_gen a b c).erase
    wots_sign := fun a b c d => (inst.wots_sign a b c d).erase
    wots_pk_from_sig := fun a b c d => (inst.wots_pk_from_sig a b c d).erase
    fors_sign := fun a b c d e => (inst.fors_sign a b c d e).erase
    fors_pk_from_sig := fun a b c d e => (inst.fors_pk_from_sig a b c d e).erase
    prf_msg := fun a b c => (inst.prf_msg a b c).erase
    h_msg := fun a b c d e => (inst.h_msg a b c d e).erase }

structure family.XmssNode (Self : Type _) (Self_Clause0_Seed : Type _) (N : Std.Usize) where
  FamilyInst : family.Family Self Self_Clause0_Seed N
  xmss_node : Aeneas.Std.Array Std.U8 N → Std.U32 → Std.U32 → Self_Clause0_Seed →
    slhdsa.address.Adrs → Ct.Leak (Aeneas.Std.Array Std.U8 N)

def family.XmssNode.erase {Self Self_Seed : Type _} {N : Std.Usize}
    (inst : family.XmssNode Self Self_Seed N) : slhdsa.family.XmssNode Self Self_Seed N :=
  { FamilyInst := inst.FamilyInst.erase
    xmss_node := fun a b c d e => (inst.xmss_node a b c d e).erase }

structure family.XmssOps (Self : Type _) (Self_Seed : Type _) (N : Std.Usize) where
  xmss_sign : slhdsa.params.Params → Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N →
    Std.U32 → Self_Seed → slhdsa.address.Adrs → Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)
  xmss_pk_from_sig : slhdsa.params.Params → Std.U32 → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Array Std.U8 N → Self_Seed → slhdsa.address.Adrs →
    Ct.Leak (Aeneas.Std.Array Std.U8 N)

def family.XmssOps.erase {Self Self_Seed : Type _} {N : Std.Usize}
    (inst : family.XmssOps Self Self_Seed N) : slhdsa.family.XmssOps Self Self_Seed N :=
  { xmss_sign := fun a b c d e f => (inst.xmss_sign a b c d e f).erase
    xmss_pk_from_sig := fun a b c d e f => (inst.xmss_pk_from_sig a b c d e f).erase }

structure family.HtOps (Self : Type _) (Self_Clause0_Seed : Type _) (N : Std.Usize) where
  FamilyInst : family.Family Self Self_Clause0_Seed N
  ht_sign : slhdsa.params.Params → Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N →
    Self_Clause0_Seed → Std.U64 → Std.U32 → Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)
  ht_verify : slhdsa.params.Params → Aeneas.Std.Array Std.U8 N → Aeneas.Std.Slice Std.U8 →
    Self_Clause0_Seed → Std.U64 → Std.U32 → Aeneas.Std.Array Std.U8 N → Ct.Leak Bool

def family.HtOps.erase {Self Self_Seed : Type _} {N : Std.Usize}
    (inst : family.HtOps Self Self_Seed N) : slhdsa.family.HtOps Self Self_Seed N :=
  { FamilyInst := inst.FamilyInst.erase
    ht_sign := fun a b c d e f => (inst.ht_sign a b c d e f).erase
    ht_verify := fun a b c d e f g => (inst.ht_verify a b c d e f g).erase }

structure family.SlhInternalOps (Self : Type _) (N : Std.Usize) where
  slh_keygen_internal : slhdsa.params.Params → Aeneas.Std.Array Std.U8 N →
    Aeneas.Std.Array Std.U8 N → Aeneas.Std.Array Std.U8 N → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Slice Std.U8 → Ct.Leak ((Aeneas.Std.Slice Std.U8) × (Aeneas.Std.Slice Std.U8))
  slh_sign_internal : slhdsa.params.Params → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Slice Std.U8 → Aeneas.Std.Array Std.U8 N →
    Ct.Leak (Aeneas.Std.alloc.vec.Vec Std.U8)
  slh_verify_internal : slhdsa.params.Params → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Slice Std.U8 → Aeneas.Std.Slice Std.U8 → Ct.Leak Bool

def family.SlhInternalOps.erase {Self : Type _} {N : Std.Usize}
    (inst : family.SlhInternalOps Self N) : slhdsa.family.SlhInternalOps Self N :=
  { slh_keygen_internal := fun a b c d e f => (inst.slh_keygen_internal a b c d e f).erase
    slh_sign_internal := fun a b c d => (inst.slh_sign_internal a b c d).erase
    slh_verify_internal := fun a b c d => (inst.slh_verify_internal a b c d).erase }

structure family.SlhPublicOps (Self : Type _) (N : Std.Usize) where
  SlhInternalOpsInst : family.SlhInternalOps Self N
  slh_verify : slhdsa.params.Params → Aeneas.Std.Slice Std.U8 → Aeneas.Std.Slice Std.U8 →
    Aeneas.Std.Slice Std.U8 → Aeneas.Std.Slice Std.U8 → Ct.Leak Bool

def family.SlhPublicOps.erase {Self : Type _} {N : Std.Usize}
    (inst : family.SlhPublicOps Self N) : slhdsa.family.SlhPublicOps Self N :=
  { SlhInternalOpsInst := inst.SlhInternalOpsInst.erase
    slh_verify := fun a b c d e => (inst.slh_verify a b c d e).erase }

abbrev core.option.OptionShared0T.copied {T : Type _}
    (_inst : Aeneas.Std.core.marker.Copy T) (o : Option T) : Ct.Leak (Option T) :=
  Leak.prim [] (Aeneas.Std.core.option.OptionShared0T.copied _inst o)


structure params.ParameterSet (Self Self_Sk Self_Pk Self_Seed Self_Rand : Type _) where
  PARAMS : Ct.Leak slhdsa.params.Params
  N : Ct.Leak Std.Usize
  PK_BYTES : Ct.Leak Std.Usize
  SK_BYTES : Ct.Leak Std.Usize
  SEED_BYTES : Ct.Leak Std.Usize
  SIG_BYTES : Ct.Leak Std.Usize
  PKCS8_BYTES : Ct.Leak Std.Usize
  SPKI_BYTES : Ct.Leak Std.Usize
  sealedSealedInst : slhdsa.params.sealed.Sealed Self


def params.ParameterSet.erase {Self Self_Sk Self_Pk Self_Seed Self_Rand : Type _}
    (inst : params.ParameterSet Self Self_Sk Self_Pk Self_Seed Self_Rand) :
    slhdsa.params.ParameterSet Self Self_Sk Self_Pk Self_Seed Self_Rand :=
  { PARAMS := inst.PARAMS.erase
    N := inst.N.erase
    PK_BYTES := inst.PK_BYTES.erase
    SK_BYTES := inst.SK_BYTES.erase
    SEED_BYTES := inst.SEED_BYTES.erase
    SIG_BYTES := inst.SIG_BYTES.erase
    PKCS8_BYTES := inst.PKCS8_BYTES.erase
    SPKI_BYTES := inst.SPKI_BYTES.erase
    sealedSealedInst := inst.sealedSealedInst }

end slhdsa_leak

namespace Ct.Build

/-- The instrumented primitives of this build beyond those of `Ct/Model.lean`. -/
def modelConsts : List Lean.Name := [
  ``slhdsa_leak.sha256.hw.arm.available,
  ``slhdsa_leak.sha256.hw.arm.zero, ``slhdsa_leak.sha256.hw.arm.pair,
  ``slhdsa_leak.sha256.hw.arm.add, ``slhdsa_leak.sha256.hw.arm.or,
  ``slhdsa_leak.sha256.hw.arm.and, ``slhdsa_leak.sha256.hw.arm.shr16,
  ``slhdsa_leak.sha256.hw.arm.shl16, ``slhdsa_leak.sha256.hw.arm.ext2,
  ``slhdsa_leak.sha256.hw.arm.ext3, ``slhdsa_leak.sha256.hw.arm.sha256h,
  ``slhdsa_leak.sha256.hw.arm.sha256h2, ``slhdsa_leak.sha256.hw.arm.sha256su0,
  ``slhdsa_leak.sha256.hw.arm.sha256su1, ``slhdsa_leak.sha256.hw.arm.store_words,
  ``slhdsa_leak.sha256.hw.arm.load_words, ``slhdsa_leak.sha256.hw.arm.load_be,
  ``slhdsa_leak.sha256.hw.arm.store_be,
  ``slhdsa_leak.core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone,
  ``slhdsa_leak.massert,
  ``slhdsa_leak.core.slice.index.Slice.index_mut,
  ``slhdsa_leak.core.result.Result.expect, ``slhdsa_leak.core.option.Option.expect, ``slhdsa_leak.core.option.Option.expect_mut,
  ``slhdsa_leak.sha512.hw.arm.available, ``slhdsa_leak.sha512.hw.arm.add,
  ``slhdsa_leak.sha512.hw.arm.ext1, ``slhdsa_leak.sha512.hw.arm.sha512h,
  ``slhdsa_leak.sha512.hw.arm.sha512h2, ``slhdsa_leak.sha512.hw.arm.sha512su0,
  ``slhdsa_leak.sha512.hw.arm.sha512su1, ``slhdsa_leak.sha512.hw.arm.store_words,
  ``slhdsa_leak.sha512.hw.arm.load_words, ``slhdsa_leak.sha512.hw.arm.load_be

  , ``slhdsa_leak.core.option.OptionShared0T.copied
  , ``slhdsa_leak.family.Family, ``slhdsa_leak.family.Family.mk
  , ``slhdsa_leak.family.Family.seed_ctx, ``slhdsa_leak.family.Family.thash_pair
  , ``slhdsa_leak.family.Family.wots_pk_gen, ``slhdsa_leak.family.Family.wots_sign
  , ``slhdsa_leak.family.Family.wots_pk_from_sig, ``slhdsa_leak.family.Family.fors_sign
  , ``slhdsa_leak.family.Family.fors_pk_from_sig, ``slhdsa_leak.family.Family.prf_msg
  , ``slhdsa_leak.family.Family.h_msg
  , ``slhdsa_leak.family.XmssNode, ``slhdsa_leak.family.XmssNode.mk
  , ``slhdsa_leak.family.XmssNode.FamilyInst, ``slhdsa_leak.family.XmssNode.xmss_node
  , ``slhdsa_leak.family.XmssOps, ``slhdsa_leak.family.XmssOps.mk
  , ``slhdsa_leak.family.XmssOps.xmss_sign, ``slhdsa_leak.family.XmssOps.xmss_pk_from_sig
  , ``slhdsa_leak.family.HtOps, ``slhdsa_leak.family.HtOps.mk
  , ``slhdsa_leak.family.HtOps.FamilyInst, ``slhdsa_leak.family.HtOps.ht_sign
  , ``slhdsa_leak.family.HtOps.ht_verify
  , ``slhdsa_leak.family.SlhInternalOps, ``slhdsa_leak.family.SlhInternalOps.mk
  , ``slhdsa_leak.family.SlhInternalOps.slh_keygen_internal
  , ``slhdsa_leak.family.SlhInternalOps.slh_sign_internal
  , ``slhdsa_leak.family.SlhInternalOps.slh_verify_internal
  , ``slhdsa_leak.family.SlhPublicOps, ``slhdsa_leak.family.SlhPublicOps.mk
  , ``slhdsa_leak.family.SlhPublicOps.SlhInternalOpsInst
  , ``slhdsa_leak.family.SlhPublicOps.slh_verify
  , ``slhdsa_leak.params.ParameterSet, ``slhdsa_leak.params.ParameterSet.mk
  , ``slhdsa_leak.params.ParameterSet.PARAMS, ``slhdsa_leak.params.ParameterSet.N
  , ``slhdsa_leak.params.ParameterSet.PK_BYTES, ``slhdsa_leak.params.ParameterSet.SK_BYTES
  , ``slhdsa_leak.params.ParameterSet.SEED_BYTES, ``slhdsa_leak.params.ParameterSet.SIG_BYTES
  , ``slhdsa_leak.params.ParameterSet.PKCS8_BYTES, ``slhdsa_leak.params.ParameterSet.SPKI_BYTES
  , ``slhdsa_leak.params.ParameterSet.sealedSealedInst
]

end Ct.Build
