import Slhdsa.Types
import Ct.Model

/-!
# The leakage model, build-specific part: the six-set crate, portable build

`Ct/Model.lean` (the single-set tree's table, unchanged) covers every primitive of this
translation but one: `core.slice.index.Slice.index_mut`, a mutable sub-slice of a *slice*
(`&mut blocks[a..b]` where `blocks` is itself a slice; the single-set tree only borrows sub-slices
of arrays mutably). It is instrumented exactly like its read-only counterpart
`core.slice.index.Slice.index` of `Ct/Model.lean`: the dictionary's event, i.e. for a range
`range r.start r.end s.length`.

| text                                        | event emitted                          |
|---------------------------------------------|----------------------------------------|
| `core.slice.index.Slice.index_mut inst s r` | `inst`'s event on `s` (`range`/`index`)|
| `massert c` (Aeneas's `assert!`)            | `branch (decide c)`                    |
| `core.result.Result.expect inst r msg`      | `branch` (whether `r` is `Ok`)         |
| `core.option.Option.expect o msg`           | `branch o.isSome`                      |

`massert` (added 2026-11-22, for the `assert!`s of `rust/src/adapter.rs`, which check the
lengths of a randomizer and of seeds) is the entry of the `hw-sha2` build's model
(`../lean-hw/Ct/ModelBuild.lean`, from the single-set tree), unchanged: an `if` that panics,
recorded as a branch.

`Result::expect` and `Option::expect` (added for the api-hardening branch, which replaced
`unwrap_or` fallbacks by `expect` where a precondition makes the failure unreachable) are
recorded the same way: a match that panics on `Err`/`None`, whose outcome is a branch event.
-/

open Aeneas Aeneas.Std

namespace slhdsa_leak

open Ct

abbrev core.slice.index.Slice.index_mut {T I Output : Type _}
    (inst : LSliceIndex I (Aeneas.Std.Slice T) Output) (s : Aeneas.Std.Slice T) (i : I) :
    Ct.Leak (Output × (Output → Aeneas.Std.Slice T)) :=
  Leak.prim (inst.ev i s) (Aeneas.Std.core.slice.index.Slice.index_mut inst.base s i)

/-- `assert!(c)`: an `if` that panics; the outcome is recorded as a branch. -/
abbrev massert (c : Prop) [Decidable c] : Ct.Leak Unit :=
  Leak.prim [.branch (decide c)] (Aeneas.Std.massert c)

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
def modelConsts : List Lean.Name :=
  [``slhdsa_leak.core.slice.index.Slice.index_mut, ``slhdsa_leak.massert,
   ``slhdsa_leak.core.result.Result.expect, ``slhdsa_leak.core.option.Option.expect, ``slhdsa_leak.core.option.Option.expect_mut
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
