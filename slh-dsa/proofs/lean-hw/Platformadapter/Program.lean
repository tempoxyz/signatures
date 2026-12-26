import Slhdsa.Funs
import Segmentedapi.Public
open Aeneas Aeneas.Std Result
open slhdsa.SegmentedApi.Program (slh.message.sign slh.message.verify)
namespace slhdsa.PlatformAdapter

structure family.SlhInternalOps (Self : Type _) (N : Std.Usize) where
  slh_keygen_internal : params.Params → Array Std.U8 N → Array Std.U8 N →
    Array Std.U8 N → Slice Std.U8 → Slice Std.U8 → Result ((Slice Std.U8)
    × (Slice Std.U8))
  slh_sign_internal : params.Params → Slice Std.U8 → Slice Std.U8 → Array
    Std.U8 N → Result (alloc.vec.Vec Std.U8)
  slh_verify_internal : params.Params → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Result Bool
  slh_sign_fast : params.Params → Slice Std.U8 → Slice Std.U8 → Slice
    Std.U8 → Array Std.U8 N → Result (Option (alloc.vec.Vec Std.U8))
  slh_verify_fast : params.Params → Slice Std.U8 → Slice Std.U8 → Slice
    Std.U8 → Slice Std.U8 → Result (Option Bool)

structure family.SlhPublicOps (Self : Type _) (N : Std.Usize) where
  SlhInternalOpsInst : family.SlhInternalOps Self N
  slh_verify : params.Params → Slice Std.U8 → Slice Std.U8 → Slice Std.U8
    → Slice Std.U8 → Result Bool
  sign_into_fast : params.Params → Slice Std.U8 → Slice Std.U8 → Slice
    Std.U8 → Array Std.U8 N → Slice Std.U8 → Result ((Option Bool) ×
    (Slice Std.U8))

def family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_sign_fast
  {N : Std.Usize} (p : params.Params) (m : Slice Std.U8) (ctx : Slice Std.U8)
  (sk : Slice Std.U8) (addrnd : Array Std.U8 N) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len m
  if i >= 1024#usize
  then let v ← slh.message.sign p m ctx sk addrnd
       ok (some v)
  else ok none

def family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_verify_fast
  (N : Std.Usize) (p : params.Params) (m : Slice Std.U8) (sig : Slice Std.U8)
  (ctx : Slice Std.U8) (pk : Slice Std.U8) :
  Result (Option Bool)
  := do
  let i := Slice.len m
  if i >= 1024#usize
  then let b ← slh.message.verify N p m ctx sig pk
       ok (some b)
  else ok none

@[reducible]
def family.Sha2.Insts.SlhdsaFamilySlhInternalOps (N : Std.Usize) :
  family.SlhInternalOps family.Sha2 N := {
  slh_keygen_internal :=
    family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_keygen_internal
  slh_sign_internal :=
    family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_sign_internal
  slh_verify_internal :=
    family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_verify_internal N
  slh_sign_fast := family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_sign_fast
  slh_verify_fast :=
    family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_verify_fast N
}

def family.Sha2.Insts.SlhdsaFamilySlhPublicOps.sign_into_fast
  {N : Std.Usize} (p : params.Params) (m : Slice Std.U8) (ctx : Slice Std.U8)
  (sk : Slice Std.U8) (rand : Array Std.U8 N) (sig : Slice Std.U8) :
  Result ((Option Bool) × (Slice Std.U8))
  := do
  let i := Slice.len m
  if i >= 1024#usize
  then
    let o ← slh.slh_sign p m ctx sk rand
    match o with
    | none => ok (some false, sig)
    | some s =>
      let s1 := alloc.vec.Vec.deref s
      let sig1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 sig s1
      ok (some true, sig1)
  else ok (none, sig)

@[reducible]
def family.Sha2.Insts.SlhdsaFamilySlhPublicOps (N : Std.Usize) :
  family.SlhPublicOps family.Sha2 N := {
  SlhInternalOpsInst := family.Sha2.Insts.SlhdsaFamilySlhInternalOps N
  slh_verify := family.Sha2.Insts.SlhdsaFamilySlhPublicOps.slh_verify N
  sign_into_fast := family.Sha2.Insts.SlhdsaFamilySlhPublicOps.sign_into_fast
}

def adapter.sign_into_with
  {F : Type _} {N : Std.Usize} (familySlhPublicOpsInst : family.SlhPublicOps F
  N) (p : params.Params) (m : Slice Std.U8) (ctx : Slice Std.U8)
  (sk : Slice Std.U8) (addrnd : Option (Slice Std.U8)) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (false, sig)
  else
    let b ← adapter.sk_ok N p sk
    if b
    then
      let b1 ← adapter.addrnd_ok N addrnd
      if b1
      then
        let i1 := Slice.len sig
        let i2 ← params.Params.sig_bytes p
        if i1 != i2
        then ok (false, sig)
        else
          let rand ← adapter.randomizer N sk addrnd
          let (o, sig1) ←
            familySlhPublicOpsInst.sign_into_fast p m ctx sk rand sig
          match o with
          | none =>
            let mp ← slh.with_context m ctx
            let s := alloc.vec.Vec.deref mp
            let s1 ←
              familySlhPublicOpsInst.SlhInternalOpsInst.slh_sign_internal p s
                sk rand
            let s2 := alloc.vec.Vec.deref s1
            let sig2 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 sig1 s2
            ok (true, sig2)
          | some ok1 => ok (ok1, sig1)
      else ok (false, sig)
    else ok (false, sig)

def adapter.sign_into
  {N : Std.Usize} (paramsValidSecurityParamSecurityParamInst :
  params.ValidSecurityParam (params.SecurityParam N)) (p : params.Params)
  (m : Slice Std.U8) (ctx : Slice Std.U8) (sk : Slice Std.U8)
  (addrnd : Option (Slice Std.U8)) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  adapter.sign_into_with (family.Sha2.Insts.SlhdsaFamilySlhPublicOps N) p m ctx
    sk addrnd sig

end slhdsa.PlatformAdapter
