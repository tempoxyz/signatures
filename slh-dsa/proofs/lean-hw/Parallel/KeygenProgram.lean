import Parallel.KeygenTickets
import Armwide.XmssKeygen
import Slhdsa.Proofs.ShakeSlh
open Aeneas Aeneas.Std Result

namespace slhdsa.ParallelKeygenHost
noncomputable section

class Engine (S : Usize → Type) where
  node {N : Usize} : Array U8 N → U32 → U32 → S N → address.Adrs → Result (Array U8 N)
  seedCtx {N : Usize} : Array U8 N → Result (S N)
  seedBytes {N : Usize} : S N → Spec.Bytes

abbrev ShakeSeed (N : Usize) := Array U8 N

def core.option.Option.unwrap_or_else {T F : Type _} (inst : core.ops.function.FnOnce F Unit T)
    (o : Option T) (f : F) : Result T := match o with
  | some x => ok x
  | none => inst.call_once f ()

def pack {N : Usize} (b : Spec.Bytes) : Result (Array U8 N) :=
  let list := b.map (fun x => (⟨x⟩ : U8))
  if h : list.length=N.val then ok (Array.from list h) else fail .panic

def word (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩

def computed {S} (e : Engine S) {N : Usize} (sk : Array U8 N) (s : S N)
    (a : address.Adrs) (h i : Nat) : Spec.Bytes := by
  classical
  exact if answer : ∃ v, e.node sk (word i) (word h) s a=ok v then bytes answer.choose.val else []

/-- Values returned by ensure_workers and the caller's attempt to claim the pool. -/
structure PoolOutcome where
  spawned : Nat
  claimed : Bool

def participants (pool : PoolOutcome) (limit : Nat) :=
  if pool.claimed then 1 + min (limit-1) pool.spawned else 1

def worker {S} (e : Engine S) {N : Usize} (P : Spec.Params) (x86 : Bool) (threads : Nat) (pool : PoolOutcome)
    (sk : Array U8 N) (s : S N) (a : address.Adrs) : Result (Option (Array U8 N)) :=
  if threads<2 ∨ P.hp<3 then ok none else do
    let sub := ParallelKeygen.subHeight x86 P.hp
    let n := ParallelKeygen.count x86 P.hp
    let st := ParallelKeygen.finished n (participants pool (min threads n)) (computed e sk s a sub)
    let root ← pack (ParallelKeygen.result P (e.seedBytes s) (adrsS a) sub st.val)
    ok (some root)

namespace S2
variable [e : Engine hash.Seed]
abbrev hash.seed_ctx {N : Usize} := @e.seedCtx N
abbrev xmss.xmss_node {N : Usize} := @e.node N
def slh.slh_keygen_internal.closure (N : Std.Usize) :=
  Array Std.U8 N × params.Params × hash.Seed N × address.Adrs
def
  slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N.call_once
  {N : Std.Usize} (c : slh.slh_keygen_internal.closure N) (_ : Unit) :
  Result (Array Std.U8 N)
  := do
  let (a, p, s, a1) := c
  xmss.xmss_node a 0#u32 p.hp s a1
@[reducible]
def slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N (N
  : Std.Usize) : core.ops.function.FnOnce (slh.slh_keygen_internal.closure N)
  Unit (Array Std.U8 N) := {
  call_once :=
    slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N.call_once
}

class Host where
  x86 : Bool
  threads : Nat
  pool : PoolOutcome

abbrev slh.parallel.keygen [Host] {N : Usize} (p : params.Params) :=
  @worker _ e N (paramsS p) Host.x86 Host.threads Host.pool

variable [Host]
def slh.slh_keygen_internal
  {N : Std.Usize} (p : params.Params) (sk_seed : Array Std.U8 N)
  (sk_prf : Array Std.U8 N) (pk_seed : Array Std.U8 N) (sk : Slice Std.U8)
  (pk : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let a ← address.Adrs.new
  let o ← lift (U32.checked_sub p.d 1#u32)
  let i ← core.option.Option.expect o (toStr "FIPS 205 sets have d >= 1")
  let adrs ← address.Adrs.with_layer a i
  let seed ← hash.seed_ctx pk_seed
  let o1 ← slh.parallel.keygen p sk_seed seed adrs
  let pk_root ←
    core.option.Option.unwrap_or_else
      (slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N
      N) o1 (sk_seed, p, seed, adrs)
  let sk1 ← util.set_block sk 0#usize sk_seed
  let sk2 ← util.set_block sk1 1#usize sk_prf
  let sk3 ← util.set_block sk2 2#usize pk_seed
  let sk4 ← util.set_block sk3 3#usize pk_root
  let pk1 ← util.set_block pk 0#usize pk_seed
  let pk2 ← util.set_block pk1 1#usize pk_root
  ok (sk4, pk2)
end S2

namespace Sh
variable [e : Engine ShakeSeed]
abbrev shake.hash.seed_ctx {N : Usize} := @e.seedCtx N
abbrev shake.xmss.xmss_node {N : Usize} := @e.node N
def shake.slh.slh_keygen_internal.closure (N : Std.Usize) :=
  Array Std.U8 N × params.Params × Array Std.U8 N × address.Adrs
def
  shake.slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N.call_once
  {N : Std.Usize} (c : shake.slh.slh_keygen_internal.closure N) (_ : Unit) :
  Result (Array Std.U8 N)
  := do
  let (a, p, a1, a2) := c
  shake.xmss.xmss_node a 0#u32 p.hp a1 a2
@[reducible]
def
  shake.slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N
  (N : Std.Usize) : core.ops.function.FnOnce
  (shake.slh.slh_keygen_internal.closure N) Unit (Array Std.U8 N) := {
  call_once :=
    shake.slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N.call_once
}

class Host where
  x86 : Bool
  threads : Nat
  pool : PoolOutcome

abbrev shake.slh.parallel.keygen [Host] {N : Usize} (p : params.Params) :=
  @worker _ e N (Shake.params p) Host.x86 Host.threads Host.pool

variable [Host]
def shake.slh.slh_keygen_internal
  {N : Std.Usize} (p : params.Params) (sk_seed : Array Std.U8 N)
  (sk_prf : Array Std.U8 N) (pk_seed : Array Std.U8 N) (sk : Slice Std.U8)
  (pk : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let a ← address.Adrs.new
  let o ← lift (U32.checked_sub p.d 1#u32)
  let i ← core.option.Option.expect o (toStr "FIPS 205 sets have d >= 1")
  let adrs ← address.Adrs.with_layer a i
  let seed ← shake.hash.seed_ctx pk_seed
  let o1 ← shake.slh.parallel.keygen p sk_seed seed adrs
  let pk_root ←
    core.option.Option.unwrap_or_else
      (shake.slh.slh_keygen_internal.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N
      N) o1 (sk_seed, p, seed, adrs)
  let sk1 ← util.set_block sk 0#usize sk_seed
  let sk2 ← util.set_block sk1 1#usize sk_prf
  let sk3 ← util.set_block sk2 2#usize pk_seed
  let sk4 ← util.set_block sk3 3#usize pk_root
  let pk1 ← util.set_block pk 0#usize pk_seed
  let pk2 ← util.set_block pk1 1#usize pk_root
  ok (sk4, pk2)
end Sh

end
end slhdsa.ParallelKeygenHost
