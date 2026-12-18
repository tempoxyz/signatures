import Armplatform.ForsProgram
import Armplatform.ForsTree
import Armplatform.ForsPath
import Armplatform.Replay
open Aeneas Aeneas.Std Result ControlFlow Error
open Lean Elab Command
namespace slhdsa.PlatformFors
def armTree := @tree .arm
def armTreeSpec := @tree_spec .arm
def armPath := @path .arm
def armPathSpec := @path_spec .arm
def x86Tree := @tree .x86
def x86TreeSpec := @tree_spec .x86
def x86Path := @path .x86
def x86PathSpec := @path_spec .x86
end slhdsa.PlatformFors

set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  for (dest,target) in [(`ArmForsReplay,"arm"), (`X86ForsReplay,"x86")] do
    let select := fun suffix => Name.str `slhdsa.PlatformFors (target ++ suffix)
    PlatformProof.replay dest [
      (`slhdsa.fors.fors_batch_loop2_loop1, select "Tree"),
      (`slhdsa.fors_batch_loop2_loop1_spec, select "TreeSpec"),
      (`slhdsa.fors.fors_pk_from_sig_loop1_loop1, select "Path"),
      (`slhdsa.fors_pk_from_sig_loop1_loop1_spec, select "PathSpec")]
      #[`slhdsa.fors_batch_loop2_spec, `slhdsa.fors_pk_from_sig_loop1_spec]

namespace slhdsa.PlatformFors

private theorem bindRight {α β : Type} (r : Result α) {f g : α → Result β}
    (h : ∀ a,f a = g a) : Std.bind r f = Std.bind r g := by rw [funext h]

private theorem logStride (logT : U32) (stride : Usize) (hst : stride.val = logT.val + 1) :
    (UScalar.ofNatCore (stride.val - 1) (by have := stride.hBounds; omega) : Usize) = UScalar.cast .Usize logT := by
  apply UScalar.eq_of_val_eq
  have fits : logT.val < 2 ^ System.Platform.numBits := by scalar_tac
  simp [hst, UScalar.cast_val_eq, Nat.mod_eq_of_lt fits]

theorem armTreeEq : @ArmForsReplay.slhdsa.fors.fors_batch_loop2 = @Program.fors.fors_batch_loop2 .arm := by
  funext N i z a a1 a2 i1 i2 i3 i4 i5 i6 blocks start stop vals lvl cnt
  unfold ArmForsReplay.slhdsa.fors.fors_batch_loop2 Program.fors.fors_batch_loop2
  congr 1
  funext q
  rcases q with ⟨b,s,e,v,l,c⟩
  change ArmForsReplay.slhdsa.fors.fors_batch_loop2.body i z a a1 a2 i1 i2 i3 i4 i5 i6 b s e v l c =
    Program.fors.fors_batch_loop2.body .arm i z a a1 a2 i1 i2 i3 i4 i5 i6 b s e v l c
  unfold ArmForsReplay.slhdsa.fors.fors_batch_loop2.body Program.fors.fors_batch_loop2.body
  split
  · split
    · rfl
    · simp only [armTree,tree,ne_eq,not_true_eq_false,ite_false,bind_tc_eq,Std.bind_assoc]
      apply bindRight; intro _; apply bindRight; intro _; repeat' (apply bindRight; intro x; rcases x with ⟨_,_⟩)
      rfl
  · rfl

theorem armPathEq {N : Usize} (sig : Slice U8) (a : Array U8 N) (a1 : Array U32 8#usize) (a2 : Array U64 8#usize)
    (adrs : address.Adrs) (logT : U32)
    (k stride : Usize) (hst : stride.val = logT.val + 1) (blocks : Array (Array U8 64#usize) 35#usize)
    (idx stop : Array U32 35#usize) (vals : Array (Array U8 N) 35#usize) (h : U32) :
    ArmForsReplay.slhdsa.fors.fors_pk_from_sig_loop1 sig a a1 a2 adrs logT k stride blocks idx stop vals h =
      Program.fors.fors_pk_from_sig_loop1 .arm sig a a1 a2 adrs logT k stride blocks idx stop vals h := by
  unfold ArmForsReplay.slhdsa.fors.fors_pk_from_sig_loop1 Program.fors.fors_pk_from_sig_loop1
  congr 1
  funext q
  rcases q with ⟨b,ix,e,v,l⟩
  change ArmForsReplay.slhdsa.fors.fors_pk_from_sig_loop1.body sig a a1 a2 adrs logT k stride b ix e v l =
    Program.fors.fors_pk_from_sig_loop1.body .arm sig a a1 a2 adrs logT k stride b ix e v l
  unfold ArmForsReplay.slhdsa.fors.fors_pk_from_sig_loop1.body Program.fors.fors_pk_from_sig_loop1.body
  split
  · split
    · rfl
    · simp only [armPath,path,ne_eq,not_true_eq_false,ite_false,logStride logT stride hst]
      rw [Std.bind_assoc, show lift (Array.to_slice_mut v) = ok (v.to_slice, v.from_slice) from rfl, bind_ok]
      apply bindRight; rintro ⟨o,g⟩
      cases o with
      | none => simp [core.option.Option.expect_mut]
      | some vs =>
        simp only [core.option.Option.expect_mut,bind_ok,lift,Array.to_slice_mut,address.Adrs.with_word2,Std.bind_assoc,uncurry]
        repeat' (apply bindRight; intro x; try (rcases x with ⟨_,_⟩))
        rfl
  · rfl

theorem x86TreeEq : @X86ForsReplay.slhdsa.fors.fors_batch_loop2 = @Program.fors.fors_batch_loop2 .x86 := by
  funext N i z a a1 a2 i1 i2 i3 i4 i5 i6 blocks start stop vals lvl cnt
  unfold X86ForsReplay.slhdsa.fors.fors_batch_loop2 Program.fors.fors_batch_loop2
  congr 1
  funext q
  rcases q with ⟨b,s,e,v,l,c⟩
  change X86ForsReplay.slhdsa.fors.fors_batch_loop2.body i z a a1 a2 i1 i2 i3 i4 i5 i6 b s e v l c =
    Program.fors.fors_batch_loop2.body .x86 i z a a1 a2 i1 i2 i3 i4 i5 i6 b s e v l c
  unfold X86ForsReplay.slhdsa.fors.fors_batch_loop2.body Program.fors.fors_batch_loop2.body
  split
  · split
    · rfl
    · simp only [x86Tree,tree,ne_eq,not_true_eq_false,ite_false,bind_tc_eq,Std.bind_assoc]
      apply bindRight; intro _; apply bindRight; intro _; repeat' (apply bindRight; intro x; rcases x with ⟨_,_⟩)
      rfl
  · rfl

theorem x86PathEq {N : Usize} (sig : Slice U8) (a : Array U8 N) (a1 : Array U32 8#usize) (a2 : Array U64 8#usize)
    (adrs : address.Adrs) (logT : U32)
    (k stride : Usize) (hst : stride.val = logT.val + 1) (blocks : Array (Array U8 64#usize) 35#usize)
    (idx stop : Array U32 35#usize) (vals : Array (Array U8 N) 35#usize) (h : U32) :
    X86ForsReplay.slhdsa.fors.fors_pk_from_sig_loop1 sig a a1 a2 adrs logT k stride blocks idx stop vals h =
      Program.fors.fors_pk_from_sig_loop1 .x86 sig a a1 a2 adrs logT k stride blocks idx stop vals h := by
  unfold X86ForsReplay.slhdsa.fors.fors_pk_from_sig_loop1 Program.fors.fors_pk_from_sig_loop1
  congr 1
  funext q
  rcases q with ⟨b,ix,e,v,l⟩
  change X86ForsReplay.slhdsa.fors.fors_pk_from_sig_loop1.body sig a a1 a2 adrs logT k stride b ix e v l =
    Program.fors.fors_pk_from_sig_loop1.body .x86 sig a a1 a2 adrs logT k stride b ix e v l
  unfold X86ForsReplay.slhdsa.fors.fors_pk_from_sig_loop1.body Program.fors.fors_pk_from_sig_loop1.body
  split
  · split
    · rfl
    · simp only [x86Path,path,ne_eq,not_true_eq_false,ite_false,logStride logT stride hst]
      rw [Std.bind_assoc, show lift (Array.to_slice_mut v) = ok (v.to_slice, v.from_slice) from rfl, bind_ok]
      apply bindRight; rintro ⟨o,g⟩
      cases o with
      | none => simp [core.option.Option.expect_mut]
      | some vs =>
        simp only [core.option.Option.expect_mut,bind_ok,lift,Array.to_slice_mut,address.Adrs.with_word2,Std.bind_assoc,uncurry]
        repeat' (apply bindRight; intro x; try (rcases x with ⟨_,_⟩))
        rfl
  · rfl
end slhdsa.PlatformFors

namespace slhdsa.PlatformFors
abbrev armTreeLoop := @Program.fors.fors_batch_loop2 .arm
abbrev x86TreeLoop := @Program.fors.fors_batch_loop2 .x86
abbrev armPathLoop := @Program.fors.fors_pk_from_sig_loop1 .arm
abbrev x86PathLoop := @Program.fors.fors_pk_from_sig_loop1 .x86

theorem armPathLoopSpec {N : Usize} (p : params.Params) (hp : PN p N) (sig : Slice U8)
    (seed : hash.Seed N) (hs : SeedOk seed)
    (adrs : address.Adrs) (k : Usize) (hk : k.val = p.k.val) (stride : Usize)
    (hst : stride.val = p.a.val + 1) (ind : List Nat)
    (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val)
    (blocks : Array (Array U8 64#usize) 35#usize) (idx «end» : Array U32 35#usize)
    (vals : Array (Array U8 N) 35#usize) (h : U32) (hh : h.val ≤ p.a.val)
    (hinv : ∀ t, t < k.val →
      bytes (vals.val[t]!).val =
        (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t h.val).1 ∧
      (idx.val[t]!).val =
        (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t h.val).2 ∧
      (idx.val[t]!).val = t * 2 ^ (p.a.val - h.val) + ind[t]! / 2 ^ h.val) :
    armPathLoop sig seed.pk_seed seed.state seed.state512 adrs p.a k stride blocks idx «end» vals h ⦃ r =>
      ∀ t, t < k.val →
        bytes (r.val[t]!).val =
          (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t p.a.val).1 ⦄ := by
  rw [armPathLoop, ← armPathEq sig seed.pk_seed seed.state seed.state512 adrs p.a k stride hst blocks idx «end» vals h]
  exact ArmForsReplay.slhdsa.fors_pk_from_sig_loop1_spec p hp sig seed hs adrs k hk stride hst ind hsig blocks idx «end» vals h hh hinv

theorem x86PathLoopSpec {N : Usize} (p : params.Params) (hp : PN p N) (sig : Slice U8)
    (seed : hash.Seed N) (hs : SeedOk seed)
    (adrs : address.Adrs) (k : Usize) (hk : k.val = p.k.val) (stride : Usize)
    (hst : stride.val = p.a.val + 1) (ind : List Nat)
    (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val)
    (blocks : Array (Array U8 64#usize) 35#usize) (idx «end» : Array U32 35#usize)
    (vals : Array (Array U8 N) 35#usize) (h : U32) (hh : h.val ≤ p.a.val)
    (hinv : ∀ t, t < k.val →
      bytes (vals.val[t]!).val =
        (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t h.val).1 ∧
      (idx.val[t]!).val =
        (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t h.val).2 ∧
      (idx.val[t]!).val = t * 2 ^ (p.a.val - h.val) + ind[t]! / 2 ^ h.val) :
    x86PathLoop sig seed.pk_seed seed.state seed.state512 adrs p.a k stride blocks idx «end» vals h ⦃ r =>
      ∀ t, t < k.val →
        bytes (r.val[t]!).val =
          (forsClimbAt (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS adrs) ind t p.a.val).1 ⦄ := by
  rw [x86PathLoop, ← x86PathEq sig seed.pk_seed seed.state seed.state512 adrs p.a k stride hst blocks idx «end» vals h]
  exact X86ForsReplay.slhdsa.fors_pk_from_sig_loop1_spec p hp sig seed hs adrs k hk stride hst ind hsig blocks idx «end» vals h hh hinv
end slhdsa.PlatformFors

run_cmd liftTermElabM do
  for (ns,target) in [(`ArmForsReplay,"arm"), (`X86ForsReplay,"x86")] do
    let label := fun suffix => Name.str `slhdsa.PlatformFors (target ++ "Tree" ++ suffix)
    PlatformProof.transport (ns ++ `slhdsa.fors_batch_loop2_spec)
      (ns ++ `slhdsa.fors.fors_batch_loop2) (label "Loop") (label "Eq") (label "LoopSpec")

#print axioms slhdsa.PlatformFors.armTreeLoopSpec
#print axioms slhdsa.PlatformFors.armPathLoopSpec
#print axioms slhdsa.PlatformFors.x86TreeLoopSpec
#print axioms slhdsa.PlatformFors.x86PathLoopSpec
