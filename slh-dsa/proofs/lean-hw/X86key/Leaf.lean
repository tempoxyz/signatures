import X86key.Funs
import Wotsapi.Fallback
import Xmssroot.Top
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Key
open X86KeyRust (wideSeed wideAddr)
open Wots.Wide

private theorem bindRight {α β : Type} (r : Result α) {f g : α → Result β}
    (h : ∀ x, f x = g x) : Std.bind r f = Std.bind r g := by rw [funext h]
def addr (a : X86KeyRust.address.Adrs) := coreAddress (wideAddr a)
def seedOf {N} (s : X86KeyRust.hash.Seed N) := coreSeed (wideSeed s)
def paramsOf (p : X86KeyRust.params.Params) : params.Params := ⟨p.n,p.h,p.d,p.hp,p.a,p.k,p.m⟩

private theorem short_block_eq (a : X86KeyRust.address.Adrs) (m : Slice U8) :
    X86KeyRust.hash.short_block a m = hash.short_block (addr a) m := by
  have hc : X86KeyRust.address.Adrs.compress a = address.Adrs.compress (addr a) := rfl
  have hb : ∀ x, X86KeyRust.hash.bit_len x = hash.bit_len x := fun _ => rfl
  unfold X86KeyRust.hash.short_block hash.short_block X86KeyRust.util.copy_at X86KeyRust.util.set_byte
  simp only [core.option.Option.expect_mut, hc, hb, Std.bind_assoc]
  apply bindRight; rintro ⟨s, ib⟩
  apply bindRight; intro a1
  apply bindRight; intro s1
  apply bindRight; intro s2
  apply bindRight; rintro ⟨s3, tsmb⟩
  apply bindRight; intro i
  apply bindRight; rintro ⟨o, gmb⟩
  cases o with
  | none => simp
  | some v =>
    simp [Std.bind_assoc]
    apply bindRight; intro s5
    apply bindRight; rintro ⟨s7, tsmb1⟩
    apply bindRight; intro i1
    apply bindRight; rintro ⟨o2, gmb1⟩
    cases o2 with
    | none => simp
    | some v2 =>
      simp [Std.bind_assoc]

theorem sk_eq {N} (sk : Array U8 N) (seed : X86KeyRust.hash.Seed N) (a : X86KeyRust.address.Adrs) :
    X86KeyRust.wots.sk_blocks sk seed a = wots.sk_blocks sk (seedOf seed) (addr a) := by
  have loopEq (b : X86KeyRust.address.Adrs) (len : Usize) :
      X86KeyRust.wots.sk_blocks_loop0 sk len b = wots.sk_blocks_loop0 sk len (addr b) := by
    funext arr i
    unfold X86KeyRust.wots.sk_blocks_loop0 wots.sk_blocks_loop0
    congr 1
    funext ⟨blocks,k⟩
    unfold X86KeyRust.wots.sk_blocks_loop0.body wots.sk_blocks_loop0.body
    simp only [X86KeyRust.address.Adrs.with_word2,address.Adrs.with_word2,lift,bind_tc_eq,bind_ok]
    split
    · simp only [short_block_eq]; rfl
    · rfl
  unfold X86KeyRust.wots.sk_blocks wots.sk_blocks
  simp only [X86KeyRust.address.Adrs.with_type,X86KeyRust.address.Adrs.with_keypair,address.Adrs.with_type,
    address.Adrs.with_keypair,bind_ok,loopEq,X86KeyRust.hash.chain_blocks,X86KeyRust.backend.chain_blocks,X86KeyRust.sha256.x86.chain_blocks,Wots.Api.chain_eq]
  with_unfolding_all rfl

theorem leaf_eq {N} (width : NOk N) (sk : Array U8 N) (seed : X86KeyRust.hash.Seed N)
    (a : X86KeyRust.address.Adrs) :
    X86KeyRust.wots.wots_pk_gen sk seed a = wots.wots_pk_gen sk (seedOf seed) (addr a) := by
  have hn := width.le32
  obtain ⟨twice,e1,h1⟩ := spec_imp_exists (Usize.mul_spec (x:=2#usize) (y:=N) (by scalar_tac))
  obtain ⟨L,e2,h2⟩ := spec_imp_exists (Usize.add_spec (x:=twice) (y:=3#usize) (by scalar_tac))
  have count : L.val = 2*N.val+3 := by rw [h2,h1]; rfl
  have getAll (arr : Array (Array U8 64#usize) 67#usize) :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice (Array U8 64#usize)) arr.to_slice ⟨0#usize, L⟩ =
        ok (some (Slice.from (arr.to_slice.val.slice (0#usize).val L.val) (by scalar_tac))) :=
    slice_get_range_some _ _ _ (by rw [UScalar.le_equiv]; simp) (by simp [Slice.length]; omega)
  have thashAll (A : X86KeyRust.address.Adrs) (arr : Array (Array U8 64#usize) 67#usize) (h) :
      X86KeyRust.hash.thash_values seed A (Slice.from (arr.to_slice.val.slice (0#usize).val L.val) h) =
        hash.thash_values (seedOf seed) (addr A) (Slice.from (arr.to_slice.val.slice (0#usize).val L.val) h) :=
    thash_eq (wideSeed seed) (wideAddr A) _ width (by simp [Slice.length, List.slice, count]; omega)
  unfold X86KeyRust.wots.wots_pk_gen wots.wots_pk_gen
  simp only [X86KeyRust.backend.sha2_wots_pk_gen,sk_eq,X86KeyRust.hash.chain_blocks,X86KeyRust.backend.chain_blocks,X86KeyRust.sha256.x86.chain_blocks,Wots.Api.chain_eq,X86KeyRust.address.Adrs.with_type,
    X86KeyRust.address.Adrs.with_keypair,address.Adrs.with_type,address.Adrs.with_keypair,bind_ok,lift,
    X86KeyRust.params.LEN2,params.LEN2,Array.to_slice_mut,uncurry,e1,e2]
  apply bindRight
  intro blocks
  rw [slice_get_mut_range_some _ _ _ (by rw [UScalar.le_equiv]; simp) (by simp [Slice.length]; omega)]
  simp only [bind_ok,uncurry,Std.bind_assoc,core.option.Option.expect_mut,core.option.Option.expect,ofOption,getAll,thashAll]
  with_unfolding_all rfl

end slhdsa.X86.Key
