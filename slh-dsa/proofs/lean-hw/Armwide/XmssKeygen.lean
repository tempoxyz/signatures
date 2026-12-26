import Armwide.XmssNode
import Slhdsa.Proofs.Slh
import Cachepath.BuilderSha2
open Aeneas Aeneas.Std Result
namespace slhdsa.Armwide.XmssLeaves.Generate
open Keygen Public.Dispatcher
noncomputable section
section
variable [Cpu] [Features]

abbrev xmss.xmss_node {N : Usize} := @Node.xmss.xmss_node _ _ N

def slh.slh_keygen_internal
  {N : Std.Usize} (p : params.Params) (sk_seed : Array Std.U8 N)
  (sk_prf : Array Std.U8 N) (pk_seed : Array Std.U8 N) (sk : Slice Std.U8)
  (pk : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let a ← address.Adrs.new
  let o ← lift (U32.checked_sub p.d 1#u32)
  let i ←
    core.option.Option.expect o (toStr "FIPS 205 sets have d >= 1")
  let adrs ← address.Adrs.with_layer a i
  let seed ← hash.seed_ctx pk_seed
  let pk_root ← xmss.xmss_node sk_seed 0#u32 p.hp seed adrs
  let sk1 ← util.set_block sk 0#usize sk_seed
  let sk2 ← util.set_block sk1 1#usize sk_prf
  let sk3 ← util.set_block sk2 2#usize pk_seed
  let sk4 ← util.set_block sk3 3#usize pk_root
  let pk1 ← util.set_block pk 0#usize pk_seed
  let pk2 ← util.set_block pk1 1#usize pk_root
  ok (sk4, pk2)
end

theorem keygen_eq_scalar [Cpu] [Features] {N : Usize} (p : params.Params) (hp : PN p N)
    (skSeed skPrf pkSeed : Array U8 N) (sk pk : Slice U8) :
    slh.slh_keygen_internal p skSeed skPrf pkSeed sk pk =
      slhdsa.slh.slh_keygen_internal p skSeed skPrf pkSeed sk pk := by
  have hd := hp.valid.d_ge
  change 2≤p.d.val at hd
  obtain ⟨seed,hs,_,valid⟩ := spec_imp_exists (seed_ctx_spec hp.nok pkSeed)
  have cap : 2^p.hp.val≤512 := Nat.pow_le_pow_right (by decide) hp.valid.hp_le
  obtain ⟨o,ho,r,hr,-⟩ := spec_imp_exists (lift_u32_checked_sub_spec p.d 1#u32 (by scalar_tac))
  unfold slh.slh_keygen_internal slhdsa.slh.slh_keygen_internal slhdsa.slh.slh_keygen_internal_with
  simp only [address.Adrs.new,address.Adrs.with_layer,ho,hr,core.option.Option.expect,Result.ofOption,hs,bind_ok,xmss.xmss_node,family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN,family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN.xmss_node,family.Sha2.Insts.SlhdsaFamilyFamilySeedN,family.Sha2.Insts.SlhdsaFamilyFamilySeedN.seed_ctx]
  rw [Node.node_eq_scalar p hp skSeed seed valid _ 0#u32 p.hp (by simp;omega)]

theorem keygen_fips [Cpu] [Features] {N : Usize} (p : params.Params) (hp : PN p N)
    (skSeed skPrf pkSeed : Array U8 N) (sk pk : Slice U8)
    (skLen : sk.length=4*N.val) (pkLen : pk.length=2*N.val) :
    slh.slh_keygen_internal p skSeed skPrf pkSeed sk pk ⦃ r =>
      (slhdsa.bytes r.1.val,slhdsa.bytes r.2.val) =
        Spec.slhKeygenInternal (paramsS p) (slhdsa.bytes skSeed.val) (slhdsa.bytes skPrf.val) (slhdsa.bytes pkSeed.val)
        ∧ r.1.length=4*N.val ∧ r.2.length=2*N.val ⦄ := by
  rw [keygen_eq_scalar p hp]
  exact slhdsa.slh_keygen_internal_spec p hp skSeed skPrf pkSeed sk pk skLen pkLen

end
end slhdsa.Armwide.XmssLeaves.Generate
