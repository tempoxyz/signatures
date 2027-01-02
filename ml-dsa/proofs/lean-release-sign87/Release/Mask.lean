import Release.Hashes
import Release.ZPolys
import Release.Pointwise
import MlDsaGateB.Codec
import MlDsaGateB.WitnessFastSponge

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.sampling MlDsaGateB.Codec
namespace MlRelease87.Signing
open DecodeStrict Wire
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private theorem fields (w n v : Nat) :
    packNat w ((List.range n).map fun i => v / 2^(w*i) % 2^w) = v % 2^(w*n) := by
  induction n generalizing v with
  | zero => simp [packNat,Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,packNat,Nat.mul_zero,pow_zero,
      Nat.div_one,Nat.mod_mod,Nat.mul_succ,Nat.add_comm (w*n),pow_add,Nat.mod_mul,← ih]
    simp only [Function.comp_def,Nat.mul_succ,Nat.div_div_eq_div_mul,pow_add,
      Nat.mul_comm (2^w)]

private theorem repack (bs : Bytes) (l : bs.length = 640) :
    packPoly 20 (unpackPoly 20 bs) = bs := by
  have lim := MlDsaGateB.WitnessFast.bn_lt bs
  rw [l] at lim
  have e : 2^(20*256) = (256:Nat)^640 := by
    rw [show 20*256 = 8*640 by rfl,pow_mul]
    exact congrArg (fun n : Nat => n^640) (show 2^8 = 256 by rfl)
  rw [packPoly,unpackPoly,fields,e,Nat.mod_eq_of_lt lim,show 32*20 = bs.length by omega]
  exact MlDsaGateB.WitnessFast.nb_bn bs

/-- A field of the decoded polynomial is the canonical residue of the
signed value returned by the wire decoder. -/
private theorem recover (p : Polynomial) (hp : canonicalPoly p) :
    (p.val.map center).toArray.map intToModQ = residues p := by
  rw [List.map_toArray,List.map_map,residues]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro x hx
  have lt := hp x hx
  simp only [Function.comp_def,center,intToModQ,Spec.Ntt.q]
  split <;> omega

theorem mask_unpack_refines (a : Array U8 640#usize) :
    ∃ p, typenum.uint.UInt_51.Insts.Ml_dsaParamMaskSamplingSize.unpack a = ok p ∧
      canonicalPoly p ∧ residues p =
        ((unpackPoly 20 (wire a)).map fun c => intToModQ (524288 - (c : Int))).toArray := by
  have l : (wire a).length = 640 := by simp [wire]
  have e : mlDsa87.zPolyBytes = 640 := by decide
  obtain ⟨p,hp,cp,ep⟩ := poly20_eq mlDsa87 rfl a (wire a) 0
    (by rw [e,List.drop_zero,List.take_of_length_le l.le];rfl) (by omega)
  refine ⟨p,hp,cp,?_⟩
  let cs := unpackPoly 20 (wire a)
  have lc : cs.length = 256 := by simp [cs,unpackPoly]
  have lt : ∀ c ∈ cs, c < 2^20 := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have er := rawZ20_packPoly 524288 cs [] [] 0 rfl lc lt
  have back : packPoly 20 cs = wire a := repack _ l
  rw [List.nil_append,List.append_nil,back] at er
  rw [bitUnpackZPoly_eq] at ep
  simp only [show mlDsa87.zBits = 20 by rfl,show mlDsa87.gamma1 = 524288 by rfl,
    show (20 : Nat) ≠ 18 by decide,↓reduceIte,Nat.cast_ofNat,er] at ep
  split at ep
  · rw [← recover p cp,← Option.some.inj ep,List.map_toArray,List.map_map]
    have hh := congrArg (List.map (fun c : Nat => intToModQ (524288 - (c : Int))))
      (map_getElem!_range cs 256 lc)
    rw [List.map_map] at hh
    exact congrArg List.toArray hh
  · cases ep

/-- The actual serial sampler at any two-byte nonce; the input polynomial
is overwritten. The right-hand side is one component of ExpandMask. -/
theorem mask_sample_refines (rho : Slice U8) (dst : Polynomial) (n : Array U8 2#usize) :
    ∃ p, ml_dsa.sampling.parallel.Mask.Insts.Ml_dsaSamplingParallelSampler.sample rho (dst,n) =
      ok p ∧ canonicalPoly p ∧ residues p =
        ((unpackPoly mlDsa87.zBits (Spec.Keccak.shake256
          (bytes rho ++ twoBytesLE (core.num.U16.from_le_bytes n).val) (32*mlDsa87.zBits))).map
          fun c => intToModQ ((mlDsa87.gamma1 : Int) - (c : Int))).toArray := by
  obtain ⟨a,ha,ea⟩ := mask_xof_refines rho (core.num.U16.from_le_bytes n)
  obtain ⟨p,hp,cp,ep⟩ := mask_unpack_refines a
  refine ⟨p,?_,cp,?_⟩
  · simp only [ml_dsa.sampling.parallel.Mask.Insts.Ml_dsaSamplingParallelSampler.sample,
      lift,bind_ok]
    apply bind_step ha
    apply bind_step hp; rfl
  · rw [← ea];exact ep

end MlRelease87.Signing
