import Release.Forest

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
open slh_dsa_gate_a.slh_dsa.fors.ForsParams.fors_pk_from_sig
open slh_dsa_gate_a.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhRelease
open Direct Batch Sponge
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem flatten_nodes {n : Usize} (nodes : Array Node n) (f : Nat → Bytes)
    (h : ∀ i (hi : i < nodes.val.length), Split.bytes nodes.val[i] = f i) :
    (nodes.val.flatMap Array.val).map Wire.byte = (List.range n.val).flatMap f := by
  rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  exact h i (by simpa only [List.length_map] using hi)

namespace Fors
def subtree (t : slh_dsa.fors.ForsMTSig) := Split.bytes t.sk ++ path t

theorem subtree_length (t : slh_dsa.fors.ForsMTSig) : (subtree t).length = 208 := by
  rw [subtree, List.length_append,node_length,path,flat_length _ _ 16 node_length,Array.property]; rfl

theorem subtree_bytes (fs : Forest) (i : Nat) (hi : i < 14) :
    let a := fs.val[i]'(by simp;omega)
    block shake_128s (forsBytes fs) (i*13) = Split.bytes a.sk ∧
    ((forsBytes fs).drop ((i*13+1)*16)).take 192 = path a := by
  have hf := fixed_chunk fs.val subtree 208 subtree_length i (by simp;omega)
  let rest := (forsBytes fs).drop (i*208)
  let a := fs.val[i]'(by simp;omega)
  change rest.take 208 = Split.bytes a.sk ++ path a at hf
  change ((forsBytes fs).drop (i*13*16)).take 16 = Split.bytes a.sk ∧
    ((forsBytes fs).drop ((i*13+1)*16)).take 192 = path a
  rw [show i*13*16 = i*208 by omega, show (i*13+1)*16 = i*208+16 by omega, ← List.drop_drop]
  have h := node_length a.sk
  constructor
  · change rest.take 16 = _
    rw [← show (rest.take 208).take 16 = rest.take 16 by rw [List.take_take]; rfl, hf, List.take_left' h]
  · change (rest.drop 16).take 192 = _
    rw [List.take_drop, show 16+192 = 208 from rfl, hf, List.drop_left' h]

theorem roots_spec (fs : Forest) (idx : Indices) (seed : Bytes) (base : Tree)
    (rs : Roots) (h : Nodes seed base fs idx 12 rs) (md : Bytes)
    (hd : idx.val.map UScalar.val = base2b md 12 14) :
    T shake_128s seed { (treeView base).setTypeAndClear FORS_ROOTS with keypair := (treeView base).keypair }
      ((rs.val.flatMap Array.val).map Wire.byte) =
    forsPkFromSig shake_128s (forsBytes fs) md seed (treeView base) := by
  unfold forsPkFromSig
  dsimp only
  apply congrArg (T shake_128s seed _)
  change _ = (List.range (14#usize).val).flatMap _
  apply flatten_nodes
  intro i hi
  have il : i < 14 := by simpa using hi
  obtain ⟨hsk,ha⟩ := subtree_bytes fs i il
  have ie : (base2b md shake_128s.a shake_128s.k)[i]! =
      (idx.val[i]'(by simp;omega)).val := by
    change (base2b md 12 14)[i]! = _
    rw [← hd, ← List.Inhabited_getElem_eq_getElem! _ _ (by simp;omega),List.getElem_map]
  rw [h i il]
  simp only [show shake_128s.a = 12 by rfl, show shake_128s.n = 16 by rfl,
    show shake_128s.k = 14 by rfl, show 12 + 1 = 13 by rfl, show 12 * 16 = 192 by rfl, hsk, ha]
  change (base2b md 12 14)[i]! = _ at ie
  rw [ie]; rfl

def rootsAddress (base : Tree) : slh_dsa.address.ForsRoots :=
  ⟨⟨0#u32⟩,base.tree_adrs_high,base.tree_adrs_low,⟨4#u32⟩,base.key_pair_adrs,⟨0#u64⟩⟩

theorem roots_address (base : Tree) (u : zerocopy.byteorder.U32) :
    slh_dsa.address.ForsTree.fors_roots {base with tree_height := u} = ok (rootsAddress base) := by
  simp only [slh_dsa.address.ForsTree.fors_roots, U32.Insts.CoreConvertIntoU32BigEndian.into,
    U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok,
    slh_dsa.address.ForsRoots.Insts.Slh_dsaAddressAddress.TYPE_CONST,rootsAddress]

end Fors
open Fors

/-- FIPS 205 Algorithm 17 at the release verifier's initial FORS address. -/
theorem fors_pk_from_sig_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (fs : Forest) (md : Array U8 21#usize) (tree : U64) (leaf : U32) :
    ∃ out : Node, slh_dsa.fors.ForsParams.fors_pk_from_sig.default s fs md (forsStart tree leaf) =
      ok out ∧ Split.bytes out = forsPkFromSig shake_128s (forsBytes fs) (Split.bytes md) seed
        ⟨0,tree.val,FORS_TREE,leaf.val,0,0⟩ := by
  let base := forsStart tree leaf
  obtain ⟨idx,hi,ei⟩ := Digits.fors_digits md.to_slice (by simp)
  simp only [Wire.bytes,Array.val_to_slice] at ei
  obtain ⟨xs,hx,ex⟩ := leaves s seed hs base idx fs
  obtain ⟨u,rs,hr,er⟩ := levels s seed hs base idx fs _ ex
  obtain ⟨out,ho,eo⟩ := fors_t_refines s (rootsAddress base) rs seed hs.1 hs.2.1
  refine ⟨out,?_,?_⟩
  · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default
    erw [clone_tree,bind_ok,Mono.ha_as_slice,bind_ok,hi,bind_ok,gather,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_pair,
      hx,bind_ok,Mono.range_into_iter,bind_ok]
    unfold typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.U32
    dsimp only
    erw [hr,bind_pair,roots_address,bind_ok,ho]
  · have eb : treeView base = ⟨0,tree.val,FORS_TREE,leaf.val,0,0⟩ := by
      simp [treeView,base,forsStart,FORS_TREE]
    have e := roots_spec fs idx seed base rs er (Split.bytes md) ei
    rw [eb] at e
    have ea : Address.fors (rootsAddress base) = ⟨0,tree.val,FORS_ROOTS,leaf.val,0,0⟩ := by
      simp [Address.fors, rootsAddress,base,forsStart,FORS_ROOTS]
    rw [ea] at eo
    exact eo.trans e

/-- Only the hypertree check remains after in-range framing, message hashing,
digest splitting and FORS recovery. -/
theorem verify_to_hypertree (vk : slh_dsa.verifying_key.VerifyingKey) (msg ctx : Slice U8)
    (sig : slh_dsa.signature_encoding.Signature) (h : ctx.val.length ≤ 255) :
    ∃ (s : Suite) (pk : Node) (tree : U64) (leaf : U32),
      Prepared s (Split.bytes vk.pk_seed) ∧ tree.val < 2^54 ∧ leaf.val < 512 ∧
      slh_dsa_gate_a.verify vk msg ctx sig =
        (do let b ← slh_dsa.hypertree.HypertreeParams.ht_verify.default s pk sig.ht_sig
              tree leaf vk.pk_root
            ok (if b then .Ok () else .Err ())) ∧
      Spec.Fips205.verify shake_128s (keyBytes vk) (bytes msg) (bytes ctx) (signatureBytes sig) =
        htVerify shake_128s (Split.bytes pk) (htBytes sig.ht_sig) (Split.bytes vk.pk_seed)
          tree.val leaf.val (Split.bytes vk.pk_root) := by
  obtain ⟨s,md,tree,leaf,hs,_,et,el,hr,es⟩ := verify_prefix vk msg ctx sig h
  obtain ⟨pk,hp,ep⟩ := fors_pk_from_sig_refines s _ hs sig.fors_sig md tree leaf
  refine ⟨s,pk,tree,leaf,hs,?_,?_,?_,?_⟩
  · rw [et,digestTree]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [el,digestLeaf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [hr,recover,hp,bind_ok]
  · rw [es,ep]

end SlhRelease
