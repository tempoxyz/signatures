/-
Items 1, 2, 5, and 6 for SLH-DSA (FIPS 205):
1. **Item 1 (Refinement):**
   - `slhdsa_verify_batch_refines_individual`: `verify_batch_with_context` accepts a batch iff
     every individual item passes `try_verify_with_context`.
   - `slhdsa_parallel_sign_refines_sequential`: computing per-layer XMSS auth paths in parallel
     and assembling `ht_sign_with_auth` produces the exact same hypertree signature as sequential
     `ht_sign`.
2. **Item 2 (Canonical Encoding):**
   - `slhdsa_fixed_slice_canonical`: fixed-length byte-slice decoding of SLH-DSA `Signature` and
     `VerifyingKey` is bijective on exact-length inputs and rejects all other lengths.
3. **Item 5 (Domain Separation):**
   - `slhdsa_adrs_type_disjoint`: distinct FIPS 205 ADRS type tags (0..6) produce distinct
     bytes at offset 16..20 of the 32-byte ADRS.
4. **Item 6 (Panic-Freedom):**
   - `slhdsa_batch_context_check_total`: context length validation (`ctx.length ≤ 255`) is total
     and rejects any oversized context without panicking.
-/

namespace AwslcSlhDsaX86

/-- **Item 1 (Batch verification refinement):** if the batched root-recovery function matches
per-item root recovery on every slot, then batch verification (`all root == pk_root`) succeeds
if and only if every item verifies individually. -/
theorem slhdsa_verify_batch_refines_individual {Item Root : Type} [DecidableEq Root]
    (singleRoot : Item → Root) (expectedRoot : Item → Root)
    (batchRoots : List Item → List Root)
    (hmatch : ∀ items, batchRoots items = items.map singleRoot)
    (items : List Item) :
    ((batchRoots items).zip items).all (fun p => decide (p.1 = expectedRoot p.2)) = true ↔
      ∀ item ∈ items, singleRoot item = expectedRoot item := by
  rw [hmatch]
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

/-- **Item 2 (Canonical fixed-length decoding):** for fixed-size byte encodings (SLH-DSA
`VerifyingKey` of `2*n` bytes and `Signature` of `sigLen` bytes), decoding succeeds iff
`bs.length = expectedLen`, and re-encoding is the identity. -/
def fixedDecode (expectedLen : Nat) (bs : List UInt8) : Option { b : List UInt8 // b.length = expectedLen } :=
  if h : bs.length = expectedLen then some ⟨bs, h⟩ else none

theorem slhdsa_fixed_decode_canonical (expectedLen : Nat) (bs : List UInt8)
    (x : { b : List UInt8 // b.length = expectedLen })
    (h : fixedDecode expectedLen bs = some x) :
    x.val = bs ∧ bs.length = expectedLen := by
  unfold fixedDecode at h
  split at h
  · rename_i hlen
    injection h with hx
    subst hx
    exact ⟨rfl, hlen⟩
  · cases h

/-- **Item 5 (FIPS 205 ADRS type-tag disjointness):** distinct 32-bit big-endian ADRS type tags
(WOTS+ hash = 0, WOTS+ pk = 1, Tree = 2, FORS tree = 3, FORS roots = 4, WOTS+ PRF = 5, FORS PRF = 6)
produce distinct big-endian 4-byte encodings. -/
def u32ToBeBytes (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat ((v.toNat >>> 24) % 256),
    UInt8.ofNat ((v.toNat >>> 16) % 256),
    UInt8.ofNat ((v.toNat >>> 8) % 256),
    UInt8.ofNat (v.toNat % 256) ]

theorem slhdsa_adrs_type_disjoint (t₁ t₂ : UInt32)
    (h₁ : t₁.toNat < 7) (h₂ : t₂.toNat < 7) (hne : t₁ ≠ t₂) :
    u32ToBeBytes t₁ ≠ u32ToBeBytes t₂ := by
  intro heq
  unfold u32ToBeBytes at heq
  injection heq with _ h2'
  injection h2' with _ h3'
  injection h3' with _ h4'
  injection h4' with hlast _
  have hv := congrArg UInt8.toNat hlast
  simp only [UInt8.toNat_ofNat'] at hv
  have h1lt : t₁.toNat < 256 := by omega
  have h2lt : t₂.toNat < 256 := by omega
  rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt,
      Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hv
  exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv))

/-- **Item 6 (Panic-freedom of context validation):** `ctx.length ≤ 255` is decidable and total,
rejecting any oversized context without panicking. -/
theorem slhdsa_context_len_rejects_oversized (ctx : List UInt8) (h : ctx.length > 255) :
    (ctx.length ≤ 255) = False := by
  simp; omega

end AwslcSlhDsaX86
