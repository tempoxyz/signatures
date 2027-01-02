import Reduction.SufCollision

/-!
# Message binding (BUFF): one signature valid for two messages (deterministic)

Message binding (Cremers et al., "BUFFing signature schemes beyond unforgeability", S&P 2021)
asks that no adversary output a public key `pk`, a signature `sig` and two messages `msg ≠ msg'`
with `sig` valid for both under `pk`. The key is adversarial, so there is no honest seed to
reduce to; the statement is an explicit extraction. If verification of the same `sig` accepts
both messages under the same `pk`, then one of these holds:

* `H_msg` collides on what verification reads: the two digests give the same FORS indices and
  the same hypertree tree and leaf (`mb_hmsgColl`). Digest bits that verification ignores may
  differ.
* the two verifications make two different tweakable-hash calls `(tweak, input)` with equal
  output (`mb_Coll`). Unlike `col_Coll`, the tweaks may differ: the key is adversarial, so
  a hash with outputs that collide across tweaks is as broken as one that collides within a
  tweak.
* a WOTS+ chain of the signature has a cycle: some signature value `x` returns to itself after
  `k ≥ 1` chain steps (`mb_chainCycle`). With a different digit at the same chain, both
  messages verify through the same chain end only if this happens or a chain call collides;
  a plain collision argument does not rule it out.

The extraction (`messageBinding_extract`) uses no probability, no adversary and no assumption
other than the address-encoding facts (`Structural`), under which distinct in-range addresses
get distinct keys. `messageBinding_bound` is its union bound over an adversary's output. With an
adversarial key there is no seeded game to reduce to, so the three events are stated as
explicit witnesses, not as advantages against keyed hash families.

Exclusive ownership needs a random-oracle argument instead: the root is an input to `H_msg`, so
a second key for the same signature is a fixed point of verification. It is in
`Reduction.ExclusiveOwnership`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security

namespace Reduction

variable {vp : ValidatedParams} {prims : Primitives vp.params}

/-! ## Collision predicate across tweaks -/

/-- Two logs contain different calls `(tweak, input)` with the same `Thash` output. -/
def mb_Coll (pk : prims.PkSeed) (L L' : List (prims.AdrsKey × List prims.Y)) : Prop :=
  ∃ c ∈ L, ∃ c' ∈ L', c ≠ c' ∧ prims.Thash pk c.1 c.2 = prims.Thash pk c'.1 c'.2

theorem mb_Coll.mono {pk : prims.PkSeed} {L L' M M' : List (prims.AdrsKey × List prims.Y)}
    (h : mb_Coll pk L L') (h1 : ∀ c ∈ L, c ∈ M) (h2 : ∀ c ∈ L', c ∈ M') : mb_Coll pk M M' := by
  obtain ⟨c, hc, c', hc', h⟩ := h
  exact ⟨c, h1 c hc, c', h2 c' hc', h⟩

theorem mb_Coll_of_col {pk : prims.PkSeed} {L L' : List (prims.AdrsKey × List prims.Y)}
    (h : col_Coll pk L L') : mb_Coll pk L L' := by
  obtain ⟨c, hc, c', hc', -, hne, h⟩ := h
  exact ⟨c, hc, c', hc', fun e => hne (congrArg Prod.snd e), h⟩

/-- Two calls with equal output: either they are the same call or they collide. -/
theorem mb_Coll_or_eq {pk : prims.PkSeed} {L L' : List (prims.AdrsKey × List prims.Y)}
    {c c' : prims.AdrsKey × List prims.Y} (hc : c ∈ L) (hc' : c' ∈ L')
    (h : prims.Thash pk c.1 c.2 = prims.Thash pk c'.1 c'.2) : mb_Coll pk L L' ∨ c = c' := by
  by_cases e : c = c'
  · exact Or.inr e
  · exact Or.inl ⟨c, hc, c', hc', e, h⟩

/-! ## Climbs from any two leaves -/

theorem mb_climbM_cons (pk : prims.PkSeed) (nA : ℕ → ℕ → Adrs) (idx : ℕ) (n a : prims.Y)
    (r : List prims.Y) :
    (PerfectMerkleTree.climbM (fun z t l r => PublicHash.h prims.core pk (nA z t) l r)
        idx n (a :: r) : OracleComp (publicHashSpec prims.core) prims.Y) =
      PublicHash.h prims.core pk (nA 1 (idx / 2)) (if idx % 2 = 0 then n else a)
          (if idx % 2 = 0 then a else n) >>= fun p =>
        PerfectMerkleTree.climbM
          (fun z t l r => PublicHash.h prims.core pk (nA (z + 1) t) l r) (idx / 2) p r := by
  rw [PerfectMerkleTree.climbM_cons]
  split_ifs <;> rfl

/-- Two climbs along the same authentication path that reach the same root, from any leaf
indices and under any node addresses, either collide or start from the same node. -/
theorem mb_climb (pk : prims.PkSeed) :
    ∀ (auth : List prims.Y) (nA nA' : ℕ → ℕ → Adrs) (idx idx' : ℕ) (n n' : prims.Y),
    simulateQ (PublicHash.impl prims)
        (PerfectMerkleTree.climbM (fun z t l r => PublicHash.h prims.core pk (nA z t) l r)
          idx n auth : OracleComp (publicHashSpec prims.core) prims.Y) =
      simulateQ (PublicHash.impl prims)
        (PerfectMerkleTree.climbM (fun z t l r => PublicHash.h prims.core pk (nA' z t) l r)
          idx' n' auth : OracleComp (publicHashSpec prims.core) prims.Y) →
    mb_Coll pk
      (col_calls (PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (nA z t) l r) idx n auth :
          OracleComp (publicHashSpec prims.core) prims.Y))
      (col_calls (PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (nA' z t) l r) idx' n' auth :
          OracleComp (publicHashSpec prims.core) prims.Y)) ∨ n = n' := by
  intro auth
  induction auth with
  | nil =>
    intro nA nA' idx idx' n n' h
    exact Or.inr h
  | cons a r ih =>
    intro nA nA' idx idx' n n' h
    rw [mb_climbM_cons, mb_climbM_cons] at h ⊢
    rw [col_sim_bind, col_sim_bind, PublicHash.simulateQ_h, PublicHash.simulateQ_h] at h
    set l := if idx % 2 = 0 then n else a
    set r1 := if idx % 2 = 0 then a else n
    set l' := if idx' % 2 = 0 then n' else a
    set r1' := if idx' % 2 = 0 then a else n'
    have hc : (prims.adrsToKey (nA 1 (idx / 2)), [l, r1]) ∈ col_calls
        (PublicHash.h prims.core pk (nA 1 (idx / 2)) l r1 >>= fun p =>
          PerfectMerkleTree.climbM
            (fun z t l r => PublicHash.h prims.core pk (nA (z + 1) t) l r) (idx / 2) p r :
          OracleComp (publicHashSpec prims.core) prims.Y) :=
      col_mem_bind_left _ (by rw [col_calls_h]; exact List.mem_singleton_self _)
    have hc' : (prims.adrsToKey (nA' 1 (idx' / 2)), [l', r1']) ∈ col_calls
        (PublicHash.h prims.core pk (nA' 1 (idx' / 2)) l' r1' >>= fun p =>
          PerfectMerkleTree.climbM
            (fun z t l r => PublicHash.h prims.core pk (nA' (z + 1) t) l r) (idx' / 2) p r :
          OracleComp (publicHashSpec prims.core) prims.Y) :=
      col_mem_bind_left _ (by rw [col_calls_h]; exact List.mem_singleton_self _)
    rcases ih (fun z t => nA (z + 1) t) (fun z t => nA' (z + 1) t) (idx / 2) (idx' / 2) _ _ h
      with hr | hp
    · left
      refine hr.mono ?_ ?_
      · intro c hc
        refine col_mem_bind_right _ ?_
        rw [PublicHash.simulateQ_h]; exact hc
      · intro c hc
        refine col_mem_bind_right _ ?_
        rw [PublicHash.simulateQ_h]; exact hc
    · rcases mb_Coll_or_eq hc hc' hp with hcol | heq
      · exact Or.inl hcol
      · right
        have hlr : l = l' ∧ r1 = r1' := by
          have := (Prod.mk.inj heq).2
          simp only [List.cons.injEq, and_true] at this
          exact this
        simp only [l, r1, l', r1'] at hlr
        split_ifs at hlr with h1 h2 h2
        · exact hlr.1
        · exact hlr.1.trans hlr.2
        · exact hlr.2.trans hlr.1
        · exact hlr.2

/-! ## Chains from two start positions -/

/-- Two chains that end at the same position with the same value, the second starting no
earlier than the first, either collide or the first reaches the second's start value at the
second's start position. -/
theorem mb_chain (pk : prims.PkSeed) (adrs : Adrs) (x y : prims.Y) (a b : ℕ) :
    ∀ (t s : ℕ), a ≤ b → a + s = b + t →
    chain prims pk adrs x a s = chain prims pk adrs y b t →
    mb_Coll pk
      (col_calls (chainM prims.core pk adrs x a s :
        OracleComp (publicHashSpec prims.core) prims.Y))
      (col_calls (chainM prims.core pk adrs y b t :
        OracleComp (publicHashSpec prims.core) prims.Y)) ∨
      chain prims pk adrs x a (b - a) = y := by
  intro t
  induction t with
  | zero =>
    intro s hab hs h
    right
    have : s = b - a := by omega
    subst this
    exact h
  | succ t ih =>
    intro s hab hs h
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hprog : ∀ (z : prims.Y) (i k : ℕ),
        (chainM prims.core pk adrs z i (k + 1) :
          OracleComp (publicHashSpec prims.core) prims.Y) =
        (chainM prims.core pk adrs z i k :
          OracleComp (publicHashSpec prims.core) prims.Y) >>= fun w =>
            PublicHash.f prims.core pk (adrs.setHashAddress (i + k)) w := fun _ _ _ => rfl
    rw [hprog x a s, hprog y b t]
    rw [chain_succ, chain_succ] at h
    have hix : a + s = b + t := by omega
    rw [hix] at h
    have hc : (prims.adrsToKey (adrs.setHashAddress (b + t)), [chain prims pk adrs x a s]) ∈
        col_calls ((chainM prims.core pk adrs x a s :
          OracleComp (publicHashSpec prims.core) prims.Y) >>= fun w =>
            PublicHash.f prims.core pk (adrs.setHashAddress (a + s)) w) := by
      refine col_mem_bind_right _ ?_
      rw [col_calls_f, hix]; exact List.mem_singleton_self _
    have hc' : (prims.adrsToKey (adrs.setHashAddress (b + t)), [chain prims pk adrs y b t]) ∈
        col_calls ((chainM prims.core pk adrs y b t :
          OracleComp (publicHashSpec prims.core) prims.Y) >>= fun w =>
            PublicHash.f prims.core pk (adrs.setHashAddress (b + t)) w) := by
      refine col_mem_bind_right _ ?_
      rw [col_calls_f]; exact List.mem_singleton_self _
    rcases mb_Coll_or_eq hc hc' h with hcol | heq
    · exact Or.inl hcol
    · have hin : chain prims pk adrs x a s = chain prims pk adrs y b t := by
        have := (Prod.mk.inj heq).2
        simpa using this
      rcases ih s hab hix hin with hr | hr
      · exact Or.inl (hr.mono (fun c hc => col_mem_bind_left _ hc)
          (fun c hc => col_mem_bind_left _ hc))
      · exact Or.inr hr

/-! ## WOTS+: one signature, two messages, same chain ends -/

/-- A WOTS+ chain of `g` at base address `W` returns to its signature value: some chain `i`
reaches `g[i]` again after `k ≥ 1` steps starting at position `a`, within the `w` positions. -/
def mb_chainCycle (pk : prims.PkSeed) (W : Adrs) (g : WotsSig vp.params prims.core) : Prop :=
  ∃ i : Fin vp.params.len, ∃ a k : ℕ, 0 < k ∧ a + k < vp.params.w ∧
    chain prims pk (wotsChainAdrs W i.val) g[i.val] a k = g[i.val]

/-- The same WOTS+ signature recovering the same chain ends for two different messages either
collides in a chain or has a chain cycle. -/
theorem mb_wots (hS : Structural vp prims) (pk : prims.PkSeed) (g : WotsSig vp.params prims.core)
    (m m' : prims.Y) (W : Adrs) (hne : m ≠ m')
    (htops : wotsPkFromSigTops prims g m pk W = wotsPkFromSigTops prims g m' pk W) :
    mb_Coll pk
      (col_calls (wotsPkFromSigTopsM prims.core g m pk W :
        OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)))
      (col_calls (wotsPkFromSigTopsM prims.core g m' pk W :
        OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len))) ∨
      mb_chainCycle pk W g := by
  obtain ⟨i, hi, hlt⟩ := chainStepsCore_two_encodings vp.valid hS.byteLaws hne
  let ch : prims.Y → Fin vp.params.len → OracleComp (publicHashSpec prims.core) prims.Y :=
    fun msg i => chainM prims.core pk (wotsChainAdrs W i.val) g[i.val]
      (chainStepsCore prims.core msg i.val) (vp.params.w - 1 - chainStepsCore prims.core msg i.val)
  have hprog : ∀ msg : prims.Y,
      (wotsPkFromSigTopsM prims.core g msg pk W :
        OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) =
      Vector.ofFnM (ch msg) := fun _ => rfl
  have hval : ∀ msg : prims.Y, wotsPkFromSigTops prims g msg pk W =
      simulateQ (PublicHash.impl prims) (Vector.ofFnM (ch msg)) := fun _ => rfl
  rw [hval m, hval m', simulateQ_ofFnM, simulateQ_ofFnM] at htops
  have hch : simulateQ (PublicHash.impl prims) (ch m ⟨i, hi⟩) =
      simulateQ (PublicHash.impl prims) (ch m' ⟨i, hi⟩) := by
    have h1 := congrArg (fun v : Vector prims.Y vp.params.len => v[i]) htops
    have e : ∀ f : Fin vp.params.len → Id prims.Y,
        (Vector.ofFnM f : Id (Vector prims.Y vp.params.len)) = Vector.ofFn f := fun f =>
      Vector.idRun_ofFnM
    simp only [e] at h1
    simpa using h1
  have ha := chainStepsCore_lt prims.core m i
  have hb := chainStepsCore_lt prims.core m' i
  rw [hprog m, hprog m']
  rcases mb_chain pk (wotsChainAdrs W i) g[i] g[i] (chainStepsCore prims.core m i)
      (chainStepsCore prims.core m' i) _ _ (le_of_lt hlt) (by simp only; omega) hch with hc | hc
  · exact Or.inl (hc.mono (fun c hc => col_mem_ofFnM (ch m) ⟨i, hi⟩ hc)
      (fun c hc => col_mem_ofFnM (ch m') ⟨i, hi⟩ hc))
  · exact Or.inr ⟨⟨i, hi⟩, chainStepsCore prims.core m i,
      chainStepsCore prims.core m' i - chainStepsCore prims.core m i, by omega, by omega, hc⟩

/-! ## XMSS: one signature at two leaves -/

/-- The same XMSS signature recovering the same root at leaves `idx`, `idx'` of trees `A`, `A'`
either collides or compresses the same chain ends under the same `T_len` key. -/
theorem mb_xmss (pk : prims.PkSeed) (idx idx' : ℕ) (g : XmssSig vp.params prims.core)
    (m m' : prims.Y) (A A' : Adrs)
    (hroot : xmssPkFromSig prims idx g m pk A = xmssPkFromSig prims idx' g m' pk A') :
    mb_Coll pk
      (col_calls (xmssPkFromSigM prims.core idx g m pk A :
        OracleComp (publicHashSpec prims.core) prims.Y))
      (col_calls (xmssPkFromSigM prims.core idx' g m' pk A' :
        OracleComp (publicHashSpec prims.core) prims.Y)) ∨
      (prims.adrsToKey (wotsPkAdrs (wotsLeafAdrs A idx)) =
          prims.adrsToKey (wotsPkAdrs (wotsLeafAdrs A' idx')) ∧
        wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A idx) =
          wotsPkFromSigTops prims g.wots m' pk (wotsLeafAdrs A' idx')) := by
  have hprog : ∀ (i : ℕ) (m : prims.Y) (A : Adrs),
      (xmssPkFromSigM prims.core i g m pk A :
        OracleComp (publicHashSpec prims.core) prims.Y) =
      ((wotsPkFromSigTopsM prims.core g.wots m pk (wotsLeafAdrs A i) :
          OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
        PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A i)) tops.toList) >>=
      fun leaf => PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (xmssNodeAdrs A z t) l r) i leaf
        g.auth.toList := fun _ _ _ => rfl
  have hleaf : ∀ (i : ℕ) (m : prims.Y) (A : Adrs),
      simulateQ (PublicHash.impl prims)
        ((wotsPkFromSigTopsM prims.core g.wots m pk (wotsLeafAdrs A i) :
          OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
        PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A i)) tops.toList) =
      prims.Tl pk (wotsPkAdrs (wotsLeafAdrs A i))
        (wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A i)).toList := by
    intro i m A
    rw [col_sim_bind, PublicHash.simulateQ_tl]
    rfl
  have hval : ∀ (i : ℕ) (m : prims.Y) (A : Adrs),
      xmssPkFromSig prims i g m pk A =
        simulateQ (PublicHash.impl prims)
          (PerfectMerkleTree.climbM
            (fun z t l r => PublicHash.h prims.core pk (xmssNodeAdrs A z t) l r) i
            (prims.Tl pk (wotsPkAdrs (wotsLeafAdrs A i))
              (wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A i)).toList)
            g.auth.toList : OracleComp (publicHashSpec prims.core) prims.Y) := by
    intro i m A
    show simulateQ (PublicHash.impl prims) (xmssPkFromSigM prims.core i g m pk A :
      OracleComp (publicHashSpec prims.core) prims.Y) = _
    rw [hprog, col_sim_bind, hleaf]
  rw [hprog idx m A, hprog idx' m' A']
  rw [hval idx m A, hval idx' m' A'] at hroot
  rcases mb_climb pk _ _ _ _ _ _ _ hroot with hc | hl
  · refine Or.inl (hc.mono ?_ ?_)
    · intro c hc
      refine col_mem_bind_right _ ?_
      rw [hleaf]; exact hc
    · intro c hc
      refine col_mem_bind_right _ ?_
      rw [hleaf]; exact hc
  · have hc1 : (prims.adrsToKey (wotsPkAdrs (wotsLeafAdrs A idx)),
        (wotsPkFromSigTops prims g.wots m pk (wotsLeafAdrs A idx)).toList) ∈ col_calls
          (((wotsPkFromSigTopsM prims.core g.wots m pk (wotsLeafAdrs A idx) :
            OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
          PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A idx)) tops.toList) >>=
        fun leaf => PerfectMerkleTree.climbM
          (fun z t l r => PublicHash.h prims.core pk (xmssNodeAdrs A z t) l r) idx leaf
          g.auth.toList) :=
      col_mem_bind_left _ (col_mem_bind_right _
        (by rw [col_calls_tl]; exact List.mem_singleton_self _))
    have hc2 : (prims.adrsToKey (wotsPkAdrs (wotsLeafAdrs A' idx')),
        (wotsPkFromSigTops prims g.wots m' pk (wotsLeafAdrs A' idx')).toList) ∈ col_calls
          (((wotsPkFromSigTopsM prims.core g.wots m' pk (wotsLeafAdrs A' idx') :
            OracleComp (publicHashSpec prims.core) (Vector prims.Y vp.params.len)) >>= fun tops =>
          PublicHash.tl prims.core pk (wotsPkAdrs (wotsLeafAdrs A' idx')) tops.toList) >>=
        fun leaf => PerfectMerkleTree.climbM
          (fun z t l r => PublicHash.h prims.core pk (xmssNodeAdrs A' z t) l r) idx' leaf
          g.auth.toList) :=
      col_mem_bind_left _ (col_mem_bind_right _
        (by rw [col_calls_tl]; exact List.mem_singleton_self _))
    rcases mb_Coll_or_eq hc1 hc2 hl with hc | heq
    · exact Or.inl hc
    · exact Or.inr ⟨(Prod.mk.inj heq).1, Vector.toList_inj.mp (Prod.mk.inj heq).2⟩

/-! ## FORS: one signature, two digests, same base address -/

/-- The same FORS signature recovering the same FORS key at the same base address from two
digests either collides or the digests select the same leaf in every tree. -/
theorem mb_fors (hS : Structural vp prims) (pk : prims.PkSeed)
    (s : ForsSigCore vp.params prims.core) (md md' : List Byte) (pos : BottomPosition vp)
    (hpk : forsPkFromSig prims s md pk pos.forsAdrs = forsPkFromSig prims s md' pk pos.forsAdrs) :
    mb_Coll pk
      (col_calls (forsPkFromSigM prims.core s md pk pos.forsAdrs :
        OracleComp (publicHashSpec prims.core) prims.Y))
      (col_calls (forsPkFromSigM prims.core s md' pk pos.forsAdrs :
        OracleComp (publicHashSpec prims.core) prims.Y)) ∨
      ∀ i, i < vp.params.k → forsIdx vp.params md i = forsIdx vp.params md' i := by
  set adrs := pos.forsAdrs with hadrsdef
  let tree : List Byte → Fin vp.params.k → OracleComp (publicHashSpec prims.core) prims.Y :=
    fun md i => do
      let leaf ← PublicHash.f prims.core pk
        (forsNodeAdrs adrs 0 (i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val)) (s[i.val]).sk
      PerfectMerkleTree.climbM (forsNodeHashWith (PublicHash.h prims.core pk) adrs)
        (i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val) leaf (s[i.val]).auth.toList
  have hprog : ∀ md : List Byte,
      (forsPkFromSigM prims.core s md pk adrs : OracleComp (publicHashSpec prims.core) prims.Y) =
        Vector.ofFnM (tree md) >>= fun roots =>
          PublicHash.tl prims.core pk (forsPkAdrs adrs) roots.toList := fun _ => rfl
  have hval : ∀ md : List Byte, forsPkFromSig prims s md pk adrs =
      prims.Tl pk (forsPkAdrs adrs)
        (simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md))).toList := by
    intro md
    show simulateQ (PublicHash.impl prims) (forsPkFromSigM prims.core s md pk adrs :
      OracleComp (publicHashSpec prims.core) prims.Y) = _
    rw [hprog, col_sim_bind, PublicHash.simulateQ_tl]
  rw [hprog md, hprog md']
  rw [hval md, hval md'] at hpk
  have hr1 : (prims.adrsToKey (forsPkAdrs adrs),
      (simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md))).toList) ∈
        col_calls (Vector.ofFnM (tree md) >>= fun roots =>
          PublicHash.tl prims.core pk (forsPkAdrs adrs) roots.toList) :=
    col_mem_bind_right _ (by rw [col_calls_tl]; exact List.mem_singleton_self _)
  have hr2 : (prims.adrsToKey (forsPkAdrs adrs),
      (simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md'))).toList) ∈
        col_calls (Vector.ofFnM (tree md') >>= fun roots =>
          PublicHash.tl prims.core pk (forsPkAdrs adrs) roots.toList) :=
    col_mem_bind_right _ (by rw [col_calls_tl]; exact List.mem_singleton_self _)
  rcases mb_Coll_or_eq hr1 hr2 hpk with hc | heq
  · exact Or.inl hc
  have hvec : simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md)) =
      simulateQ (PublicHash.impl prims) (Vector.ofFnM (tree md')) :=
    Vector.toList_inj.mp (Prod.mk.inj heq).2
  rw [simulateQ_ofFnM, simulateQ_ofFnM] at hvec
  by_cases hall : ∀ i, i < vp.params.k → forsIdx vp.params md i = forsIdx vp.params md' i
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨i, hik, hidx⟩ := hall
  have hi : simulateQ (PublicHash.impl prims) (tree md ⟨i, hik⟩) =
      simulateQ (PublicHash.impl prims) (tree md' ⟨i, hik⟩) := by
    have h1 := congrArg (fun v : Vector prims.Y vp.params.k => v[i]) hvec
    have e : ∀ g : Fin vp.params.k → Id prims.Y,
        (Vector.ofFnM g : Id (Vector prims.Y vp.params.k)) = Vector.ofFn g := fun g =>
      Vector.idRun_ofFnM
    simp only [e] at h1
    simpa using h1
  have htree : ∀ md : List Byte,
      simulateQ (PublicHash.impl prims) (tree md ⟨i, hik⟩) =
        simulateQ (PublicHash.impl prims)
          (PerfectMerkleTree.climbM
            (fun z t l r => PublicHash.h prims.core pk (forsNodeAdrs adrs z t) l r)
            (i * 2 ^ vp.params.a + forsIdx vp.params md i)
            (prims.F pk (forsNodeAdrs adrs 0
              (i * 2 ^ vp.params.a + forsIdx vp.params md i)) (s[i]).sk)
            (s[i]).auth.toList : OracleComp (publicHashSpec prims.core) prims.Y) := by
    intro md
    show simulateQ (PublicHash.impl prims) (_ >>= _) = _
    rw [col_sim_bind, PublicHash.simulateQ_f]
    rfl
  rw [htree md, htree md'] at hi
  have hsub : ∀ md : List Byte, ∀ c ∈ col_calls (tree md ⟨i, hik⟩),
      c ∈ col_calls (Vector.ofFnM (tree md) >>= fun roots =>
          PublicHash.tl prims.core pk (forsPkAdrs adrs) roots.toList) := fun md c hc =>
    col_mem_bind_left _ (col_mem_ofFnM (tree md) ⟨i, hik⟩ hc)
  have hclimb : ∀ md : List Byte, ∀ c ∈ col_calls (PerfectMerkleTree.climbM
        (fun z t l r => PublicHash.h prims.core pk (forsNodeAdrs adrs z t) l r)
        (i * 2 ^ vp.params.a + forsIdx vp.params md i)
        (prims.F pk (forsNodeAdrs adrs 0
          (i * 2 ^ vp.params.a + forsIdx vp.params md i)) (s[i]).sk)
        (s[i]).auth.toList : OracleComp (publicHashSpec prims.core) prims.Y),
      c ∈ col_calls (tree md ⟨i, hik⟩) := by
    intro md c hc
    refine col_mem_bind_right _ ?_
    rw [PublicHash.simulateQ_f]; exact hc
  rcases mb_climb pk _ _ _ _ _ _ _ hi with hc | hl
  · exact hc.mono (fun c hc => hsub md c (hclimb md c hc))
      (fun c hc => hsub md' c (hclimb md' c hc))
  · have hl1 : (prims.adrsToKey (forsNodeAdrs adrs 0 (i * 2 ^ vp.params.a +
        forsIdx vp.params md i)), [(s[i]).sk]) ∈ col_calls (tree md ⟨i, hik⟩) :=
      col_mem_bind_left _ (by rw [col_calls_f]; exact List.mem_singleton_self _)
    have hl2 : (prims.adrsToKey (forsNodeAdrs adrs 0 (i * 2 ^ vp.params.a +
        forsIdx vp.params md' i)), [(s[i]).sk]) ∈ col_calls (tree md' ⟨i, hik⟩) :=
      col_mem_bind_left _ (by rw [col_calls_f]; exact List.mem_singleton_self _)
    rcases mb_Coll_or_eq hl1 hl2 hl with hc | heq
    · exact hc.mono (hsub md) (hsub md')
    · exfalso
      have hb := hS.bounds
      have hlt : ∀ md : List Byte, i * 2 ^ vp.params.a + forsIdx vp.params md i < 2 ^ 32 := by
        intro md
        have h1 := forsIdx_lt vp.params md i
        have h2 : (i + 1) * 2 ^ vp.params.a ≤ vp.params.k * 2 ^ vp.params.a :=
          Nat.mul_le_mul_right _ hik
        have := hb.forsIndex_le
        rw [Nat.add_mul, one_mul] at h2
        omega
      have hadrs := hS.keyInj (addressFacts_forsNodeAdrs hb pos (by norm_num) (hlt md))
        (addressFacts_forsNodeAdrs hb pos (by norm_num) (hlt md')) (Prod.mk.inj heq).1
      have := congrArg Adrs.word3 hadrs
      simp only [forsNodeAdrs_eq] at this
      exact hidx (by omega)

/-! ## Hypertree: top-down descent -/

/-- Equal `T_len` keys of two reachable WOTS+ instances mean equal positions. -/
theorem mb_pos_of_key (hS : Structural vp prims) (pos pos' : LayerPosition vp)
    (h : prims.adrsToKey (wotsPkAdrs (wotsInstanceAdrs pos)) =
      prims.adrsToKey (wotsPkAdrs (wotsInstanceAdrs pos'))) : pos = pos' := by
  have ha := hS.keyInj (addressFacts_wotsPkAdrs hS.bounds pos)
    (addressFacts_wotsPkAdrs hS.bounds pos') h
  rw [wotsPkAdrs_eq, wotsPkAdrs_eq] at ha
  simp only [Adrs.mk.injEq] at ha
  obtain ⟨h1, h2, -, h3, -⟩ := ha
  apply wotsInstanceAdrs_injective vp
  have e : ∀ q : LayerPosition vp, wotsInstanceAdrs q =
      ⟨(wotsInstanceAdrs q).layer, (wotsInstanceAdrs q).tree, (wotsInstanceAdrs q).type,
        (wotsInstanceAdrs q).word1, (wotsInstanceAdrs q).word2, (wotsInstanceAdrs q).word3⟩ :=
    fun _ => rfl
  rw [e pos, e pos', h1, h2, h3]
  rfl

section Descent

variable (pkSeed : prims.PkSeed) (p p' : DigestParts vp.params)
  (s : HtSigCore vp.params prims.core) (M M' : prims.Y)

/-- One layer of the descent: equal roots at layer `j` either collide, have a chain cycle, or
come from the same position and the same message one layer down. -/
theorem mb_layer (hS : Structural vp prims) (j : Fin vp.params.d)
    (h : layerMsg pkSeed p s M (j.val + 1) = layerMsg pkSeed p' s M' (j.val + 1)) :
    mb_Coll pkSeed (col_calls (col_layerProg pkSeed p s M j))
        (col_calls (col_layerProg pkSeed p' s M' j)) ∨
      mb_chainCycle pkSeed (layerWotsAdrs p j) (s[j.val]).wots ∨
      (LayerPosition.atLayer vp p j = LayerPosition.atLayer vp p' j ∧
        layerMsg pkSeed p s M j.val = layerMsg pkSeed p' s M' j.val) := by
  rw [col_layerMsg_succ, col_layerMsg_succ] at h
  rcases mb_xmss pkSeed _ _ s[j.val] _ _ _ _ h with hc | ⟨hkey, htops⟩
  · exact Or.inl hc
  have hpos : LayerPosition.atLayer vp p j = LayerPosition.atLayer vp p' j :=
    mb_pos_of_key hS _ _ hkey
  by_cases hm : layerMsg pkSeed p s M j.val = layerMsg pkSeed p' s M' j.val
  · exact Or.inr (Or.inr ⟨hpos, hm⟩)
  have htops' : wotsPkFromSigTops prims (s[j.val]).wots (layerMsg pkSeed p s M j.val) pkSeed
        (layerWotsAdrs p j) =
      wotsPkFromSigTops prims (s[j.val]).wots (layerMsg pkSeed p' s M' j.val) pkSeed
        (layerWotsAdrs p j) := by
    have e : layerWotsAdrs p j = layerWotsAdrs p' j := by
      unfold layerWotsAdrs; rw [hpos]
    rw [e] at ⊢
    conv_lhs => rw [← e]
    exact htops
  rcases mb_wots hS pkSeed _ _ _ _ hm htops' with hc | hc
  · left
    refine hc.mono (fun c hc => col_mem_bind_left _ (col_mem_bind_left _ hc))
      (fun c hc => ?_)
    have e : layerWotsAdrs p j = wotsLeafAdrs (LayerPosition.atLayer vp p' j).toAdrs
        (LayerPosition.atLayer vp p' j).leaf.val := by
      unfold layerWotsAdrs; rw [hpos]
    rw [e] at hc
    exact col_mem_bind_left _ (col_mem_bind_left _ hc)
  · exact Or.inr (Or.inl hc)

/-- The descent from layer `j` to layer zero. -/
theorem mb_descend (hS : Structural vp prims) :
    ∀ (j : ℕ), j < vp.params.d →
    layerMsg pkSeed p s M (j + 1) = layerMsg pkSeed p' s M' (j + 1) →
    mb_Coll pkSeed
        (col_calls (GeneralHypertree.pkFromSigM vp prims.core M s pkSeed p :
          OracleComp (publicHashSpec prims.core) prims.Y))
        (col_calls (GeneralHypertree.pkFromSigM vp prims.core M' s pkSeed p' :
          OracleComp (publicHashSpec prims.core) prims.Y)) ∨
      (∃ j : Fin vp.params.d, mb_chainCycle pkSeed (layerWotsAdrs p j) (s[j.val]).wots) ∨
      (LayerPosition.initial vp p = LayerPosition.initial vp p' ∧ M = M') := by
  have hcF := (col_pkFromSig pkSeed p s M).2
  have hcH := (col_pkFromSig pkSeed p' s M').2
  intro j
  induction j with
  | zero =>
    intro hj h
    rcases mb_layer pkSeed p p' s M M' hS ⟨0, hj⟩ h with hc | hc | ⟨hpos, hm⟩
    · exact Or.inl (hc.mono (hcF _) (hcH _))
    · exact Or.inr (Or.inl ⟨_, hc⟩)
    · refine Or.inr (Or.inr ⟨?_, hm⟩)
      have e := LayerPosition.atLayer_zero_eq_initial vp p
      have e' := LayerPosition.atLayer_zero_eq_initial vp p'
      rw [← e, ← e']
      exact hpos
  | succ j ih =>
    intro hj h
    rcases mb_layer pkSeed p p' s M M' hS ⟨j + 1, hj⟩ h with hc | hc | ⟨-, hm⟩
    · exact Or.inl (hc.mono (hcF _) (hcH _))
    · exact Or.inr (Or.inl ⟨_, hc⟩)
    · exact ih (by omega) hm

end Descent

/-! ## The extraction theorem -/

/-- The two digests agree on every bit verification reads: the hypertree tree and leaf and the
FORS index of every tree. For different messages this is a collision of `H_msg` on those bits. -/
def mb_hmsgColl (q q' : DigestParts vp.params) : Prop :=
  q.idxTree = q'.idxTree ∧ q.idxLeaf = q'.idxLeaf ∧
    ∀ i, i < vp.params.k → forsIdx vp.params q.md.toList i = forsIdx vp.params q'.md.toList i

section Main

variable [DecidableEq prims.Y]

/-- **Message binding, extraction.** If one signature `sig` verifies under one public key `pk`
for `msg` and for `msg'`, then either `H_msg` gives both messages the same digest on the bits
verification reads, or the two verifications make different tweakable-hash calls with equal
output, or a WOTS+ chain of `sig` on the path of `msg` has a cycle. -/
theorem messageBinding_extract (hS : Structural vp prims) (pk : PublicKeyCore prims.core)
    (msg msg' : List Byte) (sig : GeneralScheme.SignatureCore vp prims.core)
    (hv : GeneralScheme.verifyInternal vp prims msg sig pk = true)
    (hv' : GeneralScheme.verifyInternal vp prims msg' sig pk = true) :
    mb_hmsgColl (digestParts pk sig.randomness msg) (digestParts pk sig.randomness msg') ∨
      mb_Coll pk.pkSeed (verifyCalls pk msg sig) (verifyCalls pk msg' sig) ∨
      ∃ j : Fin vp.params.d, mb_chainCycle pk.pkSeed
        (layerWotsAdrs (digestParts pk sig.randomness msg) j) (sig.hypertree[j.val]).wots := by
  rw [GeneralScheme.verifyInternal_eq_decide] at hv hv'
  have h1 := of_decide_eq_true hv
  have h2 := of_decide_eq_true hv'
  change GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors
      (digestParts pk sig.randomness msg).md.toList pk.pkSeed
      (digestParts pk sig.randomness msg).forsAdrs) sig.hypertree pk.pkSeed
      (digestParts pk sig.randomness msg) = pk.pkRoot at h1
  change GeneralHypertree.pkFromSig vp prims (forsPkFromSig prims sig.fors
      (digestParts pk sig.randomness msg').md.toList pk.pkSeed
      (digestParts pk sig.randomness msg').forsAdrs) sig.hypertree pk.pkSeed
      (digestParts pk sig.randomness msg') = pk.pkRoot at h2
  rw [col_verifyCalls_eq, col_verifyCalls_eq]
  generalize hq : digestParts pk sig.randomness msg = q at h1 ⊢
  generalize hq' : digestParts pk sig.randomness msg' = q' at h2 ⊢
  set M := forsPkFromSig prims sig.fors q.md.toList pk.pkSeed q.forsAdrs with hM
  set M' := forsPkFromSig prims sig.fors q'.md.toList pk.pkSeed q'.forsAdrs with hM'
  rw [(col_pkFromSig pk.pkSeed q sig.hypertree M).1] at h1
  rw [(col_pkFromSig pk.pkSeed q' sig.hypertree M').1] at h2
  have hroot := h1.trans h2.symm
  have hd := vp.valid.d_pos
  obtain ⟨d0, hd0⟩ : ∃ d0, vp.params.d = d0 + 1 := ⟨vp.params.d - 1, by omega⟩
  rw [hd0] at hroot
  rcases mb_descend pk.pkSeed q q' sig.hypertree M M' hS d0 (by omega) hroot with
    hc | hc | ⟨hpos, hm⟩
  · exact Or.inr (Or.inl (hc.mono (fun c hc => List.mem_append_right _ hc)
      (fun c hc => List.mem_append_right _ hc)))
  · exact Or.inr (Or.inr hc)
  have htree : q.idxTree = q'.idxTree := Fin.ext (by
    have := congrArg (fun r : LayerPosition vp => r.tree.val) hpos
    simpa using this)
  have hleaf : q.idxLeaf = q'.idxLeaf := Fin.ext (by
    have := congrArg (fun r : LayerPosition vp => r.leaf.val) hpos
    simpa using this)
  have hfa : q'.forsAdrs = (BottomPosition.ofDigestParts vp q).forsAdrs := by
    rw [BottomPosition.forsAdrs_ofDigestParts]
    unfold DigestParts.forsAdrs
    rw [htree, hleaf]
  have hfa0 : q.forsAdrs = (BottomPosition.ofDigestParts vp q).forsAdrs :=
    (BottomPosition.forsAdrs_ofDigestParts vp q).symm
  rw [hM, hM', hfa, hfa0] at hm
  rcases mb_fors hS pk.pkSeed sig.fors q.md.toList q'.md.toList _ hm with hc | hc
  · refine Or.inr (Or.inl (hc.mono (fun c hc => ?_) (fun c hc => ?_)))
    · rw [hfa0]; exact List.mem_append_left _ hc
    · rw [hfa]; exact List.mem_append_left _ hc
  · exact Or.inl ⟨htree, hleaf, hc⟩

end Main

/-! ## The message-binding game -/

section Game

variable [DecidableEq prims.Y]

/-- An output `(pk, msg, msg', sig)` of a message-binding adversary. -/
abbrev MbsOut (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  PublicKeyCore prims.core × List Byte × List Byte × GeneralScheme.SignatureCore vp prims.core

/-- The adversary wins message binding: two different messages, one signature valid for both
under one public key, all of its choosing. -/
def mbsWin (o : MbsOut vp prims) : Prop :=
  o.2.1 ≠ o.2.2.1 ∧ GeneralScheme.verifyInternal vp prims o.2.1 o.2.2.2 o.1 = true ∧
    GeneralScheme.verifyInternal vp prims o.2.2.1 o.2.2.2 o.1 = true

/-- The output is an `H_msg` collision on the bits verification reads. -/
def mbsHmsg (o : MbsOut vp prims) : Prop :=
  o.2.1 ≠ o.2.2.1 ∧ mb_hmsgColl (digestParts o.1 o.2.2.2.randomness o.2.1)
    (digestParts o.1 o.2.2.2.randomness o.2.2.1)

/-- The output's two verifications make different tweakable-hash calls with equal output. -/
def mbsThash (o : MbsOut vp prims) : Prop :=
  mb_Coll o.1.pkSeed (verifyCalls o.1 o.2.1 o.2.2.2) (verifyCalls o.1 o.2.2.1 o.2.2.2)

/-- The output's signature has a WOTS+ chain cycle on the hypertree path of the first message. -/
def mbsCycle (o : MbsOut vp prims) : Prop :=
  ∃ j : Fin vp.params.d, mb_chainCycle o.1.pkSeed
    (layerWotsAdrs (digestParts o.1 o.2.2.2.randomness o.2.1) j) (o.2.2.2.hypertree[j.val]).wots

/-- **Message binding.** For every message-binding adversary `A`, the probability that it wins
is at most the probability that its output is an `H_msg` collision on the bits verification
reads, plus the probability that it exhibits a tweakable-hash collision (across tweaks), plus
the probability that it exhibits a WOTS+ chain cycle. Each event is an explicit witness read
off `A`'s output. -/
theorem messageBinding_bound (hS : Structural vp prims) [MeasurableSpace (MbsOut vp prims)]
    (A : ProbComp (MbsOut vp prims)) :
    𝒟[A] {o | mbsWin o} ≤
      𝒟[A] {o | mbsHmsg o} + 𝒟[A] {o | mbsThash o} + 𝒟[A] {o | mbsCycle o} := by
  have hsub : {o : MbsOut vp prims | mbsWin o} ⊆
      ({o | mbsHmsg o} ∪ {o | mbsThash o}) ∪ {o | mbsCycle o} := by
    rintro ⟨pk, msg, msg', sig⟩ ⟨hne, hv, hv'⟩
    rcases messageBinding_extract hS pk msg msg' sig hv hv' with h | h | h
    · exact Or.inl (Or.inl ⟨hne, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  calc 𝒟[A] {o | mbsWin o}
      ≤ 𝒟[A] (({o | mbsHmsg o} ∪ {o | mbsThash o}) ∪ {o | mbsCycle o}) := MeasureTheory.measure_mono hsub
    _ ≤ 𝒟[A] ({o | mbsHmsg o} ∪ {o | mbsThash o}) + 𝒟[A] {o | mbsCycle o} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ 𝒟[A] {o | mbsHmsg o} + 𝒟[A] {o | mbsThash o} + 𝒟[A] {o | mbsCycle o} := by
        gcongr
        exact MeasureTheory.measure_union_le _ _

end Game

end Reduction

#print axioms Reduction.messageBinding_extract
#print axioms Reduction.messageBinding_bound
