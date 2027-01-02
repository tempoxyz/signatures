import Lean.Data.Json
import Spec

/-!
# fips-acvp-kat

Compiled validator that runs the executable FIPS 204 (`Spec.Fips204`) and FIPS 205
(`Spec.Fips205`) specifications against every NIST ACVP JSON test vector shipped in this
repository:

- `ml-dsa/tests/{key-gen,sig-gen,sig-ver}.json`
- `slh-dsa/tests/acvp/SLH-DSA-{keyGen,sigGen,sigVer}-FIPS205/internalProjection.json`

The JSON files are parsed with `Lean.Data.Json`; every vector becomes one pure job that is
evaluated on the Lean task pool. The process exits with status 1 if any vector fails, if a
file cannot be parsed, or if a field is missing or malformed.

Usage (from the repository root):

    proofs/acvp-kat/.lake/build/bin/fips-acvp-kat [--root DIR] [--only CATEGORY]...

`CATEGORY` is one of `ml-dsa-keygen`, `ml-dsa-siggen`, `ml-dsa-sigver`, `slh-dsa-keygen`,
`slh-dsa-siggen`, `slh-dsa-sigver`.
-/

open Lean

namespace AcvpKat

abbrev Bytes := List UInt8

/-! ## Hex decoding -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexDecodeGo : List Char → Bytes → Option Bytes
  | [], acc => some acc.reverse
  | [_], _ => none
  | a :: b :: rest, acc =>
    match hexVal a, hexVal b with
    | some hi, some lo => hexDecodeGo rest (UInt8.ofNat (16 * hi + lo) :: acc)
    | _, _ => none

/-- An odd number of hex digits cannot encode whole bytes. -/
theorem hexDecodeGo_odd : ∀ (cs : List Char) (acc : Bytes),
    cs.length % 2 = 1 → hexDecodeGo cs acc = none
  | [], _, h => by simp at h
  | [_], _, _ => rfl
  | a :: b :: cs, acc, h => by
    simp only [hexDecodeGo]
    split
    · apply hexDecodeGo_odd
      simp only [List.length_cons] at h
      omega
    · rfl

def hexDecode (s : String) : Option Bytes := hexDecodeGo s.toList []

/-! ## JSON field access (fail-closed) -/

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def fieldStr (j : Json) (k : String) : Except String String := do
  (← field j k).getStr?

def fieldStrD (j : Json) (k d : String) : Except String String :=
  match j.getObjVal? k with
  | .ok v => v.getStr?
  | .error _ => .ok d

def fieldNat (j : Json) (k : String) : Except String Nat := do
  (← field j k).getNat?

def fieldBool (j : Json) (k : String) : Except String Bool := do
  (← field j k).getBool?

def fieldBoolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .ok v => v.getBool?
  | .error _ => .ok d

def fieldArr (j : Json) (k : String) : Except String (Array Json) := do
  (← field j k).getArr?

def fieldHex (j : Json) (k : String) : Except String Bytes := do
  let s ← fieldStr j k
  match hexDecode s with
  | some b => pure b
  | none => throw s!"field '{k}' is not valid hex"

def fieldHexOpt (j : Json) (k : String) : Except String (Option Bytes) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok _ => do pure (some (← fieldHex j k))

/-- `messageLength` (in bits), when present, must agree with the decoded message. -/
def checkMessageLength (tc : Json) (msg : Bytes) : Except String Unit :=
  match tc.getObjVal? "messageLength" with
  | .error _ => .ok ()
  | .ok v => do
    let bits ← v.getNat?
    if bits = 8 * msg.length then pure ()
    else throw s!"messageLength {bits} does not match message of {msg.length} bytes"

/-! ## Jobs and outcomes -/

structure Outcome where
  ok : Bool
  detail : String

/-- How a test case was treated. -/
inductive Disposition where
  | run (job : Unit → Outcome)
  | skip (reason : String)

instance : Inhabited Disposition := ⟨.skip ""⟩

structure Case where
  category : String
  paramSet : String
  tgId : Nat
  tcId : Nat
  disposition : Disposition
  deriving Inhabited

def pass : Outcome := { ok := true, detail := "" }
def fail (msg : String) : Outcome := { ok := false, detail := msg }

def firstDiff : Bytes → Bytes → Nat → Option Nat
  | [], [], _ => none
  | a :: as, b :: bs, i => if a == b then firstDiff as bs (i + 1) else some i
  | _, _, i => some i

def compareBytes (what : String) (got expected : Bytes) : Option String :=
  if got == expected then none
  else
    let pos := (firstDiff got expected 0).getD 0
    some s!"{what} mismatch (got {got.length} bytes, expected {expected.length}, first difference at byte {pos})"

/-! ## ML-DSA (FIPS 204) -/

def mlDsaParams : String → Option Spec.Fips204.Params
  | "ML-DSA-44" => some Spec.Fips204.mlDsa44
  | "ML-DSA-65" => some Spec.Fips204.mlDsa65
  | "ML-DSA-87" => some Spec.Fips204.mlDsa87
  | _ => none

/-- Recompute the public key `pk = ρ ‖ t₁` from an expanded secret key
    (FIPS 204 Algorithm 6 lines 5-8 applied to `skDecode(sk)`), and require that
    `H(pk, 64)` equals the `tr` stored in the secret key. -/
def mlDsaPkFromSk (p : Spec.Fips204.Params) (sk : Bytes) : Option Bytes := do
  let (rho, _, tr, s1, s2, _) ← Spec.Fips204.decodeSk p sk
  let aHat ← Spec.Fips204.expandA p rho
  let as1 := Spec.Fips204.matVecInv p aHat (s1.map Spec.Ntt.ntt)
  let t := Array.ofFn (n := p.k) fun i => Spec.Ntt.polyAdd as1[i.val]! s2[i.val]!
  let pk := Spec.Fips204.encodePk p rho (Spec.Fips204.power2RoundVec t).1
  if Spec.Keccak.shake256 pk 64 == tr then some pk else none

/-- Upper bound on the number of FIPS 204 Algorithm 7 rejection-loop attempts. -/
def mlDsaSignFuel : Nat := 1000

def mlDsaKeyGenJob (p : Spec.Fips204.Params) (seed pk sk : Bytes) : Unit → Outcome := fun _ =>
  match Spec.Fips204.keyGenInternal p seed with
  | none => fail "keyGenInternal returned none"
  | some (pk', sk') =>
    match compareBytes "pk" pk' pk, compareBytes "sk" sk' sk with
    | none, none => pass
    | some e, _ => fail e
    | _, some e => fail e

/-- Signing interface for one ML-DSA / SLH-DSA test group. -/
inductive Iface where
  /-- Internal interface: the vector message is `M'`. -/
  | internal
  /-- External pure interface: `M' = 0 ‖ |ctx| ‖ ctx ‖ M`. -/
  | externalPure (ctx : Bytes)

def mlDsaSigGenJob (p : Spec.Fips204.Params) (iface : Iface) (sk msg rnd sig : Bytes) :
    Unit → Outcome := fun _ =>
  let signed := match iface with
    | .internal => Spec.Fips204.signInternal p sk msg rnd mlDsaSignFuel
    | .externalPure ctx => Spec.Fips204.sign p sk msg ctx rnd mlDsaSignFuel
  match signed with
  | none => fail "signing returned none"
  | some sig' =>
    match compareBytes "signature" sig' sig with
    | some e => fail e
    | none =>
      match mlDsaPkFromSk p sk with
      | none => fail "could not recompute pk from sk (tr mismatch)"
      | some pk =>
        let ok := match iface with
          | .internal => Spec.Fips204.verifyInternal p pk msg sig
          | .externalPure ctx => Spec.Fips204.verify p pk msg ctx sig
        if ok then pass else fail "verification of the expected signature returned false"

def mlDsaSigVerJob (p : Spec.Fips204.Params) (iface : Iface) (pk msg sig : Bytes)
    (expected : Bool) : Unit → Outcome := fun _ =>
  let got := match iface with
    | .internal => Spec.Fips204.verifyInternal p pk msg sig
    | .externalPure ctx => Spec.Fips204.verify p pk msg ctx sig
  if got == expected then pass
  else fail s!"verification returned {got}, expected testPassed = {expected}"

/-! ## SLH-DSA (FIPS 205) -/

def slhDsaParams : String → Option Spec.Fips205.Params
  | "SLH-DSA-SHA2-128s" => some Spec.Fips205.sha2_128s
  | "SLH-DSA-SHA2-128f" => some Spec.Fips205.sha2_128f
  | "SLH-DSA-SHA2-192s" => some Spec.Fips205.sha2_192s
  | "SLH-DSA-SHA2-192f" => some Spec.Fips205.sha2_192f
  | "SLH-DSA-SHA2-256s" => some Spec.Fips205.sha2_256s
  | "SLH-DSA-SHA2-256f" => some Spec.Fips205.sha2_256f
  | "SLH-DSA-SHAKE-128s" => some Spec.Fips205.shake_128s
  | "SLH-DSA-SHAKE-128f" => some Spec.Fips205.shake_128f
  | "SLH-DSA-SHAKE-192s" => some Spec.Fips205.shake_192s
  | "SLH-DSA-SHAKE-192f" => some Spec.Fips205.shake_192f
  | "SLH-DSA-SHAKE-256s" => some Spec.Fips205.shake_256s
  | "SLH-DSA-SHAKE-256f" => some Spec.Fips205.shake_256f
  | _ => none

def slhDsaKeyGenJob (p : Spec.Fips205.Params) (skSeed skPrf pkSeed sk pk : Bytes) :
    Unit → Outcome := fun _ =>
  let (sk', pk') := Spec.Fips205.keyGenInternal p skSeed skPrf pkSeed
  match compareBytes "pk" pk' pk, compareBytes "sk" sk' sk with
  | none, none => pass
  | some e, _ => fail e
  | _, some e => fail e

/-- `optRand = none` selects the deterministic variant (`addrnd := PK.seed`). -/
def slhDsaSigGenJob (p : Spec.Fips205.Params) (iface : Iface) (sk msg : Bytes)
    (optRand : Option Bytes) (sig : Bytes) : Unit → Outcome := fun _ =>
  match Spec.Fips205.decodeSk p sk with
  | none => fail s!"sk has {sk.length} bytes, expected {p.skBytes}"
  | some parts =>
    let rnd := optRand.getD parts.pkSeed
    let signed := match iface with
      | .internal =>
        some (match optRand with
          | none => Spec.Fips205.signInternalDet p sk msg
          | some r => Spec.Fips205.signInternal p sk msg r)
      | .externalPure ctx => Spec.Fips205.sign p sk msg ctx rnd
    match signed with
    | none => fail "signing returned none"
    | some sig' =>
      match compareBytes "signature" sig' sig with
      | some e => fail e
      | none =>
        let pk := Spec.Fips205.encodePk { pkSeed := parts.pkSeed, pkRoot := parts.pkRoot }
        let ok := match iface with
          | .internal => Spec.Fips205.verifyInternal p pk msg sig
          | .externalPure ctx => Spec.Fips205.verify p pk msg ctx sig
        if ok then pass else fail "verification of the expected signature returned false"

def slhDsaSigVerJob (p : Spec.Fips205.Params) (iface : Iface) (pk msg sig : Bytes)
    (expected : Bool) : Unit → Outcome := fun _ =>
  let got := match iface with
    | .internal => Spec.Fips205.verifyInternal p pk msg sig
    | .externalPure ctx => Spec.Fips205.verify p pk msg ctx sig
  if got == expected then pass
  else fail s!"verification returned {got}, expected testPassed = {expected}"

/-! ## Test-group interpretation -/

/-- Group-level interface selection. Returns `.error reason` for groups the
    specification does not cover (pre-hash or external-μ variants), which are skipped
    and reported. Groups without a `signatureInterface` field are internal projections. -/
def groupInterface (g : Json) : Except String (Except String Bool) := do
  let si ← fieldStrD g "signatureInterface" "internal"
  let ph ← fieldStrD g "preHash" "pure"
  let extMu ← fieldBoolD g "externalMu" false
  if extMu then
    return .error "externalMu groups are not covered by the specification"
  match si, ph with
  | "internal", _ => return .ok false
  | "external", "pure" => return .ok true
  | "external", "preHash" => return .error "preHash groups are not covered by the specification"
  | _, _ => throw s!"unsupported signatureInterface/preHash combination: {si}/{ph}"

def testIface (external : Bool) (tc : Json) : Except String Iface := do
  if external then
    let ctx ← match tc.getObjVal? "context" with
      | .error _ => pure []
      | .ok _ => fieldHex tc "context"
    pure (.externalPure ctx)
  else
    pure .internal

abbrev CaseBuilder := (paramSet : String) → (group tc : Json) → Except String Disposition

def mlDsaKeyGenCase : CaseBuilder := fun ps _ tc => do
  let some p := mlDsaParams ps | throw s!"unknown parameter set {ps}"
  pure (.run (mlDsaKeyGenJob p (← fieldHex tc "seed") (← fieldHex tc "pk") (← fieldHex tc "sk")))

def mlDsaSigGenCase : CaseBuilder := fun ps g tc => do
  let some p := mlDsaParams ps | throw s!"unknown parameter set {ps}"
  match ← groupInterface g with
  | .error reason => pure (.skip reason)
  | .ok external =>
    let iface ← testIface external tc
    let det ← fieldBool g "deterministic"
    let rnd ← if det then pure (List.replicate 32 0) else fieldHex tc "rnd"
    if rnd.length ≠ 32 then throw s!"rnd has {rnd.length} bytes"
    let msg ← fieldHex tc "message"
    pure (.run (mlDsaSigGenJob p iface (← fieldHex tc "sk") msg rnd (← fieldHex tc "signature")))

def mlDsaSigVerCase : CaseBuilder := fun ps g tc => do
  let some p := mlDsaParams ps | throw s!"unknown parameter set {ps}"
  match ← groupInterface g with
  | .error reason => pure (.skip reason)
  | .ok external =>
    let iface ← testIface external tc
    let pk ← match tc.getObjVal? "pk" with
      | .ok _ => fieldHex tc "pk"
      | .error _ => fieldHex g "pk"
    pure (.run (mlDsaSigVerJob p iface pk (← fieldHex tc "message") (← fieldHex tc "signature")
      (← fieldBool tc "testPassed")))

def slhDsaKeyGenCase : CaseBuilder := fun ps _ tc => do
  let some p := slhDsaParams ps | throw s!"unknown parameter set {ps}"
  pure (.run (slhDsaKeyGenJob p (← fieldHex tc "skSeed") (← fieldHex tc "skPrf")
    (← fieldHex tc "pkSeed") (← fieldHex tc "sk") (← fieldHex tc "pk")))

def slhDsaSigGenCase : CaseBuilder := fun ps g tc => do
  let some p := slhDsaParams ps | throw s!"unknown parameter set {ps}"
  match ← groupInterface g with
  | .error reason => pure (.skip reason)
  | .ok external =>
    let iface ← testIface external tc
    let det ← fieldBool g "deterministic"
    let optRand ← if det then pure none else do
      let r ← fieldHex tc "additionalRandomness"
      if r.length ≠ p.n then throw s!"additionalRandomness has {r.length} bytes, expected {p.n}"
      pure (some r)
    let msg ← fieldHex tc "message"
    checkMessageLength tc msg
    pure (.run (slhDsaSigGenJob p iface (← fieldHex tc "sk") msg optRand (← fieldHex tc "signature")))

def slhDsaSigVerCase : CaseBuilder := fun ps g tc => do
  let some p := slhDsaParams ps | throw s!"unknown parameter set {ps}"
  match ← groupInterface g with
  | .error reason => pure (.skip reason)
  | .ok external =>
    let iface ← testIface external tc
    let pk ← match tc.getObjVal? "pk" with
      | .ok _ => fieldHex tc "pk"
      | .error _ => fieldHex g "pk"
    let msg ← fieldHex tc "message"
    checkMessageLength tc msg
    pure (.run (slhDsaSigVerJob p iface pk msg (← fieldHex tc "signature")
      (← fieldBool tc "testPassed")))

structure Source where
  category : String
  path : String
  algorithm : String
  mode : String
  build : CaseBuilder

def sources : List Source := [
  { category := "ml-dsa-keygen", path := "ml-dsa/tests/key-gen.json",
    algorithm := "ML-DSA", mode := "keyGen", build := mlDsaKeyGenCase },
  { category := "ml-dsa-siggen", path := "ml-dsa/tests/sig-gen.json",
    algorithm := "ML-DSA", mode := "sigGen", build := mlDsaSigGenCase },
  { category := "ml-dsa-sigver", path := "ml-dsa/tests/sig-ver.json",
    algorithm := "ML-DSA", mode := "sigVer", build := mlDsaSigVerCase },
  { category := "slh-dsa-keygen",
    path := "slh-dsa/tests/acvp/SLH-DSA-keyGen-FIPS205/internalProjection.json",
    algorithm := "SLH-DSA", mode := "keyGen", build := slhDsaKeyGenCase },
  { category := "slh-dsa-siggen",
    path := "slh-dsa/tests/acvp/SLH-DSA-sigGen-FIPS205/internalProjection.json",
    algorithm := "SLH-DSA", mode := "sigGen", build := slhDsaSigGenCase },
  { category := "slh-dsa-sigver",
    path := "slh-dsa/tests/acvp/SLH-DSA-sigVer-FIPS205/internalProjection.json",
    algorithm := "SLH-DSA", mode := "sigVer", build := slhDsaSigVerCase }
]

/-- Parse one ACVP file into its test cases. -/
def loadCases (root : System.FilePath) (src : Source) : IO (Array Case) := do
  let text ← IO.FS.readFile (root / src.path)
  let res : Except String (Array Case) := do
    let j ← Json.parse text
    let alg ← fieldStr j "algorithm"
    let mode ← fieldStr j "mode"
    if alg ≠ src.algorithm || mode ≠ src.mode then
      throw s!"expected {src.algorithm}/{src.mode}, found {alg}/{mode}"
    let groups ← fieldArr j "testGroups"
    let mut out : Array Case := #[]
    for g in groups do
      let tgId ← fieldNat g "tgId"
      let ps ← fieldStr g "parameterSet"
      let tt ← fieldStrD g "testType" "AFT"
      if tt ≠ "AFT" then throw s!"tgId {tgId}: unsupported testType {tt}"
      for tc in ← fieldArr g "tests" do
        let tcId ← fieldNat tc "tcId"
        let disp ← match src.build ps g tc with
          | .ok d => pure d
          | .error e => throw s!"tgId {tgId} tcId {tcId}: {e}"
        out := out.push { category := src.category, paramSet := ps, tgId, tcId, disposition := disp }
    pure out
  match res with
  | .ok cs => pure cs
  | .error e => throw (IO.userError s!"{src.path}: {e}")

/-! ## Scheduling -/

/-- Rough relative cost of a vector (number of tweakable-hash calls for SLH-DSA, with
    SHAKE weighted twice SHA-2), used only to start the longest jobs first. -/
def estimatedCost (c : Case) : Nat :=
  match slhDsaParams c.paramSet with
  | none => 1
  | some p =>
    let fam := if p.family == .shake then 2 else 1
    let leaf := p.len * p.w
    if c.category == "slh-dsa-siggen" then
      fam * (p.d * 2 ^ p.hp * leaf + 3 * p.k * 2 ^ p.a)
    else if c.category == "slh-dsa-keygen" then
      fam * 2 ^ p.hp * leaf
    else
      fam * p.d * leaf

/-! ## Reporting -/

structure Tally where
  pass : Nat := 0
  fail : Nat := 0
  skip : Nat := 0

def bump (xs : List (String × Tally)) (k : String) (f : Tally → Tally) : List (String × Tally) :=
  if xs.any (·.1 == k) then xs.map fun (k', t) => if k' == k then (k', f t) else (k', t)
  else xs ++ [(k, f {})]

structure Config where
  root : System.FilePath := "."
  only : List String := []
  params : List String := []
  /-- `(k, n)`: run only the selected vectors whose position is `k` modulo `n`. -/
  shard : Nat × Nat := (0, 1)
  progress : Bool := false

def parseShard (s : String) : Option (Nat × Nat) :=
  match s.splitOn "/" with
  | [k, n] =>
    match k.toNat?, n.toNat? with
    | some k, some n => if k < n then some (k, n) else none
    | _, _ => none
  | _ => none

def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--root" :: d :: rest, c => parseArgs rest { c with root := d }
  | "--progress" :: rest, c => parseArgs rest { c with progress := true }
  | "--param" :: p :: rest, c => parseArgs rest { c with params := c.params ++ [p] }
  | "--shard" :: s :: rest, c =>
    match parseShard s with
    | some kn => parseArgs rest { c with shard := kn }
    | none => .error s!"invalid shard {s} (expected K/N with K < N)"
  | "--only" :: k :: rest, c =>
    if sources.any (·.category == k) then parseArgs rest { c with only := c.only ++ [k] }
    else .error s!"unknown category {k}"
  | a :: _, _ => .error s!"unknown argument {a}"

/-- Wait for every task, in completion order, reporting each result as it arrives. -/
def collect (t0 : Nat) (progress : Bool) (cases : Array Case) :
    Nat → List (Task (Nat × Outcome)) → Array (Option Outcome) → IO (Array (Option Outcome))
  | 0, _, acc => pure acc
  | _ + 1, [], acc => pure acc
  | fuel + 1, t :: ts, acc => do
    let (i, o) ← IO.waitAny (t :: ts) (by simp)
    if progress then
      let c := cases[i]!
      let now ← IO.monoMsNow
      IO.println s!"[{(now - t0) / 1000}s] {if o.ok then "ok  " else "FAIL"} {c.category} {c.paramSet} tgId={c.tgId} tcId={c.tcId}"
      (← IO.getStdout).flush
    let mut rest : List (Task (Nat × Outcome)) := []
    for u in t :: ts do
      if (← IO.hasFinished u) && u.get.1 == i then pure () else rest := u :: rest
    collect t0 progress cases fuel rest.reverse (acc.set! i (some o))

def run (cfg : Config) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let selected := sources.filter fun s => cfg.only.isEmpty || cfg.only.contains s.category
  let mut all : Array Case := #[]
  for src in selected do
    all := all ++ (← loadCases cfg.root src)
  let pool := all.filter fun c => cfg.params.isEmpty || cfg.params.contains c.paramSet
  let (shardK, shardN) := cfg.shard
  let cases := ((pool.toList.zip (List.range pool.size)).filter fun (_, i) => i % shardN = shardK).map
    (·.1) |>.toArray
  if shardN > 1 || !cfg.params.isEmpty then
    IO.println s!"selected {cases.size} vectors (shard {shardK}/{shardN}, parameter sets {cfg.params})"
  -- Launch every vector as an independent pure task, most expensive first.
  let order := (cases.toList.zip (List.range cases.size)).mergeSort fun a b =>
    estimatedCost a.1 ≥ estimatedCost b.1
  let mut tasks : List (Task (Nat × Outcome)) := []
  for (c, i) in order do
    match c.disposition with
    | .run job => tasks := tasks ++ [Task.spawn fun _ => (i, job ())]
    | .skip _ => pure ()
  let results ← collect t0 cfg.progress cases (tasks.length + 1) tasks
    (Array.replicate cases.size none)
  let mut perCat : List (String × Tally) := []
  let mut perParam : List (String × Tally) := []
  let mut failures : Nat := 0
  for i in List.range cases.size do
    let c := cases[i]!
    let key := s!"{c.category} {c.paramSet}"
    match c.disposition, results[i]! with
    | .skip reason, _ =>
      IO.println s!"SKIP {c.category} {c.paramSet} tgId={c.tgId} tcId={c.tcId}: {reason}"
      perCat := bump perCat c.category fun t => { t with skip := t.skip + 1 }
      perParam := bump perParam key fun t => { t with skip := t.skip + 1 }
    | .run _, some o =>
      if o.ok then
        perCat := bump perCat c.category fun t => { t with pass := t.pass + 1 }
        perParam := bump perParam key fun t => { t with pass := t.pass + 1 }
      else
        failures := failures + 1
        IO.println s!"FAIL {c.category} {c.paramSet} tgId={c.tgId} tcId={c.tcId}: {o.detail}"
        perCat := bump perCat c.category fun t => { t with fail := t.fail + 1 }
        perParam := bump perParam key fun t => { t with fail := t.fail + 1 }
    | .run _, none =>
      failures := failures + 1
      IO.println s!"FAIL {c.category} tgId={c.tgId} tcId={c.tcId}: no result"
  IO.println "== per parameter set =="
  for (k, t) in perParam do
    IO.println s!"  {k}: {t.pass} pass, {t.fail} fail, {t.skip} skipped"
  IO.println "== per file =="
  let mut tot : Tally := {}
  for (k, t) in perCat do
    let src := (sources.find? (·.category == k)).map (·.path) |>.getD k
    IO.println s!"  {k} ({src}): {t.pass}/{t.pass + t.fail + t.skip} pass, {t.fail} fail, {t.skip} skipped"
    tot := { pass := tot.pass + t.pass, fail := tot.fail + t.fail, skip := tot.skip + t.skip }
  let t1 ← IO.monoMsNow
  IO.println s!"TOTAL: {tot.pass} pass, {tot.fail} fail, {tot.skip} skipped of {cases.size} vectors in {(t1 - t0)} ms"
  if failures = 0 && tot.pass + tot.skip = cases.size && cases.size > 0 then
    IO.println "PASS fips-acvp-kat"
    pure 0
  else
    IO.println "FAIL fips-acvp-kat"
    pure 1

end AcvpKat

def main (args : List String) : IO UInt32 := do
  match AcvpKat.parseArgs args {} with
  | .error e =>
    IO.eprintln s!"error: {e}"
    pure 2
  | .ok cfg => AcvpKat.run cfg
