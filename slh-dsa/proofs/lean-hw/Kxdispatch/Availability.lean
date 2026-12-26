import Kxdispatch.Proof

open Aeneas Aeneas.Std Result
namespace slhdsa.Kxdispatch

/-- Project the register observations of a fresh detector invocation. The
XSAVE test guards both XGETBV reads. Both use index zero. -/
structure FeatureSample where
  leaf1Ecx : BitVec 32
  leaf7Ebx : BitVec 32
  xcr0First : BitVec 64
  xcr0Second : BitVec 64

private def passesTest {n : Nat} (value mask : BitVec n) : Bool :=
  (~~~value &&& mask) == 0

private theorem passesTest_iff {n : Nat} (value mask : BitVec n) :
    passesTest value mask = true ↔ value &&& mask = mask := by
  simp only [passesTest, beq_iff_eq]
  constructor
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i live
    have bit := congrArg (fun x : BitVec n => x.getLsbD i) eq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, live, decide_true, Bool.true_and] at bit
    cases a : value.getLsbD i <;> cases b : mask.getLsbD i <;> simp [a,b] at bit ⊢
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i live
    have bit := congrArg (fun x : BitVec n => x.getLsbD i) eq
    simp only [BitVec.getLsbD_and] at bit
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, live, decide_true, Bool.true_and]
    cases a : value.getLsbD i <;> cases b : mask.getLsbD i <;> simp only [a,b] at bit ⊢ <;>
      first | contradiction | simp

/-- Acceptance from the compiler's inverted TEST operations and the low
bit of each shifted feature word. The high bits of XCR0 are immaterial. -/
def detector (sample : FeatureSample) : Bool :=
  if passesTest sample.leaf1Ecx 201326592 then
    ((sample.leaf7Ebx >>> 16).getLsbD 0 && passesTest sample.xcr0First 230) &&
    ((sample.leaf7Ebx >>> 30).getLsbD 0 && passesTest sample.xcr0Second 230)
  else false

theorem detector_true (sample : FeatureSample) : detector sample = true ↔
    sample.leaf1Ecx &&& 0x0c000000 = 0x0c000000 ∧
    sample.leaf7Ebx.getLsbD 16 = true ∧ sample.leaf7Ebx.getLsbD 30 = true ∧
    sample.xcr0First &&& 0xe6 = 0xe6 ∧ sample.xcr0Second &&& 0xe6 = 0xe6 := by
  unfold detector
  split <;> simp_all [passesTest_iff]; tauto

/-- Register observations of a fresh `has_avx2` detector invocation. Its
single XGETBV read uses index zero and is guarded by the same XSAVE test. -/
structure Avx2Sample where
  leaf1Ecx : BitVec 32
  leaf7Ebx : BitVec 32
  xcr0 : BitVec 64

/-- The compiled `has_avx2` acceptance: XSAVE and OSXSAVE, then the AVX
bit of leaf one, the AVX2 bit of leaf seven and the XMM/YMM state in XCR0. -/
def avx2Detector (sample : Avx2Sample) : Bool :=
  if passesTest sample.leaf1Ecx 201326592 then
    (sample.leaf1Ecx >>> 28).getLsbD 0 && (sample.leaf7Ebx >>> 5).getLsbD 0 && passesTest sample.xcr0 6
  else false

theorem avx2Detector_true (sample : Avx2Sample) : avx2Detector sample = true ↔
    sample.leaf1Ecx &&& 0x0c000000 = 0x0c000000 ∧ sample.leaf1Ecx.getLsbD 28 = true ∧
    sample.leaf7Ebx.getLsbD 5 = true ∧ sample.xcr0 &&& 0x6 = 0x6 := by
  unfold avx2Detector
  split <;> simp_all [passesTest_iff]

/-- The width-eight decision Rust takes: either detector enables a kernel. -/
def fullDetector (sample : FeatureSample) (avx2 : Avx2Sample) : Bool :=
  detector sample || avx2Detector avx2

theorem fullDetector_true (sample : FeatureSample) (avx2 : Avx2Sample) :
    fullDetector sample avx2 = true ↔ detector sample = true ∨ avx2Detector avx2 = true := by
  simp [fullDetector]

/-- Relaxed loads may observe an earlier initial sentinel. If all samples
agree, that observation can only cause another identical detection. -/
def readDetector (cached : UInt8) (sample : FeatureSample) : Bool :=
  if cached = 255 then detector sample else cached = 1

def encoded (answer : Bool) : UInt8 := if answer then 1 else 0

/-- Each initializer may write after any number of overlapping probes.
Only the sentinel and the agreed encoded result occur in the history. -/
theorem cache_history (answer : Bool) (cell : UInt8)
    (history : Relation.ReflTransGen (fun (_ : UInt8) (next : UInt8) =>
      ∃ sample, detector sample = answer ∧ next = encoded (detector sample)) 255 cell) :
    cell = 255 ∨ cell = encoded answer := by
  cases history with
  | refl => exact .inl rfl
  | tail _ stored =>
    obtain ⟨sample,agrees,write⟩ := stored
    exact .inr (write.trans (congrArg encoded agrees))

theorem stable_cache (answer : Bool) (cached : UInt8) (sample : FeatureSample)
    (valid : cached = 255 ∨ cached = encoded answer) (agrees : detector sample = answer) :
    readDetector cached sample = answer := by
  rcases valid with rfl | rfl
  · simpa [readDetector] using agrees
  · cases answer <;> rfl

/-- The same width-eight branch with its observed Boolean supplied
explicitly. A false decision selects the portable caller's fallback. -/
@[instance_reducible] def machineWith (available : Bool) : ShakeBatch.Machine := ⟨8#usize,fun words => do
  massert available
  if GatherRust.avx512Available then KavxpermRust.shake256.parallel.avx512.permute words
  else Kavx2permRust.shake256.parallel.avx2.permute words⟩

theorem machineWith_original : machineWith detected = machine := by
  unfold machineWith machine
  congr 1
  funext words
  unfold KxdispatchRust.shake256.parallel.permute
  rw [available_eq]
  simp only [KxdispatchRust.sha256.x86.avx512_available,GatherRust.sha256.x86.avx512_available,bind_ok]

theorem machineWith_correct (available : Bool) (enabled : available = true) :
    @ShakeBatch.PermutationCorrect (machineWith available) := by
  intro s
  subst available
  change (do massert true; (if GatherRust.avx512Available then KavxpermRust.shake256.parallel.avx512.permute s else Kavx2permRust.shake256.parallel.avx2.permute s)) ⦃ _ => _ ⦄
  simp only [massert,ite_true,bind_ok]
  exact branch_correct s

end slhdsa.Kxdispatch
