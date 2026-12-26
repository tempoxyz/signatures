/-
Machine code of `slhdsa::shake256::permute` (with `oriented::permute` inlined) from the
static `aarch64-unknown-linux-musl` release build of `lean-bin/driver` (rust-pq `rust/` at
`main` @ 456f185, rustc 1.97.1, features `platform-sha2`, fat LTO, codegen-units 1; rebuild with
`lean-bin/build-elf.sh`). The ELF is pinned by SHA-256 below and
`permuteWords_eq_elf` proves these words are its bytes at the linked address.
-/
import Arm64
import Arm64.Trusted.Surface.FileBytes
import ProofLib

namespace KeccakBin.Code
open Arm64

set_option maxRecDepth 2000000 in
/-- The whole linked ELF, checked against its SHA-256 when this file is elaborated. -/
noncomputable def elfBytes : List (BitVec 8) :=
  file_bytes% "../bin/keccak-driver.elf" sha256 "8a20c03b3bef14a3771af25a5ef400051e352426fc2fc6cac4f4fffb223b7494"

/-- Link address of `_RNvNtCs3Sgj6bBZb40_6slhdsa8shake2567permute` (file offset 0x1e57c). -/
def permuteBase : BitVec 64 := 0x22e57c#64
/-- Link address of the 24-entry round-constant table read by `adr x12` (file offset 0x4038). -/
def rcBase : BitVec 64 := 0x204038#64

/-- The 244 instruction words of `permute`. -/
def permuteWords : List (BitVec 32) := [
    0xd10243ff#32, 0xa902fbff#32, 0xa9046ffc#32, 0xa90567fa#32, 0xa9065ff8#32, 0xa90757f6#32,
    0xa9084ff4#32, 0xa9402005#32, 0xf940601e#32, 0xa9412809#32, 0xf90003e0#32, 0xa9423c0e#32,
    0x93c8b106#32, 0xa9432010#32, 0x93c9ad32#32, 0x93ca554c#32, 0xa9440809#32, 0x93ce39d5#32,
    0x93d05211#32, 0x93c80d10#32, 0x93cf71e1#32, 0xa9450c08#32, 0x93c9b536#32, 0x93c2f449#32,
    0xa94a2c0d#32, 0x93c8050a#32, 0xa9462002#32, 0x93c3186e#32, 0xa9471c03#32, 0xa94b7019#32,
    0xf9001fe9#32, 0x93c26444#32, 0x93c82102#32, 0x93cdf9bb#32, 0xa9484c08#32, 0x93c76cf8#32,
    0x93c34869#32, 0x93cbdd7a#32, 0x93d99f39#32, 0x93dca79c#32, 0x93c89117#32, 0xa9492007#32,
    0x93d32a74#32, 0x93de0bd3#32, 0x93c73ce7#32, 0x93c8e103#32, 0x93c19020#32, 0x93cafd4b#32,
    0x93d89708#32, 0x93c650d8#32, 0x93d1b22a#32, 0x93cee9ce#32, 0x93d772ed#32, 0xaa0903e1#32,
    0x93da2749#32, 0xca050017#32, 0xca08017e#32, 0xca18015a#32, 0xa900bbe9#32, 0xca1e02f7#32,
    0xca0d01de#32, 0x93c49c8e#32, 0x93ccad84#32, 0xaa1303ec#32, 0x93d5cab3#32, 0xf9401ff5#32,
    0xa901a3e0#32, 0xca1e035a#32, 0x93d25651#32, 0x93d0f61e#32, 0x93d4da94#32, 0xaa0503e6#32,
    0x93d64ec5#32, 0x93c2e052#32, 0x93c7c4f0#32, 0x93db0b6f#32, 0x93d50eb6#32, 0x93c1b821#32,
    0x93c3207b#32, 0x93d96722#32, 0xca1103c7#32, 0xca1401d9#32, 0xca0400a0#32, 0xca100243#32,
    0xca1900e7#32, 0x93dc5f99#32, 0xca030000#32, 0x93ccf983#32, 0xca1302cc#32, 0xca1b0035#32,
    0xca15018c#32, 0xca0f02f7#32, 0xca09035a#32, 0xca0200e7#32, 0xca190000#32, 0xca03018c#32,
    0xcadafd88#32, 0xcac0ff55#32, 0xcaccfcfa#32, 0xcac7fee9#32, 0xcad7fc00#32, 0xf94017f7#32,
    0xd503201f#32, 0x10eac90c#32, 0xaa0f03fc#32, 0xca0e02ae#32, 0xca0202af#32, 0xca1e02a2#32,
    0xca1402a7#32, 0xca1102b5#32, 0xf8776991#32, 0xca04034c#32, 0xca120344#32, 0xca130014#32,
    0xa9414bf3#32, 0xca0a013e#32, 0xca03000a#32, 0xca160016#32, 0xca180137#32, 0xca1b0018#32,
    0xca100350#32, 0xca060106#32, 0xca13013b#32, 0xca190353#32, 0xca010019#32, 0xf94013e0#32,
    0xca0b010b#32, 0xca1c0103#32, 0xca120112#32, 0xca05035a#32, 0x8afefdc5#32, 0xca00011c#32,
    0x8aeeaa01#32, 0xf94007e8#32, 0xca0d012d#32, 0xca080128#32, 0xcac55629#32, 0xcac15fd1#32,
    0x8ae6b3c1#32, 0xf9000be9#32, 0x8af0e549#32, 0xf90013f1#32, 0x8aeac8d1#32, 0xcac1894a#32,
    0xcac975c5#32, 0x8af6bd69#32, 0x8aeba9ae#32, 0xf9000fea#32, 0x8aed41ea#32, 0xcad1561e#32,
    0xcac96581#32, 0x8aef7d89#32, 0xcace9ed1#32, 0xcaca1970#32, 0x8aece2ca#32, 0x8ae24c8b#32,
    0xcac945b6#32, 0x8ae4bf09#32, 0x8af8286c#32, 0xcacaa5ea#32, 0x8af38e8f#32, 0x8ae7a66d#32,
    0xcac9f84e#32, 0x8af71449#32, 0xcacc1c84#32, 0xf9001fea#32, 0xcacba2ea#32, 0x8ae3beeb#32,
    0x8afb14ec#32, 0xcacfd0e7#32, 0x8af5e74f#32, 0xcacb1f02#32, 0x8af29b6b#32, 0xcac93069#32,
    0xcacc5657#32, 0x8afac32c#32, 0xcacb4698#32, 0x8af4264b#32, 0xcacd4b74#32, 0x8afc650d#32,
    0xcacc5ebb#32, 0x8ae8f2ac#32, 0xcacb5263#32, 0x8af90b8b#32, 0xcacf2d13#32, 0xa94157e8#32,
    0xaa0503f2#32, 0xcacb3b5a#32, 0xf94017eb#32, 0xcacd9739#32, 0xcaccaf9c#32, 0xaa1e03ec#32,
    0x9100216b#32, 0xca060105#32, 0xf94013e6#32, 0xf103017f#32, 0xf90017eb#32, 0x54ffed21#32,
    0x93c650c8#32, 0xf94003ed#32, 0x93d2564b#32, 0x93ccad8c#32, 0x93cafd4a#32, 0x93c9b929#32,
    0xa90021a5#32, 0x93d5caa8#32, 0xa90131ab#32, 0x93c1902b#32, 0x93d1b22c#32, 0xa9022da8#32,
    0x93d0f608#32, 0x93d64ecb#32, 0xa94757f6#32, 0xa90321ac#32, 0xa94323fe#32, 0x93c80d08#32,
    0xa90421ab#32, 0x93cee9c8#32, 0x93c49c8b#32, 0xa90521aa#32, 0x93c2e048#32, 0x93d772ea#32,
    0xa90621ab#32, 0x93d89708#32, 0xa9465ff8#32, 0xa90721a9#32, 0x93d4da88#32, 0x93c7c4e9#32,
    0xa90821aa#32, 0x93c32068#32, 0x93db0b6a#32, 0xa90921a9#32, 0x93da2748#32, 0x93d96729#32,
    0xa94567fa#32, 0xa90a21aa#32, 0x93dc5f88#32, 0x93d3fa6a#32, 0xa9484ff4#32, 0xa9446ffc#32,
    0xa90b21a9#32, 0xf90061aa#32, 0x910243ff#32, 0xd65f03c0#32]

def permuteProg : Program := Program.ofWords 0x22e57c#64 permuteWords

open ProofLib.ProgramReflection ProofLib.GenDecodes

/-- The same words at base 0, for `word_tree_of%`. -/
def permuteTextProg : Program := Program.ofWords 0#64 permuteWords

set_option maxRecDepth 400000 in
def permuteProg_tree : WordTree := word_tree_of% permuteTextProg

set_option maxRecDepth 400000 in
theorem permuteProg_code_eq : permuteProg.code = permuteProg_tree.toBytes := by rfl_kernel

set_option maxRecDepth 400000 in
theorem permuteProg_tree_size : permuteProg_tree.checkSize? = some 244 := by rfl_kernel

theorem permuteProg_fetch_addr {off : Nat} {addr : BitVec 64} {inst : Instr}
    (h : permuteProg_tree.fetchDecodeAt off = some inst)
    (haddr : permuteBase + BitVec.ofNat 64 off = addr)
    (hb : Nat.ble off 0x10000 = true) :
    permuteProg.fetch addr = some inst :=
  haddr ▸ fetch_of_wordTree 244 permuteProg_code_eq permuteProg_tree_size h
    (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hb) (by decide))

-- One `@[simp, arm64_norm]` fetch theorem per instruction. Generation fails if any word
-- does not decode, so this line is also the instruction-coverage check.
gen_concrete_fetches permute permuteProg_tree permuteProg_fetch_addr 0x22e57c [(0x0, 0x3cc)]

set_option maxRecDepth 100000 in
/-- All 244 words sit at their link addresses: the hypothesis the symbolic stepper fetches from. -/
theorem permuteProg_hasCode : permuteProg.hasCode 0x22e57c#64 permuteWords := by decide +kernel

set_option maxRecDepth 4000000 in
/-- The words proved about are the bytes of the pinned ELF at file offset 0x1e57c. -/
theorem permuteCode_eq_elf : permuteProg.code = (elfBytes.drop 0x1e57c).take 976 := by
  rfl_kernel

end KeccakBin.Code
