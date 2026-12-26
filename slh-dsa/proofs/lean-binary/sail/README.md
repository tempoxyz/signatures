# Hand AArch64 model ↔ official Sail Arm model

This directory connects the hand-written AArch64 model `lean-binary/RpqBinary/Model.lean`
(`decode` + `exec`, unchanged) to the official Arm Sail model (sail-arm, `arm-v9.4-a`,
commit `329d500`), translated to Lean by Sail's Lean backend, for every instruction word that
occurs in `sail/objdump.txt` (the disassembly of the verified functions: 268 lines, 233
distinct words).

One command checks everything:

    bash ~/rpq-binary/scripts/check-binary-sail.sh          # STATES=200 MUTANTS=20 SEED=… optional
    REGEN=1 bash ~/rpq-binary/scripts/check-binary-sail.sh  # also regenerate the Sail slice + Lean

It (1) checks `bridge/RpqBinary/Model.lean` is byte-identical to `lean-binary/RpqBinary/Model.lean`,
(2) regenerates `Bridge/Words.lean` from the objdump, (3) asks the hand decoder what each word is
(`DumpDecode.lean`) and regenerates the per-word theorems (`sail/gen_proofs.py`), (4) builds the
Sail model, the bridge and all proofs, (5) runs `#print axioms` on every theorem and fails unless
each depends only on `[propext, Classical.choice, Quot.sound]`, and greps the bridge sources for
`sorry`/`native_decide`/`bv_decide`/`axiom`/`admit`, (6) runs the differential test, (7) runs the
differential test's mutation self-test. Exit 0 = all OK.

## Results

| Level | Classes | Words |
|---|---|---|
| **Proved** (`StepSim w`, one theorem per word) | addSubImm 41, addSubReg 24, logReg 41, extr 4, adrp 7 | 117 |
| **Proved** (`StepSimC w` = StepSim under the `Cfg` precondition) | bcond 20, bl 4, ret 1 | 25 |
| **Tested only** (differential test, 0 mismatches) | rev32 3, movi2d 1, ldp 18, stp 23, ldrImm 18, strImm 19, ldrReg 3 | 85 |
| Not covered: hand `decode` returns `none` | `mov w1,#0x4f`, `mov w1,#0x15` (movz), `sxtw x2,w0` (sbfm), three `b` (tail calls to `__rdl_*`) | 6 |

Differential test (`difftest STATES SEED`): 2000 states/word, seed 12345 → 454,000 runs over 233
words, 3,869 expected faults (both sides fault), **0 mismatches**; the default check (200 states)
→ 45,400 runs, 0 mismatches. Mutation self-test: every one of 220 mutated hand results
(each class, each observable) is caught.

### What is proved (`bridge/Bridge/Rel.lean`)

```lean
structure Rel (s : S) (st : St) : Prop where
  r  : ∀ i, i < 31 → gprVal st i = some (s.r i)        -- X0..X30  ↔ R0..R30
  sp : st.regs.get? SP_EL0 = some s.sp
  pc : st.regs.get? _PC = some s.pc
  ps : ∃ ps, st.regs.get? PSTATE = some ps ∧ ps.N = setFlag s.n ∧ ps.Z = setFlag s.z ∧
       ps.C = setFlag s.c ∧ ps.V = setFlag s.v ∧ ps.SP = 0#1 ∧ ps.EL = 0#2
  see : ∃ v, st.regs.get? SEE = some v
  bt  : ∃ v, st.regs.get? __BranchTaken = some v

def StepSim (w : BitVec 32) : Prop :=
  ∀ s st, Rel s st → ∃ s' st',
    ((decode w).bind fun i => exec i s) = some s' ∧
    (bridge_step w).run st = .ok () st' ∧ Rel s' st' ∧
    s'.mem = s.mem ∧ s'.q = s.q ∧ st'.mem = st.mem
```

`theorem sim_<word> : StepSim 0x<word>#32` for each of the 117 non-branch words (`bridge/Bridge/Proofs/*.lean`,
generated; `bridge/Axioms.lean` prints their axioms). For these words the hand decoder's result,
the hand `exec` and the *full* Sail decode tree (`__DecodeA64` → group decoder → `decode_*` →
`execute_*`) agree for every pair of related states (all register values and flags, not samples).
Rel covers the general registers, SP_EL0, PC and NZCV at EL0 with SPSel=0; it does not relate
memory, the vector registers or the system/configuration registers. That is enough for these
classes because they neither read nor write memory/vectors nor read configuration on their path.

Sail decode/execute functions per class (all reached through `__DecodeA64`):

| Hand class | Sail decode | Sail execute |
|---|---|---|
| addSubImm | decode_{add,adds,sub,subs}_addsub_imm_… | execute_aarch64_instrs_integer_arithmetic_add_sub_immediate |
| addSubReg | decode_{add,adds,sub,subs}_addsub_shift_… | execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg |
| logReg | decode_{and,bic,orr,orn,eor}_log_shift_… | execute_aarch64_instrs_integer_logical_shiftedreg |
| extr | decode_extr_… | execute_aarch64_instrs_integer_ins_ext_extract_immediate |
| adrp | decode_adrp_… | execute_aarch64_instrs_integer_arithmetic_address_pc_rel |
| rev32 | decode_rev_… | execute_aarch64_instrs_integer_arithmetic_rev |
| movi2d | decode_movi_advsimd_… | execute_aarch64_instrs_vector_logical |
| ldp / stp | decode_{ldp,stp}_gen_…, decode_{ldp,stp}_fpsimd_… | execute_…_memory_pair_{general,simdfp}_offset |
| ldrImm / strImm | decode_{ldr,str}_imm_gen_… | execute_…_memory_single_general_immediate_unsigned |
| ldrReg | decode_ldr_reg_gen_… | execute_…_memory_single_general_register |
| bcond / bl / ret | decode_b_cond_…, decode_bl_…, decode_ret_… | execute_…_branch_{conditional_cond,unconditional_immediate,unconditional_register} |

Branches (`bridge/Bridge/Branch.lean`) read configuration on their path (`BranchTo` →
`Hint_Branch`, `UsingAArch32`, `IsFeatureImplemented` for BRBE/SPE/GCS, `AArch64_BranchAddr` →
`AddrTop`/`EffectiveTBI` reading SCR_EL3/HCR_EL2/TCR_EL1), so they are proved under an extra
invariant:

```lean
structure Cfg (st : St) : Prop where
  feat : st.regs.get? FeatureImpl = some featureVec
  scr  : st.regs.get? SCR_EL3 = some (bit 0 ||| bit 10)
  tcr  : st.regs.get? TCR_EL1 = some 0#64
  nrw  : ∀ ps, st.regs.get? PSTATE = some ps → ps.nRW = 0#1

def StepSimC (w : BitVec 32) : Prop :=
  ∀ s st, Rel s st → Cfg st → ∃ s' st',
    ((decode w).bind fun i => exec i s) = some s' ∧
    (bridge_step w).run st = .ok () st' ∧ Rel s' st' ∧ Cfg st' ∧
    s'.mem = s.mem ∧ s'.q = s.q ∧ st'.mem = st.mem
```

`theorem sim_<word> : StepSimC 0x<word>#32` for the 20 `b.cond` words (b.hi, b.ne; taken and
not taken, all 16 flag combinations), the 4 `bl` words (link register X30 and target) and the
`ret` word (`ret x30`, through `execute_…_unconditional_register` with PAC/GCS off). Cfg
holds for the configured state (these are exactly the values `config` writes; `difftest` checks
them on its base state and stops otherwise) and is preserved by every StepSimC step. Key lemma:
`branchAddr` — under Cfg at EL0, `AArch64_BranchAddr v 0b00` returns `v` unchanged (TBI off).

### Why the other classes are tested, not proved

* rev32: the Sail execute is a `forIn` loop over containers/bytes; unfolding it symbolically
  needs loop lemmas not written here.
* memory and SIMD classes: Rel would have to relate the hand byte memory with Sail's memory map
  and the vector file through the flat translation, plus the alignment/tag-check paths.

## Assumptions (trusted, not proved)

1. **Fixed configuration** (`bridge/Bridge/Sim.lean`, `config`): implemented features exactly
   FEAT_AA64EL0..3, FEAT_EL0..3, FEAT_FP, FEAT_AdvSIMD; PSTATE EL0, nRW=0 (AArch64), SP=0
   (SP_EL0); SCR_EL3 = NS|RW; HCR_EL2 = RW; SCTLR_EL1 = SA0 (no alignment check, MMU-off bits
   irrelevant because translation is replaced); CPACR_EL1.FPEN = 0b11; CPTR_EL2 = CPTR_EL3 = 0;
   TCR_EL1..3 = 0 (no TBI); MDCCSR_EL0 = 0. The StepSim proofs only use EL0 and SP=0 from it (via
   Rel); the branch proofs additionally use the Cfg fields (features, SCR_EL3, TCR_EL1,
   PSTATE.nRW) — HCR_EL2 is not needed because EL2 is off (SCR_EL3.EEL2 = 0, non-secure EL0);
   the tested classes use all of it.
2. **`bridge_step`** (`sail/bridge.sail`) is the decode+execute core of sail-arm's step:
   `SEE := -1; __BranchTaken := false; __DecodeA64(UInt(_PC), opcode); if ¬__BranchTaken then
   _PC := _PC + 4`. It omits instruction fetch, interrupts, PMU/SPE/debug events and BTYPE/BTI
   bookkeeping.
3. **Flat translation** (`sail/flat_translate.sail`) replaces `AArch64_TranslateAddress`:
   PA = VA[55:0], Normal Inner/Outer Write-Back, Inner Shareable, untagged, Non-secure, no
   translation faults. Test addresses are < 2^48, so this is the identity on them.
4. **Cuts** (`sail/cuts.txt`, 21 functions): exception entry, fault reporting and optional
   feature hooks (AArch64_TakeException, AArch64_Abort, AArch64_SPAlignmentFault,
   AArch64_UndefinedFault, AArch64_AdvSIMDFPAccessTrap, BRBEBranch, SPEBranch,
   SPESampleLoadStore, SPEStartCounter, AArch64_AccessIsTagChecked, AArch64_PhysicalTag,
   AArch64_CheckTag, AArch64_TagCheckFault, FailTransaction, HandleExternalRead/WriteAbort,
   SMEAccessTrap, AuthIA, AuthIB, Prefetch, GCSDataCheckException) are replaced by a body that
   throws `ImplementationDefined("bridge-cut …")`. A cut that is reached therefore shows up as a
   Sail failure (a fault), never as silent success; the proofs show the proved words never reach
   one, and the difftest counts faults only where the hand model also faults (`none`).
5. **Decode slice**: `sail/filter_decode.py` keeps the 27 `decode_*` clauses in
   `sail/keep_decode.txt`; every other leaf of the decode tree becomes "unallocated". The model
   is then sliced (`:slice_roots bridge_step`) before translation. A word outside the kept set
   would be reported as undefined by Sail, not mis-executed.
6. **Lean translation**: Sail 0.20.3's Lean backend and `lean-sail` (`deps/lean-sail`, commit
   `a7c5565e3641a5a2bed5d0643c35eb8b3b896402`) are trusted. `sail/BridgeExtras.lean` (imported
   by the generated model) adds the small definitions the slice needs (`sign_extend`, string
   helpers, no-op `sleep/wakeup_request`), a `decreasing_trivial` rule for `Int.ediv` termination,
   and the emulator memory primitives on lean-sail's sequential byte memory (tag reads/writes
   throw: tags fail closed). It declares no axioms; its commented-out `sorry` block is inert and
   the check script's axiom gate would catch any use.
7. **Not modelled**: memory tags, exclusive monitors, caches, concurrency, other ELs. Sail memory
   is filled lazily from the hand memory (a missing byte → `OutOfMemoryRange` → filled → rerun).
8. Lean toolchain for the bridge: `leanprover/lean4:v4.34.1` (what the Sail backend / lean-sail
   need); the hand model is compiled unchanged under it (the original project pins v4.36.0).

## Layout

* `sail/gen.sh` — regenerate `gen/sliced_nc.sail` and `gen/lean/Armv9Bridge` from sail-arm
  (`SAIL_ARM`, default `~/work/sail-arm`; opam switch `sail`). Helpers: `filter_decode.py`,
  `make_cuts.py` + `cuts.txt`, `overload_roots.py`, `strip_core.py`, `fnsizes.py`;
  splices `bridge.sail`, `flat_translate.sail`; Lean prelude `BridgeExtras.lean`.
* `sail/objdump.txt` (input), `sail/decoded.txt` (hand decode of every word, for reading),
  `sail/gen_words.py` → `bridge/Bridge/Words.lean`, `sail/gen_proofs.py` → `bridge/Bridge/Proofs*.lean`,
  `bridge/Axioms.lean` (set `PROVED` / argv[3] to change the proved classes).
* `sail/proof_bl.tmpl`, `sail/proof_bcond.tmpl`, `sail/proof_ret.tmpl` — proof templates gen_proofs.py instantiates per
  branch word.
* `bridge/` — Lake project: `Bridge/Sim.lean` (config, load/observe, runner), `Bridge/Rel.lean`
  (Rel, StepSim), `Bridge/Branch.lean` (Cfg, StepSimC, feature/SCR/TCR lemmas, `branchAddr`), `Bridge/Arith.lean` (BitVec/Sail glue lemmas), `Bridge/DiffMain.lean`
  (`difftest [states] [seed] [mutate]`), `Bridge/Proofs/`, `DumpDecode.lean`, `Axioms.lean`,
  `RpqBinary/Model.lean` (byte-identical copy).

## Proof technique

Each generated theorem: `decide +kernel` fixes the hand decode of the concrete word; the Sail
top-level decode is reduced to the right group decoder by `unfold; rfl`; `simp`/`dsimp` with the
state-monad and register-map lemmas (`Std.ExtDHashMap.get?_insert`) symbolically runs decode and
execute on the abstract related state (bcond first splits on the four hand flags so
`ConditionHolds` reduces); the remaining obligations (31 GPRs by case split, SP, PC,
NZCV via `nzcv_*`/`awc_flags*` lemmas, memory/vector frame) close by `simp`. No `sorry`,
`native_decide`, `bv_decide` or new axioms.
