# ERC20 Proof Guide

This note records the proof architecture, lessons learned, and working instructions for agents
maintaining or extending the ERC20 correctness proof.

## Current State

The ERC20 correctness proof is discharged through `Examples/ERC20/Correct.lean`, with the per-body
proofs factored into ERC20-local helper files.

Expected local validation:

```bash
lake build Examples.ERC20.Correct Examples.ERC20.SpecSyntax Proofs.ERC20.BytecodeInvariant
lake env lean --run Examples/ERC20/SpecTests.lean
```

ERC20 should have no `sorry` or `admit`:

```bash
rg -n '\b(sorry|admit)\b' Examples/ERC20
```

The function selector byte facts in `Examples/ERC20/Selectors.lean` are proved by kernel reduction
(`decide +kernel`) of EthLib's pure `keccak256`. They are not ERC20-local axioms.

ERC20 should not need storage-layout noncollision axioms. The pure Keccak model computes concrete
hashes, but the ERC20 proof still avoids depending on general Keccak noncollision facts by matching
the source semantics and bytecode storage reads exactly.

## File Roles

- `Correct.lean` is the top-level dispatcher and final assembly. Preserve its shape.
  `erc20ContractSyntaxCorrect` certifies the surface specification directly.
- `TotalSupply.lean`, `BalanceOf.lean`, `Allowance.lean`, `Approve.lean`, `Transfer.lean`, and
  `TransferFrom.lean` contain function-specific source/EVM/refinement proofs.
- `Common.lean` contains ERC20-wide ABI, memory, selector, dispatcher, and return helpers.
- `Lemmas.lean` holds generic lemmas (selector matching, `SSTORE`/`SLOAD` against a Stele frame's
  slot map, `Holds` over a concatenation) that are candidates for promotion to `Reasoning/`.
- `Spec.lean` defines the Stele ERC20 spec and storage layout. Do not silently change it.
- `SpecSyntax.lean` follows the Solidity constructor and mutators, with explicit getters at the
  end. Its equality theorem checks that the surface spec is exactly the AST in `Spec.lean`.
- `SpecTests.lean` checks concrete boundary cases and generated executions against the bytecode,
  independently of the refinement proofs.
- `Bytecode.lean` is the runtime bytecode with its checked disassembly (`scripts/gen_bytecode.py`,
  from `runtime.hex`) and the jump-destination fact; `Selectors.lean` holds the selector theorems.
- `RuntimeBlocks.lean` (+ `.index`) holds the generated block summaries of the runtime code
  (`scripts/generate_rd_blocks.py`); the function files compose them and do not step opcodes.
- `creation.hex` is the hand-assembled 55-byte creation prefix; `CreationBytecode.lean`
  (`gen_bytecode.py --creation`) and `InitcodeBlocks.lean` (`generate_rd_blocks.py
  --creation-code`) are generated from it. `Initcode.lean` composes them into
  `erc20ConstructorCorrect`.

## Proof Architecture

The top-level theorem follows the standard solc dispatcher path:

1. Prologue and non-payable guard.
2. Calldata size guard.
3. Selector load.
4. Selector-arm matching (the generated `erc20_block_<pc>_taken`/`_fallthrough` summaries).
5. Dispatch to one body proof per ERC20 function.
6. Separate no-dispatch, short-calldata, and nonpayable revert paths.

Each function proof follows the same broad pattern:

1. Prove ABI decoding for valid calldata and all malformed calldata branches.
2. Prove the Stele source body result.
3. Prove EVM reachability by composing the generated block summaries of `RuntimeBlocks.lean`
   (`RD` cursors, existential memories for the intermediate lemmas).
4. Connect source and EVM results with the `reEquiv*` glue.

The generator emits no static-mode variant of a block that ends in `SSTORE`; the three
static-halt paths (`approve` at pc 370, `transfer` at 1568, `transferFrom` at 944) restate the
generated prefix of that block up to the `SSTORE` and end with `sstoreStatic`.

For mutating functions, split success and revert branches early. Do not try to prove the whole
trace in one giant script.

## Lessons Learned

### Keep The Dispatcher Top-Level Thin

`Correct.lean` should mostly route. Body-specific complexity belongs in the relevant function file.
This keeps failures local and avoids re-elaborating the whole final theorem while developing a body
proof.

### Use Existing Solc And ABI Infrastructure First

Before writing arithmetic or calldata proofs by hand, search:

```bash
rg -n 'decodeCalldata|evmSelectorDecode|solc|dispatch|reEquiv|storageLoc' Reasoning Examples
```

Useful libraries in this proof were:

- `Reasoning.Dispatch` for selector routing and no-dispatch cases.
- `Reasoning.ABIDecode` for scalar tuple decoding.
- `Reasoning.Solc` for solc guards, selector load, and common wrappers.
- `Reasoning.Reach` for the `RD` cursor the block summaries are stated with.
- `Reasoning.Storage` for the slot-map view of storage (`ownStorage`, `setOwnStorage`,
  `storageLocStore_*`) and its coupling with `SLOAD`/`SSTORE`.
- `Reasoning.SteleBody` and `Reasoning.Refinement` for source execution and equivalence.

### Prove Storage Map Behavior Separately From Layout

The Stele bodies act on the executing account's slot map (`SlotMap`); ordinary map facts
(`SlotMap.load_store`, `load_ownStorage_setOwnStorage`) come from `Reasoning.Storage`. A bytecode
state and a Stele frame are related up to `EVM.StateEquiv`; `storeEquiv`/`loadEquiv` in
`Lemmas.lean` carry that relation across an `SSTORE`/`SLOAD`.

Do not hide these as axioms. If a proof appears to need a cryptographic noncollision fact, first
check whether the source model is accidentally caching a storage value across an intervening write
while the bytecode actually reloads storage. In that case, fix the source model or proof split rather
than asserting that two Keccak-derived slots differ.

### The TransferFrom Pitfall

`transferFrom` is the only place where the compiled bytecode reloads `balanceOf[from]` after
storing `allowance[from][msg.sender]`. The source has:

```solidity
require(balanceOf[from] >= value, "ERC20: insufficient balance");
allowance[from][msg.sender] = currentAllowance - value;
balanceOf[from] -= value;
```

The `require` reads `balanceOf[from]`, but the compound assignment `balanceOf[from] -= value`
performs another storage read at the assignment site. The Stele spec must model that second read:

```lean
.assign .storage (balanceOfRef (.var "from"))
  (valueInUInt256
    (.binary .sub (.storage (balanceOfRef (.var "from"))) (.var "value")))
```

Do not replace this with subtraction from a balance cached before the allowance write. That creates a
false mismatch: the EVM proof then needs to show that writing `allowance[from][msg.sender]` cannot
affect `balanceOf[from]`, which is a Keccak noncollision fact unavailable in the current model.

The correct proof split has two balance facts:

- `transferFromBalanceEnough`: the original balance is large enough for the source-level
  `require`.
- `transferFromDebitEnough`: the balance reread after the allowance store is large enough for the
  checked subtraction.

If `transferFromDebitEnough` fails, both source and bytecode revert through the Solidity checked-subtraction
panic path. This branch lets the proof avoid an unsupported Keccak noncollision assumption.

The surface spec writes both recipient additions with `as uint256`, and also checks this
post-allowance balance subtraction. `transfer`'s sender debit and the allowance debit need no
explicit range assertion: their preceding guards bound the operands and there is no intervening
write that can change them. No changes to the frontend's arithmetic semantics are needed.

The constructor event is present in the spec to match `ERC20.sol`. The hand-assembled creation
wrapper in `Initcode.lean` does not emit it; the refinement relation compares storage and deployed
code but excludes logs and revert payloads.

### Avoiding New Axioms

Before adding any axiom, run through this checklist:

1. Identify the exact source expression and the exact bytecode read/write sequence.
2. Check whether a source storage compound assignment should be modeled as a fresh storage read.
3. Check whether an optimizer-style local in the Stele spec is stronger than the Solidity source.
4. Prove ordinary map behavior over `SlotMap` locally; do not axiomatize map updates.
5. If the remaining obligation is truly cryptographic, isolate it behind a narrow, documented
   boundary and first ask whether the spec/proof can be refactored to avoid depending on it.
6. After any change, inspect the final theorem's trusted footprint:

```bash
printf '%s\n' 'import Examples.ERC20.Correct' \
  '#print axioms ERC20.erc20Correct' | lake env lean --stdin
```

The expected footprint of `erc20Correct`, `erc20ConstructorCorrect`, `erc20ContractCorrect` and
the `Proofs/ERC20` theorems is `propext`, `Classical.choice`, `Quot.sound`.

A targeted check for removed or suspicious axioms is often easier to read:

```bash
printf '%s\n' 'import Examples.ERC20.Correct' \
  '#print axioms ERC20.erc20Correct' | lake env lean --stdin 2>&1 | rg 'axiom_name'
```

### ERC20 Has No External Calls

ERC20 does not use `CALL`, and it does not depend on `Reasoning.ExternalCall`. If an aggregate
`Examples` build reports an `ExternalCall` failure, trace the import graph before treating it as an
ERC20 issue. The local ERC20 target is:

```bash
lake build Examples.ERC20.Correct
```

### Check One Heavy File At A Time

`RuntimeBlocks.lean`, `Initcode.lean`, `Transfer.lean` and `TransferFrom.lean` are the heaviest
files (tens of seconds each). During
development, check the edited helper first, then the dependent function file, then the top-level
ERC20 target.

Recommended order:

```bash
lake env lean Examples/ERC20/Common.lean
lake build Examples.ERC20.TransferFrom
lake build Examples.ERC20.Correct
```

Adjust the first two commands to match the file being edited.

## Agent Instructions

1. Preserve the existing top-level shape in `Correct.lean`.
2. Keep function-specific helpers in the function file.
3. Put repeated ERC20-specific helpers in `Common.lean`, generic ones in `Lemmas.lean`.
4. Do not move general-looking lemmas into `Reasoning/` during ERC20 work unless explicitly asked.
5. Do not edit `Spec.lean` just to make a proof easier. If the spec looks wrong, stop, explain the
   source/bytecode mismatch, and get approval before changing it.
6. Do not edit `Selectors.lean` selector facts casually; keep their concrete hashes proved.
7. For mapping accesses, first identify the Solidity slot expression, then prove the bytecode
   scratch-memory `KECCAK256` path computes the same slot.
8. For mutating bodies, prove source behavior and EVM reachability branch by branch.
9. Treat warnings as cleanup opportunities, but prioritize proof correctness and stable structure.
10. Before introducing an axiom, document why every proof-preserving alternative failed.
11. Always finish with `lake build Examples.ERC20.Correct`, a `sorry`/`admit` scan, and an axiom
    footprint check for any new trusted names.

## Common Failure Modes

- Assuming an aggregate `Examples` failure is ERC20-related without checking imports.
- Adding a layout axiom for a basic map update fact that should be proved over `SlotMap`.
- Adding a Keccak noncollision axiom before checking whether the source spec should reread storage.
- Trying to prove Keccak noncollision from the pure `keccak256` definition.
- Duplicating long calldata-decoding or memory lemmas instead of reusing existing ABI/Solc helpers.
- Stepping opcodes by hand instead of composing (or regenerating) the block summaries.

## Future Infrastructure Candidates

These would be useful to promote later, but should remain ERC20-local during scoped ERC20 work:

- The contents of `Lemmas.lean`.
- A reusable tactic or lemma family for solc-generated mapping-slot scratch-memory sequences.
- A formal, explicit Keccak layout assumption layer for proofs that truly cannot avoid Solidity
  mapping noncollision.
