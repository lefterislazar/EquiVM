# EquiVM on EthLib: open questions

The port rebuilds EquiVM on [EthLib](https://github.com/ethereum/EthLib) (pinned at `dc1c182e2`)
in place of EVMLean.  This file lists the choices where EthLib's model and EquiVM's statements do
not line up one to one, and the choice the port made for each.  They are to be discussed.

## 1. The execution function `Ξ`

EquiVM states refinement over the Yellow Paper's `Ξ`, which runs the code of one message.  The
port takes EthLib's `runFrameWith`, started from `startFrame`, as its counterpart.  That is the
function that `processMessageWith` (calls, after the value transfer and the precompile dispatch)
and `processCreateMessageWith` (creations, between `prepareCreation` and `depositCode`) share.

`runFrameWith` is open in the runner of child messages; EthLib closes it only inside
`processMessageWith`, with an unnamed function.  EquiVM names that closure (`EVM.Ξ`) and proves
it is the one `processMessageWith` runs.

### 1a. `Ξ` or `processMessage` as the subject of refinement

Alternatively the refinement can be stated over EthLib's closed entry points: `processMessage` for
a runtime call and `processCreateMessage` for a constructor.  For them: no closure to name, the
state after a revert is the rolled-back one, and the start state is the one a caller sees, before
the value transfer.  Against them: two subjects instead of one, and the specification must then
account for the value transfer (Stele now assumes it done: `balance(this)` includes `msg.value`),
the transfer log of EIP-7708, a transfer that fails, and the dispatch to precompiles.

Proofs reach `runFrameWith` either way; `EVM.processMessage_eq_Ξ` is the bridge.  **Recommended**:
state refinement over `processMessage` / `processCreateMessage`, and use `Ξ` inside the proofs.
For now the port keeps `Ξ`, as `main` does, until this is decided.

## 2. The outcomes of `Ξ`

`Ξ` has four outcomes (success, revert, exceptional halt, and the out-of-gas halt the refinement
singles out).  The frame that `runFrameWith` ends with carries them in `error`:

| Yellow Paper `Ξ` | EthLib frame |
|---|---|
| success `(σ', g', A', o)` | `error = none`; `state`, `gas`, `substate`, `output` |
| revert `(g', o)` | `error = some .revert`; `gas`, `output` |
| exceptional halt | `error = some e`, `e ≠ .revert`, `¬ e.aborts` |
| (none) | `Except.error e` with `e.aborts`: state errors, unspecified opcodes, word overflow, unknown block hash |

* On a revert or a halt, the frame's state is not yet rolled back (`processMessageWith` rolls it
  back after).  The refinement does not look at it.
* EthLib's aborting errors have no Yellow Paper counterpart.  The port treats them like
  `outOfGas`: they leave the specification unconstrained.  **To discuss**: they stop the whole
  run (a node cannot compute an answer), so no refinement claim seems due, but they could also
  be ruled out by hypotheses on the state (code present for every code hash, etc.).

## 3. What "the same final state" means

EquiVM's refinement equates the final account maps of the bytecode run and of the specification
run.  EthLib's `TransactionState` is a log of writes over the block's state, together with the
reads of EIP-7928.  Two runs with the same effect can leave different logs (a write of the value
already there, a read the specification does not make).  The port compares states by what they
let one observe: every account (`getAccountOptional`), every storage word (`getStorage`), the
code of every code hash (`getCode`), the transient storage, and the set of created accounts.
It does not compare the reads.

**To discuss**: from Glamsterdam the reads enter the block access list, so they are observable
at the block level.  Should the specification also be required to make the same reads?

## 4. One account's storage, out of EthLib's layers

Storage backends act on one account's storage, a `SlotMap` (EthLib's `Std.ExtTreeMap Bytes32 U256`).
EthLib keeps persistent storage in layers (the transaction's writes and wipes, over the block's,
over the state before the block), for original values (EIP-2200), cheap rollback, wipes without
enumeration, and the block access lists of EIP-7928.  `OwnStorage.ownStorage` flattens the layers
of one account into a map; `setOwnStorage` writes back, as writes of the transaction, exactly the
keys whose word changed.

* The bytecode's `SSTORE` of the word already there records a write; the write-back does not.
  Observationally equal (§3), but not equal as write logs.
* Flattening reads every slot of the account, the state before the block included: fine for
  proofs, costly for the executable interpreter.  Alternative: hand backends a view and a log of
  their own writes.

## 5. The gas meter

EthLib's frames are generic in the gas meter: `Nat` up to BPO5, `StateGasMeter` (EIP-8037) from
Glamsterdam.  The closures (`runtimeRefinementOn`, `contractRefinementWFOn`, …) quantify over
every lawful meter (`[GasMeter Meter] [LawfulGasMeter Meter]`), not only over the one that
EthLib's `processTransaction` picks at each fork.  That is stronger than needed.  **To discuss**:
quantify over the fork's own meter instead, if proofs about gas need the concrete meter.

The bytecode proofs (`Reasoning/Reach.lean`, the `RD` cursor) are stated at the meter `Nat`, as
EthLib's own program logic is (`Logic.At`, `Triple`): the laws of `LawfulGasMeter` are only
inequalities, and `RD` tracks exact gas (`e.gas = g - C`).  So they give `runtimeRefinementFor` at
`Meter := Nat`, which does not discharge a closure over every lawful meter.  EthLib lifts its
`Nat` proofs to `StateGasMeter` by simulation (`Logic/MeterSimulation.lean`); a run under
`StateGasMeter` can get *further* than the `Nat` run of the same gas (state gas is drawn from the
reservoir), so the lift is not an equality of results.  **To discuss** together with the
quantification above: which meter(s) the closures should range over, and whether `RD` should be
lifted by EthLib's simulation.

## 6. Which halts refine what

* `INVALID` (`0xFE`) refines a Stele `.reverted`, as on `main`.  EthLib reports any byte that is no
  opcode at the fork as `invalidOpcode code`; the port matches only `code = 0xFE`, the documented
  intent.  On `main`, EVMLean's `InvalidInstruction` covered both.
* Out of gas and aborting errors leave the spec unconstrained (`unconstrained`).

## 7. External calls and `new`

* A call runs EthLib's `processMessage` on a message built as EthLib's `callMessage` builds it
  (data given, not read from memory), with the callee's code resolved through a delegation
  indicator from Pectra.  Before it decides whether the message runs, it makes the accesses that
  EthLib's call step makes and keeps on both paths (`callAccesses`): the target, then a delegate,
  join the accessed addresses and the EIP-7928 reads, and the read of the current account is
  recorded.  The message starts from that frame's state and a child of its substate, as EthLib's
  `runChild` does, and the caller takes it back with EthLib's `incorporateChild`, so a failed
  call keeps the caller's substate.  Only the gas and the reservoir of the message are quantified
  (`main` quantified the gas and the whole starting substate, and took the callee's substate even
  on failure).  The original `ForkTests` caught the missing delegate access on a call that is not
  made.
* A creation likewise records the read of the creator, then the access and the read of the new
  address, bumps the nonce on that state, and runs the init code from a child of that frame's
  substate (`createReader`, `createAccessed`, `createFrame`).
* The frame a call or creation leaves is not EthLib's caller frame in every field: the return
  data, the stack and the memory of the caller are not Stele's concern and are left as they were.
  The state, the substate and the meter are EthLib's.
* `new` follows EthLib's `launchCreate`: three outcomes, not two.  An address collision
  (EIP-684) is its own case, where the nonce of the creator still grows.  The new address comes
  from EthLib's `creationAddress`.
* Init code over the EIP-3860 limit is an exceptional halt of the creating frame in EthLib, where
  `main` treated it as a creation that did not happen.  No `newViaEVM` rule covers it now, so a
  Stele `new` with such init code has no outcome.  **To discuss**: a Stele result for it
  (a halt of the caller, like `.staticViolation`)?

* The interpreter's oracle now chooses only the gas and the reservoir of each message; the
  interpreter runs the message with EthLib, so it is sound for every oracle (`Oracle.Sound` is
  gone).  The differential harness traces the bytecode through EthLib's `RunObserver` and replays
  the gas and the reservoir of each message.

## 8. Environment values

`envValue` reads EthLib's message and block environment.  Stele integers are unbounded, so a block
number, gas limit, gas price, difficulty or base fee of `2^256` or more is read as it is; the
opcode aborts there (EthLib's `readNumber`).  `block.chainid` before Istanbul and `block.basefee`
before London are `notAtFork` errors.  `block.prevrandao` is the difficulty before Paris.
`chainid` was a constant of EVMLean (`Ethereum.chainId`); it is the block environment's now.

## 9. The forks of `supportedForks`

`main` had Cancun onward because EVMLean supported no earlier fork.  EthLib specifies every fork
from Frontier to Glamsterdam (Hegotá aborts).  `supportedForks` stays Dencun (Cancun) onward, as the
forks EquiVM's contracts are compiled for.

## 10. The `RD` cursor on EthLib

`RD` is rebuilt over EthLib's frame loop rather than translated from `X`/`Xstep`:

* `RD fork code msg g e0 pc stk mem rdata st C`: the run of `e0` (`runFrame` with the bound
  `msg.gas`, which is `EVM.Ξ`) is `unconstrained`, or equals the run of a frame pinned at the
  cursor with gas `g - C`.  The escape disjunct is Refine's `unconstrained` (out of gas, or an
  error that aborts the run), not only out-of-gas: calls and code reads can abort on a state
  error, and Refine asks nothing of either.
* The step counter `k` is gone: it was the fuel of `X`; EthLib's loop terminates by a measure.
* `aw` (active words) is gone: EthLib's memory size *is* its extent (a multiple of 32, kept by
  every step), and expansion costs read `memory.size`.
* `acc : AccountMap` became the `TransactionState`; `ee : ExecutionEnv` became the `Message`.
* `pc` is a `Nat`; the opcode at a pc is `opAt fork code pc` (EthLib's `Op.ofByte` at the fork),
  replacing EVMLean's fork-independent `decode`.
* The substate is not pinned, as before (access sets and logs ride along).  **To discuss**: a
  log-emitting spec needs the logs of the final frame, which `RD` does not track.
* `Stepping.lean` (`Xstep`, `st<Op>`, `X_peel`, the `Xi_*_of_X` bridges) is replaced by EthLib's
  interpreter lemmas (`runFrame_of_step_eq_next`, `step_of_instruction`, the `*Step_cons`
  equations).
* The state is pinned **up to EIP-7928 reads** (`dropReads`): every SLOAD, BALANCE, … records
  a read in the `TransactionState` at every fork, so pinning the state exactly would force each
  spec to track the read sets.  Storage, accounts and code are read through `dropReads`-invariant
  getters, so nothing a spec can observe is lost.  **To discuss**: Refine's `success` compares
  final states; a spec whose post-state is built from the pre-state matches the EVM's only up to
  reads, so Refine's equality of states should also be up to reads (or the reads dropped from
  the state on both sides).
* Instructions whose price depends on the unpinned substate (SLOAD, SSTORE, BALANCE,
  EXTCODEHASH: warm/cold accesses, and SSTORE's refund-sensitive pricing) advance with an
  existential counter `∃ C', C ≤ C' ∧ RD …` (`RD.exists_next`); old `RD.sloadMono` is this.
* Instructions that read a number into a word (NUMBER, GASLIMIT, BASEFEE, …) abort on overflow
  in EthLib (`readNumber`), which `unconstrained` absorbs; the steppers push `BitVec.ofNat`.
* `INVALID` is a byte, not an opcode, in EthLib (`Op.ofByte 0xFE = none`): `RD.invalid` /
  `RD.invalidHalt` take `code[pc] = 0xFE` in place of a decode fact.
* SSTORE in a static frame may halt with out-of-gas (the stipend check comes first) or with
  `writeInStaticContext`; `RD.sstoreStatic` concludes `RDstatic`, the out-of-gas case going to
  `unconstrained`.
* Dropped at the user's request: the `evm_run` chain macro.  Steppers keep `hdec` / `hov` as
  named hypotheses, so a later macro can supply them by name.
* `RD.call` / `staticcall` / `delegatecall` / `callcode` (via `RD.callKind`) target Stele's
  `messageCall` at a pinned frame: the callee's frame is existential, and unless the run is
  `unconstrained` it is the `callMade` outcome of `messageCall` from a frame with the cursor's
  message and state (up to reads), calldata read from the grown memory.  They are built on
  EthLib's `callStep_child_of_routes` (EIP-7702 routes included), so they need **Berlin or later**
  and **no value** (the old `RD.call` also sent no value).  Not yet rebuilt: calls with value
  (`callValue*`, which EthLib covers with `callStep_value`), the depth-limit outcome
  (`callDepthLimit`: `messageCall.callNotMade`), and the static-with-value halt.
  **To discuss**: the old `RD.call` linked its result by an equation with `Θ`; the new one is a
  relation (`messageCall`) because EthLib's runner of messages is a parameter of the loop, and
  Stele chooses the child's gas through its oracle.
* A failed child run aborts the caller's run with the same error, which EthLib proves aborting
  (`aborts_of_process_eq_error`), so it lands in `unconstrained`.

### 10.1 The stepper interface: old names → new

Rebuilt in `Reasoning/Reach.lean`, all at the `Nat` meter, every opcode located by
`hdec : opAt fork code pc = some op`:

* Arithmetic, comparison, bitwise (`RD.add` … `RD.sar`, `clz`, `addmod`, `mulmod`, `exp`), stack
  (`pop`, `push`/`pushConst`/`push0`/`push1`–`push32`, `dup`/`dup1`–`dup16`,
  `swap`/`swap1`–`swap16`), control flow (`jump`, `jumpiT`, `jumpiNT`, `jumpdest`), environment
  reads (`callvalue` … `msize`, `gas`/`genGas`, `chainid`, `prevrandao`, `number`, `gaslimit`,
  `basefee`, `blockhash`, `selfbalance`), memory (`genMload`/`mload`/`mloadWord`,
  `genMstore`/`mstore`/`mstoreWord`, `genMstore8`/`mstore8`, `calldataload`, `keccak256`/
  `genKeccak256`), copies (`gen`/plain `calldatacopy`, `codecopy`, `returndatacopy`, `mcopy`),
  logs (`genLog`, `genLog0`–`4`, `log0`–`4`, `log0Static`–`log4Static`), storage (`sload`,
  `sstore`, `sstoreStatic`, `tload`, `tstore`, `tstoreStatic`), accounts (`balance`,
  `extcodehash`, `extcodesize`), calls (`callKind`, `call`, `staticcall`, `delegatecall`,
  `callcode`, `callKindDepthLimit`, `callDepthLimit`), terminals (`genRet`/`ret`, `stop`,
  `genRev`/`rev`, `invalid`/`invalidHalt`), selector dispatch (`selectorArmTaken[Auto]`,
  `selectorArmNotTaken[Auto]`, `selectorSplitTaken[Auto]`, `selectorSplitNotTaken[Auto]`,
  `dispatchTo`), loops (`whileLoopGen`, `whileLoop`, `whileLoopCarry`, `whileLoopCarryExit`,
  `whileLoopCarryFull`), out of gas (`oog_of_cost_gt`, `chargedOOG`, `returndatacopyOOG`), and
  Refine (`RDend.xi`, `R*.reEquivElim`, `RDrev.reEquivNoDispatch`, … ).
* Merged: `*Symbolic` / `*Any` (were aliases fixing the memory/cost witnesses) are the `gen*`
  forms; `sloadMono` is `sload` (the counter is now always monotone); the `*Push2` / `Width` /
  `Resolved` selector arms are the width-generic arms with widths read from the code
  (`armShape`, decidable on literal bytecode).
* `pc` arithmetic: arms use `armSelPc`, `armCmpPc`, … which are definitionally the pcs the
  steppers produce, so folds need no normalization.
* Not rebuilt yet: `callValue*` (calls with value: EthLib's `callStep_value` covers the paid
  branch only; the out-of-gas, balance-skip and static-with-value outcomes need their own
  analysis), `execForLoop*` (they mix Stele's `ExecBlock`; they belong with the Stele-block
  files), `RDretXiResultAccountMap*` / `xiResult` (state shapes of the old `AccountMap`; to be
  restated over `TransactionState` when their users are ported).

## 11. Downstream Reasoning: decisions and open points

- **Memory facts.** Memory shapes are built with `writeWord mem a w` (the memory `RD.mstoreWord`
  produces) and described with EthLib's `Logic.Holds mem a (wordBytes v)`; `Holds.mload` gives the
  value an MLOAD pushes. Memory is now rounded to whole words, so the old byte-exact sizes
  (164, 196, 228, `160 + len`) become multiples of 32 (192, 224, 256, `ceil32 (160 + len)`).
- **Stele's local `wordAt`/`wordBytes`** were dropped for EthLib's `loadWord`/`wordBytes`.
- **Fork hypotheses on steppers.** `Op.ofByte` decodes an opcode only from the fork that adds it,
  so REVERT/TLOAD/TSTORE/EXTCODEHASH/SELFBALANCE/CHAINID derive their fork bound from `hdec`.
  EXP, PREVRANDAO, BASEFEE and the CALL family keep `hfork`: their semantics, not their
  availability, change with the fork.
- **Word arithmetic convention.** The ADD/SUB/MUL steppers state `a + b`, `a - b`, `a * b`; the
  @[simp] lemmas `add_eq_add`/`sub_eq_sub`/`mul_eq_mul` normalize EthLib's names. Some SteleBody
  source-value lemmas (`checkedMul/sub/divSourceOk`, `evalExpr_uint256_mul/sub`) still state
  `mul`/`sub`/`div`; one convention should be chosen. *(to discuss)*
- **Little-endian word lemmas dropped** (`fromBytes'_*_wordLE_*` in Solc): they served the old
  LE storage-word decoding, which Stele no longer uses.
- **Storage write to a missing account.** EthLib's state rejects it (`StateError.noAccount`);
  Stele's `setOwnStorage` writes anyway. Harmless while the executing account exists. *(to discuss)*
- **No total-supply notion.** `totalEth`/`balOf` (old EVM/Accounts) have no EthLib counterpart;
  `totalEth_storageStore` was dropped, replaced by `getAccountOptional_setOwnStorage` (the account
  is unchanged). If supply invariants are wanted, define a sum over `TransactionState`. *(to discuss)*
- **OwnStorage/SlotMap lemmas** now in `Reasoning/SteleEffects.lean` belong in `Stele/Storage.lean`.
- **Addresses.** ABI decoding builds `ByteOrder.toBE 20 n`; Reasoning uses `toAddressMasked w`;
  they agree below `2^160` (`toList_toAddressMasked`).
- **Code reads go through `byteAtOrZero`.** JumpDest/Initcode/BytecodePatching/Immutables state
  preservation through the bytes `opAt`/`pushData`/`validJumpDestinations` read, and `Holds` on
  code; the padded-read (`extract'`, `readWithPadding`, `2^64`) side conditions are gone.
- **Goal-closing decode macros dropped** (`append_decode`, `immutable_decode[_n]`): `opAt` is
  fork-dependent, so `native_decide` cannot close it for a generic fork. A replacement belongs with
  whatever succeeds `evm_run` (the benchmarks used them heavily). *(to discuss)*
- **`Layout.runtime` merged with `runtimeN`**: writes each site's own width; agrees with the old
  32-byte writes on every `inBounds` layout, differs on mixed widths. *(to discuss)*
- **Code patching uses `memoryWrite`, not MSTORE's `writeWord`** (which rounds memory up); bridges
  to `writeCascade` hold for word sites inside the template and need `template.size < 2^256`.
  Missing: the lemma linking a constructor's grown memory to `Layout.runtime`.
- **Jump-table preservation is a whole-table equation** under one scan check
  (`patchScanDisjoint`, `Layout.scanDisjoint`), replacing per-target scans; cost scales with the
  template's `opcodePositions`. `@[valid_jumps]` lemmas (from EVM/Disassembly, not yet ported)
  will state `isValidJumpDest (validJumpDestinations code) t = …`; until then `jump_dest` falls
  back to kernel `decide`, practical only for short code.
- **Constructor checked-add word lemmas are unconditional** (`BitVec.ofNat` wraps); call sites
  lose the `hno`/`h0`/`hlt` arguments.
- **`solcErrorStringRevertTail` needs no memory facts**: it ends in REVERT, and `RDrev` holds
  whatever the MLOADs read, so `hmem`/`hread64`/`hword` (and `word`) are gone from it and its
  callers. The raw message word is pushed by `PUSHn`, stated with `n : Fin 33`, `n.val ≠ 0` (was
  `op : Operation.POp`, `width`).
- **Solc legacy calls**: `RD.solcStaticcall`/`solcStaticcallDepthLimit` dropped (they re-derived
  the CALL step the `RD.staticcall`/`RD.callKindDepthLimit` steppers now give). The EXTCODESIZE
  guards take the callee code `c` (`σ.getCode … = .ok c`) and `BitVec.ofNat 256 c.size ≠ 0`
  in place of the old `extCodeSizeWord`.
- **Inlined address decoder**: the 19 per-pc `solcInlinedDecodeAddrPcN` defs became one
  `solcInlinedDecodeAddrHeadWf` with literal offsets; the jump target is `pc + 22`, needing
  `pc + 22 < 2^256` to identify the pushed word with the Nat pc.
- **Solc Theory tail dropped** (old memory model only): the `m_return_*`/`m_copy_*` active-word
  counts (`MachineState.M`; memory size is now the `ByteArray` size), the `readWithPadding`/KEC
  slot facts (`twoWordHashMem_solcMappingSlot*`, `wordAt0Mem_*`, `wordAt32Mem_*`,
  `twoWordHashMemAt_slot`, `nestedHashMem_*`, `scratchMem_mload64`; KECCAK256 now goes through
  `RD.keccakHolds`), `solcErrorStringMem*_size_grown`, `shortL1/L2_size`. `sourceWord_canonical`
  and `addressValue_masked` were duplicates of `solcSourceWord_canonical`/`solcAddressValue_masked`;
  `codeOwnerWord_clean` is now `solcTargetWord_clean`; `addressValueTransport` is subsumed by
  `toAddressMasked_toU256`.
- **Solc dispatcher scaffold**: push targets are read with `pushWidthAt fork code pc` (as the
  selector arms do), so the prefix definitions take `fork`; `solcGuardTgtOp`/`…RevertTgtOp` are
  gone ("op ≠ PUSH0" is "width ≠ 0"). `solc_dispatch_prefix` decides concrete prefixes only at a
  concrete fork; the modern prefix (PUSH0 selector load) is unsatisfiable before Shanghai.
  Open: `hsize : I.data.size < 2^256` stays a hypothesis (EthLib's `Message` does not bound
  calldata, and CALLDATASIZE wraps); frame-start lemmas need `hg : g ≤ I.gas`. *(to discuss)*
- **Constructor glue** concludes `typedConstructorRefinementFor` at `Meter := Nat` (RD's meter):
  `RDret.emptyConstructorRefinement` (was `emptyConstructorCorrect_of_RDret`),
  `RDret/RDrev.constructorRefinementEmptyParams`. The closure-level wrappers
  (`emptyConstructorCorrect_of_RDret` over all meters, `emptyContractCorrect_of_RDret`) wait on §5.
  RD's "equal up to reads" final state gives `EVM.StateEquiv` (`stateEquiv_of_dropReads`).
- **Vyper immutables**: what the EVM reads is stated with `Holds` (runtime/suffix slot reads,
  CODECOPY results, the constructor's return buffer `Holds returned 0 (deployed …)` for
  `RD.retHolds`). A 32-byte CODECOPY of a scalar slot *is* `writeWord` (`codecopy_write_scalar`),
  so MSTORE facts apply to it. The generic old-`ByteArray.write` lemmas (`copy_padding`,
  `copy_word_bytes`, `copy_window_*`, `copy_word_read`) are replaced by `bufferBytes_of_holds`,
  `holds_copy`, `copy_eq_writeWord`. CODECOPY lemmas need `mem.size % 32 = 0`; the
  `writeCascade` bridges take U256 offsets (`BitVec.ofNat`) and `layout.size < 2^256`.
  `wordsOf` reads the scalar with `loadWord … 0 32` (was `uInt256OfByteArray`).
- **Dispatch**: the Stele-side dispatch lemmas are unchanged except for `keccak256` and
  `calldata_size_ge_of_selIs data …` (takes the calldata, was the env). The Reach wrappers state
  over `startFrame msg state substate g`; `RDret.reEquivExecutionGen` asks for
  `EVM.StateEquiv acc final.state` (was equal account maps). `RDrev.reEquivExecutionRevert` and
  `RDinvalid.reEquivExecutionInvalid` (now `RDinvalid.reEquivInvalidHalt`) live in Reach.
  `byteArray_size_eq_of_beq`/`byteArray_eq_of_beq` moved here from the unported `Stepping`.
- **Proofs/Auction and Proofs/Pot import Benchmarks** (`Benchmarks.Auction.*`, `Benchmarks.Dss.Pot.*`),
  which this port leaves aside; they stay unported with the benchmarks. *(to discuss: move the
  contracts they need out of Benchmarks, or keep them with the benchmarks)*
- **HeapMemory** is restated with `Holds`. `HeapMemory mem ptr` has three fields: the size is a
  multiple of 32, `Holds mem 64 (wordBytes ptr)`, and `128 ≤ ptr`. It replaces `MemoryCursor`.
  `MemoryPrefix` keeps every held range in `[96, limit)`. A copy into memory is `writeBytes`
  (`memoryWrite` over `grow`). The active-word lemmas (`ActiveWords`, `expandedWords*`, the
  `*Words*_bounds`) are dropped. `*_read_*` lemmas became `*_holds_*`. Open questions:
  - **Dropped `gap` field.** The old `ptr ≤ mem.size + 32` served the old write's USize bound.
    If it was also meant to say that solc allocates contiguously, that statement is gone.
    *(to discuss)*
  - **`callOutputMem`** now takes the input range too, since growth covers both ranges.
    ExternalCall should reuse it.
  - **Copies take the bytes directly.** RETURNDATACOPY yields `memoryReadBytes rdata b c`, so
    proofs need a short bridge.
  - **Word-rounded sizes.** `returnMem []` is 96 bytes, not 128, so its lemmas need `ws ≠ []`.
    `errorStringMem4` is 288 bytes, not 260. Other sizes are `ceil32`-rounded, which breaks the
    exact-size SafeTransfer/Burn proofs.
  - **Word addresses.** `bytesAllocMem` writes at the word address `ptr + 32`, so it needs a
    `< 2^256` bound. Overflow bounds are now `ptr + k < 2^256`, not `≤ 2^200`.
- **Storage/PackedStorage** were ported from the `storage-backend` branch, which already works on
  one account's slot map.
  - Packed load/store lemmas are numeric, via `replaceBytes_toNat`. The little-endian byte
    lemmas are gone.
  - Address loads read `toAddressMasked (bitwiseAnd (s.load slot) solcAddrMask)`.
  - Lemmas about the old U256-keyed `Storage`, `AccountMap` and accounts are dropped. The old
    `setStorage_*`/`sstoreAccountMap_*` lemmas are renamed `setOwnStorage_*`/`sstoreState_*`.
  - Open points:
  - **Stele and EVM states are only `EVM.StateEquiv`, not equal.** `setOwnStorage` records only
    changed words, while `sstoreState` records every write, zeros included. So the old
    state-equality lemmas became StateEquiv lemmas. `EVMStateEquiv` is now "same `message` plus
    `EVM.StateEquiv`". *(to discuss)*
  - **`ownStorage (setOwnStorage evm s) = s` holds only for `s.NoZero`.** Elsewhere equality is up
    to `getD`.
  - **`sstoreState` writes without an account.** EthLib's `setStorage` errors on a missing account,
    so the absent-account lemmas (`sstoreAccountMap_absent_same`, `solcSlotWord_absent`) are
    dropped. *(to discuss with §11 "storage write to a missing account")*
  - **Upstream candidates:** the SlotMap basics, `extTreeMap_insert_insert_self`/`insert_comm`
    (Std on this toolchain lacks them) and `StateEquiv.symm/trans` belong in Stele/Storage.lean
    and EVM/Semantics.lean.
  - **Proof engineering:** `congr 2` on `some (s.store slot w) = some (s.store slot w')` makes
    the kernel try `rfl` on 256-bit words and can overflow the stack, non-deterministically.
    Use `congrArg` instead.
- **Disassembly** is rebuilt on `Op.decode`. Its `Instr` constructors are `op`, `push n v`,
  `immutable i` and `invalid b`. `Decodes fork code σ pc is` gives `opAt`/`pushData` facts.
  `@[valid_jumps]` is stated over `isValidJumpDest (validJumpDestinations code) t`. Open points:
  - **The fork check is per section**, not per table: `decodes_code (hF : F ≤ fork)` together
    with `sinceLe F s = true` by `decide`. Metadata bytes near the end of the code decode to
    recent opcodes, so a per-table bound would push most contracts to Dencun…Glamsterdam.
    *(to discuss)*
  - **DUPN/SWAPN/EXCHANGE (0xe6–0xe8, Glamsterdam):** EthLib's jumpdest scan gives them width 1,
    but execution reads an immediate. The disassembly follows the scan, so stepping over one would
    land between listed instructions. *(to discuss; possibly an EthLib question)*
  - **`codeCheck` now requires 32-byte immutable sites;** PUSH20 sites are not representable.
  - **Appended code** gets the implication-form `jumpdest_code`, but no `@[valid_jumps]`
    equation. *(to discuss)*
  - **Kernel depth:** `set_option maxRecDepth 100000` precedes `check`; the kernel's `cut` needs it
    for large contracts.
  - **Still on the old API:** `scripts/generate_rd_blocks.py`, and
    `scripts/test_scaffold_tools.py`'s bytecode-file test, which compares against
    not-yet-regenerated files.
- **Transient storage matches EthLib exactly.**
  - `setOwnTransient a ((ownTransient a).store k v)` is, by `rfl`, EthLib's
    `setTransientStorage a (toBeBytes k) v`. Both write without an account, so the
    persistent-storage open points do not apply.
  - The one gap: writing back the transient map of an account with no entry inserts `∅`. That
    equals the original state only up to `EVM.StateEquiv`.
  - `EVMStateEquiv` gives equal transient loads, not equal maps. EthLib does not rule out zero
    entries in `transientStorage`. *(to discuss: an invariant that it has none)*
- **TransientPackedStorage is deleted.** Its lemmas are PackedStorage's `SlotMap` lemmas applied to
  `ownTransient evm`.
- **The Vyper mapping hash is restated with `keccak`/`Holds`.** Scratch-memory facts need
  `mem.size % 32 = 0` instead of `64 ≤ mem.size`. `wordAt0Mem`/`wordAt32Mem` become
  `writeWord … 0`/`writeWord … 32`.
- **ExternalCall is rebuilt on `messageCall`.** `RD.typedCall`/`RD.typedStaticcall` give the
  Stele `typedCallViaEVM` fact from the cursor's witness frame. `callCoincides` is two lines.
  - `SourceState`, `callState`, `callBridge`, the `Θ`/`AccountMap` plumbing and the
    `*_sameInputs` family are gone; `messageCall_congr` and `messageCall_eq_with` replace them.
    `callBridge` needed value-sending calls, which are not rebuilt.
  - Static calls keep storage: `typedCallViaEVM_static_ownStorage`.
  - Open points:
  - **A call coincides only from the cursor's own frame.** `messageCall` starts the child from the
    caller's exact state and substate. RD pins the state only up to reads and does not pin the
    substate. A Stele frame that is only `StateEquiv` to the EVM's frame gets no coupling, and the
    callee could tell the difference through warm/cold gas. The old `Θ` quantified the substate.
    *(to discuss: take the Stele frame at a call to be the EVM's frame, or prove in EthLib that
    `processMessage` respects `dropReads`/StateEquiv up to gas)*
  - **Static calls keep storage only from Byzantium on** (`processMessage_touches_static`). Before
    Paris a static call may still create empty accounts.
  - **Ecrecover** needs the transaction's precompile map to route the callee to `0x01`, and the
    callee must not be delegated (EIP-7702). `ecrecover_compute_size` re-proves EthLib's
    `compute_size`, whose olean is not built here.
  - **`evalExpr_extCodeGuard_false` needs `c.size < 2^256`:** Stele compares the unbounded code
    size, while the EVM compares it wrapped to a word.
- **Nat-meter closures (`Reasoning/RefineNat.lean`).** RD proves results at the meter `Nat` only,
  and Refine's closures range over every lawful meter (§5), which is not changed here. The
  examples therefore prove `runtimeRefinementNat`, `typedConstructorRefinementNat` and
  `contractRefinementNat`: the same closures with the meter fixed to `Nat`. Each Stele closure
  implies its Nat version (`*.toNat`). This is a stopgap until §5 is decided. Also,
  `runtimeRefinementOn` already assumes `message.data.size < 2^256`, which discharges the
  dispatcher's `hsize`.
- **WordArithmetic is rebuilt on `U256` and EthLib's instructions.**
  - It went from 3499 to 1665 lines.
  - 29 lemmas about `EVM.address` and the old `Fin` words are dropped. Each has a replacement in EthLib or in the ported files.
  - Open points:
  - **Signed integers relate to words by `U256.fromSigned i = w`.** The old form was
    `i % 2^256 = w.toNat`. The signed guards and `signedSubWrap`/`signedAddWrap` take the new form.
    *(to discuss: should Stele's value encoding state `fromSigned` directly?)*
  - **SDIV lemmas follow EthLib's `natAbs` definition.** `u256_sdiv_high_low` is now
    `sdiv p r = 0 - div (0 - p) r`. The users are in Benchmarks (Dss/Vat, Comet, UniswapV3).
  - **The `aw * 32` word facts are kept** (`awNotGe`, `wordMul32_*`, `set_Mul32_*`,
    `not_mload64_oob_*`). Their callers used the active-word bound, which is gone (§10), so they are
    likely dead. *(drop once SolcRoutines/StringStoreLite are ported?)*
  - **The zero address is `toAddressMasked 0`.** EthLib has no named zero `Address`.
    *(add one?)*
- **StorageLoops is rebuilt on `sstoreState`.** The loops are equalities of states. Matching
  Stele still goes through `clearSolidityBytesDataWordsFrom_stateEquiv`.
  - Open points:
  - **The copy loop reads from memory as it was before the loop.** The EVM's MLOAD reads memory
    grown at each step. The two agree because growing only appends zeros, but a "loadWord over
    grow" lemma is still missing from Memory. *(to discuss: add it, or state the loop over grown
    memory?)*
  - **No active-word count.** `longDataWordsLoopAw*` is dropped (§10). StringStoreLite's
    `*_setHelper_*` and `*MloadCost*` lemmas need restating over memory size and `growCost`.
  - **`longDataWordsForwardFrom_absent_same` is dropped:** `sstoreState` writes even without an
    account.
- **VyperDispatch.** The dispatcher lemmas use EthLib's `mod`, `bitwiseAnd`, `bitwiseShl` and
  `bitwiseShr`. The shift comes first, so the old `shiftRight w 1` is `bitwiseShr 1 w`.
  - The jump-table copy is `bufferRead_append_left`/`codecopy_append_left`: CODECOPY reads only
    the template when `src + len ≤ template.size`.
  - `memLoad_*` and `keccakWord_hash32` are dropped. The `Holds`/`writeWord` lemmas and Vyper.lean's
    mapping-hash facts replace them.
  - `RDrev.reEquivOfDispatch` no longer takes `hcode`, since `RDrev` does not name the code.
  - **Bool word.** EthLib has no `Bool.toUInt256`, so a Stele `bool` word is written
    `if b then 1 else 0` (`valueToWord`'s arm). *(to discuss: add a named `boolWord`?)*
- **VyperBounded and VyperCalls are rebuilt.** The Vyper call bridges go through
  `RD.typedCall`/`RD.typedStaticcall` and `callNotMade_depthLimit`. They need Berlin or later and
  send no value.
  - Open points:
  - **No bound on a call's return size.** The old bridge got `out.size < 2^138` from `Θ`'s gas.
    The decode lemmas need `out.size < 2^255`, and `RD.typedCall` gives no bound.
    *(to discuss: derive one from memory-expansion gas, or keep it as a hypothesis)*
  - **Depth-limit witness frame.** At the depth limit, Stele calls from
    `{ e0 with message := msg, state := st }`. That is enough for the result (`messageCall_congr`),
    but the frame's substate is not pinned (§10).
  - **`retWord` is `loadWord out 0 32`,** which zero-pads. It agrees with the old reading when
    `32 ≤ out.size`.
- **SolcRoutines is rebuilt.** It went from 3020 to 2031 lines.
  - Revert tails need no memory facts. The `*AnyWords`, `*Grown` and `*_dynamic` variants merge
    into their base lemmas.
  - One-word return routines take `mem.size % 32 = 0` and `Holds mem 64 (wordBytes 128)`.
  - The packed getters lost `hmask`, since masking is idempotent.
  - Open points:
  - **Pushed jump targets as Nat pcs.** The entry Wfs state `(pushData code p 2).toNat = pc`,
    while the inlined address decoder in Solc assumes a `< 2^256` bound. *(choose one convention)*
  - **`RD.solcCallDepthLimit` is dropped** for `RD.callDepthLimit`. That stepper needs Berlin or
    later, the callee's code and its `Routes`, where the old lemma needed only `depth = 1024`.
    *(to discuss: is resolving the callee before the depth check intended, or should a route-free
    depth-limit stepper exist?)*
  - **Mapping0 stores of 0 record an explicit zero** in `sstoreState`. Stele's `setOwnStorage`
    does not, so the two match only up to `EVM.StateEquiv`.
- **ABIComposite fix.** The earlier commit of ABIComposite did not compile: a stack overflow and
  unported names. Now `readNat?_calldataWord_eq` and `calldataLoad_of_readNat_drop4` take
  `cd : ByteArray`, and `decodeReturnValue_bytes32_ok` returns
  `U256.toBeBytes (calldataWord rd 0)`.
- **ABIViews and SteleArithmetic are rebuilt.** ABIViews went from 2597 to 1660 lines. The packed
  `(uint256, bool, bytes32)` hashing memory is rebuilt on `writeWord`/`Holds`.
  - Open points:
  - **Two spellings of an address.** Decoder-built addresses are `ByteOrder.toBE 20 n`; addresses
    built from words are `toAddressMasked (bitwiseAnd w solcAddrMask)`. `toBE_twenty_masked` and
    `toBE_twenty_zero` bridge them. *(choose one canonical form; see the zero-address point)*
  - **Two views of the ecrecover address.** One is exact (`ofBE (o.extract 0 32)`, needs
    `32 ≤ o.size`), the other zero-padded (`loadWord o 0 32`). Do the Permit proofs need both?
  - **Two keccak forms.** Stele's is `keccak256 bytes : ByteArray`; the EVM pushes
    `keccak bytes : U256`. `toBeBytes_keccak` links them.
  - **BlindAuction's packed-encoding memory lost its exact sizes** (`fp + 97`) to word rounding.
    The Reveal proofs need restructuring around `RD.mstoreW`/`RD.keccakHolds`.
  - **The timestamp is a word in EthLib.** The `timestamp_add_duration` lemmas are now
    unconditional wrapping adds. The old overflow side condition belongs at the call site.
  - **`sourceWrappingSub256` uses `Int.ofNat (2 ^ 256)`.** Examples must spell the Stele
    expression the same way to match.
- **Dispatcher layout read from the bytes.** `pushWidthAt` and the arm and prefix positions
  (`armSel`, `armTgt`, `solcGuardTgt`, …) are now computed from the code bytes with `Op.decode`,
  with no fork argument. The shape predicates still use `opAt fork`.
  - `armShape.mono` and `solcDispatchPrefixWellFormed.mono` lift a shape checked at Dencun to every
    later fork.
  - `op_at hF` proves a concrete `opAt fork code pc = some op` by evaluating it at Dencun in the
    kernel and lifting it (`opAt_mono`). The examples use it in place of the old per-pc decode
    theorems.
- **Examples: the Truth pilot.** Truth and CtorTruth are rebuilt on the RD steppers, with `op_at`
  decode facts and the generic solc dispatcher lemmas. `truthContractCorrect` covers constructor
  and runtime at every supported fork, at the meter `Nat`. It uses only the standard axioms and
  checks in about 8 s. The old per-pc decode theorems in `Initcode.lean` are gone.
- **Module-name clash: `Examples`.** VCVio, a dependency of EthLib, declares
  `lean_lib Examples`. Lake therefore resolves an import of `Examples.X` inside our `Examples`
  to VCVio's package, and `lake build` fails ("no such file … VCVio/Examples/…"). Lean's own
  search finds our oleans, so `lake env lean -o` works as a stopgap. *(to decide: rename our
  `Examples` root, e.g. `EquiVMExamples/` or `Examples` → `Contracts`, or patch upstream)*
- **Generated block summaries (`scripts/generate_rd_blocks.py`, ported).** Summaries quantify
  `hF : Fork.dencun ≤ fork` and take decode facts from the contract's disassembly
  (`decodes_code hF`), or from `op_at` when there is none.
  - Counters are exact (`C + n + growCost …`). Warm/cold blocks end in `∃ C', C ≤ C' ∧ RD …`.
  - MLOAD, KECCAK and RETURN take `Holds` hypotheses on quantified words. Callers discharge them
    with lemmas like `solcReturnMem_holds64`.
  - Truth and CtorTruth now use generated summaries (`RuntimeBlocks.lean`, `InitcodeBlocks.lean`).
  - Still unsupported in summaries: CALL*, CREATE*, SELFDESTRUCT, PC, GASPRICE, EXTCODECOPY and
    BLOBHASH/BLOBBASEFEE. Immutable mode handles 32-byte sites only.
  - `decodes_code` checks the fork per section, so one late opcode makes the whole section need
    that fork.
  - The RETURNDATACOPY full-copy guard is a hypothesis: it holds only when
    `rdata.size < 2^256`.
  - Stale: `proof_skeleton.py` still emits the old API, and 3 of its tests fail.
    `audit_rd_steppers.py` imports a module that no longer exists.
- **Examples: CtorStore, Pow, Reuse and Caller** are rebuilt on generated summaries, using only
  the standard axioms.
  - **Caller is conditional.** `callerCorrect`/`callerContractCorrect` hold under
    `callerCallWF`, a `StorageWF`. It requires the callee's code to be fetchable and routable, and
    the value-free CALL from any read-equivalent frame to give the same result as from the start
    frame, with output size below `2^256`. This is the "a call coincides only from the cursor's own
    frame" point above, made concrete. *(to discuss)*
  - The static-mode SSTORE paths are hand-stepped, because the generator emits SSTORE only under
    `msg.isStatic = false`.
  - Generator gaps: there is no "summarize only the initcode prefix" option; the creation
    constant name is forced to `<prefix>CreationBytecode`; there is no static-halt SSTORE variant.
  - Local lemmas to promote: `holds_append_left`, `fromSigned_of_nonneg`, the generic
    `returnEquiv .empty none []` (`cVoidReturnEquiv`), and `(incorporateChild …).state =
    child.state`.
- **ERC20 and Proofs/ERC20** are rebuilt on generated summaries, using only the standard axioms.
  SpecTests: 420/420 generated cases agree.
  - The static-halt SSTORE paths are hand-stepped, from the generated prefix.
  - `Inv` is stated on a `SlotMap`, with `Inv_congr`, because the Stele post-state agrees load
    by load. `CodeOwnerExists` hypotheses are gone.
  - *(to discuss)* Logs appear in neither the refinement nor the invariant
    (`execBlock_emit_cons` leaves the frame unchanged). The hand-assembled creation prefix
    emits no constructor `Transfer` event.
  - *(to discuss)* The invariant still assumes unshared slots per call (`CallClean`,
    `SupplyClean`) rather than Keccak non-collision.
  - Lemmas to promote: `Examples/ERC20/Lemmas.lean`, of which several are duplicated in other
    examples.
- **StringStoreLite** is rebuilt on generated summaries (5 shards). Its four loops use
  `RD.whileLoopGen`, and the four static-mode SSTORE halts are hand-stepped. Only the standard
  axioms are used.
  - The old per-branch theorems are replaced by per-arm refinements (`setRefines`, …). The
    top theorem `stringStoreLiteCorrect` is kept, at the Nat meter.
  - `Initcode.lean` holds only the bytes now, because the diff tests use it. There is still no
    constructor theorem, as before.
  - *(to discuss)* For calldata of size in `[2^255, 2^255+4)` the outcomes match, but Stele
    rejects it as `totalHigh` while the bytecode reverts on its length-word check.
  - *(to discuss)* The clear counts of `set` agree only through `cleanCount`: Stele clears
    `oldWords − newWords` whenever the old value is unpacked, and the bytecode clears only when
    old is long and longer.
  - The generic `RDrev.reEquivOfDispatch` lives in `VyperDispatch.lean` and should move to
    `Dispatch.lean`. Lemmas to promote: `loadWord_padded`, `dataWords_succ`, the
    `currentWrite_*` backend lemmas.
- **SimpleAuction** is rebuilt on generated summaries, with its constructor proved
  (`typedConstructorRefinementNat`), using only the standard axioms. **It is conditional:**
  `simpleAuctionCorrect`/`simpleAuctionContractCorrect` assume `SimpleAuctionCallsRefine`. That
  hypothesis covers only the messages that reach the value-sending CALL in `withdraw()` or
  `auctionEnd()`. On main the theorem was unconditional. *(to discuss: the main open point
  of the port)*
  - There is no RD stepper for a value-sending CALL. EthLib's `callStep_value*` assume
    enough gas and no delegation. This part is fixable on our side.
  - The deeper issue is the same as Caller's. Stele runs the call's `processMessage` from its
    own frame, which is `setOwnStorage(startFrame …)` with the initial substate. The EVM frame
    has `sstoreState` and warm keys. EthLib has no congruence of `processMessage` over
    `StateEquiv` or the substate, and a re-entering callee can observe warm/cold gas.
    Options: make Stele's frame at a call be the EVM's frame, or prove the congruence up to
    gas.
  - Generator: `--creation-code` must get only the constructor prefix. Given the full creation
    code, the summaries cover the whole runtime and the check blows up in memory.
- **VyperERC20** is rebuilt on generated summaries, with runtime, constructor, contract and
  syntax correctness proved. Only the standard axioms are used. The 30 split `TransferFrom*`
  files are now a single file.
  - It imports `Examples.ERC20.Lemmas`. Both should move into Reasoning when the local lemmas
    are promoted.
  - *(to discuss)* The Vyper bytecode emits a `Transfer` event at construction that the Stele
    constructor lacks; logs are not compared. Vyper's dispatcher compares selectors without a
    size check, which is sound only because every selector's last byte is non-zero.
- **Ballot** is rebuilt on generated summaries (`ballotCorrect`, `ballotSyntaxCorrect`), using
  only the standard axioms. The constructor is not covered: main had no constructor theorem
  either, only a partial prelude using `native_decide`.
  - A `delegate` chain that never ends is covered only by EVM out-of-gas, where refinement is
    unconstrained.
  - `bytes32ReturnEncoding'` is a kernel-checked replacement for
    `Reasoning.bytes32ReturnEncoding`, which still uses `native_decide`.
- **TinyImmutable and VyperImmutable** are rebuilt, with TinyImmutable's runtime, constructor
  and contract proved. Nothing is hand-stepped, and the generator's immutable PUSH32 mode works.
  - TinyImmutable's `creation.hex` is now the constructor prefix only. VyperImmutable keeps the
    full creation code, which a script test reads. *(to discuss: one convention?)*
  - Generator fix: counter equations now use a generated `rd_counters` macro, which reduces
    `(n : U256).toNat` literals (CODECOPY with a literal source) when `omega` alone fails.
- **Remaining, not yet ported:** BlindAuction (WIP, committed as is), OpenZeppelinBench,
  UniswapV2Pair, Proofs/CallDepth, Tests (DiffTest, Pipeline). `scaffold.py` and
  `proof_skeleton.py` still emit the old API.
- **The static-mode SSTORE gap** came up in every Solidity example: about 15 hand-stepped
  prefixes. The generator should emit an `_static` variant ending in `sstoreStatic`.
