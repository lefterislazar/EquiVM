# LeanXmssVerifier — hand-off from the scaffolding session

The leanXMSS signature verifier of [EIP-8483](https://github.com/ethereum/EIPs/pull/12609), in
Geas, against the Solidity reference of `ethereum/leanxmss-evm-verifier`. Scaffolded with
`Misc/scaffold-prompt.md`. The contract is neither Solidity nor Vyper, so several steps of that
prompt were done by hand; section 7 lists them.

## 1. Compiler settings and provenance

| | |
|---|---|
| Bytecode | `bytecode/leanxmss_test/main.hex` of [ethereum/sys-asm#60](https://github.com/ethereum/sys-asm/pull/60) at its head `a38d73bc6dab4600cad29daf20764a8cd37e04b3`: 702 bytes, no metadata, no immutables |
| Its sources | `src/common/leanxmss_test.eas`, which includes `src/common/leanxmss.eas` (same commit) |
| Assembler | geas v0.3.3, the version the `Makefile` of sys-asm pins; `#pragma target "prague"` |
| Specification | `contracts/test/helpers/LeanXmssReference.sol` of `ethereum/leanxmss-evm-verifier` at `5c3b3b2204bb25a3cc6a93e5c58973a319d79859` (its `main` on 2026-12-10), function `verify` |
| Creation code | none: sys-asm has no `ctor.hex` for this wrapper |

`leanxmss.eas` only defines macros. `leanxmss_test` is the wrapper sys-asm tests the verifier
with: it takes `publicKey (36) ‖ message (36) ‖ signature (1894)` as calldata, runs
`%LeanXmssVerify(0, 72, @revert)`, returns the word `1` when the signature verifies and reverts
with no data otherwise. The two registration contracts of the pull request
(`pq_builder_registrations`, `pq_validator_registrations`) include the same macro at other
offsets; they are not part of this scaffold.

The pinned copies are under [contracts](contracts/), with the upstream paths, and
[sources.sha256](sources.sha256) has their hashes. `runtime.hex` is `main.hex` with a newline.
The bytecode reproduces from the pinned sources:

```sh
cd Benchmarks/LeanXMSS/contracts/sys-asm/src/common
geas -a -no-nl leanxmss_test.eas | cmp - ../../bytecode/leanxmss_test/main.hex
```

`leanxmss-evm-verifier` pins sys-asm one commit earlier (`a82fa4bc`, in
`contracts/test/sys-asm/COMMIT`). The two `.eas` files and `main.hex` are identical at the two
commits: the head only updates the copy of the test vectors.

Generated, from the repository root:

```sh
D=Benchmarks/LeanXMSS; M=Benchmarks.LeanXMSS
python3 scripts/scaffold.py lean     --dir $D --contract LeanXmssVerifier --module $M
python3 scripts/scaffold.py blocks   --dir $D --contract LeanXmssVerifier --module $M
python3 scripts/bytecode_report.py $D --name LeanXmssVerifier --output $D/LeanXmssVerifier.report.md
python3 scripts/proof_skeleton.py    --dir $D --contract LeanXmssVerifier --module $M
python3 scripts/scaffold.py difftest --dir $D --contract LeanXmssVerifier --module $M --no-register
python3 scripts/scaffold.py check    --dir $D --contract LeanXmssVerifier --module $M   # 6 ok lines
```

`LeanXmssVerifier.abi.json` is `[]`: the bytecode has no selector. There is no build JSON.

## 2. Differential run

The suite of the prompt agrees, but it only reaches the size check:

```
lake exe stele-difftest --only LeanXmssVerifier --count 50
stele-difftest: 1 target(s), seed 2026, 50 cases per transition
LeanXmssVerifier: 200 cases: 200 agree (0 successful), 0 disagree, 0 stuck, 0 EVM out of gas, 0 spec out of fuel
  successful/cases: stray 0/100, () 0/100
```

The contract has no transition, so every case is calldata "that selects nothing", which the
generator makes at most 100 bytes long (`genStrayCalldata`). All 200 cases revert at
`CALLDATASIZE == 1966`. `()` is the sequence family, which has no transition to pick. No count
or `words` changes this: `Target` has no field for calldata.

[VectorTest.lean](VectorTest.lean) runs the same comparison (`Stele.DiffTest.runCase`) on the
test vectors of leanxmss-evm-verifier, as sys-asm copies them in `test/vectors/leanxmss` at the
commit of section 1 (the copy's `SHA256SUMS` verifies; it records leanxmss-evm-verifier
`5c3b3b22` and leanVM `bindings-v0.23.0-beta.2`, `f0e952ad`). A case passes when the two sides
agree and the execution is successful exactly when the vector's output is `true`. A vector that
verifies is also run with call value 1 and in static mode.

```
lake env lean --run Benchmarks/LeanXMSS/VectorTest.lean
LeanXmssVerifier vectors (Benchmarks/LeanXMSS/vectors/cases.txt): 98 cases from 64 vectors, 98 pass (51 successful), 0 fail
```

[vectors/cases.txt](vectors/cases.txt) has 64 of the 756 vectors: the 12 of leanVM, the first
of every other class of `cases.json` (suite, family, output, failing check), and the valid
signature at leaf `0xffffffff`. [vectors/select_vectors.py](vectors/select_vectors.py) wrote
it, and with `--all` it writes all 756. On those, run once from a checkout of sys-asm and not
kept here (3 MB):

```
1222 cases from 756 vectors, 1222 pass (699 successful), 0 fail
```

That is the 233 vectors that verify, three times each, and the 523 that don't: 500 that reach
the verifier (171 fail the codeword check, 476 the root, 147 of them both) and 23 with a field
of another size.

## 3. The specification, the reference and the bytecode

`SpecSyntax.lean` has `LeanXmssReference.verify` and its eleven callees under their names, in
the reference's order, statement for statement (`verify`, `root`, `leafIndex`, `otsLeaf`,
`messageDigest`, `digits`, `chainEnds`, `fold`, `parent`, `th`, `adrs`, `fromLe`). The
`fallback` is the wrapper, and it is the only part that follows the bytecode instead:

- **Result.** The reference returns `false`. The wrapper reverts with no data (pc 698), and
  returns the 32-byte word `1` when the signature verifies (pc 690). The `fallback` is
  `fallback(bytes) returns (bytes)` (raw return bytes): `require(accepted)` on the result of
  `verify`, then `return abi.encodePacked(uint256(1))`.
- **Sizes.** The wrapper checks one length, `CALLDATASIZE == 1966` (pc 0), and reads the fields
  at fixed offsets. The `fallback` has that check and gives `verify` the slices `0..36`,
  `36..72`, `72..1966`, so the three length checks of `verify` always pass. The wrapper cannot
  see another split of 1966 bytes.
- **Call value.** The bytecode has no `CALLVALUE`. The `fallback` is `payable`.

One difference between the reference and the bytecode is **not** in the specification:

- **Order.** The wrapper leaves at the codeword check (pc 209) before it walks a chain.
  `verify` computes the root for any digest and returns `codeword && reached == root`, as the
  reference does. Nothing observes the order (no state, no call, and gas is not modelled), but
  the proof has to run the specification to its end on a path where the bytecode has already
  reverted (section 5).

What the surface language makes different from the Solidity, with the same values:

- **Hash values.** Stele casts neither `bytes32` nor a slice to `bytes18`, so a `bytes18` is a
  `bytes` of length 18, and `th` and `messageDigest` truncate with a slice of the packed hash.
- **Integers.** They are mathematical: the `uint8` and `uint32` parameters are `uint256`, and
  the shifts and masks name the width the reference has (`>>[uint8]`, `>>[uint32]`,
  `>>[uint64]`).
- **Digits.** `uint256[]` of length 72 for `uint256[72]`.
- **Calls.** An internal call is bound to a name before it is used; a pair is `r.0`, `r.1`.
- **Constructor.** `ContractDecl` needs one; it is empty and nothing runs it.

## 4. Audit against the bytecode

Every block of `LeanXmssVerifier.report.md` was walked against the specification. No finding is
left open. Offsets are calldata offsets; `X`, `Y`, `Z` are the buffers at memory `0x00`, `0x50`,
`0xa0`, and the leaf buffer is at `0xf0`.

| pc | Bytecode | Specification |
|---|---|---|
| 0–8 | `CALLDATASIZE ^ 1966`, jump to 698 | `require(input.length == 1966)`; the three length checks of `verify` then pass |
| 9–122 | the 122 bytes `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)` at `0x00..0x7a`, `KECCAK256`. `e` is assembled from bytes 72..75 with `BYTE`/`SHL`/`OR` (pc 82–111) | `leafIndex` and `fromLe`; `messageDigest` |
| 123–209 | the sum of the 72 digits of the first 18 bytes, in parallel: pairs under `0x33…`, bytes under `0x0f…`, the product by `0x01…01`, `BYTE 14`; `^ 147`, jump to 698 | the `sum` loop of `otsLeaf` and `codeword`. The bytecode reverts here; the specification goes on, `verify` returns `false`, and `require(accepted)` reverts |
| 210–260 | word 0 (`P ‖ 0^9 ‖ typ ‖ BE_32(e)`) and word 1 of `X`, `Y`, `Z` (positions 2, 1, 0) and of the leaf buffer (`typ = 1`) | memory only: the `adrs` of the chain steps and of the leaf |
| 261–274 | pass head: `d` is byte `i / 4` of the digest, `threes = d & (d >> 1)` | `digits`: `x[i]` for the four chains of the pass |
| 275–350, 351–426, 427–502, 503–578 | chain `j` of the pass: its value from `94 + ptr + 18 j`; digit 3 jumps to the end, 2 enters at `X`, 1 at `Y`, 0 at `Z`; a step is `MSTORE` of the value at `+0x28`, `MSTORE8` of `i` at `+0x23`, `KECCAK256` of 58 bytes; then `MSTORE` of the end at `0x118 + ptr + 18 j`, and `i + 1` | one iteration of the outer `for` of `chainEnds`: `values[18 i : 18 i + 18]`, `th(parameter, adrs(0, e, i, position), value)` for `position = x, …, 2`, `ends = ends ‖ value` |
| 579–594 | `ptr + 72`, loop while `i ≠ 72` | the bound of that `for` |
| 595–603 | `KECCAK256` of 1336 bytes at `0xf0` | `th(parameter, a, ends)` in `otsLeaf`, with `a = adrs(1, e, 0, 0)` |
| 604–615 | word 0 of the tree address (`typ = 2`, keypair 0) in `X`; `lvl = 1` | memory only: `adrs(2, 0, …)` |
| 616–677 | per level: word 1 is `BE_32(lvl) ‖ BE_32(e >> 1)`; the node at `0x28 ^ s`, the sibling (`CALLDATACOPY` of 18 bytes from `1372 + 18 lvl`) at `0x3a ^ s`, with `s = 18 (e & 1)`; `KECCAK256` of 76 bytes; `e := e >> 1`; loop while `lvl ≠ 33` | `fold`, `parent` (`level = lvl - 1`) |
| 678–689 | `(CALLDATALOAD(0) ^ node) >> 112`, jump to 698 | `r.1 == publicKey[0 : 18]` in `verify` (`r.0` is true on this path), then `require(accepted)` |
| 690–697 | `RETURN` of the word `1` | `return abi.encodePacked(uint256(1))` |
| 698–701 | `REVERT(0, 0)` | the two `require`s of the `fallback` |

Checked in particular:

- **Reads.** Every `CALLDATALOAD` and the `CALLDATACOPY` read below 1966: the last chain value
  is read as a word at `1372..1404`, the last sibling at `1948..1966`. No read depends on
  bytes past the calldata.
- **Overlapping writes.** A value is 18 bytes and `MSTORE` writes 32. In the digest input each
  write covers the 14 bytes that follow the previous field, and `M[32:36]` is written first, at
  `0x72`, where no later write reaches. A chain end's 14 extra bytes are covered by the next
  end, and those of the last end (`0x628..0x636`) are past the 1336 bytes hashed. On the path,
  the node is written before the sibling, which covers its extra bytes when it is the left
  child; when it is the right child they are past the 76 bytes hashed.
- **Chain index.** `MSTORE8` at `+0x23` writes the low byte of `BE_32(i)`. The other three are
  zero from word 1, and `i < 72`.
- **Arithmetic.** No operation of the bytecode wraps: `ptr ≤ 1224`, `lvl ≤ 33`, and the sums of
  the codeword check carry nowhere (a pair of digits is at most 6, a byte at most 12, the 18
  bytes at most 216). The product by `0x01…01` exceeds 256 bits only above the byte that is
  read. In the specification, on 1966 bytes of calldata, no slice or index is out of range
  (`i / 4 < 18`, `x[i]` with `i < 72`), no shift is negative (`6 - 2 (i mod 4) ≥ 0`) or reaches
  its width (`level ≤ 31` at `uint32`, `level + 1 ≤ 32` at `uint64`), and `fromLe` is below
  `2^32`. So `verify` returns a `bool` for every such input, and the `fallback` reverts only at
  its two `require`s.
- **A statement without blocks.** On a digest that is not a codeword, `chainEnds`, the leaf and
  `fold` run in the specification and have no block on the bytecode's path (the order, section
  3). This is the one place where the walk does not pair up, and it is kept on purpose.
- **Environment, storage, calls, logs.** None. The bytecode has no state-changing opcode, so a
  static call behaves the same, and the specification has no state-changing statement.
- **Memory.** No statement of the specification models memory. The bytecode's memory is the
  constants `0x00..0x636`.

## 5. For the proving session

- **Theorem.** `leanXmssVerifierCorrect : runtimeRefinement config leanXmssVerifierBytecode
  contract` in `Correct.lean`, proved from the one stub, `leanXmssVerifierFallbackBody` in
  `Fallback.lean`. There is no `contractRefinement`: no creation code, no constructor theorem,
  and `Misc/prompt.md`'s constructor sections do not apply.
- **Dispatch.** `Fallback.lean` proves the Stele side: every calldata reaches the `fallback`
  (`dispatch_fallback`), its argument is the calldata (`fallbackCallargs_eq`), and it returns raw
  bytes (`fallbackReturnConvention_eq`). The bridges of `Reasoning/Reach.lean` and
  `Reasoning/Dispatch.lean` (`reEquiv_execution`, `RDret.reEquivExecution`, …) all take
  `contract.fallback = none`, so the session needs its own from `steleExec.fallback` and
  `returnDataEquiv.rawBytes`. They are short, but they are missing.
- **Generated files.** `Selectors.lean` (an empty table), `Common.lean` and `Dispatch.lean` are
  what `proof_skeleton.py` writes for a contract with no transition. `Dispatch.lean` has no
  lemma; it imports the block summaries.
- **No storage, no immutables, no external call.** `config` is the generated one;
  `defaultExternalCallABI` is never used, and no calldata decoder runs (a `fallback` takes the
  raw calldata).
- **Block summaries.** 51 units in `RuntimeBlocks_001..003.lean`. The pass body
  (pc 261–594) is 25 blocks with 13 conditional jumps; the level body (pc 616–677) is one
  block.
- **Expected to be hard.**
  - *The rejected codeword.* When the sum is not 147 the bytecode reverts at pc 209 and the
    specification still walks 72 chains and 32 levels before `verify` returns `false`. This
    needs, on the Stele side alone, that `root` returns for every 1894-byte signature: a
    totality lemma for `otsLeaf` (`chainEnds` with any digits) and `fold`. If it turns out to
    cost more than the rest, the alternative is a `fallback` in the bytecode's order
    (`require(sum == 147)` before `chainEnds`), which is the reference no longer.
  - *The codeword check* (pc 123–209): the parallel sum equals the sum of `x[0..71]`, where
    `digits` fills `x` from the bytes of the digest. It is a fact about 144-bit words; a
    per-byte lemma (256 cases) and the no-carry argument of section 4 are the likely route,
    since `decide` on the whole word is out of reach.
  - *Memory as hash input.* Each `KECCAK256` reads a buffer that overlapping `MSTORE`s built.
    The proof needs the buffer as a `ByteArray` equal to the specification's
    `abi.encodePacked(…)`, for five shapes: digest (122), step (58, three buffers), leaf (1336),
    node (76, two orders). The leaf's is an invariant over 72 writes.
  - *Loop shapes.* The bytecode does 18 passes of 4 chains with the digit dispatch unrolled, and
    the specification 72 iterations with an inner loop of 0 to 3 steps. The invariant relates
    `(i, ptr)` to the specification's `i`, and the memory at `0x118..0x118 + 18 i` to `ends`.
    The bytecode reads a digit from the digest word (`d`, `threes`), the specification from the
    array `x`. On the path, `e` on the stack is the specification's `e >> level`.
  - *Values.* A hash value is a 32-byte word on the stack whose first 18 bytes are the
    specification's `bytes`. The low 14 bytes are whatever followed in calldata or in the hash.
- **Not checked by the differential runs.** Out of gas, and calldata that is 1966 bytes but
  whose fields were cut elsewhere (the wrapper cannot tell).

## 6. Gas bound

`noGasBound`. Nothing in the bytecode depends on the starting gas: it has no `GAS`, no call,
and every memory offset is a constant below `0x636`, so no pointer or size arithmetic relies on
memory expansion running out of gas first. A call that runs out of gas is the `outOfGas` case.

## 7. Deviations from `Misc/scaffold-prompt.md`

- **Step 1.** No `scaffold.py compile`: the bytecode is assembled by geas, and it is pinned
  with its sources and checked by reassembling it (section 1). `scaffold.py all` was run as its
  `lean`, `blocks`, `difftest` and `check` parts.
- **Step 3.** No `sol2stele.py`: the Solidity is a `library` of `internal` functions that does
  not compile to this bytecode. `SpecSyntax.lean` was written by hand from it, and has no hole.
- **Step 5.** `proof_skeleton.py` wrote `Spec.lean`, `Common.lean`, `Dispatch.lean`. Its
  `Constructor.lean` (it imports a `CreationBytecode` that does not exist) was deleted, and its
  `Correct.lean` (the constructor and contract theorems, and a `sorry` for the unmatched
  calldata) was replaced by `Fallback.lean` and a `Correct.lean` written in the same shape.
- **Step 7.** The suite cannot reach past the size check; `VectorTest.lean` was added
  (section 2).
- **Registry.** `scaffold.py difftest` was run with `--no-register`, and the `LeanXMSS` import
  and entry were added to `Tests/DiffTest/Generated.lean` by hand. Without the flag it rewrites
  the registry from every `DiffTarget.lean` in the repository, which on this branch also adds
  `Benchmarks/CurveVault` and `Benchmarks/Midnight`.
