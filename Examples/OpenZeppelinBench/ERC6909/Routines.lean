import Examples.OpenZeppelinBench.ERC6909.Common
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Storage
import Reasoning.WordArithmetic

/-!
# ERC6909 shared block routines

The vocabulary the per-function proofs use to chain the generated block summaries
(`ERC6909/RuntimeBlocks_*.lean`, namespace `erc6909BenchBlocks`):

* `RD.e69Cast` restates a cursor's stack, memory and accounts;
* `erc6909Mem` is the memory shape every routine preserves (96 bytes, free pointer `0x80` at
  `0x40`); the solc mapping-slot scratch writes `mstore(0, a); mstore(32, b)` keep it
  (`erc6909Mem_two`), and `erc6909Keccak2` turns the generated `keccakWord` of those writes into
  `mapSlot a b`, so storage slots appear as `mapSlot` terms with no hash-memory bookkeeping;
* `erc6909Store` names an `SLOAD` result;
* return epilogues: `erc6909ReturnWord155` (one word, blocks 155, 165) and
  `erc6909ReturnBool193` (one bool, blocks 193, 165); `erc6909ReturnBool193_160` is the latter
  after an event word was written at `0x80` (memory shape `erc6909Mem160`, built by
  `erc6909Mem160_event`);
* calldata decoders, each with its success, length-revert and argument-revert routines:
  `(address,uint256)` at 1656, `bytes4` at 1696, `(address,uint256,uint256)` at 1742,
  `(address,bool)` at 1790, `(address,address,uint256)` at 1847, `(address,address)` at 1905,
  `(address,address,uint256,uint256)` at 1954.
  The inlined address decoder at 1629 is `erc6909DecodeAddrOk`/`erc6909DecodeAddrRevert` in
  `Common.lean`;
* `_transfer` (pc 661) and `_update` (pc 1323), shared by `transfer` and `transferFrom`:
  `erc6909Transfer661` (success, to `ret` with `erc6909CreditAcc`/`erc6909DebitAcc` accounts
  and memory `erc6909Mem192`, which `erc6909ReturnBool193_192` returns from),
  `erc6909Transfer661SenderZero`/`ReceiverZero`/`Insufficient`/`Static`/`Overflow`, and the
  pieces they chain (`erc6909Update1323Debit`, `erc6909Update1476Credit`,
  `erc6909Update1545Event`, the checked addition `erc6909CheckedAdd2017`, the static halt
  `erc6909Static1437`).

The custom-error reverts (blocks 781, 822, 972, 1013, … then 698) need no memory facts: chain
the error block and `erc6909Bench_block_698` directly.

Decoders take the stack the external wrapper leaves (`4 :: calldatasize :: ret :: R`) and return
the decoded words to `ret`, last argument on top, as `calldataWord` terms.
-/

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

/-- Restate a cursor's stack, memory and accounts (typically the unfolded `@[rd_block]` results
    of a block summary) in the proof's own vocabulary. -/
theorem Reasoning.Reach.RD.e69Cast {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {stk stk' : List UInt256} {mem mem' : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc acc' : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C) (hs : stk = stk') (hm : mem = mem')
    (ha : acc = acc') :
    RD fork code ee g s0 pc stk' mem' aw rdata acc' k C :=
  hs ▸ hm ▸ ha ▸ h

namespace OpenZeppelinBench.ERC6909

/-! ## Memory, keccak and storage vocabulary -/

/-- The memory shape the routines preserve: 96 bytes with the free pointer `0x80` at `0x40`. -/
def erc6909Mem (m : ByteArray) : Prop :=
  m.size = 96 ∧ m.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩

theorem erc6909Mem_free : erc6909Mem solcFreePtrMem :=
  ⟨solcFreePtrMem_size, solcFreePtrMem_read64⟩

/-- The mapping-slot scratch writes `mstore(0, a); mstore(32, b)` keep `erc6909Mem`. -/
theorem erc6909Mem_two {m : ByteArray} (hm : erc6909Mem m) (a b : UInt256) :
    erc6909Mem (b.toByteArray.write 0 (a.toByteArray.write 0 m (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32) :=
  ⟨twoWordHashMem_size_96 a b hm.1, twoWordHashMem_read64_of_ge_96 a b (by rw [hm.1]) hm.2⟩

theorem erc6909MemLoad64 {m : ByteArray} (hm : erc6909Mem m) :
    memLoad (UInt256.ofNat 64) m = ⟨128⟩ :=
  mloadFreePtrValue (by rw [hm.1]; decide) hm.2

/-- The `KECCAK256(0, 64)` after the scratch writes `a`, `b` is the mapping slot of `a` at
    base `b`. -/
theorem erc6909Keccak2 (m : ByteArray) (a b : UInt256) :
    keccakWord ⟨0⟩ (UInt256.ofNat 64) (b.toByteArray.write 0
      (a.toByteArray.write 0 m (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) =
      mapSlot a b := by
  change UInt256.ofNat (fromByteArrayBigEndian (KEC (((UInt256.toByteArray b).write 0
      ((UInt256.toByteArray a).write 0 m 0 32) 32 32).readWithPadding 0 64))) = _
  rw [twoWordWrite_read0_64_any, mapSlot, uInt256OfByteArray_eq]

/-- The storage word of `slot` in `o`'s account (an `SLOAD` result). -/
def erc6909Store (σ : AccountMap) (o : AccountAddress) (slot : UInt256) : UInt256 :=
  σ.get? o |>.option ⟨0⟩ (fun ac => ac.storage.getD slot ⟨0⟩)

/-- The solc address mask, as the generated summaries spell it, cleans a canonical address
    (mask on the left). -/
theorem erc6909AddrMask_left {w : UInt256} (h : w.toNat < EVM.addressModulus) :
    UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1)) w = w := by
  rw [erc6909AddrMask]
  exact solcAddrMask_clean_left h

/-- `erc6909AddrMask_left` with the mask on the right. -/
theorem erc6909AddrMask_right {w : UInt256} (h : w.toNat < EVM.addressModulus) :
    UInt256.land w (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1)) = w := by
  rw [u256_land_comm]
  exact erc6909AddrMask_left h

/-! ## Return epilogues -/

/-- The return epilogue writes the word `w` at `0x80` over an `erc6909Mem` memory. -/
theorem erc6909Write128 {mem : ByteArray} (hm : erc6909Mem mem) (w : UInt256) :
    (w.toByteArray.write 0 mem 128 32).size = 160
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 128 32 = w.toByteArray := by
  obtain ⟨hsz, h64⟩ := hm
  rw [toByteArray_write_eq _ _ _ (by omega) (by rw [hsz]; exact lt_usize _ (by norm_num))]
  have hpad : (mem ++ ByteArray.zeroes (128 - mem.size)).size = 128 := by
    rw [ByteArray.size_append, hsz, ByteArray_zeroes_size]
  have hsize : (mem ++ ByteArray.zeroes (128 - mem.size) ++ w.toByteArray).size = 160 := by
    rw [ByteArray.size_append, hpad, toByteArray_size]
  refine ⟨hsize, ?_, ?_⟩
  · rw [readWithPadding_eq_extract _ 64 (by omega),
      extract_append_left _ _ _ _ (by omega), extract_append_left _ _ _ _ (by omega),
      ← readWithPadding_eq_extract _ 64 (by omega), h64]
  · rw [readWithPadding_eq_extract _ 128 (by omega),
      extract_append_right_window _ _ 128 160 (by omega), hpad]
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray w).size ≤ 160 - 128
      rw [toByteArray_size])

/-- The return data of the epilogue (blocks 155/193 then 165) over an `erc6909Mem` memory. -/
theorem erc6909ReturnData {mem : ByteArray} (hm : erc6909Mem mem) (w : UInt256) :
    (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding
        (memLoad (UInt256.ofNat 64)
          (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)).toNat
        (UInt256.sub (UInt256.ofNat 32 + memLoad (UInt256.ofNat 64) mem)
          (memLoad (UInt256.ofNat 64)
            (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))).toNat
      = w.toByteArray := by
  obtain ⟨hs, h64, h128⟩ := erc6909Write128 hm w
  rw [erc6909MemLoad64 hm, show (⟨128⟩ : UInt256).toNat = 128 from rfl,
    show memLoad (UInt256.ofNat 64) (w.toByteArray.write 0 mem 128 32) = ⟨128⟩ from
      mloadFreePtrValue (by rw [hs]; decide) h64,
    show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 by decide]
  exact h128

open erc6909BenchBlocks

/-- The solc `uint256` return epilogue (blocks 155, 165). -/
theorem erc6909ReturnWord155 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 155) (x :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hov : R.length + 3 ≤ 1024) :
    RDret fork erc6909BenchBytecode g s0 σ (UInt256.toByteArray x) := by
  have r := erc6909Bench_block_165 (by rd_stack) (erc6909Bench_block_155 (by rd_stack) h)
  simp only [rd_block] at r
  rwa [erc6909ReturnData hm] at r

/-- The solc `bool` return epilogue (blocks 193, 165). -/
theorem erc6909ReturnBool193 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 193) (x :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hov : R.length + 3 ≤ 1024) :
    RDret fork erc6909BenchBytecode g s0 σ
      (UInt256.toByteArray (UInt256.isZero (UInt256.isZero x))) := by
  have r := erc6909Bench_block_165 (by rd_stack) (erc6909Bench_block_193 (by rd_stack) h)
  simp only [rd_block] at r
  rwa [erc6909ReturnData hm] at r

/-! ### After an event word

The state-changing functions write their event data word at the free pointer `0x80` before the
return epilogue writes the return word over it, so their memory is 160 bytes long. -/

/-- The memory shape after a word is written at `0x80` over `erc6909Mem`: 160 bytes with the
    free pointer `0x80` at `0x40`. -/
def erc6909Mem160 (m : ByteArray) : Prop :=
  m.size = 160 ∧ m.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩

/-- Writing a word at the free pointer of an `erc6909Mem` memory gives `erc6909Mem160`. -/
theorem erc6909Mem160_event {mem : ByteArray} (hm : erc6909Mem mem) (w : UInt256) :
    erc6909Mem160 (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) := by
  rw [erc6909MemLoad64 hm]
  exact ⟨(erc6909Write128 hm w).1, (erc6909Write128 hm w).2.1⟩

theorem erc6909MemLoad64_160 {m : ByteArray} (hm : erc6909Mem160 m) :
    memLoad (UInt256.ofNat 64) m = ⟨128⟩ :=
  mloadFreePtrValue (by rw [hm.1]; decide) hm.2

/-- The return word written at `0x80` over an `erc6909Mem160` memory. -/
theorem erc6909Write128_160 {mem : ByteArray} (hm : erc6909Mem160 mem) (w : UInt256) :
    (w.toByteArray.write 0 mem 128 32).size = 160
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 128 32 = w.toByteArray := by
  obtain ⟨hsz, h64⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hsz]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, hsz, toByteArray_size]
    omega
  · rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size]) (by rw [hsz]; omega)
      (by omega), h64]
  · rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [hsz]; omega)]
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray w).size ≤ 32
      rw [toByteArray_size])

/-- `erc6909ReturnData` over an `erc6909Mem160` memory. -/
theorem erc6909ReturnData160 {mem : ByteArray} (hm : erc6909Mem160 mem) (w : UInt256) :
    (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding
        (memLoad (UInt256.ofNat 64)
          (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)).toNat
        (UInt256.sub (UInt256.ofNat 32 + memLoad (UInt256.ofNat 64) mem)
          (memLoad (UInt256.ofNat 64)
            (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))).toNat
      = w.toByteArray := by
  obtain ⟨hs, h64, h128⟩ := erc6909Write128_160 hm w
  rw [erc6909MemLoad64_160 hm, show (⟨128⟩ : UInt256).toNat = 128 from rfl,
    show memLoad (UInt256.ofNat 64) (w.toByteArray.write 0 mem 128 32) = ⟨128⟩ from
      mloadFreePtrValue (by rw [hs]; decide) h64,
    show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 by decide]
  exact h128

/-- `erc6909ReturnBool193` after an event word (`erc6909Mem160`). -/
theorem erc6909ReturnBool193_160 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 193) (x :: R) mem aw rdata σ k C)
    (hm : erc6909Mem160 mem) (hov : R.length + 3 ≤ 1024) :
    RDret fork erc6909BenchBytecode g s0 σ
      (UInt256.toByteArray (UInt256.isZero (UInt256.isZero x))) := by
  have r := erc6909Bench_block_165 (by rd_stack) (erc6909Bench_block_193 (by rd_stack) h)
  simp only [rd_block] at r
  rwa [erc6909ReturnData160 hm] at r

/-! ## Calldata decoders -/

/-! ### `(address, uint256)` at pc 1656 (blocks 1656, 1673, 1629, 1682) -/

/-- The `(address, uint256)` decoder returns `id :: owner` to `ret`. -/
theorem erc6909Decode1656 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1656)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hcanon : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 36 :: calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have r1673 := erc6909Bench_block_1656_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1629 := erc6909Bench_block_1673 (by rd_stack) r1673
  obtain ⟨_, _, r1682⟩ := erc6909DecodeAddrOk r1629 hcanon (by jump_dest) (by rd_stack)
  exact ⟨_, _, (erc6909Bench_block_1682 (by rd_stack) hret r1682).e69Cast
    (by
      simp only [rd_block]
      rw [show (UInt256.ofNat 32 + UInt256.ofNat 4).toNat = 36 by decide]
      rfl)
    rfl rfl⟩

/-- The `(address, uint256)` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1656Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1656)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1670 (by rd_stack)
    (erc6909Bench_block_1656_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, uint256)` decoder reverts on a non-canonical address word. -/
theorem erc6909Decode1656Noncanon {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1656)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1673 := erc6909Bench_block_1656_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1673 (by rd_stack) r1673) hnc
    (by rd_stack)

/-! ### `bytes4` at pc 1696 (blocks 1696, 1712, 1735) -/

/-- The `bytes4` cleanliness mask `~((1 << 224) - 1)`, as the generated summaries spell it. -/
abbrev erc6909Bytes4Mask : UInt256 :=
  UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224))
    (UInt256.ofNat 1))

/-- The `bytes4` decoder returns the argument word to `ret`. -/
theorem erc6909Decode1696 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1696)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩)
    (hclean : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) erc6909Bytes4Mask) ≠ ⟨0⟩)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret (calldataWord ee.calldata 4 :: R)
      mem aw rdata σ k' C' := by
  have r1712 := erc6909Bench_block_1696_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1735 := erc6909Bench_block_1712_taken (by rd_stack)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hclean) r1712
  exact ⟨_, _, erc6909Bench_block_1735 (by rd_stack) hret r1735⟩

/-- The `bytes4` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1696Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1696)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩)
    (hov : R.length + 8 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1709 (by rd_stack)
    (erc6909Bench_block_1696_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `bytes4` decoder reverts on a word with nonzero low 28 bytes. -/
theorem erc6909Decode1696Dirty {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1696)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩)
    (hdirty : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) erc6909Bytes4Mask) = ⟨0⟩)
    (hov : R.length + 8 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1712 := erc6909Bench_block_1696_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909Bench_block_1732 (by rd_stack)
    (erc6909Bench_block_1712_fallthrough (by rd_stack)
      (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hdirty) r1712)

/-! ### `(address, address, uint256)` at pc 1847 (blocks 1847, 1865, 1874, 1888, twice 1629) -/

/-- The `(address, address, uint256)` decoder returns `id :: spender :: owner` to `ret`. -/
theorem erc6909Decode1847 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1847)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hcanon1 : (calldataWord ee.calldata 36).toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 12 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 68 :: calldataWord ee.calldata 36 ::
        calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have h36 : (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 := by decide
  have r1865 := erc6909Bench_block_1847_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1629 := erc6909Bench_block_1865 (by rd_stack) r1865
  obtain ⟨_, _, r1874⟩ := erc6909DecodeAddrOk r1629 hcanon0 (by jump_dest) (by rd_stack)
  have r1629' := erc6909Bench_block_1874 (by rd_stack) r1874
  obtain ⟨_, _, r1888⟩ := erc6909DecodeAddrOk r1629' (by rw [h36]; exact hcanon1)
    (by jump_dest) (by rd_stack)
  exact ⟨_, _, (erc6909Bench_block_1888 (by rd_stack) hret r1888).e69Cast
    (by
      simp only [rd_block]
      rw [h36, show (UInt256.ofNat 64 + UInt256.ofNat 4).toNat = 68 by decide]
      rfl)
    rfl rfl⟩

/-- The `(address, address, uint256)` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1847Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1847)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨1⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1862 (by rd_stack)
    (erc6909Bench_block_1847_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, address, uint256)` decoder reverts on a non-canonical first address. -/
theorem erc6909Decode1847Noncanon0 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1847)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1865 := erc6909Bench_block_1847_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1865 (by rd_stack) r1865) hnc
    (by rd_stack)

/-- The `(address, address, uint256)` decoder reverts on a non-canonical second address. -/
theorem erc6909Decode1847Noncanon1 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1847)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (calldataWord ee.calldata 36)
      (UInt256.land (calldataWord ee.calldata 36) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1865 := erc6909Bench_block_1847_taken (by rd_stack) (by erw [hslt]; decide) h
  obtain ⟨_, _, r1874⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1865 (by rd_stack) r1865)
    hcanon0 (by jump_dest) (by rd_stack)
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1874 (by rd_stack) r1874)
    (by rw [show (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 by decide]; exact hnc)
    (by rd_stack)

/-! ### `(address, address)` at pc 1905 (blocks 1905, 1922, 1931, 1945, twice 1629) -/

/-- The `(address, address)` decoder returns `spender :: owner` to `ret`. -/
theorem erc6909Decode1905 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1905)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hcanon1 : (calldataWord ee.calldata 36).toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 36 :: calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have h36 : (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 := by decide
  have r1922 := erc6909Bench_block_1905_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1629 := erc6909Bench_block_1922 (by rd_stack) r1922
  obtain ⟨_, _, r1931⟩ := erc6909DecodeAddrOk r1629 hcanon0 (by jump_dest) (by rd_stack)
  have r1629' := erc6909Bench_block_1931 (by rd_stack) r1931
  obtain ⟨_, _, r1945⟩ := erc6909DecodeAddrOk r1629' (by rw [h36]; exact hcanon1)
    (by jump_dest) (by rd_stack)
  exact ⟨_, _, (erc6909Bench_block_1945 (by rd_stack) hret r1945).e69Cast
    (by simp only [rd_block]; rw [h36]; rfl) rfl rfl⟩

/-- The `(address, address)` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1905Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1905)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1919 (by rd_stack)
    (erc6909Bench_block_1905_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, address)` decoder reverts on a non-canonical first address. -/
theorem erc6909Decode1905Noncanon0 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1905)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1922 := erc6909Bench_block_1905_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1922 (by rd_stack) r1922) hnc
    (by rd_stack)

/-- The `(address, address)` decoder reverts on a non-canonical second address. -/
theorem erc6909Decode1905Noncanon1 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1905)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (calldataWord ee.calldata 36)
      (UInt256.land (calldataWord ee.calldata 36) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1922 := erc6909Bench_block_1905_taken (by rd_stack) (by erw [hslt]; decide) h
  obtain ⟨_, _, r1931⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1922 (by rd_stack) r1922)
    hcanon0 (by jump_dest) (by rd_stack)
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1931 (by rd_stack) r1931)
    (by rw [show (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 by decide]; exact hnc)
    (by rd_stack)

/-! ### `(address, uint256, uint256)` at pc 1742 (blocks 1742, 1760, 1629, 1769) -/

/-- The `(address, uint256, uint256)` decoder returns `c :: b :: a` to `ret`. -/
theorem erc6909Decode1742 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1742)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩)
    (hcanon : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 12 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 68 :: calldataWord ee.calldata 36 ::
        calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have r1760 := erc6909Bench_block_1742_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1629 := erc6909Bench_block_1760 (by rd_stack) r1760
  obtain ⟨_, _, r1769⟩ := erc6909DecodeAddrOk r1629 hcanon (by jump_dest) (by rd_stack)
  exact ⟨_, _, (erc6909Bench_block_1769 (by rd_stack) hret r1769).e69Cast
    (by
      simp only [rd_block]
      rw [show (UInt256.ofNat 4 + UInt256.ofNat 64).toNat = 68 by decide,
        show (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 by decide]
      rfl)
    rfl rfl⟩

/-- The `(address, uint256, uint256)` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1742Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1742)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨1⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1757 (by rd_stack)
    (erc6909Bench_block_1742_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, uint256, uint256)` decoder reverts on a non-canonical address word. -/
theorem erc6909Decode1742Noncanon {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1742)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1760 := erc6909Bench_block_1742_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1760 (by rd_stack) r1760) hnc
    (by rd_stack)

/-! ### `(address, bool)` at pc 1790 (blocks 1790, 1807, 1629, 1816, 1836) -/

/-- The `(address, bool)` decoder returns `flag :: addr` to `ret`. -/
theorem erc6909Decode1790 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1790)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hcanon : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hbool : calldataWord ee.calldata 36 = ⟨0⟩ ∨ calldataWord ee.calldata 36 = ⟨1⟩)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 36 :: calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have h36 : (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 := by decide
  have r1807 := erc6909Bench_block_1790_taken (by rd_stack) (by erw [hslt]; decide) h
  have r1629 := erc6909Bench_block_1807 (by rd_stack) r1807
  obtain ⟨_, _, r1816⟩ := erc6909DecodeAddrOk r1629 hcanon (by jump_dest) (by rd_stack)
  have r1836 := erc6909Bench_block_1816_taken (by rd_stack)
    (by rw [h36]; exact boolCanonJump hbool) r1816
  exact ⟨_, _, (erc6909Bench_block_1836 (by rd_stack) hret r1836).e69Cast
    (by simp only [rd_block]; rw [h36]; rfl) rfl rfl⟩

/-- The `(address, bool)` decoder reverts on short or oversized calldata. -/
theorem erc6909Decode1790Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1790)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1804 (by rd_stack)
    (erc6909Bench_block_1790_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, bool)` decoder reverts on a non-canonical address word. -/
theorem erc6909Decode1790Noncanon {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1790)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1807 := erc6909Bench_block_1790_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1807 (by rd_stack) r1807) hnc
    (by rd_stack)

/-- The `(address, bool)` decoder reverts on a bool word other than `0` or `1`. -/
theorem erc6909Decode1790Dirty {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1790)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩)
    (hcanon : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hnz : calldataWord ee.calldata 36 ≠ ⟨0⟩) (hno : calldataWord ee.calldata 36 ≠ ⟨1⟩)
    (hov : R.length + 11 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1807 := erc6909Bench_block_1790_taken (by rd_stack) (by erw [hslt]; decide) h
  obtain ⟨_, _, r1816⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1807 (by rd_stack) r1807)
    hcanon (by jump_dest) (by rd_stack)
  exact erc6909Bench_block_1833 (by rd_stack)
    (erc6909Bench_block_1816_fallthrough (by rd_stack)
      (by
        rw [show (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 by decide]
        exact boolNoncanonJump hnz hno) r1816)

/-! ### `(address, address, uint256, uint256)` at pc 1954

Blocks 1954, 1973, 1982, 1996 and twice the address decoder at 1629. -/

/-- The `(address, address, uint256, uint256)` decoder returns `d :: c :: b :: a` to `ret`. -/
theorem erc6909Decode1954 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1954)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨128⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hcanon1 : (calldataWord ee.calldata 36).toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (calldataWord ee.calldata 100 :: calldataWord ee.calldata 68 ::
        calldataWord ee.calldata 36 :: calldataWord ee.calldata 4 :: R) mem aw rdata σ k' C' := by
  have h36 : (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 := by decide
  have r1973 := erc6909Bench_block_1954_taken (by rd_stack) (by erw [hslt]; decide) h
  obtain ⟨_, _, r1982⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1973 (by rd_stack) r1973)
    hcanon0 (by jump_dest) (by rd_stack)
  obtain ⟨_, _, r1996⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1982 (by rd_stack) r1982)
    (by rw [h36]; exact hcanon1) (by jump_dest) (by rd_stack)
  exact ⟨_, _, (erc6909Bench_block_1996 (by rd_stack) hret r1996).e69Cast
    (by
      simp only [rd_block]
      rw [h36, show (UInt256.ofNat 96 + UInt256.ofNat 4).toNat = 100 by decide,
        show (UInt256.ofNat 4 + UInt256.ofNat 64).toNat = 68 by decide]
      rfl)
    rfl rfl⟩

/-- The `(address, address, uint256, uint256)` decoder reverts on short or oversized
    calldata. -/
theorem erc6909Decode1954Len {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1954)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨128⟩ = ⟨1⟩)
    (hov : R.length + 13 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1970 (by rd_stack)
    (erc6909Bench_block_1954_fallthrough (by rd_stack) (by erw [hslt]; decide) h)

/-- The `(address, address, uint256, uint256)` decoder reverts on a non-canonical first
    address. -/
theorem erc6909Decode1954Noncanon0 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1954)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨128⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 13 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1973 := erc6909Bench_block_1954_taken (by rd_stack) (by erw [hslt]; decide) h
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1973 (by rd_stack) r1973) hnc
    (by rd_stack)

/-- The `(address, address, uint256, uint256)` decoder reverts on a non-canonical second
    address. -/
theorem erc6909Decode1954Noncanon1 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1954)
      (UInt256.ofNat 4 :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata σ k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨128⟩ = ⟨0⟩)
    (hcanon0 : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (calldataWord ee.calldata 36)
      (UInt256.land (calldataWord ee.calldata 36) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 13 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1973 := erc6909Bench_block_1954_taken (by rd_stack) (by erw [hslt]; decide) h
  obtain ⟨_, _, r1982⟩ := erc6909DecodeAddrOk (erc6909Bench_block_1973 (by rd_stack) r1973)
    hcanon0 (by jump_dest) (by rd_stack)
  exact erc6909DecodeAddrRevert (erc6909Bench_block_1982 (by rd_stack) r1982)
    (by rw [show (UInt256.ofNat 4 + UInt256.ofNat 32).toNat = 36 by decide]; exact hnc)
    (by rd_stack)

/-! ## `_transfer` (pc 661) and `_update` (pc 1323)

`_transfer(from, to, id, amount)` is entered at 661 with `amount :: id :: to :: from :: ret :: R`.
It reverts with `ERC6909InvalidSender(0)` (blocks 661, 676, 698) or
`ERC6909InvalidReceiver(0)` (blocks 707, 722, 698), and otherwise calls
`_update(from, to, id, amount)` at 1323 with return address 760 (block 748), which pops the
arguments and returns to `ret` (block 760).

For nonzero `from` and `to`, `_update` pushes `msg.sender`, debits `_balances[from][id]`
(blocks 1323, 1340, 1437; `ERC6909InsufficientBalance` revert at 1381, 698), credits
`_balances[to][id]` with a checked add (blocks 1476, 1492, then 2017, 441 back to 1539;
`Panic(0x11)` at 2029) and emits `Transfer` (block 1545, which writes the two event data words at
`0x80`, giving the memory shape `erc6909Mem192`). The routines below take any entry memory with
`erc6909Mem`, any accounts and any return address, so `transfer` and `transferFrom` share them;
the account results are `erc6909DebitAcc` and `erc6909CreditAcc`. -/

/-- The slot of `_balances[owner][id]`. -/
abbrev erc6909BalanceSlot (owner id : UInt256) : UInt256 :=
  mapSlot id (mapSlot owner ⟨0⟩)

/-- The accounts after `_update` subtracts `amount` from `_balances[owner][id]`. -/
def erc6909DebitAcc (o : AccountAddress) (σ : AccountMap) (owner id amount : UInt256) :
    AccountMap :=
  sstoreAccountMap o σ (erc6909BalanceSlot owner id)
    (UInt256.sub (erc6909Store σ o (erc6909BalanceSlot owner id)) amount)

/-- The accounts after `_update` adds `amount` to `_balances[owner][id]`. -/
def erc6909CreditAcc (o : AccountAddress) (σ : AccountMap) (owner id amount : UInt256) :
    AccountMap :=
  sstoreAccountMap o σ (erc6909BalanceSlot owner id)
    (erc6909Store σ o (erc6909BalanceSlot owner id) + amount)

/-! ### The checked addition at pc 2017 -/

/-- Solidity's checked `a + b` (blocks 2017, 441) returns the sum to `ret`. -/
theorem erc6909CheckedAdd2017 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {a b ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 2017) (a :: b :: ret :: R)
      mem aw rdata σ k C)
    (hfit : a.toNat + b.toNat < UInt256.size)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret ((a + b) :: R) mem aw rdata σ k' C' := by
  have hgt : UInt256.gt a (b + a) = ⟨0⟩ := Reasoning.Theory.ugt_zero (by
    rw [uadd_toNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  have r441 := erc6909Bench_block_2017_taken (by rd_stack) (by rw [hgt]; decide) h
  exact ⟨_, _, (erc6909Bench_block_441 (by rd_stack) hret r441).e69Cast
    (by simp only [rd_block]; rw [u256_add_comm b a]) rfl rfl⟩

/-- Solidity's checked `a + b` reverts with `Panic(0x11)` on overflow (blocks 2017, 2029). -/
theorem erc6909CheckedAdd2017Overflow {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {a b : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 2017) (a :: b :: R)
      mem aw rdata σ k C)
    (hover : UInt256.size ≤ a.toNat + b.toNat) (hov : R.length + 5 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have ha : a.toNat < UInt256.size := a.val.isLt
  have hb : b.toNat < UInt256.size := b.val.isLt
  have hgt : UInt256.gt a (b + a) = ⟨1⟩ := by
    show UInt256.fromBool (decide (a > b + a)) = ⟨1⟩
    rw [decide_eq_true]
    · rfl
    · show a.toNat > (b + a).toNat
      rw [uadd_toNat, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  exact erc6909Bench_block_2029 (by rd_stack)
    (erc6909Bench_block_2017_fallthrough (by rd_stack) (by rw [hgt]; decide) h)

/-! ### `_transfer`'s address checks (blocks 661, 707, 748) -/

/-- `_transfer` reverts with `ERC6909InvalidSender(0)` (blocks 661, 676, 698). -/
theorem erc6909Transfer661SenderZero {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hsender : sender = ⟨0⟩) (hov : R.length + 9 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_676 (by rd_stack)
    (erc6909Bench_block_661_fallthrough (by rd_stack) (by rw [hsender]; decide) h))

/-- `_transfer` reverts with `ERC6909InvalidReceiver(0)` (blocks 661, 707, 722, 698). -/
theorem erc6909Transfer661ReceiverZero {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hreceiver : receiver = ⟨0⟩) (hov : R.length + 9 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_722 (by rd_stack)
    (erc6909Bench_block_707_fallthrough (by rd_stack) (by rw [hreceiver]; decide)
      (erc6909Bench_block_661_taken (by rd_stack)
        (by rw [erc6909AddrMask_right hcs]; exact hsnz) h)))

/-- `_transfer`'s checks pass and it calls `_update` at 1323 with return address 760
    (blocks 661, 707, 748). -/
theorem erc6909Transfer661Checked {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: UInt256.ofNat 760 ::
        amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k' C' :=
  ⟨_, _, erc6909Bench_block_748 (by rd_stack)
    (erc6909Bench_block_707_taken (by rd_stack)
      (by rw [erc6909AddrMask_right hcr]; exact hrnz)
      (erc6909Bench_block_661_taken (by rd_stack)
        (by rw [erc6909AddrMask_right hcs]; exact hsnz) h))⟩

/-! ### `_update`'s debit of `_balances[from][id]` (blocks 1323, 1340, 1437) -/

/-- `_update` with nonzero `from` loads `_balances[from][id]` (blocks 1323, 1340) and finds it
    covers `amount`. -/
theorem erc6909Update1323Enough {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hov : R.length + 12 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0
      (UInt256.ofNat 1437)
      (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id) ::
        UInt256.ofNat ee.source.val :: amount :: id :: receiver :: sender :: ret :: R)
      mem' aw' rdata σ k' C' := by
  have r1340 := erc6909Bench_block_1323_fallthrough (by rd_stack)
    (by rw [erc6909AddrMask_right hcs]; exact isZero_eq_zero_of_ne hsnz) h
  obtain ⟨_, _, r1437⟩ := erc6909Bench_block_1340_taken (by rd_stack)
    (by
      rw [erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2]
      exact (show UInt256.isZero (UInt256.lt
          (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)) amount) ≠ ⟨0⟩ by
        rw [ult_zero henough]; decide)) r1340
  refine ⟨_, _, _, _, ?_, r1437.e69Cast ?_ rfl rfl⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two hm _ _) _ _
  · simp only [rd_block]
    rw [erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2]
    rfl

/-- `_update` reverts with `ERC6909InsufficientBalance` when `_balances[from][id] < amount`
    (blocks 1323, 1340, 1381, 698). -/
theorem erc6909Update1323Insufficient {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hlt : (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat < amount.toNat)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  have r1340 := erc6909Bench_block_1323_fallthrough (by rd_stack)
    (by rw [erc6909AddrMask_right hcs]; exact isZero_eq_zero_of_ne hsnz) h
  obtain ⟨_, _, r1381⟩ := erc6909Bench_block_1340_fallthrough (by rd_stack)
    (by
      rw [erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2]
      exact (show UInt256.isZero (UInt256.lt
          (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)) amount) = ⟨0⟩ by
        rw [ult_one hlt]; decide)) r1340
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_1381 (by rd_stack) r1381)

/-- `_update` stores the debited balance (block 1437). -/
theorem erc6909Update1323Debit {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hperm : ee.perm = true) (hov : R.length + 13 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0
      (UInt256.ofNat 1476)
      (UInt256.ofNat ee.source.val :: amount :: id :: receiver :: sender :: ret :: R)
      mem' aw' rdata (erc6909DebitAcc ee.codeOwner σ sender id amount) k' C' := by
  obtain ⟨_, _, _, _, hm1, r1437⟩ := erc6909Update1323Enough h hm hcs hsnz henough (by omega)
  obtain ⟨_, _, r1476⟩ := erc6909Bench_block_1437 (by rd_stack) hperm r1437
  refine ⟨_, _, _, _, ?_, r1476.e69Cast rfl rfl ?_⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two hm1 _ _) _ _
  · rw [erc6909AddrMask_right hcs, erc6909Keccak2, erc6909Keccak2]
    rfl

/-- `_update`'s debit halts at its `SSTORE` in static mode: the steps of the generated summary
    `erc6909Bench_block_1437` up to `RD.sstoreStatic`. -/
theorem erc6909Static1437 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024) (hperm : ee.perm = false)
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1437)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.ERC6909.Bytecode.decodes_code (t := 1437) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup7 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 64) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genKeccak256 r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup8 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup5 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genKeccak256 r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup4 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.sub d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  exact RD.sstoreStatic r33 hperm d33.head (by evm_ov)

/-- `_update` halts at the debit's `SSTORE` in static mode (blocks 1323, 1340, 1437). -/
theorem erc6909Update1323Static {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hperm : ee.perm = false) (hov : R.length + 13 ≤ 1024) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, _, _, _, r1437⟩ := erc6909Update1323Enough h hm hcs hsnz henough (by omega)
  exact erc6909Static1437 (by rd_stack) hperm r1437

/-! ### `_update`'s credit of `_balances[to][id]` (blocks 1476, 1492, 2017, 441, 1539) -/

/-- `_update` with nonzero `to` loads `_balances[to][id]` and calls the checked addition
    (blocks 1476, 1492). -/
theorem erc6909Update1476Load {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {src amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1476)
      (src :: amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (hov : R.length + 13 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0
      (UInt256.ofNat 2017)
      (erc6909Store σ ee.codeOwner (erc6909BalanceSlot receiver id) :: amount ::
        UInt256.ofNat 1539 :: ⟨0⟩ :: erc6909BalanceSlot receiver id :: amount ::
        src :: amount :: id :: receiver :: sender :: ret :: R)
      mem' aw' rdata σ k' C' := by
  have r1492 := erc6909Bench_block_1476_fallthrough (by rd_stack)
    (by rw [erc6909AddrMask_right hcr]; exact isZero_eq_zero_of_ne hrnz) h
  obtain ⟨_, _, r2017⟩ := erc6909Bench_block_1492 (by rd_stack) r1492
  refine ⟨_, _, _, _, ?_, r2017.e69Cast ?_ rfl rfl⟩
  · simp only [rd_block]
    exact erc6909Mem_two (erc6909Mem_two hm _ _) _ _
  · simp only [rd_block]
    rw [erc6909AddrMask_right hcr, erc6909Keccak2, erc6909Keccak2]
    rfl

/-- `_update` stores the credited balance (blocks 1476, 1492, 2017, 441, 1539). -/
theorem erc6909Update1476Credit {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {src amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1476)
      (src :: amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (hfit : (erc6909Store σ ee.codeOwner (erc6909BalanceSlot receiver id)).toNat + amount.toNat
      < UInt256.size)
    (hperm : ee.perm = true) (hov : R.length + 15 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0
      (UInt256.ofNat 1545) (src :: amount :: id :: receiver :: sender :: ret :: R)
      mem' aw' rdata (erc6909CreditAcc ee.codeOwner σ receiver id amount) k' C' := by
  obtain ⟨_, _, _, _, hm1, r2017⟩ := erc6909Update1476Load h hm hcr hrnz (by omega)
  obtain ⟨_, _, r1539⟩ := erc6909CheckedAdd2017 r2017 hfit (by jump_dest) (by rd_stack)
  obtain ⟨_, _, r1545⟩ := erc6909Bench_block_1539 (by rd_stack) hperm r1539
  exact ⟨_, _, _, _, hm1, r1545⟩

/-- `_update`'s credit reverts with `Panic(0x11)` when `_balances[to][id] + amount` overflows
    (blocks 1476, 1492, 2017, 2029). -/
theorem erc6909Update1476Overflow {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {src amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1476)
      (src :: amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (hover : UInt256.size ≤
      (erc6909Store σ ee.codeOwner (erc6909BalanceSlot receiver id)).toNat + amount.toNat)
    (hov : R.length + 15 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, _, _, _, r2017⟩ := erc6909Update1476Load h hm hcr hrnz (by omega)
  exact erc6909CheckedAdd2017Overflow r2017 hover (by rd_stack)

/-! ### The `Transfer` event (block 1545) and the whole of `_update` and `_transfer` -/

/-- The memory shape after the two `Transfer` data words are written at `0x80` over
    `erc6909Mem`: 192 bytes with the free pointer `0x80` at `0x40`. -/
def erc6909Mem192 (m : ByteArray) : Prop :=
  m.size = 192 ∧ m.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩

/-- Block 1545's event data writes (two words at the free pointer) give `erc6909Mem192`. -/
theorem erc6909Mem192_event {mem : ByteArray} (hm : erc6909Mem mem) (w0 w1 : UInt256) :
    erc6909Mem192 (w1.toByteArray.write 0
      (w0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)
      (memLoad (UInt256.ofNat 64) mem + UInt256.ofNat 32).toNat 32) := by
  obtain ⟨hs, h64, -⟩ := erc6909Write128 hm w0
  rw [erc6909MemLoad64 hm, show (⟨128⟩ + UInt256.ofNat 32 : UInt256).toNat = 160 by decide,
    show (⟨128⟩ : UInt256).toNat = 128 from rfl]
  refine ⟨?_, ?_⟩
  · rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hs]),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, hs, toByteArray_size]
    omega
  · rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size]) (by rw [hs]) (by omega), h64]

theorem erc6909MemLoad64_192 {m : ByteArray} (hm : erc6909Mem192 m) :
    memLoad (UInt256.ofNat 64) m = ⟨128⟩ :=
  mloadFreePtrValue (by rw [hm.1]; decide) hm.2

/-- The return word written at `0x80` over an `erc6909Mem192` memory. -/
theorem erc6909Write128_192 {mem : ByteArray} (hm : erc6909Mem192 mem) (w : UInt256) :
    (w.toByteArray.write 0 mem 128 32).size = 192
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩
      ∧ (w.toByteArray.write 0 mem 128 32).readWithPadding 128 32 = w.toByteArray := by
  obtain ⟨hsz, h64⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hsz]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, hsz, toByteArray_size]
    omega
  · rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size]) (by rw [hsz]; omega)
      (by omega), h64]
  · rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [hsz]; omega)]
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray w).size ≤ 32
      rw [toByteArray_size])

/-- `erc6909ReturnData` over an `erc6909Mem192` memory. -/
theorem erc6909ReturnData192 {mem : ByteArray} (hm : erc6909Mem192 mem) (w : UInt256) :
    (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding
        (memLoad (UInt256.ofNat 64)
          (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)).toNat
        (UInt256.sub (UInt256.ofNat 32 + memLoad (UInt256.ofNat 64) mem)
          (memLoad (UInt256.ofNat 64)
            (w.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))).toNat
      = w.toByteArray := by
  obtain ⟨hs, h64, h128⟩ := erc6909Write128_192 hm w
  rw [erc6909MemLoad64_192 hm, show (⟨128⟩ : UInt256).toNat = 128 from rfl,
    show memLoad (UInt256.ofNat 64) (w.toByteArray.write 0 mem 128 32) = ⟨128⟩ from
      mloadFreePtrValue (by rw [hs]; decide) h64,
    show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 by decide]
  exact h128

/-- `erc6909ReturnBool193` after the `Transfer` event (`erc6909Mem192`). -/
theorem erc6909ReturnBool193_192 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 193) (x :: R) mem aw rdata σ k C)
    (hm : erc6909Mem192 mem) (hov : R.length + 3 ≤ 1024) :
    RDret fork erc6909BenchBytecode g s0 σ
      (UInt256.toByteArray (UInt256.isZero (UInt256.isZero x))) := by
  have r := erc6909Bench_block_165 (by rd_stack) (erc6909Bench_block_193 (by rd_stack) h)
  simp only [rd_block] at r
  rwa [erc6909ReturnData192 hm] at r

/-- `_update` emits `Transfer(msg.sender, from, to, id, amount)` and returns to `ret`
    (block 1545). -/
theorem erc6909Update1545Event {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {src amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1545)
      (src :: amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hperm : ee.perm = true)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 13 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem192 mem' ∧
      RD fork erc6909BenchBytecode ee g s0 ret R mem' aw' rdata σ k' C' := by
  have r := erc6909Bench_block_1545 (by rd_stack) hperm hret h
  refine ⟨_, _, _, _, ?_, r⟩
  simp only [rd_block]
  exact erc6909Mem192_event hm _ _

/-- `_update(from, to, id, amount)` for nonzero `from`, `to`, enough balance and no overflow:
    debits, credits, emits `Transfer` and returns to `ret`. -/
theorem erc6909Update1323 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1323)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hfit : (erc6909Store (erc6909DebitAcc ee.codeOwner σ sender id amount) ee.codeOwner
      (erc6909BalanceSlot receiver id)).toNat + amount.toNat < UInt256.size)
    (hperm : ee.perm = true) (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 15 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem192 mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret R mem' aw'
      rdata (erc6909CreditAcc ee.codeOwner (erc6909DebitAcc ee.codeOwner σ sender id amount)
        receiver id amount) k' C' := by
  obtain ⟨_, _, _, _, hm1, r1476⟩ :=
    erc6909Update1323Debit h hm hcs hsnz henough hperm (by omega)
  obtain ⟨_, _, _, _, hm2, r1545⟩ := erc6909Update1476Credit r1476 hm1 hcr hrnz hfit hperm hov
  exact erc6909Update1545Event r1545 hm2 hperm hret (by omega)

/-- `_transfer(from, to, id, amount)` for nonzero `from`, `to`, enough balance and no overflow
    (blocks 661, 707, 748, `_update`, 760): returns to `ret` with both balances updated. -/
theorem erc6909Transfer661 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hfit : (erc6909Store (erc6909DebitAcc ee.codeOwner σ sender id amount) ee.codeOwner
      (erc6909BalanceSlot receiver id)).toNat + amount.toNat < UInt256.size)
    (hperm : ee.perm = true) (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 20 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem192 mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret R mem' aw'
      rdata (erc6909CreditAcc ee.codeOwner (erc6909DebitAcc ee.codeOwner σ sender id amount)
        receiver id amount) k' C' := by
  obtain ⟨_, _, r1323⟩ := erc6909Transfer661Checked h hcs hsnz hcr hrnz (by omega)
  obtain ⟨_, _, _, _, hm', r760⟩ := erc6909Update1323 r1323 hm hcs hsnz hcr hrnz henough hfit
    hperm (by jump_dest) (by simp; omega)
  exact ⟨_, _, _, _, hm', erc6909Bench_block_760 (by rd_stack) hret r760⟩

/-- `_transfer` reverts with `ERC6909InsufficientBalance` (blocks 661, 707, 748, 1323, 1340,
    1381, 698). -/
theorem erc6909Transfer661Insufficient {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (hlt : (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat < amount.toNat)
    (hov : R.length + 20 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, r1323⟩ := erc6909Transfer661Checked h hcs hsnz hcr hrnz (by omega)
  exact erc6909Update1323Insufficient r1323 hcs hsnz hlt (by simp; omega)

/-- `_transfer` halts at the debit's `SSTORE` in static mode. -/
theorem erc6909Transfer661Static {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hperm : ee.perm = false) (hov : R.length + 20 ≤ 1024) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, r1323⟩ := erc6909Transfer661Checked h hcs hsnz hcr hrnz (by omega)
  exact erc6909Update1323Static r1323 hm hcs hsnz henough hperm (by simp; omega)

/-- `_transfer` reverts with `Panic(0x11)` when the credit overflows. -/
theorem erc6909Transfer661Overflow {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {amount id receiver sender ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 661)
      (amount :: id :: receiver :: sender :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcs : sender.toNat < EVM.addressModulus) (hsnz : sender ≠ ⟨0⟩)
    (hcr : receiver.toNat < EVM.addressModulus) (hrnz : receiver ≠ ⟨0⟩)
    (henough : amount.toNat ≤ (erc6909Store σ ee.codeOwner (erc6909BalanceSlot sender id)).toNat)
    (hover : UInt256.size ≤ (erc6909Store (erc6909DebitAcc ee.codeOwner σ sender id amount)
      ee.codeOwner (erc6909BalanceSlot receiver id)).toNat + amount.toNat)
    (hperm : ee.perm = true) (hov : R.length + 20 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 := by
  obtain ⟨_, _, r1323⟩ := erc6909Transfer661Checked h hcs hsnz hcr hrnz (by omega)
  obtain ⟨_, _, _, _, hm1, r1476⟩ :=
    erc6909Update1323Debit r1323 hm hcs hsnz henough hperm (by simp; omega)
  exact erc6909Update1476Overflow r1476 hm1 hcr hrnz hover (by simp; omega)

end OpenZeppelinBench.ERC6909
