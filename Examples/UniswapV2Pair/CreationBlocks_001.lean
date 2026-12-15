import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.UniswapV2Pair.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV2PairCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left UniswapV2Pair.uniswapV2PairCreationBytecode

/-- Final stack for bytecode block summary `uniswapV2PairCreation_block_0_taken`. -/
@[rd_block] def uniswapV2PairCreation_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `uniswapV2PairCreation_block_0_taken`. -/
@[rd_block] def uniswapV2PairCreation_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem uniswapV2PairCreation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 21) (uniswapV2PairCreation_block_0_taken_stack (ee := ee) (R := R)) (uniswapV2PairCreation_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 12) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.callvalue d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 21) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.UniswapV2Pair.CreationBytecode.jumpdest_code tail (t := 21) rfl rfl) (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2PairCreation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 21) (uniswapV2PairCreation_block_0_taken_stack (ee := ee) (R := R)) (uniswapV2PairCreation_block_0_taken_memory (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2PairCreation_block_0_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2PairCreation_block_0_fallthrough`. -/
@[rd_block] def uniswapV2PairCreation_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `uniswapV2PairCreation_block_0_fallthrough`. -/
@[rd_block] def uniswapV2PairCreation_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem uniswapV2PairCreation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 17) (uniswapV2PairCreation_block_0_fallthrough_stack (ee := ee) (R := R)) (uniswapV2PairCreation_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 12) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.callvalue d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 21) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2PairCreation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 17) (uniswapV2PairCreation_block_0_fallthrough_stack (ee := ee) (R := R)) (uniswapV2PairCreation_block_0_fallthrough_memory (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2PairCreation_block_0_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 17. -/
theorem uniswapV2PairCreation_block_17 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 17) R mem aw rdata σ k C)
    : RDrev fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 0) rfl).drop 11 17 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2PairCreation_block_21`. -/
@[rd_block] def uniswapV2PairCreation_block_21_stack {tail : ByteArray} {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 49) (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toNat 32)) :: (UInt256.ofNat 64) :: (UInt256.ofNat 32) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat ee.block.chainId) :: R)

/-- Final memory for bytecode block summary `uniswapV2PairCreation_block_21`. -/
@[rd_block] def uniswapV2PairCreation_block_21_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  ((keccakWord (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)))) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 49) (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 49) (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toNat 32))).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21. -/
theorem uniswapV2PairCreation_block_21 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 21) (x0 :: R) mem aw rdata σ k C)
    : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 107) (uniswapV2PairCreation_block_21_stack (tail := tail) (ee := ee) (mem := mem) (R := R)) (uniswapV2PairCreation_block_21_memory (tail := tail) (mem := mem)) (M (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 49) (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toNat 32))) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((182) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) + (3 + 3 * (((UInt256.ofNat 82).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) + (30 + 6 * ((((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)))).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.ofNat 82)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) ((UInt256.ofNat 82) + (UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 49) (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.shiftLeft (UInt256.ofNat 201718945720142287350553) (UInt256.ofNat 177)).toByteArray.write 0 ((UInt256.ofNat 10).toByteArray.write 0 (((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toByteArray.write 0 ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat) (UInt256.ofNat 64).toNat 32) (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat)).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 9094).toNat mem (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 82).toNat))).toNat 32))).toNat 32))) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 21) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.chainid d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 82) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push2 (UInt256.ofNat 9094) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genCodecopy r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 82) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup3 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 10) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := RD.genMstore r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.pushConst (UInt256.ofNat 201718945720142287350553) (width := 10) (op := .PUSH10) (by decide) d30.head (by evm_ov)
  have d31 := d30.next (Nat.succ 10) rfl
  have r32 := r31.push1 (UInt256.ofNat 177) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.shl d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 32) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.swap4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup5 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMload r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup4 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup4 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := RD.genMstore r44 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 1) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 49) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.push1 (UInt256.ofNat 248) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.shl d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap1 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.dup5 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.add d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := RD.genMstore r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup2 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := RD.genMload r56 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.dup1 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup5 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.add d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.swap2 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genMstore r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2PairCreation_block_21_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 21) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 107) (uniswapV2PairCreation_block_21_stack (tail := tail) (ee := ee) (mem := mem) (R := R)) (uniswapV2PairCreation_block_21_memory (tail := tail) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2PairCreation_block_21 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2PairCreation_block_107`. -/
@[rd_block] def uniswapV2PairCreation_block_107_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat ee.source.val) :: (UInt256.land (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 3) (keccakWord ((memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) + x2) (memLoad (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 5) (⟨0⟩ : UInt256)))) :: (UInt256.ofNat 5) :: R)

/-- Final memory for bytecode block summary `uniswapV2PairCreation_block_107`. -/
@[rd_block] def uniswapV2PairCreation_block_107_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x4 : UInt256} : ByteArray :=
  ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 107. -/
theorem uniswapV2PairCreation_block_107 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 107) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 244) (uniswapV2PairCreation_block_107_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x4 := x4) (R := R)) (uniswapV2PairCreation_block_107_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x4 := x4)) (M (M (M (M (M (M (M (M (M aw (x1 + x0) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) (⟨32⟩ : UInt256)) ((memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) + x2) (memLoad (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32))) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 3) (keccakWord ((memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) + x2) (memLoad (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32))) k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 21) rfl).drop 64 107 rfl
  have r1 := r0.pushConst (UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126) (width := 32) (op := .PUSH32) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 32) rfl
  have r7 := r6.push1 (UInt256.ofNat 96) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 128) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.address d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 160) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup7 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap2 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMload r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup7 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.sub d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genMstore r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 192) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.swap1 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap5 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := RD.genMstore r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genMload r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap3 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genKeccak256 r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 3) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  obtain ⟨_, _, r52⟩ := RD.sstore r51 hperm d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.pop d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 5) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.dup1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  obtain ⟨_, _, r56⟩ := RD.sload r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 1) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.push1 (UInt256.ofNat 1) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.push1 (UInt256.ofNat 160) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.shl d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.sub d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.not d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.and d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.caller d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2PairCreation_block_107_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 107) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 244) (uniswapV2PairCreation_block_107_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x4 := x4) (R := R)) (uniswapV2PairCreation_block_107_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x4 := x4)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 3) (keccakWord ((memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) + x2) (memLoad (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32)) ((x0 + (UInt256.ofNat 192)).toByteArray.write 0 (((UInt256.ofNat 160) + (UInt256.sub x0 (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)))).toByteArray.write 0 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (memLoad x1 ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 (x4.toByteArray.write 0 ((UInt256.ofNat 90743482286830539503240959006302832933333810038750515972785732718729991261126).toByteArray.write 0 ((UInt256.ofNat 86753177656789946143617852270382413483605072673293953774383968070347263481656).toByteArray.write 0 mem (x1 + x0).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toNat 32) x1.toNat 32))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2PairCreation_block_107 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 244. -/
theorem uniswapV2PairCreation_block_244 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 244) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RDret fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ x2 (UInt256.lor x0 x1)) (((UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail).write (UInt256.ofNat 261).toNat mem (UInt256.ofNat 0).toNat (UInt256.ofNat 8833).toNat).readWithPadding (UInt256.ofNat 0).toNat (UInt256.ofNat 8833).toNat) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 21) rfl).drop 128 244 rfl
  have r1 := r0.or d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 8833) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 261) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.push1 (UInt256.ofNat 0) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genCodecopy r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 0) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  exact RD.genRet r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 260. -/
theorem uniswapV2PairCreation_block_260 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 260) R mem aw rdata σ k C)
    : RDinvalid fork (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.CreationBytecode.decodes_code tail (t := 21) rfl).drop 138 260 rfl
  exact RD.invalid r0 d0.head

end uniswapV2PairCreationBlocks
