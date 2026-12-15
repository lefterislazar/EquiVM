import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.UniswapV2Pair.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV2PairBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1421_taken`. -/
@[rd_block] def uniswapV2Pair_block_1421_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) :: (UInt256.ofNat 4) :: (UInt256.ofNat 861) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1421. -/
theorem uniswapV2Pair_block_1421_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) (UInt256.ofNat 64))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1421) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1443) (uniswapV2Pair_block_1421_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1421) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 861) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.lt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.iszero d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 1443) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1443) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1421_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) (UInt256.ofNat 64))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1421) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1443) (uniswapV2Pair_block_1421_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1421_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1421_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_1421_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) :: (UInt256.ofNat 4) :: (UInt256.ofNat 861) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1421. -/
theorem uniswapV2Pair_block_1421_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) (UInt256.ofNat 64))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1421) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1439) (uniswapV2Pair_block_1421_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1421) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 861) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.lt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.iszero d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 1443) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1421_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) (UInt256.ofNat 64))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1421) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1439) (uniswapV2Pair_block_1421_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1421_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1439. -/
theorem uniswapV2Pair_block_1439 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1439) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1421) rfl).drop 12 1439 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1443`. -/
@[rd_block] def uniswapV2Pair_block_1443_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 32) + x1).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (uInt256OfByteArray (ee.calldata.readBytes x1.toNat 32))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1443. -/
theorem uniswapV2Pair_block_1443 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1443) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5987) (uniswapV2Pair_block_1443_stack (ee := ee) (x1 := x1) (R := R)) mem aw rdata σ (k + 18) (C + ((56))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1443) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 160) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.calldataload d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.calldataload d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 5987) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 5987) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1443_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1443) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5987) (uniswapV2Pair_block_1443_stack (ee := ee) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1443 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1467`. -/
@[rd_block] def uniswapV2Pair_block_1467_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 570) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1467. -/
theorem uniswapV2Pair_block_1467 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1467) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) (uniswapV2Pair_block_1467_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1467) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 570) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 6016) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6016) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1467_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1467) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) (uniswapV2Pair_block_1467_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1467 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1475. -/
theorem uniswapV2Pair_block_1475_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1475) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1475) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 12) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1550) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1550) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1475_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1475) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_1475_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1475. -/
theorem uniswapV2Pair_block_1475_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1475) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1486) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1475) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 12) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1550) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1475_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1475) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1486) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_1475_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1486. -/
theorem uniswapV2Pair_block_1486 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1486) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1475) rfl).drop 7 1486 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4594637) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.push1 (UInt256.ofNat 229) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 17) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 36) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 7267690950230416977285330377544234619217) (width := 17) (op := .PUSH17) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 17) rfl
  have r20 := r19.push1 (UInt256.ofNat 122) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 68) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.sub d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 100) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  exact RD.genRev r34 d34.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1550_taken`. -/
@[rd_block] def uniswapV2Pair_block_1550_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.isZero x4)) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1550. -/
theorem uniswapV2Pair_block_1550_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero x4)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (uniswapV2Pair_block_1550_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1550) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 12) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1569) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1569) rfl rfl) (by evm_ov)
  exact ⟨_, _, r10⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1550_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero x4)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (uniswapV2Pair_block_1550_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_1550_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1550_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_1550_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.isZero x4)) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1550. -/
theorem uniswapV2Pair_block_1550_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero x4)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1564) (uniswapV2Pair_block_1550_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1550) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 12) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1569) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact ⟨_, _, r10⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1550_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero x4)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1550) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1564) (uniswapV2Pair_block_1550_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_1550_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1564`. -/
@[rd_block] def uniswapV2Pair_block_1564_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.gt x4 (UInt256.ofNat 0)) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1564. -/
theorem uniswapV2Pair_block_1564 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1564) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (uniswapV2Pair_block_1564_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 4) (C + ((11))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1550) rfl).drop 10 1564 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1564_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1564) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (uniswapV2Pair_block_1564_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1564 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1569_taken`. -/
@[rd_block] def uniswapV2Pair_block_1569_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1569. -/
theorem uniswapV2Pair_block_1569_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1628) (uniswapV2Pair_block_1569_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1569) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1628) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1628) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1569_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1628) (uniswapV2Pair_block_1569_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1569_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1569_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_1569_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1569. -/
theorem uniswapV2Pair_block_1569_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1574) (uniswapV2Pair_block_1569_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1569) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1628) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1569_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1569) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1574) (uniswapV2Pair_block_1569_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1569_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1574. -/
theorem uniswapV2Pair_block_1574 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1574) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1569) rfl).drop 3 1574 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 4594637) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.push1 (UInt256.ofNat 229) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 4) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 37) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 8595) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.push1 (UInt256.ofNat 37) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.swap2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genCodecopy r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 64) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pop d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pop d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 64) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := RD.genMload r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.sub d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  exact RD.genRev r39 d39.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1628`. -/
@[rd_block] def uniswapV2Pair_block_1628_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1639) :: (UInt256.ofNat 0) :: (UInt256.ofNat 0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1628. -/
theorem uniswapV2Pair_block_1628 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1628) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 2852) (uniswapV2Pair_block_1628_stack (R := R)) mem aw rdata σ (k + 6) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1628) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1639) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 2852) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 2852) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1628_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1628) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 2852) (uniswapV2Pair_block_1628_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1628 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1639_taken`. -/
@[rd_block] def uniswapV2Pair_block_1639_taken_stack {x1 : UInt256} {x2 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2)) :: x1 :: x2 :: x5 :: x6 :: x7 :: x8 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1639. -/
theorem uniswapV2Pair_block_1639_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1639) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (uniswapV2Pair_block_1639_taken_stack (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw rdata σ (k + 19) (C + ((59))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1639) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 112) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1676) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1676) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1639_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1639) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (uniswapV2Pair_block_1639_taken_stack (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1639_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1639_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_1639_fallthrough_stack {x1 : UInt256} {x2 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2)) :: x1 :: x2 :: x5 :: x6 :: x7 :: x8 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1639. -/
theorem uniswapV2Pair_block_1639_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1639) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1663) (uniswapV2Pair_block_1639_fallthrough_stack (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw rdata σ (k + 19) (C + ((59))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1639) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 112) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.and d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1676) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1639_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x9 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x2))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1639) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1663) (uniswapV2Pair_block_1639_fallthrough_stack (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1639_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1663`. -/
@[rd_block] def uniswapV2Pair_block_1663_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lt x6 (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112)) (UInt256.ofNat 1)) x1)) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1663. -/
theorem uniswapV2Pair_block_1663 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1663) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (uniswapV2Pair_block_1663_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw rdata σ (k + 10) (C + ((29))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1639) rfl).drop 19 1663 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 112) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup7 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.lt d9.head (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1663_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1663) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (uniswapV2Pair_block_1663_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1663 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1676_taken`. -/
@[rd_block] def uniswapV2Pair_block_1676_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1676. -/
theorem uniswapV2Pair_block_1676_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1735) (uniswapV2Pair_block_1676_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1676) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1735) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 1735) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1676_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1735) (uniswapV2Pair_block_1676_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1676_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_1676_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_1676_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1676. -/
theorem uniswapV2Pair_block_1676_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1681) (uniswapV2Pair_block_1676_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 1676) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1735) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_1676_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1676) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 1681) (uniswapV2Pair_block_1676_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_1676_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end uniswapV2PairBlocks
