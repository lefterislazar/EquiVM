import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.BlindAuction.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace blindAuctionCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left blindAuctionCreationBytecode

/-- Final stack for bytecode block summary `blindAuctionCreation_block_0_taken`. -/
@[rd_block] def blindAuctionCreation_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem blindAuctionCreation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (blindAuctionCreation_block_0_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 9) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.BlindAuction.CreationBytecode.jumpdest_code tail (t := 9) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (blindAuctionCreation_block_0_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (blindAuctionCreation_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `blindAuctionCreation_block_0_fallthrough`. -/
@[rd_block] def blindAuctionCreation_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem blindAuctionCreation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) (blindAuctionCreation_block_0_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 9) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) (blindAuctionCreation_block_0_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (blindAuctionCreation_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6. -/
theorem blindAuctionCreation_block_6 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) R mem aw rdata σ k C)
    : RDrev fork (blindAuctionCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 0) rfl).drop 5 6 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `blindAuctionCreation_block_9_taken`. -/
@[rd_block] def blindAuctionCreation_block_9_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `blindAuctionCreation_block_9_taken`. -/
@[rd_block] def blindAuctionCreation_block_9_taken_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem blindAuctionCreation_block_9_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + (UInt256.ofNat ee.block.time)) (UInt256.ofNat ee.block.time)) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 142) (blindAuctionCreation_block_9_taken_stack (R := R)) (blindAuctionCreation_block_9_taken_memory (tail := tail) (mem := mem)) (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.land (UInt256.lnot (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))))) k' C' := by
  let r0 := h
  have d0 := Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 9) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (UInt256.ofNat 2347) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d9.head (by evm_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨_, _, r13⟩ := RD.sload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d13.head (by evm_ov)
  have d14 := d13.next 21 rfl
  have r15 := r14.not d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.or d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  obtain ⟨_, _, r21⟩ := RD.sstore r20 hperm d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push2 (UInt256.ofNat 2283) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.push0 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genCodecopy r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.timestamp d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.lt d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 142) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.jumpiT d35.head hcond (Examples.BlindAuction.CreationBytecode.jumpdest_code tail (t := 142) rfl rfl) (by evm_ov)
  exact ⟨_, _, r36⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_9_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + (UInt256.ofNat ee.block.time)) (UInt256.ofNat ee.block.time)) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 142) (blindAuctionCreation_block_9_taken_stack (R := R)) (blindAuctionCreation_block_9_taken_memory (tail := tail) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.land (UInt256.lnot (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := blindAuctionCreation_block_9_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `blindAuctionCreation_block_9_fallthrough`. -/
@[rd_block] def blindAuctionCreation_block_9_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `blindAuctionCreation_block_9_fallthrough`. -/
@[rd_block] def blindAuctionCreation_block_9_fallthrough_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem blindAuctionCreation_block_9_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + (UInt256.ofNat ee.block.time)) (UInt256.ofNat ee.block.time)) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) (blindAuctionCreation_block_9_fallthrough_stack (R := R)) (blindAuctionCreation_block_9_fallthrough_memory (tail := tail) (mem := mem)) (M (M (M (M aw (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.land (UInt256.lnot (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))))) k' C' := by
  let r0 := h
  have d0 := Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 9) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (UInt256.ofNat 2347) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d9.head (by evm_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨_, _, r13⟩ := RD.sload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d13.head (by evm_ov)
  have d14 := d13.next 21 rfl
  have r15 := r14.not d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.or d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  obtain ⟨_, _, r21⟩ := RD.sstore r20 hperm d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push2 (UInt256.ofNat 2283) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.push0 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genCodecopy r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.timestamp d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.lt d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 142) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.jumpiNT d35.head hcond (by evm_ov)
  exact ⟨_, _, r36⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_9_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2283).toNat ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + (UInt256.ofNat ee.block.time)) (UInt256.ofNat ee.block.time)) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) (blindAuctionCreation_block_9_fallthrough_stack (R := R)) (blindAuctionCreation_block_9_fallthrough_memory (tail := tail) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.land (UInt256.lnot (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2347).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := blindAuctionCreation_block_9_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `blindAuctionCreation_block_92_taken`. -/
@[rd_block] def blindAuctionCreation_block_92_taken_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 92. -/
theorem blindAuctionCreation_block_92_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 142) R (blindAuctionCreation_block_92_taken_memory (tail := tail) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))) k' C' := by
  let r0 := h
  have d0 := (Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 9) rfl).drop 36 92 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.timestamp d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push2 (UInt256.ofNat 2315) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genCodecopy r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.lt d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pop d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 142) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.jumpiT d21.head hcond (Examples.BlindAuction.CreationBytecode.jumpdest_code tail (t := 142) rfl rfl) (by evm_ov)
  exact ⟨_, _, r22⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_92_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 142) R (blindAuctionCreation_block_92_taken_memory (tail := tail) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := blindAuctionCreation_block_92_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `blindAuctionCreation_block_92_fallthrough`. -/
@[rd_block] def blindAuctionCreation_block_92_fallthrough_memory {tail : ByteArray} {mem : ByteArray} : ByteArray :=
  ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 92. -/
theorem blindAuctionCreation_block_92_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 120) R (blindAuctionCreation_block_92_fallthrough_memory (tail := tail) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))) k' C' := by
  let r0 := h
  have d0 := (Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 9) rfl).drop 36 92 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.timestamp d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push2 (UInt256.ofNat 2315) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genCodecopy r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.lt d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pop d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 142) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.jumpiNT d21.head hcond (by evm_ov)
  exact ⟨_, _, r22⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem blindAuctionCreation_block_92_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt ((memLoad (⟨0⟩ : UInt256) ((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 2315).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) + ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 92) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 120) R (blindAuctionCreation_block_92_fallthrough_memory (tail := tail) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 1) ((UInt256.ofNat ee.block.time) + (memLoad (⟨0⟩ : UInt256) mem))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := blindAuctionCreation_block_92_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 120. -/
theorem blindAuctionCreation_block_120 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 120) R mem aw rdata σ k C)
    : RDret fork (blindAuctionCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) + (memLoad (⟨0⟩ : UInt256) mem))) (((blindAuctionCreationBytecode ++ tail).write (UInt256.ofNat 146).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 2137).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 2137).toNat) := by
  let r0 := h
  have d0 := (Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 9) rfl).drop 58 120 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 2) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  obtain ⟨_, _, r7⟩ := RD.sstore r6 hperm d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 2137) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push2 (UInt256.ofNat 146) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genCodecopy r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 2137) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.push0 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  exact RD.genRet r13 d13.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 142. -/
theorem blindAuctionCreation_block_142 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (blindAuctionCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 142) R mem aw rdata σ k C)
    : RDrev fork (blindAuctionCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Examples.BlindAuction.CreationBytecode.decodes_code tail (t := 142) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

end blindAuctionCreationBlocks
