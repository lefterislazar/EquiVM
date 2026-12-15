import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.ERC20.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace erc20CreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left erc20CreationBytecode

/-- Final stack for bytecode block summary `erc20Creation_block_0_taken`. -/
@[rd_block] def erc20Creation_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20Creation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (erc20Creation_block_0_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 9) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.CreationBytecode.jumpdest_code tail (t := 9) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20Creation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (erc20Creation_block_0_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20Creation_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20Creation_block_0_fallthrough`. -/
@[rd_block] def erc20Creation_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem erc20Creation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) (erc20Creation_block_0_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail (t := 0) rfl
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
theorem erc20Creation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) (erc20Creation_block_0_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20Creation_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6. -/
theorem erc20Creation_block_6 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 6) R mem aw rdata σ k C)
    : RDrev fork (erc20CreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.ERC20.CreationBytecode.decodes_code tail (t := 0) rfl).drop 5 6 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem erc20Creation_block_9 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (erc20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 9) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (erc20CreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((erc20CreationBytecode ++ tail).write (UInt256.ofNat 2763).toNat ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (memLoad (UInt256.ofNat 64) ((erc20CreationBytecode ++ tail).write (UInt256.ofNat 2763).toNat ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat))) (UInt256.ofNat 2) (memLoad (UInt256.ofNat 64) ((erc20CreationBytecode ++ tail).write (UInt256.ofNat 2763).toNat ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat))) (((erc20CreationBytecode ++ tail).write (UInt256.ofNat 55).toNat ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((erc20CreationBytecode ++ tail).write (UInt256.ofNat 2763).toNat ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 2708).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 2708).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.CreationBytecode.decodes_code tail (t := 9) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 128) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push2 (UInt256.ofNat 2763) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genCodecopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.caller d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push0 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genKeccak256 r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sstore r21 hperm d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 2) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  obtain ⟨_, _, r24⟩ := RD.sstore r23 hperm d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 2708) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.push1 (UInt256.ofNat 55) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.push0 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genCodecopy r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (UInt256.ofNat 2708) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  exact RD.genRet r30 d30.head (by evm_ov)

end erc20CreationBlocks
