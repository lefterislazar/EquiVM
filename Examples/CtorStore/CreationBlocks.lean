import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.CtorStore.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace ctorStoreCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left ctorStoreCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ctorStoreCreation_block_0 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (ctorStoreCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RDret fork (ctorStoreCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (memLoad (⟨0⟩ : UInt256) ((ctorStoreCreationBytecode ++ tail).write (UInt256.ofNat 28).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))) (((ctorStoreCreationBytecode ++ tail).write (UInt256.ofNat 20).toNat ((ctorStoreCreationBytecode ++ tail).write (UInt256.ofNat 28).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 8).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 8).toNat) := by
  let r0 := h
  have d0 := Examples.CtorStore.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 28) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  obtain ⟨_, _, r8⟩ := RD.sstore r7 hperm d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 8) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 20) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genCodecopy r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 8) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  exact RD.genRet r14 d14.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 20. -/
theorem ctorStoreCreation_block_20 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ctorStoreCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 20) R mem aw rdata σ k C)
    : RDrev fork (ctorStoreCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.CtorStore.CreationBytecode.decodes_code tail (t := 0) rfl).drop 15 20 rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  exact RD.genRev r5 d5.head (by evm_ov)

end ctorStoreCreationBlocks
