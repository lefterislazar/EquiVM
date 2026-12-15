import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.VyperERC20.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vyperERC20Blocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem vyperERC20_block_623_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1889567281)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 623) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1889567281) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_623_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1889567281)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 623) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_623_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem vyperERC20_block_623_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1889567281)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 623) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1889567281) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_623_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1889567281)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 623) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_623_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 635. -/
theorem vyperERC20_block_635_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl).drop 6 635 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_635_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_635_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 635. -/
theorem vyperERC20_block_635_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl).drop 6 635 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_635_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 635) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_635_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_645_taken`. -/
@[rd_block] def vyperERC20_block_645_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem vyperERC20_block_645_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_645_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl).drop 13 645 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_645_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_645_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_645_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_645_fallthrough`. -/
@[rd_block] def vyperERC20_block_645_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem vyperERC20_block_645_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 656) (vyperERC20_block_645_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl).drop 13 645 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_645_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 645) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 656) (vyperERC20_block_645_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_645_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 656. -/
theorem vyperERC20_block_656 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 656) (x0 :: R) mem aw rdata σ k C)
    : RDret fork vyperERC20Bytecode g s0 σ (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 96).toNat 32).readWithPadding (UInt256.ofNat 96).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 623) rfl).drop 20 656 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨_, _, r13⟩ := RD.sload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 96) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (UInt256.ofNat 96) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  exact RD.genRet r17 d17.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem vyperERC20_block_681_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3714247998)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 681) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3714247998) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_681_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3714247998)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 681) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_681_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 681. -/
theorem vyperERC20_block_681_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3714247998)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 681) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3714247998) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_681_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3714247998)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 681) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_681_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 693. -/
theorem vyperERC20_block_693_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 68))) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 6 693 rfl
  have r1 := r0.push1 (UInt256.ofNat 68) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_693_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 68))) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_693_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 693. -/
theorem vyperERC20_block_693_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 68))) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 6 693 rfl
  have r1 := r0.push1 (UInt256.ofNat 68) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_693_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 68))) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 693) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_693_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_703_taken`. -/
@[rd_block] def vyperERC20_block_703_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 703. -/
theorem vyperERC20_block_703_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_703_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 13 703 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_703_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_703_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_703_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_703_fallthrough`. -/
@[rd_block] def vyperERC20_block_703_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 703. -/
theorem vyperERC20_block_703_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (vyperERC20_block_703_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 13 703 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 801) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_703_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 703) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (vyperERC20_block_703_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_703_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_714_taken`. -/
@[rd_block] def vyperERC20_block_714_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_714_taken`. -/
@[rd_block] def vyperERC20_block_714_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 714. -/
theorem vyperERC20_block_714_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_714_taken_stack (ee := ee) (R := R)) (vyperERC20_block_714_taken_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 9) (C + ((34) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 20 714 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 36) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 801) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_714_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) (vyperERC20_block_714_taken_stack (ee := ee) (R := R)) (vyperERC20_block_714_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_714_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperERC20_block_714_fallthrough`. -/
@[rd_block] def vyperERC20_block_714_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperERC20_block_714_fallthrough`. -/
@[rd_block] def vyperERC20_block_714_fallthrough_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 714. -/
theorem vyperERC20_block_714_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 728) (vyperERC20_block_714_fallthrough_stack (ee := ee) (R := R)) (vyperERC20_block_714_fallthrough_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 9) (C + ((34) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 20 714 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 36) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 801) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_714_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 714) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 728) (vyperERC20_block_714_fallthrough_stack (ee := ee) (R := R)) (vyperERC20_block_714_fallthrough_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_714_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 728. -/
theorem vyperERC20_block_728 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 728) (x0 :: R) mem aw rdata σ k C)
    : RDret fork vyperERC20Bytecode g s0 σ (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))).toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 128).toNat 32).readWithPadding (UInt256.ofNat 128).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 681) rfl).drop 29 728 rfl
  have r1 := r0.push1 (UInt256.ofNat 96) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 96) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := RD.genMload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 64) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  obtain ⟨_, _, r25⟩ := RD.sload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 128) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 32) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push1 (UInt256.ofNat 128) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  exact RD.genRet r29 d29.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 769. -/
theorem vyperERC20_block_769_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 404098525)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 769) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 769) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 404098525) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 797) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_769_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 404098525)) ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 769) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_769_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 769. -/
theorem vyperERC20_block_769_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 404098525)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 769) (x0 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 769) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 404098525) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 797) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_769_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 404098525)) = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 769) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_769_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 781. -/
theorem vyperERC20_block_781_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 769) rfl).drop 6 781 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 801) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperERC20.Bytecode.jumpdest_code (t := 801) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_781_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_781_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 781. -/
theorem vyperERC20_block_781_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) R mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 786) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 769) rfl).drop 6 781 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 801) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_781_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 781) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 786) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_781_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end vyperERC20Blocks
