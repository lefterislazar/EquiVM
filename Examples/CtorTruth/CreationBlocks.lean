import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.CtorTruth.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace ctorTruthCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left ctorTruthCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem ctorTruthCreation_block_0 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RDret fork (ctorTruthCreationBytecode ++ tail) g s0 σ (((ctorTruthCreationBytecode ++ tail).write (UInt256.ofNat 15).toNat ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 123).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 123).toNat) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 123) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 15) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genCodecopy r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRet r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem ctorTruthCreation_block_14 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) R mem aw rdata σ k C)
    : RDinvalid fork (ctorTruthCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 0) rfl).drop 10 14 rfl
  exact RD.invalid r0 d0.head

/-- Final stack for bytecode block summary `ctorTruthCreation_block_15_taken`. -/
@[rd_block] def ctorTruthCreation_block_15_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `ctorTruthCreation_block_15_taken`. -/
@[rd_block] def ctorTruthCreation_block_15_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ctorTruthCreation_block_15_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 14) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) (ctorTruthCreation_block_15_taken_stack (ee := ee) (R := R)) (ctorTruthCreation_block_15_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 0) rfl).drop 11 15 rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 14) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiT d7.head hcond (j tail (UInt256.ofNat 14) hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_15_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 14) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) (ctorTruthCreation_block_15_taken_stack (ee := ee) (R := R)) (ctorTruthCreation_block_15_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_15_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_15_fallthrough`. -/
@[rd_block] def ctorTruthCreation_block_15_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `ctorTruthCreation_block_15_fallthrough`. -/
@[rd_block] def ctorTruthCreation_block_15_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem ctorTruthCreation_block_15_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) (ctorTruthCreation_block_15_fallthrough_stack (ee := ee) (R := R)) (ctorTruthCreation_block_15_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 0) rfl).drop 11 15 rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 14) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_15_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) (ctorTruthCreation_block_15_fallthrough_stack (ee := ee) (R := R)) (ctorTruthCreation_block_15_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_15_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 26. -/
theorem ctorTruthCreation_block_26 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) R mem aw rdata σ k C)
    : RDrev fork (ctorTruthCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 0) rfl).drop 19 26 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `ctorTruthCreation_block_29_taken`. -/
@[rd_block] def ctorTruthCreation_block_29_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem ctorTruthCreation_block_29_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 38) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 29) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) (ctorTruthCreation_block_29_taken_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 29) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 38) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 38) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_29_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 38) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 29) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) (ctorTruthCreation_block_29_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_29_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_29_fallthrough`. -/
@[rd_block] def ctorTruthCreation_block_29_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 29. -/
theorem ctorTruthCreation_block_29_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 29) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) (ctorTruthCreation_block_29_fallthrough_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 29) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 38) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_29_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 29) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) (ctorTruthCreation_block_29_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_29_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_38_taken`. -/
@[rd_block] def ctorTruthCreation_block_38_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem ctorTruthCreation_block_38_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2661241298) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 42) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) R mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 42) (ctorTruthCreation_block_38_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 29) rfl).drop 7 38 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 2661241298) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 42) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiT d8.head hcond (j tail (UInt256.ofNat 42) hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_38_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2661241298) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 42) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 42) (ctorTruthCreation_block_38_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_38_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_38_fallthrough`. -/
@[rd_block] def ctorTruthCreation_block_38_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 38. -/
theorem ctorTruthCreation_block_38_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2661241298) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) R mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 53) (ctorTruthCreation_block_38_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 29) rfl).drop 7 38 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 2661241298) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 42) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_38_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2661241298) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 38) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 53) (ctorTruthCreation_block_38_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_38_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 53. -/
theorem ctorTruthCreation_block_53 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 53) R mem aw rdata σ k C)
    : RDrev fork (ctorTruthCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 53) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `ctorTruthCreation_block_57`. -/
@[rd_block] def ctorTruthCreation_block_57_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 48) :: R)

/-- Automatically generated RD summary for bytecode block at pc 57. -/
theorem ctorTruthCreation_block_57 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 68) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 57) R mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 68) (ctorTruthCreation_block_57_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 57) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 48) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 68) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.jump d3.head (j tail (UInt256.ofNat 68) hvalid) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_57_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 68) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 57) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 68) (ctorTruthCreation_block_57_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_57 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_63`. -/
@[rd_block] def ctorTruthCreation_block_63_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 59) :: R)

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem ctorTruthCreation_block_63 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 100) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 100) (ctorTruthCreation_block_63_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 63) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 59) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 100) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jump d7.head (j tail (UInt256.ofNat 100) hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_63_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 100) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 100) (ctorTruthCreation_block_63_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_63 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem ctorTruthCreation_block_74 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (ctorTruthCreationBytecode ++ tail) g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 74) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  exact RD.genRet r7 d7.head (by evm_ov)

/-- Final stack for bytecode block summary `ctorTruthCreation_block_83`. -/
@[rd_block] def ctorTruthCreation_block_83_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 83. -/
theorem ctorTruthCreation_block_83 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x0 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 83) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x0 (ctorTruthCreation_block_83_stack (R := R)) mem aw rdata σ (k + 7) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 83) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (j tail x0 hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_83_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x0 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 83) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x0 (ctorTruthCreation_block_83_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_83 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_91`. -/
@[rd_block] def ctorTruthCreation_block_91_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.isZero x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 91. -/
theorem ctorTruthCreation_block_91 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x1 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 91) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x1 (ctorTruthCreation_block_91_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 11) (C + ((33))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 91) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head (j tail x1 hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_91_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x1 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 91) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x1 (ctorTruthCreation_block_91_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_91 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_102`. -/
@[rd_block] def ctorTruthCreation_block_102_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 94) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 102. -/
theorem ctorTruthCreation_block_102 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 76) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 102) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 76) (ctorTruthCreation_block_102_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 102) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 94) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 76) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.jump d4.head (j tail (UInt256.ofNat 76) hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_102_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 76) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 102) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 76) (ctorTruthCreation_block_102_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_102 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_109`. -/
@[rd_block] def ctorTruthCreation_block_109_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `ctorTruthCreation_block_109`. -/
@[rd_block] def ctorTruthCreation_block_109_memory {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem x2.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 109. -/
theorem ctorTruthCreation_block_109 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x3 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 109) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x3 (ctorTruthCreation_block_109_stack (R := R)) (ctorTruthCreation_block_109_memory (mem := mem) (x0 := x0) (x2 := x2)) (M aw x2 (⟨32⟩ : UInt256)) rdata σ (k + 6) (C + ((19) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 109) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head (j tail x3 hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_109_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x3 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 109) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x3 (ctorTruthCreation_block_109_stack (R := R)) (ctorTruthCreation_block_109_memory (mem := mem) (x0 := x0) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_109 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_115`. -/
@[rd_block] def ctorTruthCreation_block_115_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (x0 + (⟨0⟩ : UInt256)) :: (UInt256.ofNat 117) :: (x0 + (UInt256.ofNat 32)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 115. -/
theorem ctorTruthCreation_block_115 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 87) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 115) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 87) (ctorTruthCreation_block_115_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 14) (C + ((42))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 115) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 117) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 87) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.jump d13.head (j tail (UInt256.ofNat 87) hvalid) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_115_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains (UInt256.ofNat 87) = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 115) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 87) (ctorTruthCreation_block_115_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_115 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ctorTruthCreation_block_132`. -/
@[rd_block] def ctorTruthCreation_block_132_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 132. -/
theorem ctorTruthCreation_block_132 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x3 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 132) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x3 (ctorTruthCreation_block_132_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Examples.CtorTruth.CreationBytecode.decodes_code tail (t := 132) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head (j tail x3 hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ctorTruthCreation_block_132_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ctorTruthCreationBytecode 0).contains x3 = true)
    (h : RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 132) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ctorTruthCreationBytecode ++ tail) ee g s0 x3 (ctorTruthCreation_block_132_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ctorTruthCreation_block_132 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end ctorTruthCreationBlocks
