import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.OpenZeppelinBench.AccessControl.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace accessControlBenchBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 111. -/
theorem accessControlBench_block_111_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 791671133) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 111) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 214) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 88) rfl).drop 11 111 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 791671133) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 214) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 214) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_111_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 791671133) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 111) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 214) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_111_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 111. -/
theorem accessControlBench_block_111_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 791671133) x0) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 111) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 122) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 88) rfl).drop 11 111 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 791671133) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 214) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_111_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 791671133) x0) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 111) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 122) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_111_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 122. -/
theorem accessControlBench_block_122 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 122) R mem aw rdata σ k C)
    : RDrev fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode g s0 := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 122) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `accessControlBench_block_126`. -/
@[rd_block] def accessControlBench_block_126_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 140) :: (UInt256.ofNat 145) :: R)

/-- Automatically generated RD summary for bytecode block at pc 126. -/
theorem accessControlBench_block_126 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 126) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 853) (accessControlBench_block_126_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 126) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 145) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 140) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 853) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 853) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_126_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 126) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 853) (accessControlBench_block_126_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_126 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 140. -/
theorem accessControlBench_block_140 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 140) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 140) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 299) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 299) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_140_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 140) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_140 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_145`. -/
@[rd_block] def accessControlBench_block_145_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_145`. -/
@[rd_block] def accessControlBench_block_145_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.isZero (UInt256.isZero x0)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 145. -/
theorem accessControlBench_block_145 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 145) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 157) (accessControlBench_block_145_stack (mem := mem) (R := R)) (accessControlBench_block_145_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((28) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 145) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_145_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 145) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 157) (accessControlBench_block_145_stack (mem := mem) (R := R)) (accessControlBench_block_145_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_145 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 157. -/
theorem accessControlBench_block_157 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 157) (x0 :: R) mem aw rdata σ k C)
    : RDret fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 157) rfl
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

/-- Final stack for bytecode block summary `accessControlBench_block_166`. -/
@[rd_block] def accessControlBench_block_166_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 180) :: (UInt256.ofNat 200) :: R)

/-- Automatically generated RD summary for bytecode block at pc 166. -/
theorem accessControlBench_block_166 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 166) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 899) (accessControlBench_block_166_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 166) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 200) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 180) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 899) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 899) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_166_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 166) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 899) (accessControlBench_block_166_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_166 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_180`. -/
@[rd_block] def accessControlBench_block_180_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_180`. -/
@[rd_block] def accessControlBench_block_180_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 180. -/
theorem accessControlBench_block_180 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x1 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 180) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x1 (accessControlBench_block_180_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (accessControlBench_block_180_memory (mem := mem) (x0 := x0)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 180) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  obtain ⟨_, _, r15⟩ := RD.sload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.jump d16.head hvalid (by evm_ov)
  exact ⟨_, _, r17⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_180_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x1 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 180) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x1 (accessControlBench_block_180_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (accessControlBench_block_180_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := accessControlBench_block_180 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_200`. -/
@[rd_block] def accessControlBench_block_200_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_200`. -/
@[rd_block] def accessControlBench_block_200_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 200. -/
theorem accessControlBench_block_200 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 200) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 157) (accessControlBench_block_200_stack (mem := mem) (R := R)) (accessControlBench_block_200_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((33) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 200) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 157) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 157) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_200_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 200) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 157) (accessControlBench_block_200_stack (mem := mem) (R := R)) (accessControlBench_block_200_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_200 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_214`. -/
@[rd_block] def accessControlBench_block_214_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 228) :: (UInt256.ofNat 233) :: R)

/-- Automatically generated RD summary for bytecode block at pc 214. -/
theorem accessControlBench_block_214 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 214) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_214_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 214) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 233) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 228) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 922) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 922) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_214_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 214) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_214_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_214 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem accessControlBench_block_228 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 228) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 353) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 228) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 353) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 353) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_228_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 228) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 353) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_228 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 233. -/
theorem accessControlBench_block_233 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 233) R mem aw rdata σ k C)
    : RDret fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 233) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head (by evm_ov)

/-- Final stack for bytecode block summary `accessControlBench_block_235`. -/
@[rd_block] def accessControlBench_block_235_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 249) :: (UInt256.ofNat 233) :: R)

/-- Automatically generated RD summary for bytecode block at pc 235. -/
theorem accessControlBench_block_235 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 235) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_235_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 235) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 233) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 249) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 922) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 922) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_235_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 235) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_235_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_235 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 249. -/
theorem accessControlBench_block_249 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 249) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 249) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 395) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 395) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_249_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 249) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_249 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_254`. -/
@[rd_block] def accessControlBench_block_254_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 268) :: (UInt256.ofNat 145) :: R)

/-- Automatically generated RD summary for bytecode block at pc 254. -/
theorem accessControlBench_block_254 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 254) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_254_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 254) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 145) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 268) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 922) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 922) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_254_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 254) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_254_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_254 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 268. -/
theorem accessControlBench_block_268 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 268) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 451) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 451) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_268_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_268 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_273`. -/
@[rd_block] def accessControlBench_block_273_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (UInt256.ofNat 200) :: R)

/-- Automatically generated RD summary for bytecode block at pc 273. -/
theorem accessControlBench_block_273 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 200) (accessControlBench_block_273_stack (R := R)) mem aw rdata σ (k + 5) (C + ((17))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 273) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 200) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 200) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_273_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 200) (accessControlBench_block_273_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_273 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_280`. -/
@[rd_block] def accessControlBench_block_280_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 294) :: (UInt256.ofNat 233) :: R)

/-- Automatically generated RD summary for bytecode block at pc 280. -/
theorem accessControlBench_block_280 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 280) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_280_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 280) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 233) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 294) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 922) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 922) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_280_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 280) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 922) (accessControlBench_block_280_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_280 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 294. -/
theorem accessControlBench_block_294 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 294) R mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 491) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 294) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 491) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 491) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_294_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 294) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 491) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_294 hstack h)
  exact ⟨_, k', C', h'⟩

end accessControlBenchBlocks
