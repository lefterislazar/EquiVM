import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.OpenZeppelinBench.AccessControl.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace accessControlBenchBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `accessControlBench_block_299_taken`. -/
@[rd_block] def accessControlBench_block_299_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) :: (⟨0⟩ : UInt256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 299. -/
theorem accessControlBench_block_299_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (accessControlBench_block_299_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 17) (C + ((55))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 299) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 224) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.not d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push4 (UInt256.ofNat 2036718347) d10.head (by evm_ov)
  have d11 := d10.next 5 rfl
  have r12 := r11.push1 (UInt256.ofNat 224) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.eq d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 347) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 347) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_299_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (accessControlBench_block_299_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_299_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_299_fallthrough`. -/
@[rd_block] def accessControlBench_block_299_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) :: (⟨0⟩ : UInt256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 299. -/
theorem accessControlBench_block_299_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 326) (accessControlBench_block_299_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 17) (C + ((55))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 299) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 224) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.not d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push4 (UInt256.ofNat 2036718347) d10.head (by evm_ov)
  have d11 := d10.next 5 rfl
  have r12 := r11.push1 (UInt256.ofNat 224) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.eq d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 347) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_299_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.shiftLeft (UInt256.ofNat 2036718347) (UInt256.ofNat 224)) (UInt256.land x0 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1))))) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 299) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 326) (accessControlBench_block_299_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_299_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_326`. -/
@[rd_block] def accessControlBench_block_326_stack {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.eq (UInt256.land x2 (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 224)) (UInt256.ofNat 1)))) (UInt256.shiftLeft (UInt256.ofNat 33540519) (UInt256.ofNat 224))) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 326. -/
theorem accessControlBench_block_326 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 326) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (accessControlBench_block_326_stack (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 13) (C + ((38))) := by
  let r0 := h
  have d0 := (Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 299) rfl).drop 17 326 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 33540519) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 224) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.eq d12.head (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_326_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 326) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (accessControlBench_block_326_stack (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_326 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_347`. -/
@[rd_block] def accessControlBench_block_347_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 347. -/
theorem accessControlBench_block_347 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x3 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x3 (accessControlBench_block_347_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 347) rfl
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
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_347_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x3 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 347) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x3 (accessControlBench_block_347_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_347 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_353`. -/
@[rd_block] def accessControlBench_block_353_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 379) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_353`. -/
@[rd_block] def accessControlBench_block_353_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 353. -/
theorem accessControlBench_block_353 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 353) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (accessControlBench_block_353_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_353_memory (mem := mem) (x1 := x1)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 353) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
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
  have r16 := r15.push2 (UInt256.ofNat 379) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 527) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 527) rfl rfl) (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_353_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 353) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (accessControlBench_block_353_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_353_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := accessControlBench_block_353 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_379`. -/
@[rd_block] def accessControlBench_block_379_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x2 :: (UInt256.ofNat 389) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 379. -/
theorem accessControlBench_block_379 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 540) (accessControlBench_block_379_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 6) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 379) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 389) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 540) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 540) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_379_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 540) (accessControlBench_block_379_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_379 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_389`. -/
@[rd_block] def accessControlBench_block_389_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 389. -/
theorem accessControlBench_block_389 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x4 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 389) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x4 (accessControlBench_block_389_stack (R := R)) mem aw rdata σ (k + 6) (C + ((17))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 389) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_389_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x4 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 389) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x4 (accessControlBench_block_389_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_389 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 395. -/
theorem accessControlBench_block_395_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat ee.source.val) (UInt256.land x0 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 436) (x0 :: R) mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 395) rfl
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
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.caller d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.eq d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 436) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 436) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_395_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat ee.source.val) (UInt256.land x0 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 436) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_395_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 395. -/
theorem accessControlBench_block_395_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat ee.source.val) (UInt256.land x0 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 412) (x0 :: R) mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 395) rfl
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
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.caller d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.eq d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 436) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_395_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat ee.source.val) (UInt256.land x0 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 395) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 412) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_395_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 412. -/
theorem accessControlBench_block_412 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 412) R mem aw rdata σ k C)
    : RDrev fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 395) rfl).drop 12 412 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (UInt256.ofNat 860608793) d2.head (by evm_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (UInt256.ofNat 225) d3.head (by evm_ov)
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
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  exact RD.genRev r15 d15.head (by evm_ov)

/-- Final stack for bytecode block summary `accessControlBench_block_436`. -/
@[rd_block] def accessControlBench_block_436_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: (UInt256.ofNat 446) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 436. -/
theorem accessControlBench_block_436 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 683) (accessControlBench_block_436_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 6) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 436) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 446) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 683) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 683) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_436_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 683) (accessControlBench_block_436_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_436 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_446`. -/
@[rd_block] def accessControlBench_block_446_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 446. -/
theorem accessControlBench_block_446 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x3 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 446) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x3 (accessControlBench_block_446_stack (R := R)) mem aw rdata σ (k + 5) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 446) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_446_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x3 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 446) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x3 (accessControlBench_block_446_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_446 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_451`. -/
@[rd_block] def accessControlBench_block_451_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.ofNat 255) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256)))) :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_451`. -/
@[rd_block] def accessControlBench_block_451_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 451. -/
theorem accessControlBench_block_451 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x2 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x2 (accessControlBench_block_451_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_451_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 451) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (UInt256.ofNat 160) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shl d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.and d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup5 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genKeccak256 r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  obtain ⟨_, _, r30⟩ := RD.sload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 255) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.and d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.jump d33.head hvalid (by evm_ov)
  exact ⟨_, _, r34⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_451_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x2 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x2 (accessControlBench_block_451_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_451_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := accessControlBench_block_451 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_491`. -/
@[rd_block] def accessControlBench_block_491_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 517) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `accessControlBench_block_491`. -/
@[rd_block] def accessControlBench_block_491_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 491. -/
theorem accessControlBench_block_491 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 491) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (accessControlBench_block_491_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_491_memory (mem := mem) (x1 := x1)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 491) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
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
  have r16 := r15.push2 (UInt256.ofNat 517) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 527) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 527) rfl rfl) (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_491_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 491) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (accessControlBench_block_491_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (accessControlBench_block_491_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := accessControlBench_block_491 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_517`. -/
@[rd_block] def accessControlBench_block_517_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x2 :: (UInt256.ofNat 389) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 517. -/
theorem accessControlBench_block_517 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 517) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 683) (accessControlBench_block_517_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 6) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 517) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 389) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 683) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 683) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_517_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 517) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 683) (accessControlBench_block_517_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_517 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_527`. -/
@[rd_block] def accessControlBench_block_527_stack {ee : ExecutionEnv} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat ee.source.val) :: x0 :: (UInt256.ofNat 537) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 527. -/
theorem accessControlBench_block_527 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 788) (accessControlBench_block_527_stack (ee := ee) (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((20))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 527) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 537) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.caller d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 788) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 788) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_527_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 527) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 788) (accessControlBench_block_527_stack (ee := ee) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_527 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_537`. -/
@[rd_block] def accessControlBench_block_537_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 537. -/
theorem accessControlBench_block_537 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x1 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 537) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x1 (accessControlBench_block_537_stack (R := R)) mem aw rdata σ (k + 3) (C + ((11))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 537) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_537_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J OpenZeppelinBench.AccessControl.accessControlBenchBytecode 0).contains x1 = true)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 537) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 x1 (accessControlBench_block_537_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_537 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_540`. -/
@[rd_block] def accessControlBench_block_540_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: (UInt256.ofNat 551) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 540. -/
theorem accessControlBench_block_540 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 540) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) (accessControlBench_block_540_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 540) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 551) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 451) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 451) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_540_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 540) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 451) (accessControlBench_block_540_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_540 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_551_taken`. -/
@[rd_block] def accessControlBench_block_551_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 551. -/
theorem accessControlBench_block_551_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 551) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 676) (accessControlBench_block_551_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 551) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 676) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.OpenZeppelinBench.AccessControl.Bytecode.jumpdest_code (t := 676) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_551_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 551) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 676) (accessControlBench_block_551_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_551_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `accessControlBench_block_551_fallthrough`. -/
@[rd_block] def accessControlBench_block_551_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 551. -/
theorem accessControlBench_block_551_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 551) (x0 :: R) mem aw rdata σ k C)
    : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 556) (accessControlBench_block_551_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.AccessControl.Bytecode.decodes_code (t := 551) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 676) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem accessControlBench_block_551_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 551) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork OpenZeppelinBench.AccessControl.accessControlBenchBytecode ee g s0 (UInt256.ofNat 556) (accessControlBench_block_551_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (accessControlBench_block_551_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end accessControlBenchBlocks
