import Reasoning.Reach
import Benchmarks.LeanXMSS.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanXmssVerifierBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `leanXmssVerifier_block_544`. -/
def leanXmssVerifier_block_544_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_544`. -/
def leanXmssVerifier_block_544_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 544. -/
theorem leanXmssVerifier_block_544 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 557) (leanXmssVerifier_block_544_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_544_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 544) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 120) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 115) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 80) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_544_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 557) (leanXmssVerifier_block_544_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_544_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_544 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_557`. -/
def leanXmssVerifier_block_557_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_557`. -/
def leanXmssVerifier_block_557_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 557. -/
theorem leanXmssVerifier_block_557 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 557) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (leanXmssVerifier_block_557_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_557_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 557) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 40) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_557_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 557) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (leanXmssVerifier_block_557_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_557_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_557 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_569_taken`. -/
def leanXmssVerifier_block_569_taken_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_569_taken`. -/
def leanXmssVerifier_block_569_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 569. -/
theorem leanXmssVerifier_block_569_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (leanXmssVerifier_block_569_taken_stack (x1 := x1) (x4 := x4) (R := R)) (leanXmssVerifier_block_569_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 569) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 334) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 72) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 72) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 261) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 261) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_569_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (leanXmssVerifier_block_569_taken_stack (x1 := x1) (x4 := x4) (R := R)) (leanXmssVerifier_block_569_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_569_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_569_fallthrough`. -/
def leanXmssVerifier_block_569_fallthrough_stack {x1 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x1) :: ((UInt256.ofNat 72) + x4) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_569_fallthrough`. -/
def leanXmssVerifier_block_569_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 334) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 569. -/
theorem leanXmssVerifier_block_569_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 595) (leanXmssVerifier_block_569_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (leanXmssVerifier_block_569_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw ((UInt256.ofNat 334) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 569) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 334) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 72) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 72) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 261) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_569_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 72) ((UInt256.ofNat 1) + x1)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 569) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 595) (leanXmssVerifier_block_569_fallthrough_stack (x1 := x1) (x4 := x4) (R := R)) (leanXmssVerifier_block_569_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_569_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_595`. -/
def leanXmssVerifier_block_595_stack {mem : ByteArray} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: x3 :: (keccakWord (UInt256.ofNat 240) (UInt256.ofNat 1336) mem) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_595`. -/
def leanXmssVerifier_block_595_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((UInt256.lor (UInt256.ofNat 8589934592) x4).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 595. -/
theorem leanXmssVerifier_block_595 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 595) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (leanXmssVerifier_block_595_stack (mem := mem) (x3 := x3) (R := R)) (leanXmssVerifier_block_595_memory (mem := mem) (x4 := x4)) (M (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) + (30 + 6 * (((UInt256.ofNat 1336).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 240) (UInt256.ofNat 1336)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 569) rfl).drop 19 595 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1336) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push1 (UInt256.ofNat 240) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genKeccak256 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 8589934592) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_595_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 595) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (leanXmssVerifier_block_595_stack (mem := mem) (x3 := x3) (R := R)) (leanXmssVerifier_block_595_memory (mem := mem) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_595 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_616_taken`. -/
def leanXmssVerifier_block_616_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1372) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_616_taken`. -/
def leanXmssVerifier_block_616_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1372) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 616. -/
theorem leanXmssVerifier_block_616_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (leanXmssVerifier_block_616_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_616_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 616) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 192) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 224) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 18) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mul d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 40) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.xor d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 58) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.xor d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 18) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 1372) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 18) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genCalldatacopy r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 33) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.xor d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 616) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiT d44.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 616) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_616_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (leanXmssVerifier_block_616_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_616_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_616_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_616_fallthrough`. -/
def leanXmssVerifier_block_616_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: (UInt256.shiftRight x1 (UInt256.ofNat 1)) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (ee.calldata.write ((UInt256.ofNat 1372) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_616_fallthrough`. -/
def leanXmssVerifier_block_616_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (ee.calldata.write ((UInt256.ofNat 1372) + (UInt256.mul (UInt256.ofNat 18) x0)).toNat (x2.toByteArray.write 0 ((UInt256.lor (UInt256.shiftLeft x0 (UInt256.ofNat 224)) (UInt256.shiftLeft (UInt256.shiftRight x1 (UInt256.ofNat 1)) (UInt256.ofNat 192))).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat 32) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))).toNat (UInt256.ofNat 18).toNat)

/-- Automatically generated RD summary for bytecode block at pc 616. -/
theorem leanXmssVerifier_block_616_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (leanXmssVerifier_block_616_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_616_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) rdata σ (k + 45) (C + ((137) + (memExpansionCost aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) + (3 + 3 * (((UInt256.ofNat 18).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (⟨32⟩ : UInt256)) (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.land (UInt256.ofNat 1) x1))) (UInt256.ofNat 18)) (⟨0⟩ : UInt256) (UInt256.ofNat 76)) + (30 + 6 * (((UInt256.ofNat 76).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 616) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 192) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 224) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 18) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mul d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 40) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.xor d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 58) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.xor d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 18) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 1372) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 18) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genCalldatacopy r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 76) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genKeccak256 r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 1) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 33) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.xor d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 616) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.jumpiNT d44.head hcond (by evm_ov)
  exact RD.normalizeCounters r45 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_616_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 33) ((UInt256.ofNat 1) + x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 616) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (leanXmssVerifier_block_616_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_616_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_616_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_678_taken`. -/
def leanXmssVerifier_block_678_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 678. -/
theorem leanXmssVerifier_block_678_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) (leanXmssVerifier_block_678_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 616) rfl).drop 45 678 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.xor d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 112) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 698) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 698) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_678_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) x2) (UInt256.ofNat 112)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) (leanXmssVerifier_block_678_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_678_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_678_fallthrough`. -/
def leanXmssVerifier_block_678_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 678. -/
theorem leanXmssVerifier_block_678_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 690) (leanXmssVerifier_block_678_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 616) rfl).drop 45 678 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.xor d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 112) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 698) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_678_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (UInt256.xor (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) x2) (UInt256.ofNat 112)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 678) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 690) (leanXmssVerifier_block_678_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_678_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 690. -/
theorem leanXmssVerifier_block_690 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 690) R mem aw rdata σ k C)
    : RDret fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode g s0 σ (((UInt256.ofNat 1).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 616) rfl).drop 54 690 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 32) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  exact RD.genRet r5 d5.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 698. -/
theorem leanXmssVerifier_block_698 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 698) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

end leanXmssVerifierBlocks
