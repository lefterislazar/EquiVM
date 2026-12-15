import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.Caller.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace callerBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 369. -/
theorem caller_block_369 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 369) R mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 370) R mem aw rdata σ (k + 1) (C + ((1))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 369) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_369_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 369) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 370) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_369 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_370`. -/
@[rd_block] def caller_block_370_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x2 + (⟨0⟩ : UInt256)) :: x3 :: (UInt256.ofNat 383) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem caller_block_370 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 277) (caller_block_370_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 9) (C + ((29))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 383) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup6 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 277) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.Caller.Bytecode.jumpdest_code (t := 277) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_370_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 277) (caller_block_370_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_370 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_383`. -/
@[rd_block] def caller_block_383_stack {x0 : UInt256} {x2 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x4 + (UInt256.ofNat 32)) :: x5 :: (UInt256.ofNat 400) :: (UInt256.ofNat 32) :: x2 :: x0 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 383. -/
theorem caller_block_383 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 383) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 328) (caller_block_383_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem aw rdata σ (k + 12) (C + ((37))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 383) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 400) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup7 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 328) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Examples.Caller.Bytecode.jumpdest_code (t := 328) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_383_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 383) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 328) (caller_block_383_stack (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_383 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_400`. -/
@[rd_block] def caller_block_400_stack {x0 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 400. -/
theorem caller_block_400 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x6 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 400) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 x6 (caller_block_400_stack (x0 := x0) (x3 := x3) (R := R)) mem aw rdata σ (k + 10) (C + ((29))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 400) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head hvalid (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_400_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x6 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 400) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 x6 (caller_block_400_stack (x0 := x0) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_400 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_410`. -/
@[rd_block] def caller_block_410_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 419) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem caller_block_410 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 410) (x0 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 297) (caller_block_410_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 410) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 419) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 297) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Caller.Bytecode.jumpdest_code (t := 297) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_410_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 410) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 297) (caller_block_410_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_410 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_419`. -/
@[rd_block] def caller_block_419_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `caller_block_419`. -/
@[rd_block] def caller_block_419_memory {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem x2.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem caller_block_419 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 419) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 x3 (caller_block_419_stack (R := R)) (caller_block_419_memory (mem := mem) (x0 := x0) (x2 := x2)) (M aw x2 (⟨32⟩ : UInt256)) rdata σ (k + 6) (C + ((19) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 419) rfl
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
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_419_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 419) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 x3 (caller_block_419_stack (R := R)) (caller_block_419_memory (mem := mem) (x0 := x0) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_419 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_425`. -/
@[rd_block] def caller_block_425_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (x0 + (⟨0⟩ : UInt256)) :: (UInt256.ofNat 444) :: (x0 + (UInt256.ofNat 32)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 425. -/
theorem caller_block_425 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 425) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 410) (caller_block_425_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 14) (C + ((42))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 425) rfl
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
  have r8 := r7.push2 (UInt256.ofNat 444) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 410) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.Caller.Bytecode.jumpdest_code (t := 410) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_425_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 425) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 410) (caller_block_425_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_425 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_444`. -/
@[rd_block] def caller_block_444_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 444. -/
theorem caller_block_444 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 444) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 x3 (caller_block_444_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 444) rfl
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
theorem caller_block_444_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 444) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 x3 (caller_block_444_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_444 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_450`. -/
@[rd_block] def caller_block_450_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad x0 mem) :: (UInt256.ofNat 464) :: (memLoad x0 mem) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 450. -/
theorem caller_block_450 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 450) (x0 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 306) (caller_block_450_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((31) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 450) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 464) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 306) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.Caller.Bytecode.jumpdest_code (t := 306) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_450_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 450) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 306) (caller_block_450_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_450 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_464`. -/
@[rd_block] def caller_block_464_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 464. -/
theorem caller_block_464 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 464) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 x3 (caller_block_464_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 464) rfl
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
theorem caller_block_464_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x3 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 464) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 x3 (caller_block_464_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_464 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_470_taken`. -/
@[rd_block] def caller_block_470_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 470. -/
theorem caller_block_470_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 470) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 491) (caller_block_470_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((34))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 470) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 491) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Caller.Bytecode.jumpdest_code (t := 491) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_470_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 470) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 491) (caller_block_470_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_470_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_470_fallthrough`. -/
@[rd_block] def caller_block_470_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 470. -/
theorem caller_block_470_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 470) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 483) (caller_block_470_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((34))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 470) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 491) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_470_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 470) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 483) (caller_block_470_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_470_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_483`. -/
@[rd_block] def caller_block_483_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 490) :: R)

/-- Automatically generated RD summary for bytecode block at pc 483. -/
theorem caller_block_483 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 483) R mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 203) (caller_block_483_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code (t := 470) rfl).drop 10 483 rfl
  have r1 := r0.push2 (UInt256.ofNat 490) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 203) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Caller.Bytecode.jumpdest_code (t := 203) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_483_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 483) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 203) (caller_block_483_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_483 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 490. -/
theorem caller_block_490 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 490) R mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 491) R mem aw rdata σ (k + 1) (C + ((1))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 490) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_490_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 490) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 491) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_490 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_491`. -/
@[rd_block] def caller_block_491_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (⟨0⟩ : UInt256)) :: x2 :: (UInt256.ofNat 504) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 491. -/
theorem caller_block_491 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 491) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 (UInt256.ofNat 450) (caller_block_491_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 9) (C + ((29))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 491) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 504) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 450) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.Caller.Bytecode.jumpdest_code (t := 450) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_491_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 491) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 (UInt256.ofNat 450) (caller_block_491_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_491 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `caller_block_504`. -/
@[rd_block] def caller_block_504_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 504. -/
theorem caller_block_504 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x5 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 504) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork callerBytecode ee g s0 x5 (caller_block_504_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 9) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.Caller.Bytecode.decodes_code (t := 504) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem caller_block_504_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J callerBytecode 0).contains x5 = true)
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 504) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork callerBytecode ee g s0 x5 (caller_block_504_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (caller_block_504 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 513. -/
theorem caller_block_513 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork callerBytecode ee g s0 (UInt256.ofNat 513) R mem aw rdata σ k C)
    : RDinvalid fork callerBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.Caller.Bytecode.decodes_code (t := 504) rfl).drop 9 513 rfl
  exact RD.invalid r0 d0.head

end callerBlocks
