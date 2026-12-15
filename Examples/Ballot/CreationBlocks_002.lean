import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.Ballot.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace ballotCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left ballotCreationBytecode

/-- Final stack for bytecode block summary `ballotCreation_block_247_fallthrough`. -/
@[rd_block] def ballotCreation_block_247_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x2 + x0) :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 247. -/
theorem ballotCreation_block_247_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.sgt x3 ((x2 + x0) + (UInt256.ofNat 31))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 247) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 260) (ballotCreation_block_247_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 247) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 31) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sgt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 263) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_247_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.sgt x3 ((x2 + x0) + (UInt256.ofNat 31))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 247) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 260) (ballotCreation_block_247_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_247_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 260. -/
theorem ballotCreation_block_260 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 260) R mem aw rdata σ k C)
    : RDrev fork (ballotCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 247) rfl).drop 10 260 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `ballotCreation_block_263_taken`. -/
@[rd_block] def ballotCreation_block_263_taken_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad x0 mem) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 263. -/
theorem ballotCreation_block_263_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 263) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (ballotCreation_block_263_taken_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((44) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 263) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.gt d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 288) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 288) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_263_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 263) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (ballotCreation_block_263_taken_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_263_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_263_fallthrough`. -/
@[rd_block] def ballotCreation_block_263_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad x0 mem) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 263. -/
theorem ballotCreation_block_263_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 263) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 281) (ballotCreation_block_263_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((44) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 263) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.gt d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 288) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_263_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 263) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 281) (ballotCreation_block_263_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_263_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_281`. -/
@[rd_block] def ballotCreation_block_281_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 288) :: R)

/-- Automatically generated RD summary for bytecode block at pc 281. -/
theorem ballotCreation_block_281 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 281) R mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 190) (ballotCreation_block_281_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 263) rfl).drop 13 281 rfl
  have r1 := r0.push2 (UInt256.ofNat 288) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 190) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 190) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_281_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 281) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 190) (ballotCreation_block_281_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_281 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_288_taken`. -/
@[rd_block] def ballotCreation_block_288_taken_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.shiftLeft x0 (UInt256.ofNat 5)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 288. -/
theorem ballotCreation_block_288_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (memLoad (UInt256.ofNat 64) mem)) (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (ballotCreation_block_288_taken_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 30) (C + ((95) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 288) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 5) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 63) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 31) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.not d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 1) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (UInt256.ofNat 1) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.gt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.lt d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.iszero d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (UInt256.ofNat 334) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.jumpiT d29.head hcond (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 334) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r30 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_288_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (memLoad (UInt256.ofNat 64) mem)) (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (ballotCreation_block_288_taken_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_288_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_288_fallthrough`. -/
@[rd_block] def ballotCreation_block_288_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.shiftLeft x0 (UInt256.ofNat 5)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 288. -/
theorem ballotCreation_block_288_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (memLoad (UInt256.ofNat 64) mem)) (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (x0 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 327) (ballotCreation_block_288_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 30) (C + ((95) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 288) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 5) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 63) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 31) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.not d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 1) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (UInt256.ofNat 1) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.gt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.lt d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.iszero d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (UInt256.ofNat 334) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.jumpiNT d29.head hcond (by evm_ov)
  exact RD.normalizeCounters r30 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_288_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (memLoad (UInt256.ofNat 64) mem)) (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.land (UInt256.lnot (UInt256.ofNat 31)) ((UInt256.shiftLeft x0 (UInt256.ofNat 5)) + (UInt256.ofNat 63)))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))))) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 288) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 327) (ballotCreation_block_288_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_288_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_327`. -/
@[rd_block] def ballotCreation_block_327_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 334) :: R)

/-- Automatically generated RD summary for bytecode block at pc 327. -/
theorem ballotCreation_block_327 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 327) R mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 190) (ballotCreation_block_327_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 288) rfl).drop 30 327 rfl
  have r1 := r0.push2 (UInt256.ofNat 334) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 190) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 190) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_327_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 327) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 190) (ballotCreation_block_327_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_327 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_334_taken`. -/
@[rd_block] def ballotCreation_block_334_taken_stack {x1 : UInt256} {x2 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 32)) :: x1 :: x2 :: ((UInt256.ofNat 32) + (x4 + x2)) :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `ballotCreation_block_334_taken`. -/
@[rd_block] def ballotCreation_block_334_taken_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} : ByteArray :=
  (x3.toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 334. -/
theorem ballotCreation_block_334_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt ((UInt256.ofNat 32) + (x4 + x2)) x7)) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 363) (ballotCreation_block_334_taken_stack (x1 := x1) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (ballotCreation_block_334_taken_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) rdata σ (k + 22) (C + ((71) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 334) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup8 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 363) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiT d21.head hcond (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 363) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_334_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt ((UInt256.ofNat 32) + (x4 + x2)) x7)) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 363) (ballotCreation_block_334_taken_stack (x1 := x1) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (ballotCreation_block_334_taken_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_334_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_334_fallthrough`. -/
@[rd_block] def ballotCreation_block_334_fallthrough_stack {x1 : UInt256} {x2 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 32)) :: x1 :: x2 :: ((UInt256.ofNat 32) + (x4 + x2)) :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `ballotCreation_block_334_fallthrough`. -/
@[rd_block] def ballotCreation_block_334_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} : ByteArray :=
  (x3.toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 334. -/
theorem ballotCreation_block_334_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt ((UInt256.ofNat 32) + (x4 + x2)) x7)) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 360) (ballotCreation_block_334_fallthrough_stack (x1 := x1) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (ballotCreation_block_334_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) rdata σ (k + 22) (C + ((71) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 334) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup8 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 363) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiNT d21.head hcond (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_334_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt ((UInt256.ofNat 32) + (x4 + x2)) x7)) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 334) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 360) (ballotCreation_block_334_fallthrough_stack (x1 := x1) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (ballotCreation_block_334_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_334_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 360. -/
theorem ballotCreation_block_360 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 360) R mem aw rdata σ k C)
    : RDrev fork (ballotCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 334) rfl).drop 22 360 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `ballotCreation_block_363`. -/
@[rd_block] def ballotCreation_block_363_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: x2 :: x3 :: (x4 + (UInt256.ofNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 363. -/
theorem ballotCreation_block_363 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 363) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (ballotCreation_block_363_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 6) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 363) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_363_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 363) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (ballotCreation_block_363_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_363 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem ballotCreation_block_370_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x4 x3)) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 398) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 398) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 398) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_370_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x4 x3)) ≠ (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 398) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_370_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem ballotCreation_block_370_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x4 x3)) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 398) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_370_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x4 x3)) = (UInt256.ofNat 0))
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_370_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_379`. -/
@[rd_block] def ballotCreation_block_379_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + x0) :: x1 :: (memLoad x4 mem) :: x3 :: ((UInt256.ofNat 32) + x4) :: R)

/-- Final memory for bytecode block summary `ballotCreation_block_379`. -/
@[rd_block] def ballotCreation_block_379_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  ((memLoad x4 mem).toByteArray.write 0 mem x0.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 379. -/
theorem ballotCreation_block_379 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (ballotCreation_block_379_stack (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (ballotCreation_block_379_memory (mem := mem) (x0 := x0) (x4 := x4)) (M (M aw x4 (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((52) + (memExpansionCost aw x4 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x4 (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 370) rfl).drop 7 379 rfl
  have r1 := r0.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.swap6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap6 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 370) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (Examples.Ballot.CreationBytecode.jumpdest_code tail (t := 370) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_379_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 379) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (ballotCreation_block_379_stack (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (ballotCreation_block_379_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_379 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballotCreation_block_398`. -/
@[rd_block] def ballotCreation_block_398_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 398. -/
theorem ballotCreation_block_398 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J ballotCreationBytecode 0).contains x8 = true)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 398) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (ballotCreationBytecode ++ tail) ee g s0 x8 (ballotCreation_block_398_stack (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((29))) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 398) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap6 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head (j tail x8 hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballotCreation_block_398_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J ballotCreationBytecode 0).contains x8 = true)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 398) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (ballotCreationBytecode ++ tail) ee g s0 x8 (ballotCreation_block_398_stack (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballotCreation_block_398 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 409. -/
theorem ballotCreation_block_409 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 409) R mem aw rdata σ k C)
    : RDrev fork (ballotCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 409) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1313373041) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 50) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 4) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 36) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  exact RD.genRev r11 d11.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 429. -/
theorem ballotCreation_block_429 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 429) R mem aw rdata σ k C)
    : RDret fork (ballotCreationBytecode ++ tail) g s0 σ (((ballotCreationBytecode ++ tail).write (UInt256.ofNat 442).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1926).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 1926).toNat) := by
  let r0 := h
  have d0 := Examples.Ballot.CreationBytecode.decodes_code tail (t := 429) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1926) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 442) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  exact RD.genRet r7 d7.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 441. -/
theorem ballotCreation_block_441 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (ballotCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 441) R mem aw rdata σ k C)
    : RDinvalid fork (ballotCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Examples.Ballot.CreationBytecode.decodes_code tail (t := 429) rfl).drop 8 441 rfl
  exact RD.invalid r0 d0.head

end ballotCreationBlocks
