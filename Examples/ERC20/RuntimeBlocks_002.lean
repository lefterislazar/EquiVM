import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.ERC20.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace erc20Blocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `erc20_block_126`. -/
@[rd_block] def erc20_block_126_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 139) :: R)

/-- Automatically generated RD summary for bytecode block at pc 126. -/
theorem erc20_block_126 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 126) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_126_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 126) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 139) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2033) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_126_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 126) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_126_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_126 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem erc20_block_139 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 139) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 139) rfl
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

/-- Final stack for bytecode block summary `erc20_block_148`. -/
@[rd_block] def erc20_block_148_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 156) :: R)

/-- Automatically generated RD summary for bytecode block at pc 148. -/
theorem erc20_block_148 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 148) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 607) (erc20_block_148_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 148) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 156) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 607) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.ERC20.Bytecode.jumpdest_code (t := 607) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_148_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 148) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 607) (erc20_block_148_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_148 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_156`. -/
@[rd_block] def erc20_block_156_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 169) :: R)

/-- Automatically generated RD summary for bytecode block at pc 156. -/
theorem erc20_block_156 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 156) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_156_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 156) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 169) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2073) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_156_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 156) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_156_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_156 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 169. -/
theorem erc20_block_169 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 169) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 169) rfl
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

/-- Final stack for bytecode block summary `erc20_block_178`. -/
@[rd_block] def erc20_block_178_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: ((UInt256.ofNat 4) + (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4))) :: (UInt256.ofNat 199) :: (UInt256.ofNat 204) :: R)

/-- Automatically generated RD summary for bytecode block at pc 178. -/
theorem erc20_block_178 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 178) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2098) (erc20_block_178_stack (ee := ee) (R := R)) mem aw rdata σ (k + 14) (C + ((44))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 178) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 204) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 199) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 2098) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2098) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_178_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 178) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2098) (erc20_block_178_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_178 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 199. -/
theorem erc20_block_199 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 199) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 199) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 613) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 613) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_199_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 199) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_199 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_204`. -/
@[rd_block] def erc20_block_204_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 217) :: R)

/-- Automatically generated RD summary for bytecode block at pc 204. -/
theorem erc20_block_204 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 204) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_204_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 204) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 217) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2033) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_204_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 204) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_204_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_204 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 217. -/
theorem erc20_block_217 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 217) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 217) rfl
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

/-- Final stack for bytecode block summary `erc20_block_226`. -/
@[rd_block] def erc20_block_226_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: ((UInt256.ofNat 4) + (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4))) :: (UInt256.ofNat 247) :: (UInt256.ofNat 252) :: R)

/-- Automatically generated RD summary for bytecode block at pc 226. -/
theorem erc20_block_226 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 226) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2178) (erc20_block_226_stack (ee := ee) (R := R)) mem aw rdata σ (k + 14) (C + ((44))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 226) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 252) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 247) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 2178) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2178) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_226_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 226) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2178) (erc20_block_226_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_226 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 247. -/
theorem erc20_block_247 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 247) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1345) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 247) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1345) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1345) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_247_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 247) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1345) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_247 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_252`. -/
@[rd_block] def erc20_block_252_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 265) :: R)

/-- Automatically generated RD summary for bytecode block at pc 252. -/
theorem erc20_block_252 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 252) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_252_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 252) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 265) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2073) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_252_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 252) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_252_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_252 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 265. -/
theorem erc20_block_265 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 265) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 265) rfl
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

/-- Final stack for bytecode block summary `erc20_block_274`. -/
@[rd_block] def erc20_block_274_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: ((UInt256.ofNat 4) + (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4))) :: (UInt256.ofNat 295) :: (UInt256.ofNat 300) :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem erc20_block_274 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1945) (erc20_block_274_stack (ee := ee) (R := R)) mem aw rdata σ (k + 14) (C + ((44))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 274) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 300) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 295) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 1945) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1945) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_274_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1945) (erc20_block_274_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_274 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 295. -/
theorem erc20_block_295 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 295) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 295) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1365) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1365) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_295_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 295) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_295 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_300`. -/
@[rd_block] def erc20_block_300_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 313) :: R)

/-- Automatically generated RD summary for bytecode block at pc 300. -/
theorem erc20_block_300 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 300) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_300_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 300) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 313) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2033) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2033) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_300_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 300) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2033) (erc20_block_300_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_300 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 313. -/
theorem erc20_block_313 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 313) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 313) rfl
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

/-- Final stack for bytecode block summary `erc20_block_322`. -/
@[rd_block] def erc20_block_322_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: ((UInt256.ofNat 4) + (UInt256.sub (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4))) :: (UInt256.ofNat 343) :: (UInt256.ofNat 348) :: R)

/-- Automatically generated RD summary for bytecode block at pc 322. -/
theorem erc20_block_322 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 322) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2221) (erc20_block_322_stack (ee := ee) (R := R)) mem aw rdata σ (k + 14) (C + ((44))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 322) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 348) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 343) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 2221) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2221) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_322_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 322) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2221) (erc20_block_322_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_322 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 343. -/
theorem erc20_block_343 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 343) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1768) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 343) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1768) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_343_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 343) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1768) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_343 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_348`. -/
@[rd_block] def erc20_block_348_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 361) :: R)

/-- Automatically generated RD summary for bytecode block at pc 348. -/
theorem erc20_block_348 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 348) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_348_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 348) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 361) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2073) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_348_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 348) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_348_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_348 hstack h)
  exact ⟨_, k', C', h'⟩

end erc20Blocks
