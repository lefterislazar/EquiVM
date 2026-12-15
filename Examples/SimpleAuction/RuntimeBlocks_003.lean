import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.SimpleAuction.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace simpleAuctionBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `simpleAuction_block_250`. -/
@[rd_block] def simpleAuction_block_250_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 260) :: R)

/-- Automatically generated RD summary for bytecode block at pc 250. -/
theorem simpleAuction_block_250 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 250) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (simpleAuction_block_250_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 250) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 260) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 260) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_250_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 250) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (simpleAuction_block_250_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_250 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_260`. -/
@[rd_block] def simpleAuction_block_260_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_260`. -/
@[rd_block] def simpleAuction_block_260_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 260. -/
theorem simpleAuction_block_260 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (x0 :: R) mem aw rdata σ k C)
    : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 194) (simpleAuction_block_260_stack (mem := mem) (R := R)) (simpleAuction_block_260_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((33) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 260) rfl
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
  have r9 := r8.push2 (UInt256.ofNat 194) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 194) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_260_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 194) (simpleAuction_block_260_stack (mem := mem) (R := R)) (simpleAuction_block_260_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (simpleAuction_block_260 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_274_taken`. -/
@[rd_block] def simpleAuction_block_274_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem simpleAuction_block_274_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 285) (simpleAuction_block_274_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 274) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 285) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 285) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_274_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 285) (simpleAuction_block_274_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (simpleAuction_block_274_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_274_fallthrough`. -/
@[rd_block] def simpleAuction_block_274_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 274. -/
theorem simpleAuction_block_274_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 282) (simpleAuction_block_274_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 274) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 285) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_274_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 274) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 282) (simpleAuction_block_274_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (simpleAuction_block_274_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 282. -/
theorem simpleAuction_block_282 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 282) R mem aw rdata σ k C)
    : RDrev fork simpleAuctionBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code (t := 274) rfl).drop 6 282 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `simpleAuction_block_285`. -/
@[rd_block] def simpleAuction_block_285_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) :: (UInt256.ofNat 174) :: R)

/-- Automatically generated RD summary for bytecode block at pc 285. -/
theorem simpleAuction_block_285 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 285) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 174) (simpleAuction_block_285_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 285) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 174) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 160) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.jump d13.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 174) rfl rfl) (by evm_ov)
  exact ⟨_, _, r14⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_285_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 285) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 174) (simpleAuction_block_285_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_285 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_305_taken`. -/
@[rd_block] def simpleAuction_block_305_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 305. -/
theorem simpleAuction_block_305_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 305) R mem aw rdata σ k C)
    : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 316) (simpleAuction_block_305_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 305) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 316) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 316) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_305_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 305) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 316) (simpleAuction_block_305_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (simpleAuction_block_305_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_305_fallthrough`. -/
@[rd_block] def simpleAuction_block_305_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Automatically generated RD summary for bytecode block at pc 305. -/
theorem simpleAuction_block_305_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 305) R mem aw rdata σ k C)
    : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 313) (simpleAuction_block_305_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 305) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 316) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_305_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 305) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 313) (simpleAuction_block_305_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (simpleAuction_block_305_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 313. -/
theorem simpleAuction_block_313 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 313) R mem aw rdata σ k C)
    : RDrev fork simpleAuctionBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code (t := 305) rfl).drop 6 313 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `simpleAuction_block_316`. -/
@[rd_block] def simpleAuction_block_316_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 260) :: R)

/-- Automatically generated RD summary for bytecode block at pc 316. -/
theorem simpleAuction_block_316 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 316) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (simpleAuction_block_316_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 316) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 260) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (UInt256.ofNat 3) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 260) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_316_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 316) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (simpleAuction_block_316_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_316 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 326. -/
theorem simpleAuction_block_326_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat ee.block.time) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 326) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 326) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 361) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 361) rfl rfl) (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_326_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat ee.block.time) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 326) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_326_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 326. -/
theorem simpleAuction_block_326_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat ee.block.time) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 326) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 337) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 326) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.timestamp d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 361) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_326_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat ee.block.time) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 1) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 326) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 337) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_326_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 337. -/
theorem simpleAuction_block_337 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 337) R mem aw rdata σ k C)
    : RDrev fork simpleAuctionBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code (t := 326) rfl).drop 8 337 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (UInt256.ofNat 3492706125) d2.head (by evm_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (UInt256.ofNat 224) d3.head (by evm_ov)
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

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem simpleAuction_block_361_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt ee.weiValue (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 361) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 410) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 410) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_361_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt ee.weiValue (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_361_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem simpleAuction_block_361_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt ee.weiValue (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 371) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 361) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 410) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_361_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.gt ee.weiValue (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 361) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 371) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_361_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_371`. -/
@[rd_block] def simpleAuction_block_371_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + ((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem))) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_371`. -/
@[rd_block] def simpleAuction_block_371_memory {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} : ByteArray :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1309852091) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 371. -/
theorem simpleAuction_block_371 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 371) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 401) (simpleAuction_block_371_stack (mem := mem) (R := R)) (simpleAuction_block_371_memory (ee := ee) (mem := mem) (σ := σ)) (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code (t := 361) rfl).drop 7 371 rfl
  have r1 := r0.push1 (UInt256.ofNat 3) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push4 (UInt256.ofNat 1309852091) d4.head (by evm_ov)
  have d5 := d4.next 5 rfl
  have r6 := r5.push1 (UInt256.ofNat 224) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 401) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.jump d18.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 401) rfl rfl) (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_371_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 371) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 401) (simpleAuction_block_371_stack (mem := mem) (R := R)) (simpleAuction_block_371_memory (ee := ee) (mem := mem) (σ := σ)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_371 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 401. -/
theorem simpleAuction_block_401 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 401) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork simpleAuctionBytecode g s0 := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 401) rfl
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
  exact RD.genRev r7 d7.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem simpleAuction_block_410_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 468) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 410) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 468) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 468) rfl rfl) (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_410_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 468) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_410_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 410. -/
theorem simpleAuction_block_410_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 419) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 410) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 468) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_410_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 410) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 419) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_410_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `simpleAuction_block_419`. -/
@[rd_block] def simpleAuction_block_419_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 462) :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_419`. -/
@[rd_block] def simpleAuction_block_419_memory {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} : ByteArray :=
  ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem simpleAuction_block_419 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 419) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 956) (simpleAuction_block_419_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (simpleAuction_block_419_memory (ee := ee) (mem := mem) (σ := σ)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code (t := 410) rfl).drop 6 419 rfl
  have r1 := r0.push1 (UInt256.ofNat 3) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 4) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genKeccak256 r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 462) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup5 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 956) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.jump d30.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 956) rfl rfl) (by evm_ov)
  exact ⟨_, _, r31⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem simpleAuction_block_419_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 419) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 956) (simpleAuction_block_419_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (simpleAuction_block_419_memory (ee := ee) (mem := mem) (σ := σ)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := simpleAuction_block_419 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end simpleAuctionBlocks
