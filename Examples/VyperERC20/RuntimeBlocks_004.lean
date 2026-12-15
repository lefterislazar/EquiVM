import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.VyperERC20.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vyperERC20Blocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 786. -/
theorem vyperERC20_block_786 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 786) R mem aw rdata σ k C)
    : RDret fork vyperERC20Bytecode g s0 σ (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 769) rfl).drop 9 786 rfl
  have r1 := r0.push1 (UInt256.ofNat 2) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  exact RD.genRet r6 d6.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 797. -/
theorem vyperERC20_block_797 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 797) R mem aw rdata σ k C)
    : RDrev fork vyperERC20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 797) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 801. -/
theorem vyperERC20_block_801 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 801) R mem aw rdata σ k C)
    : RDrev fork vyperERC20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.VyperERC20.Bytecode.decodes_code (t := 801) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `vyperERC20_block_805`. -/
@[rd_block] def vyperERC20_block_805_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem vyperERC20_block_805 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 806) (vyperERC20_block_805_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 1) (C + ((5))) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 801) rfl).drop 4 805 rfl
  have r1 := r0.mul d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20_block_805_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 806) (vyperERC20_block_805_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20_block_805 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 806: push16 (0x6f). No RD transition is asserted. -/

end vyperERC20Blocks
