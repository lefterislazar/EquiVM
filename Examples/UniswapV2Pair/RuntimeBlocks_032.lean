import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.UniswapV2Pair.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV2PairBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8727`. -/
@[rd_block] def uniswapV2Pair_block_8727_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 8727. -/
theorem uniswapV2Pair_block_8727 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8727) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8729) (uniswapV2Pair_block_8727_stack (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (memLoad x0 mem) x1) k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 118 8727 rfl
  have r1 := RD.genMload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sstore r1 hperm d1.head (by evm_ov)
  exact ⟨_, _, r2⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8727_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8727) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8729) (uniswapV2Pair_block_8727_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (memLoad x0 mem) x1) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8727 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8729: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8730 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8730`. -/
@[rd_block] def uniswapV2Pair_block_8730_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.block.prevRandao :: R)

/-- Automatically generated RD summary for bytecode block at pc 8730. -/
theorem uniswapV2Pair_block_8730 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8730) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8731) (uniswapV2Pair_block_8730_stack (ee := ee) (R := R)) mem aw rdata σ (k + 1) (C + ((2))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 121 8730 rfl
  have r1 := r0.prevrandao d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8730_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8730) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8731) (uniswapV2Pair_block_8730_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_8730 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8731: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8732 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8732`. -/
@[rd_block] def uniswapV2Pair_block_8732_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8732. -/
theorem uniswapV2Pair_block_8732 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8732) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8733) (uniswapV2Pair_block_8732_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 123 8732 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  exact ⟨_, _, r1⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8732_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8732) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8733) (uniswapV2Pair_block_8732_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8732 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8733: unsupported_59 (0x59). No RD transition is asserted. Summaries resume at pc 8734 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8734`. -/
@[rd_block] def uniswapV2Pair_block_8734_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `uniswapV2Pair_block_8734`. -/
@[rd_block] def uniswapV2Pair_block_8734_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem x0.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8734. -/
theorem uniswapV2Pair_block_8734 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8734) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8738) (uniswapV2Pair_block_8734_stack (R := R)) (uniswapV2Pair_block_8734_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw x0 (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat ee.block.time) (⟨0⟩ : UInt256)) k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 125 8734 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.timestamp d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  exact ⟨_, _, r4⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8734_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8734) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8738) (uniswapV2Pair_block_8734_stack (R := R)) (uniswapV2Pair_block_8734_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat ee.block.time) (⟨0⟩ : UInt256)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8734 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8738: unsupported_4e (0x4e). No RD transition is asserted. Summaries resume at pc 8739 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8739`. -/
@[rd_block] def uniswapV2Pair_block_8739_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 547533105557768735061098543241840198) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8739. -/
theorem uniswapV2Pair_block_8739 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8739) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8758) (uniswapV2Pair_block_8739_stack (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ ee.block.prevRandao (UInt256.ofNat ee.block.blockGasLimit)) k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 130 8739 rfl
  have r1 := r0.gaslimit d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.prevrandao d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 547533105557768735061098543241840198) (width := 15) (op := .PUSH15) (by decide) d3.head (by evm_ov)
  exact ⟨_, _, r4⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8739_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8739) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8758) (uniswapV2Pair_block_8739_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ ee.block.prevRandao (UInt256.ofNat ee.block.blockGasLimit)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8739 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8758: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8759 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8759`. -/
@[rd_block] def uniswapV2Pair_block_8759_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat ee.block.number) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8759. -/
theorem uniswapV2Pair_block_8759 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8759) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8760) (uniswapV2Pair_block_8759_stack (ee := ee) (R := R)) mem aw rdata σ (k + 1) (C + ((2))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 135 8759 rfl
  have r1 := r0.number d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8759_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8759) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8760) (uniswapV2Pair_block_8759_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_8759 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8760: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8761 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8761`. -/
@[rd_block] def uniswapV2Pair_block_8761_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat ee.block.blockGasLimit) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8761. -/
theorem uniswapV2Pair_block_8761 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8761) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8762) (uniswapV2Pair_block_8761_stack (ee := ee) (R := R)) mem aw rdata σ (k + 1) (C + ((2))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 137 8761 rfl
  have r1 := r0.gaslimit d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8761_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8761) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8762) (uniswapV2Pair_block_8761_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_8761 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8762: unsupported_4e (0x4e). No RD transition is asserted. Summaries resume at pc 8763 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8763`. -/
@[rd_block] def uniswapV2Pair_block_8763_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8763. -/
theorem uniswapV2Pair_block_8763 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8763) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8765) (uniswapV2Pair_block_8763_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 139 8763 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  exact ⟨_, _, r2⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8763_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8763) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8765) (uniswapV2Pair_block_8763_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8763 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8765: unsupported_4c (0x4c). No RD transition is asserted. Summaries resume at pc 8766 from a fresh symbolic RD state. -/

/- Unsupported instruction boundary at pc 8766: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8767 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8767`. -/
@[rd_block] def uniswapV2Pair_block_8767_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 8767. -/
theorem uniswapV2Pair_block_8767 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8767) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8769) (uniswapV2Pair_block_8767_stack (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (memLoad x0 mem) x1) k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 143 8767 rfl
  have r1 := RD.genMload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sstore r1 hperm d1.head (by evm_ov)
  exact ⟨_, _, r2⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8767_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8767) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8769) (uniswapV2Pair_block_8767_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (memLoad x0 mem) x1) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8767 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8769: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8770 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8770`. -/
@[rd_block] def uniswapV2Pair_block_8770_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.block.prevRandao :: R)

/-- Automatically generated RD summary for bytecode block at pc 8770. -/
theorem uniswapV2Pair_block_8770 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8770) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8771) (uniswapV2Pair_block_8770_stack (ee := ee) (R := R)) mem aw rdata σ (k + 1) (C + ((2))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 146 8770 rfl
  have r1 := r0.prevrandao d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8770_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8770) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8771) (uniswapV2Pair_block_8770_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_8770 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8771: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8772 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8772`. -/
@[rd_block] def uniswapV2Pair_block_8772_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8772. -/
theorem uniswapV2Pair_block_8772 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8772) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8773) (uniswapV2Pair_block_8772_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 148 8772 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  exact ⟨_, _, r1⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8772_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8772) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8773) (uniswapV2Pair_block_8772_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8772 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8773: unsupported_59 (0x59). No RD transition is asserted. Summaries resume at pc 8774 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8774`. -/
@[rd_block] def uniswapV2Pair_block_8774_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8774. -/
theorem uniswapV2Pair_block_8774 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8774) R mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8775) (uniswapV2Pair_block_8774_stack (R := R)) mem aw rdata σ (k + 1) (C + ((2))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 150 8774 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8774_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8774) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8775) (uniswapV2Pair_block_8774_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_8774 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 8775: unsupported_4d (0x4d). No RD transition is asserted. Summaries resume at pc 8776 from a fresh symbolic RD state. -/

/- Unsupported instruction boundary at pc 8776: blobhash (0x49). No RD transition is asserted. Summaries resume at pc 8777 from a fresh symbolic RD state. -/

/- Unsupported instruction boundary at pc 8777: unsupported_4e (0x4e). No RD transition is asserted. Summaries resume at pc 8778 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_8778`. -/
@[rd_block] def uniswapV2Pair_block_8778_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (ee.block.prevRandao :: (UInt256.ofNat ee.block.blockGasLimit) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8778. -/
theorem uniswapV2Pair_block_8778 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8778) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8781) (uniswapV2Pair_block_8778_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 8515) rfl).drop 154 8778 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.gaslimit d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.prevrandao d2.head (by evm_ov)
  exact ⟨_, _, r3⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_8778_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8778) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 8781) (uniswapV2Pair_block_8778_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_8778 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end uniswapV2PairBlocks
