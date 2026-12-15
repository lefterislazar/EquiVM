import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.UniswapV2Pair.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV2PairBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5433`. -/
@[rd_block] def uniswapV2Pair_block_5433_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5433. -/
theorem uniswapV2Pair_block_5433 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x3 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5433) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x3 (uniswapV2Pair_block_5433_stack (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5433) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 12) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5433_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x3 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5433) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x3 (uniswapV2Pair_block_5433_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 1)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_5433 hstack hperm hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5443`. -/
@[rd_block] def uniswapV2Pair_block_5443_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 5) (⟨0⟩ : UInt256)))) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 5443. -/
theorem uniswapV2Pair_block_5443 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x0 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5443) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x0 (uniswapV2Pair_block_5443_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5443) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 5) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5443_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x0 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5443) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x0 (uniswapV2Pair_block_5443_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_5443 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5458`. -/
@[rd_block] def uniswapV2Pair_block_5458_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256)))) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 5458. -/
theorem uniswapV2Pair_block_5458 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x0 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5458) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x0 (uniswapV2Pair_block_5458_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5458) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 7) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5458_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x0 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5458) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x0 (uniswapV2Pair_block_5458_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_5458 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5473. -/
theorem uniswapV2Pair_block_5473_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x3 (UInt256.ofNat ee.block.time))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5473) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5547) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5473) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.timestamp d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 5547) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 5547) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5473_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x3 (UInt256.ofNat ee.block.time))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5473) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5547) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5473_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5473. -/
theorem uniswapV2Pair_block_5473_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x3 (UInt256.ofNat ee.block.time))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5473) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5482) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5473) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.timestamp d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 5547) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5473_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x3 (UInt256.ofNat ee.block.time))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5473) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5482) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5473_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5482. -/
theorem uniswapV2Pair_block_5482 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5482) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5473) rfl).drop 7 5482 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4594637) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.push1 (UInt256.ofNat 229) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 18) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 36) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 1860528883258986746185044576161230704906577) (width := 18) (op := .PUSH18) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 18) rfl
  have r20 := r19.push1 (UInt256.ofNat 114) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 68) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.sub d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 100) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  exact RD.genRev r34 d34.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5547`. -/
@[rd_block] def uniswapV2Pair_block_5547_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 1) :: (UInt256.ofNat 64) :: (UInt256.ofNat 32) :: (UInt256.ofNat 0) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) :: ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 160)) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_5547`. -/
@[rd_block] def uniswapV2Pair_block_5547_memory {mem : ByteArray} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  (x4.toByteArray.write 0 ((UInt256.land x5 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 ((UInt256.ofNat 49955707469362902507454157297736832118868343942642399513960811609542965143241).toByteArray.write 0 ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))).toNat 32) ((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))).toNat 32) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 128)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5547. -/
theorem uniswapV2Pair_block_5547 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 19 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5547) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5655) (uniswapV2Pair_block_5547_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (uniswapV2Pair_block_5547_memory (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6)) (M (M (M (M (M (M (M (M aw (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) + (UInt256.ofNat 1))) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 3) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup10 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 0) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 4) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 64) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup1 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genKeccak256 r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨_, _, r26⟩ := RD.sload r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 1) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.dup1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup3 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  obtain ⟨_, _, r33⟩ := RD.sstore r32 hperm d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup3 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genMload r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.pushConst (UInt256.ofNat 49955707469362902507454157297736832118868343942642399513960811609542965143241) (width := 32) (op := .PUSH32) (by decide) d35.head (by evm_ov)
  have d36 := d35.next (Nat.succ 32) rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup7 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup5 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.swap7 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.swap7 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := RD.genMstore r46 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap6 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup14 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 96) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.dup7 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.add d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := RD.genMstore r53 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 128) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup6 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.dup13 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.swap1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genMstore r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push1 (UInt256.ofNat 160) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.dup6 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.swap6 d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5547_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 19 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5547) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5655) (uniswapV2Pair_block_5547_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (uniswapV2Pair_block_5547_memory (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6)) aw' rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land x6 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) + (UInt256.ofNat 1))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_5547 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5655`. -/
@[rd_block] def uniswapV2Pair_block_5655_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 322) :: x2 :: x3 :: x4 :: x5 :: x1 :: (memLoad x2 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32)) :: x8 :: x9 :: x10 :: x11 :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_5655`. -/
@[rd_block] def uniswapV2Pair_block_5655_memory {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {x3 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x11 : UInt256} : ByteArray :=
  (((UInt256.ofNat 290) + (UInt256.sub x5 (memLoad x2 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32)))).toByteArray.write 0 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32) (memLoad x2 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5655. -/
theorem uniswapV2Pair_block_5655 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5655) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5732) (uniswapV2Pair_block_5655_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (uniswapV2Pair_block_5655_memory (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (x7 := x7) (x11 := x11)) (M (M (M (M (M (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((189) + (memExpansionCost aw x6 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) + (30 + 6 * (((memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw x6 (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) (⟨32⟩ : UInt256)) (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32))) (x5 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x5 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (memLoad x2 ((keccakWord (x3 + (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32))) (memLoad (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)) ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32)).toByteArray.write 0 (x7.toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 6401) (UInt256.ofNat 240)).toByteArray.write 0 ((x5 + (UInt256.ofNat 224)).toByteArray.write 0 (((UInt256.ofNat 192) + (UInt256.sub x5 (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)))).toByteArray.write 0 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32) (memLoad x2 (x11.toByteArray.write 0 (x0.toByteArray.write 0 mem x6.toNat 32) (x5 + (UInt256.ofNat 192)).toNat 32)).toNat 32) x2.toNat 32) (x5 + (UInt256.ofNat 256)).toNat 32) (x5 + (UInt256.ofNat 258)).toNat 32) (x5 + (UInt256.ofNat 290)).toNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 64 5655 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap6 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 192) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup12 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup7 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.sub d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 224) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup6 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genKeccak256 r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (UInt256.ofNat 6401) d31.head (by evm_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.push1 (UInt256.ofNat 240) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.shl d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 256) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.dup7 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push2 (UInt256.ofNat 258) d38.head (by evm_ov)
  have d39 := d38.next 3 rfl
  have r40 := r39.dup6 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.add d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap7 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.swap7 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := RD.genMstore r44 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (UInt256.ofNat 290) d45.head (by evm_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.dup1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup6 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.add d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.swap7 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.swap1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap7 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup1 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := RD.genMload r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup1 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup6 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.sub d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.swap1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.swap7 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.add d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup7 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push2 (UInt256.ofNat 322) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5655_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5655) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5732) (uniswapV2Pair_block_5655_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (uniswapV2Pair_block_5655_memory (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (x7 := x7) (x11 := x11)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5655 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5732`. -/
@[rd_block] def uniswapV2Pair_block_5732_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad x1 (x7.toByteArray.write 0 (x8.toByteArray.write 0 ((UInt256.land x9 (UInt256.ofNat 255)).toByteArray.write 0 ((keccakWord (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)).toByteArray.write 0 ((x4 + (UInt256.ofNat 354)).toByteArray.write 0 (x3.toByteArray.write 0 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32) (x4 + x0).toNat 32) x1.toNat 32) (x4 + (UInt256.ofNat 354)).toNat 32) (x4 + (UInt256.ofNat 386)).toNat 32) (x4 + (UInt256.ofNat 418)).toNat 32) (x4 + (UInt256.ofNat 450)).toNat 32)) :: (UInt256.sub x4 (memLoad x1 (x7.toByteArray.write 0 (x8.toByteArray.write 0 ((UInt256.land x9 (UInt256.ofNat 255)).toByteArray.write 0 ((keccakWord (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)).toByteArray.write 0 ((x4 + (UInt256.ofNat 354)).toByteArray.write 0 (x3.toByteArray.write 0 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32) (x4 + x0).toNat 32) x1.toNat 32) (x4 + (UInt256.ofNat 354)).toNat 32) (x4 + (UInt256.ofNat 386)).toNat 32) (x4 + (UInt256.ofNat 418)).toNat 32) (x4 + (UInt256.ofNat 450)).toNat 32))) :: (UInt256.ofNat 482) :: ((memLoad x1 (x7.toByteArray.write 0 (x8.toByteArray.write 0 ((UInt256.land x9 (UInt256.ofNat 255)).toByteArray.write 0 ((keccakWord (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)).toByteArray.write 0 ((x4 + (UInt256.ofNat 354)).toByteArray.write 0 (x3.toByteArray.write 0 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32) (x4 + x0).toNat 32) x1.toNat 32) (x4 + (UInt256.ofNat 354)).toNat 32) (x4 + (UInt256.ofNat 386)).toNat 32) (x4 + (UInt256.ofNat 418)).toNat 32) (x4 + (UInt256.ofNat 450)).toNat 32)) + (UInt256.lnot (UInt256.ofNat 31))) :: x2 :: (x4 + (UInt256.ofNat 482)) :: x5 :: x3 :: (keccakWord (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) :: x7 :: x8 :: x9 :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_5732`. -/
@[rd_block] def uniswapV2Pair_block_5732_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} : ByteArray :=
  (x7.toByteArray.write 0 (x8.toByteArray.write 0 ((UInt256.land x9 (UInt256.ofNat 255)).toByteArray.write 0 ((keccakWord (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)) ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)).toByteArray.write 0 ((x4 + (UInt256.ofNat 354)).toByteArray.write 0 (x3.toByteArray.write 0 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32) (x4 + x0).toNat 32) x1.toNat 32) (x4 + (UInt256.ofNat 354)).toNat 32) (x4 + (UInt256.ofNat 386)).toNat 32) (x4 + (UInt256.ofNat 418)).toNat 32) (x4 + (UInt256.ofNat 450)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5732. -/
theorem uniswapV2Pair_block_5732 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5732) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5808) (uniswapV2Pair_block_5732_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (uniswapV2Pair_block_5732_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9)) (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 386)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 418)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 450)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((189) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) + (30 + 6 * (((memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32)).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 386)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 386)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 418)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 386)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 418)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 450)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) (x2 + x6) (memLoad x6 ((x4 + x0).toByteArray.write 0 mem x1.toNat 32))) (x4 + x0) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 354)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 386)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 418)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 450)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 128 5732 rfl
  have r1 := r0.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap7 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap7 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap6 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup4 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 354) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.dup5 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup7 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 255) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.dup10 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.and d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push2 (UInt256.ofNat 386) d30.head (by evm_ov)
  have d31 := d30.next 3 rfl
  have r32 := r31.dup6 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 418) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.dup5 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup9 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push2 (UInt256.ofNat 450) d40.head (by evm_ov)
  have d41 := d40.next 3 rfl
  have r42 := r41.dup5 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup8 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := RD.genMload r46 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap2 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap4 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.swap3 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push2 (UInt256.ofNat 482) d50.head (by evm_ov)
  have d51 := d50.next 3 rfl
  have r52 := r51.dup1 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.dup3 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.add d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.swap4 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 31) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.not d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.dup2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.add d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.swap3 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.sub d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.swap1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5732_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5732) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5808) (uniswapV2Pair_block_5732_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (uniswapV2Pair_block_5732_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5732 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5808`. -/
@[rd_block] def uniswapV2Pair_block_5808_stack {g : Sat256} {C : ℕ} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((12)) + 2)).toUInt256) :: x6 :: x0 :: (x2 + x1) :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 5808. -/
theorem uniswapV2Pair_block_5808 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5808) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5813) (uniswapV2Pair_block_5808_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw rdata σ (k + 5) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 192 5808 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup6 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genGas (RD.normalizeCounters (k' := k + 4) (C' := C + ((12))) r4 (by omega) (by omega)) d4.head (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5808_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5808) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5813) (uniswapV2Pair_block_5808_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5808 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 5813: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 5814 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5814_taken`. -/
@[rd_block] def uniswapV2Pair_block_5814_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5814. -/
theorem uniswapV2Pair_block_5814_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5814) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (uniswapV2Pair_block_5814_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 198 5814 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 5830) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 5830) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5814_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5814) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (uniswapV2Pair_block_5814_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5814_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5814_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_5814_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5814. -/
theorem uniswapV2Pair_block_5814_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5814) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5821) (uniswapV2Pair_block_5814_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 198 5814 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 5830) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5814_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5814) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5821) (uniswapV2Pair_block_5814_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5814_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5821. -/
theorem uniswapV2Pair_block_5821 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5821) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5547) rfl).drop 203 5821 rfl
  have r1 := r0.returndatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genReturndatacopy r3 d3.head (by
    have hz : UInt256.ofNat 0 = (⟨0⟩ : UInt256) := by decide
    simpa only [hz] using returnDataCopyFullGuard rdata) (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 0) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  exact RD.genRev r6 d6.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5830_taken`. -/
@[rd_block] def uniswapV2Pair_block_5830_taken_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))))) :: (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5830. -/
theorem uniswapV2Pair_block_5830_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (uniswapV2Pair_block_5830_taken_stack (mem := mem) (R := R)) mem (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) (⟨32⟩ : UInt256)) rdata σ (k + 25) (C + ((76) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5830) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 31) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.not d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 160) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.iszero d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 5884) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiT d24.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 5884) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r25 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5830_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (uniswapV2Pair_block_5830_taken_stack (mem := mem) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5830_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5830_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_5830_fallthrough_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))))) :: (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5830. -/
theorem uniswapV2Pair_block_5830_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5862) (uniswapV2Pair_block_5830_fallthrough_stack (mem := mem) (R := R)) mem (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) (⟨32⟩ : UInt256)) rdata σ (k + 25) (C + ((76) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5830) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 31) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.not d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 160) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.iszero d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 5884) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiNT d24.head hcond (by evm_ov)
  exact RD.normalizeCounters r25 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5830_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (memLoad ((UInt256.lnot (UInt256.ofNat 31)) + (memLoad (UInt256.ofNat 64) mem)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5830) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5862) (uniswapV2Pair_block_5830_fallthrough_stack (mem := mem) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5830_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5862`. -/
@[rd_block] def uniswapV2Pair_block_5862_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.eq (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x1) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x9)) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R)

/-- Automatically generated RD summary for bytecode block at pc 5862. -/
theorem uniswapV2Pair_block_5862 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5862) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (uniswapV2Pair_block_5862_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw rdata σ (k + 16) (C + ((47))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5830) rfl).drop 25 5862 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup9 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 160) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 1) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push1 (UInt256.ofNat 1) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (UInt256.ofNat 160) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.eq d15.head (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5862_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5862) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (uniswapV2Pair_block_5862_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5862 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5884_taken`. -/
@[rd_block] def uniswapV2Pair_block_5884_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5884. -/
theorem uniswapV2Pair_block_5884_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5965) (uniswapV2Pair_block_5884_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5884) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 5965) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 5965) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5884_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5965) (uniswapV2Pair_block_5884_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5884_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5884_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_5884_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5884. -/
theorem uniswapV2Pair_block_5884_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5889) (uniswapV2Pair_block_5884_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5884) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 5965) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5884_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5884) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5889) (uniswapV2Pair_block_5884_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5884_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5889. -/
theorem uniswapV2Pair_block_5889 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5889) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5884) rfl).drop 3 5889 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4594637) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.push1 (UInt256.ofNat 229) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 4) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 28) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 36) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 38641673103035791731704587899846419028922750264491344903186080211751768424448) (width := 32) (op := .PUSH32) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 32) rfl
  have r20 := r19.push1 (UInt256.ofNat 68) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.sub d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 100) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  exact RD.genRev r32 d32.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5965`. -/
@[rd_block] def uniswapV2Pair_block_5965_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (x6 :: x7 :: x8 :: (UInt256.ofNat 5976) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 5965. -/
theorem uniswapV2Pair_block_5965 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5965) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 7412) (uniswapV2Pair_block_5965_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5965) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 5976) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup10 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup10 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup10 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 7412) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 7412) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5965_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5965) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 7412) (uniswapV2Pair_block_5965_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5965 hstack h)
  exact ⟨_, k', C', h'⟩

end uniswapV2PairBlocks
