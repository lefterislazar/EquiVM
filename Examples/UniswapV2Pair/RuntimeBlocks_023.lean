import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.UniswapV2Pair.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV2PairBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5976`. -/
@[rd_block] def uniswapV2Pair_block_5976_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5976. -/
theorem uniswapV2Pair_block_5976 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x9 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5976) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x9 (uniswapV2Pair_block_5976_stack (R := R)) mem aw rdata σ (k + 11) (C + ((27))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5976) rfl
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
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5976_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x9 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5976) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x9 (uniswapV2Pair_block_5976_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_5976 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_5987`. -/
@[rd_block] def uniswapV2Pair_block_5987_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) (x0.toByteArray.write 0 ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) (x1.toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32)).toByteArray.write 0 (x1.toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32)) (⟨0⟩ : UInt256))) :: x2 :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_5987`. -/
@[rd_block] def uniswapV2Pair_block_5987_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) (x1.toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32)).toByteArray.write 0 (x1.toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5987. -/
theorem uniswapV2Pair_block_5987 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x2 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x2 (uniswapV2Pair_block_5987_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (uniswapV2Pair_block_5987_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 5987) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 0) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup5 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  obtain ⟨_, _, r23⟩ := RD.sload r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.jump d24.head hvalid (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_5987_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains x2 = true)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5987) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 x2 (uniswapV2Pair_block_5987_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (uniswapV2Pair_block_5987_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_5987 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6016. -/
theorem uniswapV2Pair_block_6016_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6016) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 12) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 6091) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6091) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6016_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6016_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6016. -/
theorem uniswapV2Pair_block_6016_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6027) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6016) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 12) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.eq d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 6091) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6016_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 12) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6016) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6027) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6016_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6027. -/
theorem uniswapV2Pair_block_6027 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6027) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6016) rfl).drop 7 6027 rfl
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
  have r14 := r13.push1 (UInt256.ofNat 17) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 36) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 7267690950230416977285330377544234619217) (width := 17) (op := .PUSH17) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 17) rfl
  have r20 := r19.push1 (UInt256.ofNat 122) d19.head (by evm_ov)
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

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6091_taken`. -/
@[rd_block] def uniswapV2Pair_block_6091_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))))) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: ((UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32))) + (UInt256.ofNat 36)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 32) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) :: (UInt256.ofNat 1889567281) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))) :: (UInt256.ofNat 6363) :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_6091_taken`. -/
@[rd_block] def uniswapV2Pair_block_6091_taken_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6091. -/
theorem uniswapV2Pair_block_6091_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256))))))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6172) (uniswapV2Pair_block_6091_taken_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (uniswapV2Pair_block_6091_taken_memory (ee := ee) (mem := mem)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6091) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 12) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 6) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push4 (UInt256.ofNat 1889567281) d9.head (by evm_ov)
  have d10 := d9.next 5 rfl
  have r11 := r10.push1 (UInt256.ofNat 224) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shl d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.address d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 4) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 6363) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.swap3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 1) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.push1 (UInt256.ofNat 1) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push1 (UInt256.ofNat 160) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.shl d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.and d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push4 (UInt256.ofNat 1889567281) d30.head (by evm_ov)
  have d31 := d30.next 5 rfl
  have r32 := r31.swap2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 36) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.dup1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap3 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 32) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.swap3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.sub d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup7 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  obtain ⟨_, _, r49⟩ := r48.extcodesize d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.iszero d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.iszero d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 6172) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiT d53.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6172) rfl rfl) (by evm_ov)
  exact ⟨_, _, r54⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6091_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256))))))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6172) (uniswapV2Pair_block_6091_taken_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (uniswapV2Pair_block_6091_taken_memory (ee := ee) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6091_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6091_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6091_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))))) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: ((UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32))) + (UInt256.ofNat 36)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 32) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) :: (UInt256.ofNat 1889567281) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256)))) :: (UInt256.ofNat 6363) :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_6091_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6091_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6091. -/
theorem uniswapV2Pair_block_6091_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256))))))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6168) (uniswapV2Pair_block_6091_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (uniswapV2Pair_block_6091_fallthrough_memory (ee := ee) (mem := mem)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6091) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 12) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 6) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push4 (UInt256.ofNat 1889567281) d9.head (by evm_ov)
  have d10 := d9.next 5 rfl
  have r11 := r10.push1 (UInt256.ofNat 224) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shl d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.address d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 4) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 6363) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.swap3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 1) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.push1 (UInt256.ofNat 1) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.push1 (UInt256.ofNat 160) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.shl d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.and d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push4 (UInt256.ofNat 1889567281) d30.head (by evm_ov)
  have d31 := d30.next 5 rfl
  have r32 := r31.swap2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 36) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.dup1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap3 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 32) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.swap3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.sub d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup7 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  obtain ⟨_, _, r49⟩ := r48.extcodesize d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.iszero d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.iszero d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 6172) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiNT d53.head hcond (by evm_ov)
  exact ⟨_, _, r54⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6091_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 6) (⟨0⟩ : UInt256))))))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6091) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6168) (uniswapV2Pair_block_6091_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (R := R)) (uniswapV2Pair_block_6091_fallthrough_memory (ee := ee) (mem := mem)) aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 12) (UInt256.ofNat 0)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6091_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6168. -/
theorem uniswapV2Pair_block_6168 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6168) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6091) rfl).drop 54 6168 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6172`. -/
@[rd_block] def uniswapV2Pair_block_6172_stack {g : Sat256} {C : ℕ} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((3)) + 2)).toUInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6172. -/
theorem uniswapV2Pair_block_6172 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6172) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6175) (uniswapV2Pair_block_6172_stack (g := g) (C := C) (R := R)) mem aw rdata σ (k + 3) (C + ((5))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6172) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genGas (RD.normalizeCounters (k' := k + 2) (C' := C + ((3))) r2 (by omega) (by omega)) d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6172_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6172) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6175) (uniswapV2Pair_block_6172_stack (g := g) (C := C) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6172 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 6175: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 6176 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6176_taken`. -/
@[rd_block] def uniswapV2Pair_block_6176_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6176. -/
theorem uniswapV2Pair_block_6176_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6176) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (uniswapV2Pair_block_6176_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6172) rfl).drop 4 6176 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 6192) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6192) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6176_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6176) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (uniswapV2Pair_block_6176_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6176_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6176_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6176_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6176. -/
theorem uniswapV2Pair_block_6176_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6176) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6183) (uniswapV2Pair_block_6176_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6172) rfl).drop 4 6176 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 6192) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6176_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6176) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6183) (uniswapV2Pair_block_6176_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6176_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6183. -/
theorem uniswapV2Pair_block_6183 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6183) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6172) rfl).drop 9 6183 rfl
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

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6192_taken`. -/
@[rd_block] def uniswapV2Pair_block_6192_taken_stack {mem : ByteArray} {rdata : ByteArray} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat rdata.size) :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6192. -/
theorem uniswapV2Pair_block_6192_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.ofNat rdata.size) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (uniswapV2Pair_block_6192_taken_stack (mem := mem) (rdata := rdata) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 14) (C + ((42) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6192) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.returndatasize d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 6214) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6214) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6192_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.ofNat rdata.size) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (uniswapV2Pair_block_6192_taken_stack (mem := mem) (rdata := rdata) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6192_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6192_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6192_fallthrough_stack {mem : ByteArray} {rdata : ByteArray} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat rdata.size) :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6192. -/
theorem uniswapV2Pair_block_6192_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.ofNat rdata.size) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6210) (uniswapV2Pair_block_6192_fallthrough_stack (mem := mem) (rdata := rdata) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 14) (C + ((42) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6192) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.returndatasize d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 6214) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6192_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (UInt256.ofNat rdata.size) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6192) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6210) (uniswapV2Pair_block_6192_fallthrough_stack (mem := mem) (rdata := rdata) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6192_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6210. -/
theorem uniswapV2Pair_block_6210 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6210) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6192) rfl).drop 14 6210 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6214_taken`. -/
@[rd_block] def uniswapV2Pair_block_6214_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))))) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: ((UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32))) + (UInt256.ofNat 36)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 32) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) :: (UInt256.ofNat 1889567281) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (memLoad x1 mem) :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_6214_taken`. -/
@[rd_block] def uniswapV2Pair_block_6214_taken_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6214. -/
theorem uniswapV2Pair_block_6214_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6291) (uniswapV2Pair_block_6214_taken_stack (ee := ee) (mem := mem) (σ := σ) (x1 := x1) (R := R)) (uniswapV2Pair_block_6214_taken_memory (ee := ee) (mem := mem)) (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6214) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 7) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push4 (UInt256.ofNat 1889567281) d8.head (by evm_ov)
  have d9 := d8.next 5 rfl
  have r10 := r9.push1 (UInt256.ofNat 224) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.address d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 4) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 1) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push1 (UInt256.ofNat 1) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push1 (UInt256.ofNat 160) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.shl d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.sub d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push4 (UInt256.ofNat 1889567281) d29.head (by evm_ov)
  have d30 := d29.next 5 rfl
  have r31 := r30.swap2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 36) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup3 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.add d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.swap3 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 32) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.swap3 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.sub d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup7 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  obtain ⟨_, _, r49⟩ := r48.extcodesize d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.iszero d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.iszero d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 6291) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiT d53.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6291) rfl rfl) (by evm_ov)
  exact ⟨_, _, r54⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6214_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6291) (uniswapV2Pair_block_6214_taken_stack (ee := ee) (mem := mem) (σ := σ) (x1 := x1) (R := R)) (uniswapV2Pair_block_6214_taken_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6214_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6214_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6214_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))))) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: ((UInt256.sub (memLoad (UInt256.ofNat 64) mem) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32))) + (UInt256.ofNat 36)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 32) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) :: (UInt256.ofNat 1889567281) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (memLoad x1 mem) :: R)

/-- Final memory for bytecode block summary `uniswapV2Pair_block_6214_fallthrough`. -/
@[rd_block] def uniswapV2Pair_block_6214_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6214. -/
theorem uniswapV2Pair_block_6214_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6287) (uniswapV2Pair_block_6214_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x1 := x1) (R := R)) (uniswapV2Pair_block_6214_fallthrough_memory (ee := ee) (mem := mem)) (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6214) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 7) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push4 (UInt256.ofNat 1889567281) d8.head (by evm_ov)
  have d9 := d8.next 5 rfl
  have r10 := r9.push1 (UInt256.ofNat 224) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.address d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 4) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 1) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push1 (UInt256.ofNat 1) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push1 (UInt256.ofNat 160) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.shl d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.sub d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push4 (UInt256.ofNat 1889567281) d29.head (by evm_ov)
  have d30 := d29.next 5 rfl
  have r31 := r30.swap2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 36) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup3 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.add d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.swap3 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 32) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.swap3 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.swap1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.sub d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup7 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  obtain ⟨_, _, r49⟩ := r48.extcodesize d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.iszero d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.iszero d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 6291) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.jumpiNT d53.head hcond (by evm_ov)
  exact ⟨_, _, r54⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6214_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (extCodeSizeWord σ (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 7) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))))) = (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6214) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6287) (uniswapV2Pair_block_6214_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x1 := x1) (R := R)) (uniswapV2Pair_block_6214_fallthrough_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := uniswapV2Pair_block_6214_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6287. -/
theorem uniswapV2Pair_block_6287 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6287) R mem aw rdata σ k C)
    : RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6214) rfl).drop 54 6287 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6291`. -/
@[rd_block] def uniswapV2Pair_block_6291_stack {g : Sat256} {C : ℕ} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((3)) + 2)).toUInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6291. -/
theorem uniswapV2Pair_block_6291 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6291) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6294) (uniswapV2Pair_block_6291_stack (g := g) (C := C) (R := R)) mem aw rdata σ (k + 3) (C + ((5))) := by
  let r0 := h
  have d0 := Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6291) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genGas (RD.normalizeCounters (k' := k + 2) (C' := C + ((3))) r2 (by omega) (by omega)) d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6291_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6291) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6294) (uniswapV2Pair_block_6291_stack (g := g) (C := C) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6291 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 6294: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 6295 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `uniswapV2Pair_block_6295_taken`. -/
@[rd_block] def uniswapV2Pair_block_6295_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6295. -/
theorem uniswapV2Pair_block_6295_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6295) (x0 :: R) mem aw rdata σ k C)
    : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6311) (uniswapV2Pair_block_6295_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Examples.UniswapV2Pair.Bytecode.decodes_code (t := 6291) rfl).drop 4 6295 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 6311) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.UniswapV2Pair.Bytecode.jumpdest_code (t := 6311) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV2Pair_block_6295_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6295) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 6311) (uniswapV2Pair_block_6295_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV2Pair_block_6295_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

end uniswapV2PairBlocks
