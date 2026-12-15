import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.ERC20.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace erc20Blocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `erc20_block_1365_fallthrough`. -/
@[rd_block] def erc20_block_1365_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_1365_fallthrough`. -/
@[rd_block] def erc20_block_1365_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1365. -/
theorem erc20_block_1365_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1435) (erc20_block_1365_fallthrough_stack (x0 := x0) (R := R)) (erc20_block_1365_fallthrough_memory (ee := ee) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1365) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d6.head (by evm_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d8.head (by evm_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 32) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genKeccak256 r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.lt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.iszero d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 1493) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiNT d25.head hcond (by evm_ov)
  exact ⟨_, _, r26⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1365_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1435) (erc20_block_1365_fallthrough_stack (x0 := x0) (R := R)) (erc20_block_1365_fallthrough_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1365_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1435`. -/
@[rd_block] def erc20_block_1435_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 1484) :: R)

/-- Final memory for bytecode block summary `erc20_block_1435`. -/
@[rd_block] def erc20_block_1435_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1435. -/
theorem erc20_block_1435 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1435) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2477) (erc20_block_1435_stack (mem := mem) (R := R)) (erc20_block_1435_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((38) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code (t := 1365) rfl).drop 26 1435 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 4) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1484) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 2477) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2477) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1435_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1435) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2477) (erc20_block_1435_stack (mem := mem) (R := R)) (erc20_block_1435_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1435 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1484. -/
theorem erc20_block_1484 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1484) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1484) rfl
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

/-- Final stack for bytecode block summary `erc20_block_1493`. -/
@[rd_block] def erc20_block_1493_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: x1 :: (UInt256.ofNat 1568) :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) :: x1 :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_1493`. -/
@[rd_block] def erc20_block_1493_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1493. -/
theorem erc20_block_1493 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_1493_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_1493_memory (ee := ee) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1493) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.caller d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d7.head (by evm_ov)
  have d8 := d7.next 21 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genKeccak256 r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  obtain ⟨_, _, r24⟩ := RD.sload r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 1568) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.swap2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (UInt256.ofNat 2552) d27.head (by evm_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jump d28.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl) (by evm_ov)
  exact ⟨_, _, r29⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1493_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_1493_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_1493_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1493 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1568`. -/
@[rd_block] def erc20_block_1568_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x2 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (((sstoreAccountMap ee.codeOwner σ x2 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x6)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: x5 :: (UInt256.ofNat 1650) :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x6)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) :: x5 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `erc20_block_1568`. -/
@[rd_block] def erc20_block_1568_memory {mem : ByteArray} {x6 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x6)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1568. -/
theorem erc20_block_1568 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1568) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2603) (erc20_block_1568_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (erc20_block_1568_memory (mem := mem) (x6 := x6)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1568) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sstore r6 hperm d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d12.head (by evm_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d14.head (by evm_ov)
  have d15 := d14.next 21 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 32) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 32) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genKeccak256 r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push0 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup3 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  obtain ⟨_, _, r31⟩ := RD.sload r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (UInt256.ofNat 1650) d31.head (by evm_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 2603) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jump d35.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2603) rfl rfl) (by evm_ov)
  exact ⟨_, _, r36⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1568_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1568) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2603) (erc20_block_1568_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (erc20_block_1568_memory (mem := mem) (x6 := x6)) aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1568 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1650`. -/
@[rd_block] def erc20_block_1650_stack {ee : ExecutionEnv} {mem : ByteArray} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x5 :: (UInt256.ofNat 1750) :: (UInt256.ofNat 100389287136786176327247604509743168900146139575972864366142685224231313322991) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val)) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x6) :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1650. -/
theorem erc20_block_1650 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1650) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_1650_stack (ee := ee) (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1650) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sstore r6 hperm d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d9.head (by evm_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.caller d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d12.head (by evm_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 100389287136786176327247604509743168900146139575972864366142685224231313322991) (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.dup5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 64) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 1750) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 2073) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl) (by evm_ov)
  exact ⟨_, _, r23⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1650_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1650) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_1650_stack (ee := ee) (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1650 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1750`. -/
@[rd_block] def erc20_block_1750_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1750. -/
theorem erc20_block_1750 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x7 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1750) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x7 (erc20_block_1750_stack (R := R)) mem (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) rdata σ (k + 16) (C + ((45) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) + (375 + 8 * (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat + 3 * 375))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1750) rfl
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
  have r8 := RD.genLog3 r7 d7.head hperm (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.jump d15.head hvalid (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1750_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x7 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1750) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x7 (erc20_block_1750_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1750 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1768`. -/
@[rd_block] def erc20_block_1768_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (x0.toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (x1.toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 (x1.toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_1768`. -/
@[rd_block] def erc20_block_1768_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (x1.toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 (x1.toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1768. -/
theorem erc20_block_1768 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x2 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1768) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x2 (erc20_block_1768_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_1768_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1768) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genKeccak256 r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 32) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 64) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push0 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genKeccak256 r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pop d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.pop d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  obtain ⟨_, _, r25⟩ := RD.sload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.jump d26.head hvalid (by evm_ov)
  exact ⟨_, _, r27⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1768_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x2 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1768) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x2 (erc20_block_1768_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_1768_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1768 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1800. -/
theorem erc20_block_1800 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1800) R mem aw rdata σ k C)
    : RDrev fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1800) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `erc20_block_1804`. -/
@[rd_block] def erc20_block_1804_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1804. -/
theorem erc20_block_1804 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1804) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x1 (erc20_block_1804_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 11) (C + ((33))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1804) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d2.head (by evm_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1804_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1804) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x1 (erc20_block_1804_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1804 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1835`. -/
@[rd_block] def erc20_block_1835_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 1845) :: (⟨0⟩ : UInt256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1835. -/
theorem erc20_block_1835 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1835) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1804) (erc20_block_1835_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((20))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1835) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1845) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1804) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1804) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1835_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1835) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1804) (erc20_block_1835_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1835 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1845`. -/
@[rd_block] def erc20_block_1845_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1845. -/
theorem erc20_block_1845 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x3 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1845) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x3 (erc20_block_1845_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 7) (C + ((22))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1845) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1845_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x3 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1845) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x3 (erc20_block_1845_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1845 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1852`. -/
@[rd_block] def erc20_block_1852_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 1861) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1852. -/
theorem erc20_block_1852 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1852) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1835) (erc20_block_1852_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1852) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1861) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1835) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1835) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1852_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1852) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1835) (erc20_block_1852_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1852 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1861_taken`. -/
@[rd_block] def erc20_block_1861_taken_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1861. -/
theorem erc20_block_1861_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq x1 x0) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1871) (erc20_block_1861_taken_stack (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((20))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1861) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1871) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1871) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1861_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq x1 x0) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1871) (erc20_block_1861_taken_stack (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1861_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1861_fallthrough`. -/
@[rd_block] def erc20_block_1861_fallthrough_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1861. -/
theorem erc20_block_1861_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq x1 x0) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1868) (erc20_block_1861_fallthrough_stack (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((20))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1861) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1871) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1861_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq x1 x0) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1861) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1868) (erc20_block_1861_fallthrough_stack (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1861_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1868. -/
theorem erc20_block_1868 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1868) R mem aw rdata σ k C)
    : RDrev fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code (t := 1861) rfl).drop 5 1868 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `erc20_block_1871`. -/
@[rd_block] def erc20_block_1871_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1871. -/
theorem erc20_block_1871 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1871) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x1 (erc20_block_1871_stack (R := R)) mem aw rdata σ (k + 3) (C + ((11))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1871) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1871_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1871) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x1 (erc20_block_1871_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1871 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1874`. -/
@[rd_block] def erc20_block_1874_stack {ee : ExecutionEnv} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes x0.toNat 32)) :: (UInt256.ofNat 1888) :: (uInt256OfByteArray (ee.calldata.readBytes x0.toNat 32)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1874. -/
theorem erc20_block_1874 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1874) (x0 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1852) (erc20_block_1874_stack (ee := ee) (x0 := x0) (R := R)) mem aw rdata σ (k + 10) (C + ((31))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1874) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1888) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1852) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.ERC20.Bytecode.jumpdest_code (t := 1852) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1874_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1874) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1852) (erc20_block_1874_stack (ee := ee) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1874 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1888`. -/
@[rd_block] def erc20_block_1888_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1888. -/
theorem erc20_block_1888 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x3 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1888) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x3 (erc20_block_1888_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1888) rfl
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
theorem erc20_block_1888_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x3 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1888) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x3 (erc20_block_1888_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1888 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1894`. -/
@[rd_block] def erc20_block_1894_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1894. -/
theorem erc20_block_1894 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1894) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x1 (erc20_block_1894_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 9) (C + ((27))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1894) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1894_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1894) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x1 (erc20_block_1894_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1894 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

end erc20Blocks
