import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.ERC20.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace erc20Blocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 361. -/
theorem erc20_block_361 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 361) (x0 :: R) mem aw rdata σ k C)
    : RDret fork erc20Bytecode g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 361) rfl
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

/-- Final stack for bytecode block summary `erc20_block_370`. -/
@[rd_block] def erc20_block_370_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x1)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) :: x0 :: (UInt256.ofNat 589) :: (UInt256.ofNat 63486140976153616755203102783360879283472101686154884697241723088393386309925) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val)) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x1) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_370`. -/
@[rd_block] def erc20_block_370_memory {ee : ExecutionEnv} {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x1)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem erc20_block_370 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_370_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_370_memory (ee := ee) (mem := mem) (x1 := x1)) (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x1)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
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
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d25.head (by evm_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 32) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genKeccak256 r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  obtain ⟨_, _, r41⟩ := RD.sstore r40 hperm d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.pop d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d43.head (by evm_ov)
  have d44 := d43.next 21 rfl
  have r45 := r44.and d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.caller d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d46.head (by evm_ov)
  have d47 := d46.next 21 rfl
  have r48 := r47.and d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.pushConst (UInt256.ofNat 63486140976153616755203102783360879283472101686154884697241723088393386309925) (width := 32) (op := .PUSH32) (by decide) d48.head (by evm_ov)
  have d49 := d48.next (Nat.succ 32) rfl
  have r50 := r49.dup5 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 64) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := RD.genMload r51 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push2 (UInt256.ofNat 589) d52.head (by evm_ov)
  have d53 := d52.next 3 rfl
  have r54 := r53.swap2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.swap1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (UInt256.ofNat 2073) d55.head (by evm_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.jump d56.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2073) rfl rfl) (by evm_ov)
  exact ⟨_, _, r57⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_370_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_370_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_370_memory (ee := ee) (mem := mem) (x1 := x1)) aw' rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x1)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_370 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_589`. -/
@[rd_block] def erc20_block_589_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 589. -/
theorem erc20_block_589 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x7 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 589) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x7 (erc20_block_589_stack (R := R)) mem (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) rdata σ (k + 16) (C + ((45) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) + (375 + 8 * (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat + 3 * 375))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 589) rfl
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
theorem erc20_block_589_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x7 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 589) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x7 (erc20_block_589_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_589 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_607`. -/
@[rd_block] def erc20_block_607_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 607. -/
theorem erc20_block_607 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x0 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 607) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x0 (erc20_block_607_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 607) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid (by evm_ov)
  exact ⟨_, _, r5⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_607_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x0 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 607) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x0 (erc20_block_607_stack (ee := ee) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_607 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_613_taken`. -/
@[rd_block] def erc20_block_613_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_613_taken`. -/
@[rd_block] def erc20_block_613_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x2 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 613. -/
theorem erc20_block_613_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (erc20_block_613_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_613_taken_memory (ee := ee) (mem := mem) (x2 := x2)) (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 613) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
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
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.caller d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d25.head (by evm_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 32) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genKeccak256 r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  obtain ⟨_, _, r39⟩ := RD.sload r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.pop d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup2 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.lt d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.iszero d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (UInt256.ofNat 805) d45.head (by evm_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.jumpiT d46.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 805) rfl rfl) (by evm_ov)
  exact ⟨_, _, r47⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_613_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (erc20_block_613_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_613_taken_memory (ee := ee) (mem := mem) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_613_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_613_fallthrough`. -/
@[rd_block] def erc20_block_613_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `erc20_block_613_fallthrough`. -/
@[rd_block] def erc20_block_613_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x2 : UInt256} : ByteArray :=
  ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 613. -/
theorem erc20_block_613_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 747) (erc20_block_613_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_613_fallthrough_memory (ee := ee) (mem := mem) (x2 := x2)) (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 613) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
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
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.caller d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d25.head (by evm_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 32) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genKeccak256 r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  obtain ⟨_, _, r39⟩ := RD.sload r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.pop d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup2 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.lt d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.iszero d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (UInt256.ofNat 805) d45.head (by evm_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.jumpiNT d46.head hcond (by evm_ov)
  exact ⟨_, _, r47⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_613_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x2)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 613) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 747) (erc20_block_613_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (erc20_block_613_fallthrough_memory (ee := ee) (mem := mem) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_613_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_747`. -/
@[rd_block] def erc20_block_747_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 796) :: R)

/-- Final memory for bytecode block summary `erc20_block_747`. -/
@[rd_block] def erc20_block_747_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 747. -/
theorem erc20_block_747 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 747) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2373) (erc20_block_747_stack (mem := mem) (R := R)) (erc20_block_747_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((38) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code (t := 613) rfl).drop 47 747 rfl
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
  have r8 := r7.push2 (UInt256.ofNat 796) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 2373) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2373) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_747_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 747) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2373) (erc20_block_747_stack (mem := mem) (R := R)) (erc20_block_747_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_747 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 796. -/
theorem erc20_block_796 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 796) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 796) rfl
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

/-- Final memory for bytecode block summary `erc20_block_805_taken`. -/
@[rd_block] def erc20_block_805_taken_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem erc20_block_805_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 932) (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_taken_memory (mem := mem) (x4 := x4)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 805) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup8 d4.head (by evm_ov)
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
  obtain ⟨_, _, r21⟩ := RD.sload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.iszero d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 932) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiT d24.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 932) rfl rfl) (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_805_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 932) (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_taken_memory (mem := mem) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_805_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `erc20_block_805_fallthrough`. -/
@[rd_block] def erc20_block_805_fallthrough_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 805. -/
theorem erc20_block_805_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x2)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 874) (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_fallthrough_memory (mem := mem) (x4 := x4)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 805) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup8 d4.head (by evm_ov)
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
  obtain ⟨_, _, r21⟩ := RD.sload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.iszero d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 932) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiNT d24.head hcond (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_805_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x4)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x2)) = (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 805) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 874) (x0 :: x1 :: x2 :: x3 :: x4 :: R) (erc20_block_805_fallthrough_memory (mem := mem) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_805_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_874`. -/
@[rd_block] def erc20_block_874_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 923) :: R)

/-- Final memory for bytecode block summary `erc20_block_874`. -/
@[rd_block] def erc20_block_874_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 874. -/
theorem erc20_block_874 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 874) R mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2477) (erc20_block_874_stack (mem := mem) (R := R)) (erc20_block_874_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((38) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code (t := 805) rfl).drop 25 874 rfl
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
  have r8 := r7.push2 (UInt256.ofNat 923) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 2477) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2477) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_874_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 874) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2477) (erc20_block_874_stack (mem := mem) (R := R)) (erc20_block_874_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_874 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 923. -/
theorem erc20_block_923 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 923) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 923) rfl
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

/-- Final stack for bytecode block summary `erc20_block_932`. -/
@[rd_block] def erc20_block_932_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x2 :: (UInt256.ofNat 944) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 932. -/
theorem erc20_block_932 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 932) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_932_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 8) (C + ((27))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 932) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 944) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 2552) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_932_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 932) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_932_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_932 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_944`. -/
@[rd_block] def erc20_block_944_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1143) :: ((sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: x3 :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) :: x3 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `erc20_block_944`. -/
@[rd_block] def erc20_block_944_memory {ee : ExecutionEnv} {mem : ByteArray} {x5 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 944. -/
theorem erc20_block_944 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 944) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1137) (erc20_block_944_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (erc20_block_944_memory (ee := ee) (mem := mem) (x5 := x5)) (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 944) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup8 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d6.head (by evm_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 32) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push0 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genKeccak256 r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.caller d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d21.head (by evm_ov)
  have d22 := d21.next 21 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 32) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup2 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 32) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push0 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genKeccak256 r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap1 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  obtain ⟨_, _, r39⟩ := RD.sstore r38 hperm d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.pop d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push0 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push0 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup8 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d44.head (by evm_ov)
  have d45 := d44.next 21 rfl
  have r46 := r45.and d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d46.head (by evm_ov)
  have d47 := d46.next 21 rfl
  have r48 := r47.and d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genMstore r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 32) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap1 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup2 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := RD.genMstore r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push1 (UInt256.ofNat 32) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genKeccak256 r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push0 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup3 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup3 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  obtain ⟨_, _, r63⟩ := RD.sload r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push2 (UInt256.ofNat 1143) d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_944_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 944) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1137) (erc20_block_944_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (erc20_block_944_memory (ee := ee) (mem := mem) (x5 := x5)) aw' rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x5)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32) (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_944 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1137`. -/
@[rd_block] def erc20_block_1137_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x2 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1137. -/
theorem erc20_block_1137 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1137) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_1137_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 4) (C + ((17))) := by
  let r0 := h
  have d0 := (Examples.ERC20.Bytecode.decodes_code (t := 944) rfl).drop 64 1137 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 2552) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.ERC20.Bytecode.jumpdest_code (t := 2552) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1137_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1137) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2552) (erc20_block_1137_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1137 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1143`. -/
@[rd_block] def erc20_block_1143_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x2 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  (((sstoreAccountMap ee.codeOwner σ x2 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x7)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) :: x6 :: (UInt256.ofNat 1225) :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x7)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) :: x6 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `erc20_block_1143`. -/
@[rd_block] def erc20_block_1143_memory {mem : ByteArray} {x7 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x7)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1143. -/
theorem erc20_block_1143 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1143) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2603) (erc20_block_1143_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (erc20_block_1143_memory (mem := mem) (x7 := x7)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1143) rfl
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
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup7 d11.head (by evm_ov)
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
  have r32 := r31.push2 (UInt256.ofNat 1225) d31.head (by evm_ov)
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
theorem erc20_block_1143_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1143) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2603) (erc20_block_1143_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (erc20_block_1143_memory (mem := mem) (x7 := x7)) aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1143 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1225`. -/
@[rd_block] def erc20_block_1225_stack {mem : ByteArray} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x6 :: (UInt256.ofNat 1325) :: (UInt256.ofNat 100389287136786176327247604509743168900146139575972864366142685224231313322991) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x8) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) x7) :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1225. -/
theorem erc20_block_1225 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1225) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_1225_stack (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1225) rfl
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
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d9.head (by evm_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d12.head (by evm_ov)
  have d13 := d12.next 21 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 100389287136786176327247604509743168900146139575972864366142685224231313322991) (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.dup6 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 64) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 1325) d18.head (by evm_ov)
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
theorem erc20_block_1225_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1225) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 2073) (erc20_block_1225_stack (mem := mem) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1225 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1325`. -/
@[rd_block] def erc20_block_1325_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1325. -/
theorem erc20_block_1325 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x9 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1325) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork erc20Bytecode ee g s0 x9 (erc20_block_1325_stack (R := R)) mem (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) rdata σ (k + 18) (C + ((49) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem))) + (375 + 8 * (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat + 3 * 375))) := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1325) rfl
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
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.pop d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1325_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J erc20Bytecode 0).contains x9 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1325) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x9 (erc20_block_1325_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (erc20_block_1325 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1345`. -/
@[rd_block] def erc20_block_1345_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (x0.toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) :: x1 :: R)

/-- Final memory for bytecode block summary `erc20_block_1345`. -/
@[rd_block] def erc20_block_1345_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1345. -/
theorem erc20_block_1345 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1345) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x1 (erc20_block_1345_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_1345_memory (mem := mem) (x0 := x0)) (M (M (M aw (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 1345) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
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
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1345_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J erc20Bytecode 0).contains x1 = true)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1345) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 x1 (erc20_block_1345_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (erc20_block_1345_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1345 hstack hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `erc20_block_1365_taken`. -/
@[rd_block] def erc20_block_1365_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: R)

/-- Final memory for bytecode block summary `erc20_block_1365_taken`. -/
@[rd_block] def erc20_block_1365_taken_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1365. -/
theorem erc20_block_1365_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1493) (erc20_block_1365_taken_stack (x0 := x0) (R := R)) (erc20_block_1365_taken_memory (ee := ee) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)))) rdata σ k' C' := by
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
  have r26 := r25.jumpiT d25.head hcond (Examples.ERC20.Bytecode.jumpdest_code (t := 1493) rfl rfl) (by evm_ov)
  exact ⟨_, _, r26⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem erc20_block_1365_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) ((UInt256.ofNat 32) + ((UInt256.ofNat 32) + (⟨0⟩ : UInt256))) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (UInt256.ofNat ee.source.val))).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) ((UInt256.ofNat 32) + (⟨0⟩ : UInt256)).toNat 32)) (⟨0⟩ : UInt256))) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1365) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork erc20Bytecode ee g s0 (UInt256.ofNat 1493) (erc20_block_1365_taken_stack (x0 := x0) (R := R)) (erc20_block_1365_taken_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := erc20_block_1365_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end erc20Blocks
