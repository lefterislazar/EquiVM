import Reasoning.Reach
import Reasoning.BlockDefs
import Reasoning.Initcode
import Examples.VyperERC20.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vyperERC20CreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left vyperERC20CreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperERC20Creation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 103) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 103) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Examples.VyperERC20.CreationBytecode.jumpdest_code tail (t := 103) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20Creation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 103) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20Creation_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperERC20Creation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 5) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 103) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperERC20Creation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 5) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperERC20Creation_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 5. -/
theorem vyperERC20Creation_block_5 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 5) R mem aw rdata σ k C)
    : RDret fork (vyperERC20CreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (memLoad (⟨0⟩ : UInt256) ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))) (UInt256.ofNat 2) (memLoad (⟨0⟩ : UInt256) ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))) (((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 107).toNat ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((vyperERC20CreationBytecode ++ tail).write (UInt256.ofNat 926).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 0).toNat (UInt256.ofNat 819).toNat).readWithPadding (UInt256.ofNat 0).toNat (UInt256.ofNat 819).toNat) := by
  let r0 := h
  have d0 := (Examples.VyperERC20.CreationBytecode.decodes_code tail (t := 0) rfl).drop 3 5 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (UInt256.ofNat 926) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.caller d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 64) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genKeccak256 r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sstore r15 hperm d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push2 (UInt256.ofNat 926) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genCodecopy r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 2) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  obtain ⟨_, _, r24⟩ := RD.sstore r23 hperm d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.caller d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.pushConst (UInt256.ofNat 100389287136786176327247604509743168900146139575972864366142685224231313322991) (width := 32) (op := .PUSH32) (by decide) d26.head (by evm_ov)
  have d27 := d26.next (Nat.succ 32) rfl
  have r28 := r27.push1 (UInt256.ofNat 32) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push2 (UInt256.ofNat 926) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.push1 (UInt256.ofNat 64) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := RD.genCodecopy r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 32) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.push1 (UInt256.ofNat 64) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := RD.genLog3 r33 d33.head hperm (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 819) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.push2 (UInt256.ofNat 107) d35.head (by evm_ov)
  have d36 := d35.next 3 rfl
  have r37 := r36.push2 (UInt256.ofNat 0) d36.head (by evm_ov)
  have d37 := d36.next 3 rfl
  have r38 := RD.genCodecopy r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push2 (UInt256.ofNat 819) d38.head (by evm_ov)
  have d39 := d38.next 3 rfl
  have r40 := r39.push2 (UInt256.ofNat 0) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  exact RD.genRet r40 d40.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 103. -/
theorem vyperERC20Creation_block_103 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (vyperERC20CreationBytecode ++ tail) ee g s0 (UInt256.ofNat 103) R mem aw rdata σ k C)
    : RDrev fork (vyperERC20CreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Examples.VyperERC20.CreationBytecode.decodes_code tail (t := 103) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

end vyperERC20CreationBlocks
