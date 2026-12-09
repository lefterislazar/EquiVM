import Reasoning.Reach
import Benchmarks.LeanXMSS.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace leanXmssVerifierBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem leanXmssVerifier_block_0_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 1966) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1966) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.xor d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 698) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 698) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_0_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 1966) (UInt256.ofNat ee.calldata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem leanXmssVerifier_block_0_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 1966) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 9) R mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl
  have r1 := r0.calldatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1966) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.xor d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 698) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_0_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 1966) (UInt256.ofNat ee.calldata.size)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 9) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_9`. -/
def leanXmssVerifier_block_9_stack {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) ((UInt256.shiftLeft (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 24))))) (UInt256.ofNat 224)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (UInt256.ofNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 76).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 114).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 82).toNat 32) (UInt256.ofNat 118).toNat 32)) :: (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 24))))) :: (UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112)) :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_9`. -/
def leanXmssVerifier_block_9_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 24))))) (UInt256.ofNat 224)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (UInt256.ofNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 76).toNat 32)).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 224)).toByteArray.write 0 mem (UInt256.ofNat 114).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 18).toNat 32) (UInt256.ofNat 36).toNat 32) (UInt256.ofNat 54).toNat 32) (UInt256.ofNat 82).toNat 32) (UInt256.ofNat 118).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 9. -/
theorem leanXmssVerifier_block_9 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 9) R mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (leanXmssVerifier_block_9_stack (ee := ee) (mem := mem) (R := R)) (leanXmssVerifier_block_9_memory (ee := ee) (mem := mem)) (M (M (M (M (M (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)) (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) rdata σ (k + 64) (C + ((185) + (memExpansionCost aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)) (UInt256.ofNat 118) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 114) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 18) (⟨32⟩ : UInt256)) (UInt256.ofNat 36) (⟨32⟩ : UInt256)) (UInt256.ofNat 54) (⟨32⟩ : UInt256)) (UInt256.ofNat 82) (⟨32⟩ : UInt256)) (UInt256.ofNat 118) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 122)) + (30 + 6 * (((UInt256.ofNat 122).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl).drop 5 9 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 68) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 224) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shr d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 224) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 114) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 76) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.calldataload d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push0 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 4) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.calldataload d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 112) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.shl d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 18) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.calldataload d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 36) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pushConst (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (width := 27) (op := .PUSH27) (by decide) d25.head (by evm_ov)
  have d26 := d25.next (Nat.succ 27) rfl
  have r27 := r26.push1 (UInt256.ofNat 32) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.shl d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 54) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := RD.genMstore r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 82) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := RD.genMstore r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 72) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.calldataload d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 3) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.byte d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 24) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.shl d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup2 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 2) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.byte d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 16) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.shl d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.or d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 1) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.byte d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 8) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.shl d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.or d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap1 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push0 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.byte d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.or d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push1 (UInt256.ofNat 224) d57.head (by evm_ov)
  have d58 := d57.next 2 rfl
  have r59 := r58.shl d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 118) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := RD.genMstore r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 122) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push0 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genKeccak256 r63 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_9_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 9) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (leanXmssVerifier_block_9_stack (ee := ee) (mem := mem) (R := R)) (leanXmssVerifier_block_9_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_9 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 123. -/
theorem leanXmssVerifier_block_123_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) (x0 :: R) mem aw rdata σ (k + 26) (C + ((87))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl).drop 69 123 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 112) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shr d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4460149039706124628307143654529672301196083) (width := 18) (op := .PUSH18) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 18) rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 2) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 4) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d16.head (by evm_ov)
  have d17 := d16.next (Nat.succ 18) rfl
  have r18 := r17.and d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 87453902739335777025630267735875927474433) (width := 18) (op := .PUSH18) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 18) rfl
  have r20 := r19.mul d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 14) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.byte d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 147) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.xor d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 698) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiT d25.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 698) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r26 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_123_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 698) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_123_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 123. -/
theorem leanXmssVerifier_block_123_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 210) (x0 :: R) mem aw rdata σ (k + 26) (C + ((87))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl).drop 69 123 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 112) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shr d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 4460149039706124628307143654529672301196083) (width := 18) (op := .PUSH18) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 18) rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 2) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shr d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 4) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.pushConst (UInt256.ofNat 1311808541090036655384454016038138912116495) (width := 18) (op := .PUSH18) (by decide) d16.head (by evm_ov)
  have d17 := d16.next (Nat.succ 18) rfl
  have r18 := r17.and d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pushConst (UInt256.ofNat 87453902739335777025630267735875927474433) (width := 18) (op := .PUSH18) (by decide) d18.head (by evm_ov)
  have d19 := d18.next (Nat.succ 18) rfl
  have r20 := r19.mul d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 14) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.byte d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 147) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.xor d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 698) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiNT d25.head hcond (by evm_ov)
  exact RD.normalizeCounters r26 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_123_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.ofNat 147) (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight x0 (UInt256.ofNat 112)) (UInt256.ofNat 2))))))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 210) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_123_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_210`. -/
def leanXmssVerifier_block_210_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_210`. -/
def leanXmssVerifier_block_210_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.lor (UInt256.ofNat 4294967296) (UInt256.lor x1 x2)).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 192)).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2) (UInt256.ofNat 192)).toByteArray.write 0 ((UInt256.lor x1 x2).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 80).toNat 32) (UInt256.ofNat 112).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 240).toNat 32) (UInt256.ofNat 272).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 210. -/
theorem leanXmssVerifier_block_210 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (leanXmssVerifier_block_210_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_210_memory (mem := mem) (x1 := x1) (x2 := x2)) (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) (UInt256.ofNat 272) (⟨32⟩ : UInt256)) rdata σ (k + 34) (C + ((97) + (memExpansionCost aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 80) (⟨32⟩ : UInt256)) (UInt256.ofNat 112) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 240) (⟨32⟩ : UInt256)) (UInt256.ofNat 272) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 0) rfl).drop 95 210 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.or d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 2) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 192) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shl d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 80) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (UInt256.ofNat 192) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shl d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 112) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 160) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push0 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 192) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pushConst (UInt256.ofNat 4294967296) (width := 5) (op := .PUSH5) (by decide) d25.head (by evm_ov)
  have d26 := d25.next (Nat.succ 5) rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 240) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push0 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push2 (UInt256.ofNat 272) d30.head (by evm_ov)
  have d31 := d30.next 3 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push0 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push0 d33.head (by evm_ov)
  exact RD.normalizeCounters r34 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_210_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (leanXmssVerifier_block_210_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (leanXmssVerifier_block_210_memory (mem := mem) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_210 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_261_taken`. -/
def leanXmssVerifier_block_261_taken_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 94) + x1).toNat 32)) :: x0 :: (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) :: (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1))) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 261. -/
theorem leanXmssVerifier_block_261_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (leanXmssVerifier_block_261_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 21) (C + ((68))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.byte d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 94) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.calldataload d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup4 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 341) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 341) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_261_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (leanXmssVerifier_block_261_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_261_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_261_fallthrough`. -/
def leanXmssVerifier_block_261_fallthrough_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 94) + x1).toNat 32)) :: x0 :: (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) :: (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1))) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 261. -/
theorem leanXmssVerifier_block_261_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (leanXmssVerifier_block_261_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 21) (C + ((68))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 2) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.byte d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shr d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 94) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.calldataload d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup4 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 341) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_261_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) (UInt256.land (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.shiftRight (UInt256.byteAt (UInt256.shiftRight x0 (UInt256.ofNat 2)) x2) (UInt256.ofNat 1)))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (leanXmssVerifier_block_261_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_261_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 288. -/
theorem leanXmssVerifier_block_288_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl).drop 21 288 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 329) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 329) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_288_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_288_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 288. -/
theorem leanXmssVerifier_block_288_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl).drop 21 288 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 329) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_288_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 128) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 288) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_288_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 296. -/
theorem leanXmssVerifier_block_296_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl).drop 26 296 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 316) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 316) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_296_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_296_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 296. -/
theorem leanXmssVerifier_block_296_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 304) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl).drop 26 296 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 316) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_296_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 64) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 296) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 304) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_296_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_304`. -/
def leanXmssVerifier_block_304_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 160) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_304`. -/
def leanXmssVerifier_block_304_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 200).toNat 32) (UInt256.ofNat 195).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 304. -/
theorem leanXmssVerifier_block_304 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 304) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (leanXmssVerifier_block_304_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_304_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) rdata σ (k + 8) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 200) (⟨32⟩ : UInt256)) (UInt256.ofNat 195) (⟨1⟩ : UInt256)) (UInt256.ofNat 160) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 261) rfl).drop 31 304 rfl
  have r1 := r0.push1 (UInt256.ofNat 200) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 195) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore8 r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 58) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_304_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 304) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (leanXmssVerifier_block_304_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_304_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_304 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_316`. -/
def leanXmssVerifier_block_316_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (UInt256.ofNat 80) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_316`. -/
def leanXmssVerifier_block_316_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 120).toNat 32) (UInt256.ofNat 115).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 316. -/
theorem leanXmssVerifier_block_316 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (leanXmssVerifier_block_316_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_316_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((22) + (memExpansionCost aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 120) (⟨32⟩ : UInt256)) (UInt256.ofNat 115) (⟨1⟩ : UInt256)) (UInt256.ofNat 80) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 316) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 120) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 115) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 80) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_316_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 316) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (leanXmssVerifier_block_316_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_316_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_316 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_329`. -/
def leanXmssVerifier_block_329_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 58) ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)) :: x1 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_329`. -/
def leanXmssVerifier_block_329_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((⟨#[UInt8.ofNat x1.toNat]⟩ : ByteArray).write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 40).toNat 32) (UInt256.ofNat 35).toNat 1)

/-- Automatically generated RD summary for bytecode block at pc 329. -/
theorem leanXmssVerifier_block_329 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (leanXmssVerifier_block_329_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_329_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) rdata σ (k + 9) (C + ((21) + (memExpansionCost aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 40) (⟨32⟩ : UInt256)) (UInt256.ofNat 35) (⟨1⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 58)) + (30 + 6 * (((UInt256.ofNat 58).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 329) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 40) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 35) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore8 r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 58) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genKeccak256 r8 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_329_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 329) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (leanXmssVerifier_block_329_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (leanXmssVerifier_block_329_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_329 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_341_taken`. -/
def leanXmssVerifier_block_341_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 112) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_341_taken`. -/
def leanXmssVerifier_block_341_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 341. -/
theorem leanXmssVerifier_block_341_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 417) (leanXmssVerifier_block_341_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanXmssVerifier_block_341_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 341) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 280) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 112) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 16) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 417) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 417) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_341_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 417) (leanXmssVerifier_block_341_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanXmssVerifier_block_341_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_341_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `leanXmssVerifier_block_341_fallthrough`. -/
def leanXmssVerifier_block_341_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 112) + x4).toNat 32)) :: ((UInt256.ofNat 1) + x1) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `leanXmssVerifier_block_341_fallthrough`. -/
def leanXmssVerifier_block_341_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((UInt256.ofNat 280) + x4).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 341. -/
theorem leanXmssVerifier_block_341_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (leanXmssVerifier_block_341_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanXmssVerifier_block_341_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((53) + (memExpansionCost aw ((UInt256.ofNat 280) + x4) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 341) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 280) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 112) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 16) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 417) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_341_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x3) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 341) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (leanXmssVerifier_block_341_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (leanXmssVerifier_block_341_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_341_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 364. -/
theorem leanXmssVerifier_block_364_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 405) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 341) rfl).drop 16 364 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 405) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 405) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_364_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 405) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_364_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 364. -/
theorem leanXmssVerifier_block_364_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 372) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 341) rfl).drop 16 364 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 405) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_364_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 32) x2) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 364) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 372) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_364_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 372. -/
theorem leanXmssVerifier_block_372_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 372) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 392) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.LeanXMSS.Bytecode.decodes_code (t := 341) rfl).drop 21 372 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 392) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.LeanXMSS.Bytecode.jumpdest_code (t := 392) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem leanXmssVerifier_block_372_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.land (UInt256.ofNat 16) x2) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 372) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.LeanXMSS.leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 392) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (leanXmssVerifier_block_372_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

end leanXmssVerifierBlocks
