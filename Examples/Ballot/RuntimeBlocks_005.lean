import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.Ballot.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace ballotBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `ballot_block_1222_taken`. -/
@[rd_block] def ballot_block_1222_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 2) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256))) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1222. -/
theorem ballot_block_1222_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1222) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1245) (ballot_block_1222_taken_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1174) rfl).drop 36 1222 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨_, _, r9⟩ := RD.sload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1245) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1245) rfl rfl) (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1222_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1222) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1245) (ballot_block_1222_taken_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1222_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1222_fallthrough`. -/
@[rd_block] def ballot_block_1222_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 2) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256))) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1222. -/
theorem ballot_block_1222_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1222) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1238) (ballot_block_1222_fallthrough_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1174) rfl).drop 36 1222 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨_, _, r9⟩ := RD.sload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1245) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1222_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + x0) (⟨0⟩ : UInt256))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1222) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1238) (ballot_block_1222_fallthrough_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1222_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1238`. -/
@[rd_block] def ballot_block_1238_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1245) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1238. -/
theorem ballot_block_1238 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1238) R mem aw rdata σ k C)
    : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1238_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1174) rfl).drop 49 1238 rfl
  have r1 := r0.push2 (UInt256.ofNat 1245) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 1815) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1238_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1238) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1238_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballot_block_1238 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1245`. -/
@[rd_block] def ballot_block_1245_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) :: x2 :: (UInt256.ofNat 1274) :: (⟨0⟩ : UInt256) :: ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) :: x2 :: R)

/-- Final memory for bytecode block summary `ballot_block_1245`. -/
@[rd_block] def ballot_block_1245_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1245. -/
theorem ballot_block_1245 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1245) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1835) (ballot_block_1245_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ballot_block_1245_memory (mem := mem) (x1 := x1)) (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1245) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 2) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  obtain ⟨_, _, r17⟩ := RD.sload r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1274) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 1835) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jump d21.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1835) rfl rfl) (by evm_ov)
  exact ⟨_, _, r22⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1245_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1245) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1835) (ballot_block_1245_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ballot_block_1245_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1245 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1274`. -/
@[rd_block] def ballot_block_1274_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1274. -/
theorem ballot_block_1274 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1274) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (ballot_block_1274_stack (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1274) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1310) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1310) rfl rfl) (by evm_ov)
  exact ⟨_, _, r9⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1274_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1274) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (ballot_block_1274_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1274 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1285`. -/
@[rd_block] def ballot_block_1285_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256))) :: (UInt256.ofNat 1304) :: (⟨0⟩ : UInt256) :: x0 :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256))) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1285. -/
theorem ballot_block_1285 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1285) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1835) (ballot_block_1285_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1285) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1304) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 1835) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jump d14.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1835) rfl rfl) (by evm_ov)
  exact ⟨_, _, r15⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1285_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1285) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1835) (ballot_block_1285_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1285 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1304`. -/
@[rd_block] def ballot_block_1304_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1304. -/
theorem ballot_block_1304 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1304) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (ballot_block_1304_stack (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1304) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1304_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1304) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (ballot_block_1304_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1304 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1310`. -/
@[rd_block] def ballot_block_1310_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1310. -/
theorem ballot_block_1310 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ballotBytecode 0).contains x3 = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork ballotBytecode ee g s0 x3 (ballot_block_1310_stack (R := R)) mem aw rdata σ (k + 5) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1310) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1310_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J ballotBytecode 0).contains x3 = true)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1310) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 x3 (ballot_block_1310_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballot_block_1310 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1315`. -/
@[rd_block] def ballot_block_1315_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1315. -/
theorem ballot_block_1315 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1315) R mem aw rdata σ k C)
    : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (ballot_block_1315_stack (R := R)) mem aw rdata σ (k + 4) (C + ((9))) := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1315) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1315_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1315) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (ballot_block_1315_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballot_block_1315 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1319. -/
theorem ballot_block_1319_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1420) (x0 :: R) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1319) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1420) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1420) rfl rfl) (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1319_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1420) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1319_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1319. -/
theorem ballot_block_1319_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: R) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1319) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1420) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1319_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1319) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1319_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1330_taken`. -/
@[rd_block] def ballot_block_1330_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 2) :: x1 :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1330. -/
theorem ballot_block_1330_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (ballot_block_1330_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1319) rfl).drop 8 1330 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1349) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1349) rfl rfl) (by evm_ov)
  exact ⟨_, _, r9⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1330_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (ballot_block_1330_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1330_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1330_fallthrough`. -/
@[rd_block] def ballot_block_1330_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 2) :: x1 :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1330. -/
theorem ballot_block_1330_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1342) (ballot_block_1330_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1319) rfl).drop 8 1330 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨_, _, r5⟩ := RD.sload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1349) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact ⟨_, _, r9⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1330_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1342) (ballot_block_1330_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1330_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1342`. -/
@[rd_block] def ballot_block_1342_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1349) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1342. -/
theorem ballot_block_1342 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1342) R mem aw rdata σ k C)
    : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1342_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1319) rfl).drop 17 1342 rfl
  have r1 := r0.push2 (UInt256.ofNat 1349) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 1815) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1342_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1342) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1342_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballot_block_1342 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1349_taken`. -/
@[rd_block] def ballot_block_1349_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `ballot_block_1349_taken`. -/
@[rd_block] def ballot_block_1349_taken_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1349. -/
theorem ballot_block_1349_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1412) (ballot_block_1349_taken_stack (R := R)) (ballot_block_1349_taken_memory (mem := mem) (x1 := x1)) (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1349) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 2) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 1412) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1412) rfl rfl) (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1349_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1412) (ballot_block_1349_taken_stack (R := R)) (ballot_block_1349_taken_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1349_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1349_fallthrough`. -/
@[rd_block] def ballot_block_1349_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `ballot_block_1349_fallthrough`. -/
@[rd_block] def ballot_block_1349_fallthrough_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1349. -/
theorem ballot_block_1349_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) x2)) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (ballot_block_1349_fallthrough_stack (R := R)) (ballot_block_1349_fallthrough_memory (mem := mem) (x1 := x1)) (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1349) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 2) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 1412) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1349_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) x2)) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1349) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (ballot_block_1349_fallthrough_stack (R := R)) (ballot_block_1349_fallthrough_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1349_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1372_taken`. -/
@[rd_block] def ballot_block_1372_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 2) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1372. -/
theorem ballot_block_1372_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1390) (ballot_block_1372_taken_stack (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1349) rfl).drop 18 1372 rfl
  have r1 := r0.push1 (UInt256.ofNat 2) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1390) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1390) rfl rfl) (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1372_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1390) (ballot_block_1372_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1372_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1372_fallthrough`. -/
@[rd_block] def ballot_block_1372_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 2) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1372. -/
theorem ballot_block_1372_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1383) (ballot_block_1372_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1349) rfl).drop 18 1372 rfl
  have r1 := r0.push1 (UInt256.ofNat 2) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1390) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact ⟨_, _, r8⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1372_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lt x0 (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1372) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1383) (ballot_block_1372_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1372_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1383`. -/
@[rd_block] def ballot_block_1383_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1390) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1383. -/
theorem ballot_block_1383 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1383) R mem aw rdata σ k C)
    : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1383_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code (t := 1349) rfl).drop 26 1383 rfl
  have r1 := r0.push2 (UInt256.ofNat 1390) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 1815) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1383_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1383) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1815) (ballot_block_1383_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (ballot_block_1383 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `ballot_block_1390`. -/
@[rd_block] def ballot_block_1390_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 1) + ((UInt256.mul (UInt256.ofNat 2) x0) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))) :: x2 :: R)

/-- Final memory for bytecode block summary `ballot_block_1390`. -/
@[rd_block] def ballot_block_1390_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1390. -/
theorem ballot_block_1390 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1390) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1412) (ballot_block_1390_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ballot_block_1390_memory (mem := mem) (x1 := x1)) (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code (t := 1390) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 2) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem ballot_block_1390_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork ballotBytecode ee g s0 (UInt256.ofNat 1390) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork ballotBytecode ee g s0 (UInt256.ofNat 1412) (ballot_block_1390_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (ballot_block_1390_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := ballot_block_1390 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end ballotBlocks
