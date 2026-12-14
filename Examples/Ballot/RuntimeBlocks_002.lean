import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.Ballot.Bytecode

namespace Examples.Ballot.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `ballot_block_715_taken`. -/
abbrev ballot_block_715_taken_stack {R : List U256} {kb729 : ByteArray} : List U256 :=
  ((keccak kb729) :: R)

/-- Final memory for bytecode block summary `ballot_block_715_taken`. -/
abbrev ballot_block_715_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 715. -/
theorem ballot_block_715_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb729 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk729 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb729)
    (hks729 : kb729.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb729)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 715 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 810 (ballot_block_715_taken_stack (R := R) (kb729 := kb729)) (ballot_block_715_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 715) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk729 hks729 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (810 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 810) rfl rfl)
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_715_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb729 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk729 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb729)
    (hks729 : kb729.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb729)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 715 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 810 (ballot_block_715_taken_stack (R := R) (kb729 := kb729)) (ballot_block_715_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_715_taken hF hstack hk729 hks729 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_715_fallthrough`. -/
abbrev ballot_block_715_fallthrough_stack {R : List U256} {kb729 : ByteArray} : List U256 :=
  ((keccak kb729) :: R)

/-- Final memory for bytecode block summary `ballot_block_715_fallthrough`. -/
abbrev ballot_block_715_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 715. -/
theorem ballot_block_715_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb729 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk729 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb729)
    (hks729 : kb729.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb729)))) = 0)
    (h : RD fork ballotBytecode msg g e0 715 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 739 (ballot_block_715_fallthrough_stack (R := R) (kb729 := kb729)) (ballot_block_715_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 715) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mstoreW d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk729 hks729 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (810 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_715_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb729 : ByteArray}
    (hstack : R.length + 3 ≤ 1024)
    (hk729 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (1 : U256)) 0 kb729)
    (hks729 : kb729.size = 64)
    (hcond : ((0 : U256) - (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb729)))) = 0)
    (h : RD fork ballotBytecode msg g e0 715 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 739 (ballot_block_715_fallthrough_stack (R := R) (kb729 := kb729)) (ballot_block_715_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_715_fallthrough hF hstack hk729 hks729 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_739`. -/
abbrev ballot_block_739_stack {R : List U256} {m741 : U256} : List U256 :=
  (((100 : U256) + m741) :: R)

/-- Final memory for bytecode block summary `ballot_block_739`. -/
abbrev ballot_block_739_memory {mem : ByteArray} {m741 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m741 (bitwiseShl (229 : U256) (4594637 : U256))) (m741 + (4 : U256)) (32 : U256)) (m741 + (36 : U256)) (25 : U256)) (m741 + (68 : U256)) (0x596f752068617665206e6f20726967687420746f20766f746500000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 739. -/
theorem ballot_block_739 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m741 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm741 : Holds mem 64 (wordBytes m741))
    (h : RD fork ballotBytecode msg g e0 739 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_739_stack (R := R) (m741 := m741)) (ballot_block_739_memory (mem := mem) (m741 := m741)) rdata st (C + (83 + growCost mem [(m741, 32)] + growCost (writeWord mem m741 (bitwiseShl (229 : U256) (4594637 : U256))) [((m741 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m741 (bitwiseShl (229 : U256) (4594637 : U256))) (m741 + (4 : U256)) (32 : U256)) [((m741 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m741 (bitwiseShl (229 : U256) (4594637 : U256))) (m741 + (4 : U256)) (32 : U256)) (m741 + (36 : U256)) (25 : U256)) [((m741 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 715) rfl).drop 19 739 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm741
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (25 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x596f752068617665206e6f20726967687420746f20766f746500000000000000 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (100 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (507 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r26 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_739_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m741 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm741 : Holds mem 64 (wordBytes m741))
    (h : RD fork ballotBytecode msg g e0 739 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_739_stack (R := R) (m741 := m741)) (ballot_block_739_memory (mem := mem) (m741 := m741)) rdata st C' := by
  exact RD.pack (ballot_block_739 hF hstack hm741 h)

/-- Automatically generated RD summary for bytecode block at pc 810. -/
theorem ballot_block_810_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 810 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 884 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 810) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (255 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (884 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 884) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_810_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 810 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 884 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_810_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 810. -/
theorem ballot_block_810_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 810 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 824 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 810) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (255 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (884 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_810_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 810 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 824 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_810_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_824`. -/
abbrev ballot_block_824_stack {R : List U256} {m826 : U256} : List U256 :=
  (((100 : U256) + m826) :: R)

/-- Final memory for bytecode block summary `ballot_block_824`. -/
abbrev ballot_block_824_memory {mem : ByteArray} {m826 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m826 (bitwiseShl (229 : U256) (4594637 : U256))) (m826 + (4 : U256)) (32 : U256)) (m826 + (36 : U256)) (18 : U256)) (m826 + (68 : U256)) (bitwiseShl (113 : U256) (0x2cb7ba9030b63932b0b23c903b37ba32b217 : U256)))

/-- Automatically generated RD summary for bytecode block at pc 824. -/
theorem ballot_block_824 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m826 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm826 : Holds mem 64 (wordBytes m826))
    (h : RD fork ballotBytecode msg g e0 824 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_824_stack (R := R) (m826 := m826)) (ballot_block_824_memory (mem := mem) (m826 := m826)) rdata st (C + (89 + growCost mem [(m826, 32)] + growCost (writeWord mem m826 (bitwiseShl (229 : U256) (4594637 : U256))) [((m826 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m826 (bitwiseShl (229 : U256) (4594637 : U256))) (m826 + (4 : U256)) (32 : U256)) [((m826 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m826 (bitwiseShl (229 : U256) (4594637 : U256))) (m826 + (4 : U256)) (32 : U256)) (m826 + (36 : U256)) (18 : U256)) [((m826 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 810) rfl).drop 10 824 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm826
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (18 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push18 (0x2cb7ba9030b63932b0b23c903b37ba32b217 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 19 rfl
  have r19 := r18.push1 (113 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (68 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup3 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.mstoreW d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (100 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (507 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r28 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_824_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m826 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm826 : Holds mem 64 (wordBytes m826))
    (h : RD fork ballotBytecode msg g e0 824 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_824_stack (R := R) (m826 := m826)) (ballot_block_824_memory (mem := mem) (m826 := m826)) rdata st C' := by
  exact RD.pack (ballot_block_824 hF hstack hm826 h)

/-- Automatically generated RD summary for bytecode block at pc 884. -/
theorem ballot_block_884_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : ((bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) - msg.caller.toU256) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st (C + (40)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 884) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (160 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (972 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 972) rfl rfl)
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_884_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : ((bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) - msg.caller.toU256) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_884_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 884. -/
theorem ballot_block_884_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : ((bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) - msg.caller.toU256) = 0)
    (h : RD fork ballotBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 901 (x0 :: x1 :: R) mem rdata st (C + (40)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 884) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (160 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup4 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (972 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_884_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : ((bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) - msg.caller.toU256) = 0)
    (h : RD fork ballotBytecode msg g e0 884 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 901 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ballot_block_884_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_901`. -/
abbrev ballot_block_901_stack {R : List U256} {m903 : U256} : List U256 :=
  (((100 : U256) + m903) :: R)

/-- Final memory for bytecode block summary `ballot_block_901`. -/
abbrev ballot_block_901_memory {mem : ByteArray} {m903 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m903 (bitwiseShl (229 : U256) (4594637 : U256))) (m903 + (4 : U256)) (32 : U256)) (m903 + (36 : U256)) (30 : U256)) (m903 + (68 : U256)) (0x53656c662d64656c65676174696f6e20697320646973616c6c6f7765642e0000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 901. -/
theorem ballot_block_901 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m903 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm903 : Holds mem 64 (wordBytes m903))
    (h : RD fork ballotBytecode msg g e0 901 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_901_stack (R := R) (m903 := m903)) (ballot_block_901_memory (mem := mem) (m903 := m903)) rdata st (C + (83 + growCost mem [(m903, 32)] + growCost (writeWord mem m903 (bitwiseShl (229 : U256) (4594637 : U256))) [((m903 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m903 (bitwiseShl (229 : U256) (4594637 : U256))) (m903 + (4 : U256)) (32 : U256)) [((m903 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m903 (bitwiseShl (229 : U256) (4594637 : U256))) (m903 + (4 : U256)) (32 : U256)) (m903 + (36 : U256)) (30 : U256)) [((m903 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 884) rfl).drop 12 901 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm903
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (30 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x53656c662d64656c65676174696f6e20697320646973616c6c6f7765642e0000 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (100 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (507 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r26 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_901_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m903 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm903 : Holds mem 64 (wordBytes m903))
    (h : RD fork ballotBytecode msg g e0 901 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_901_stack (R := R) (m903 := m903)) (ballot_block_901_memory (mem := mem) (m903 := m903)) rdata st C' := by
  exact RD.pack (ballot_block_901 hF hstack hm903 h)

/-- Final memory for bytecode block summary `ballot_block_972_taken`. -/
abbrev ballot_block_972_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 972. -/
theorem ballot_block_972_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb999 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk999 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb999)
    (hks999 : kb999.size = 64)
    (hcond : (isZero (bitwiseAnd (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb999) + (1 : U256)))) (256 : U256)) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) (ballot_block_972_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 972) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (1 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (32 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (64 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap2 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.keccakHolds d21.head hk999 hks999 rfl
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  obtain ⟨C1, hC1, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (256 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.swap1 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.div d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.iszero d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (1134 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.jumpiT d30.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1134) rfl rfl)
  exact ⟨_, by omega, r31⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_972_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb999 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk999 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb999)
    (hks999 : kb999.size = 64)
    (hcond : (isZero (bitwiseAnd (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb999) + (1 : U256)))) (256 : U256)) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) (ballot_block_972_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_972_taken hF hstack hk999 hks999 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `ballot_block_972_fallthrough`. -/
abbrev ballot_block_972_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 972. -/
theorem ballot_block_972_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb999 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk999 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb999)
    (hks999 : kb999.size = 64)
    (hcond : (isZero (bitwiseAnd (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb999) + (1 : U256)))) (256 : U256)) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) (ballot_block_972_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 972) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (1 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (32 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (64 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.swap2 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.keccakHolds d21.head hk999 hks999 rfl
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head
  have d23 := d22.next 1 rfl
  obtain ⟨C1, hC1, r24⟩ := r23.sload d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (256 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.swap1 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.div d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.iszero d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (1134 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.jumpiNT d30.head hcond
  exact ⟨_, by omega, r31⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_972_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb999 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk999 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb999)
    (hks999 : kb999.size = 64)
    (hcond : (isZero (bitwiseAnd (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb999) + (1 : U256)))) (256 : U256)) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 972 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) (ballot_block_972_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_972_fallthrough hF hstack hk999 hks999 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1013_taken`. -/
abbrev ballot_block_1013_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} {kb1039 : ByteArray} : List U256 :=
  (x0 :: (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) :: R)

/-- Final memory for bytecode block summary `ballot_block_1013_taken`. -/
abbrev ballot_block_1013_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1013. -/
theorem ballot_block_1013_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1039 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1039 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb1039)
    (hks1039 : kb1039.size = 64)
    (hcond : ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) - msg.caller.toU256) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1129 (ballot_block_1013_taken_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1039 := kb1039)) (ballot_block_1013_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 972) rfl).drop 31 1013 rfl
  have r1 := r0.push1 (1 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (160 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.sub d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1039 hks1039 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (256 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.div d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.and d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head
  have d30 := d29.next 1 rfl
  have r31 := r30.caller d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.sub d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (1129 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.jumpiT d34.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1129) rfl rfl)
  exact ⟨_, by omega, r35⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1013_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1039 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1039 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb1039)
    (hks1039 : kb1039.size = 64)
    (hcond : ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) - msg.caller.toU256) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1129 (ballot_block_1013_taken_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1039 := kb1039)) (ballot_block_1013_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1013_taken hF hstack hk1039 hks1039 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1013_fallthrough`. -/
abbrev ballot_block_1013_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} {kb1039 : ByteArray} : List U256 :=
  (x0 :: (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) :: R)

/-- Final memory for bytecode block summary `ballot_block_1013_fallthrough`. -/
abbrev ballot_block_1013_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1013. -/
theorem ballot_block_1013_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1039 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1039 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb1039)
    (hks1039 : kb1039.size = 64)
    (hcond : ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) - msg.caller.toU256) = 0)
    (h : RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1058 (ballot_block_1013_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1039 := kb1039)) (ballot_block_1013_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 972) rfl).drop 31 1013 rfl
  have r1 := r0.push1 (1 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (160 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.sub d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1039 hks1039 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (256 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.div d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.and d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head
  have d30 := d29.next 1 rfl
  have r31 := r30.caller d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by rd_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.sub d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (1129 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.jumpiNT d34.head hcond
  exact ⟨_, by omega, r35⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1013_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1039 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1039 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x1)) (32 : U256) (1 : U256)) 0 kb1039)
    (hks1039 : kb1039.size = 64)
    (hcond : ((bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (div (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1039) + (1 : U256)))) (256 : U256))) - msg.caller.toU256) = 0)
    (h : RD fork ballotBytecode msg g e0 1013 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1058 (ballot_block_1013_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1039 := kb1039)) (ballot_block_1013_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1013_fallthrough hF hstack hk1039 hks1039 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1058`. -/
abbrev ballot_block_1058_stack {R : List U256} {m1060 : U256} : List U256 :=
  (((100 : U256) + m1060) :: R)

/-- Final memory for bytecode block summary `ballot_block_1058`. -/
abbrev ballot_block_1058_memory {mem : ByteArray} {m1060 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m1060 (bitwiseShl (229 : U256) (4594637 : U256))) (m1060 + (4 : U256)) (32 : U256)) (m1060 + (36 : U256)) (25 : U256)) (m1060 + (68 : U256)) (0x466f756e64206c6f6f7020696e2064656c65676174696f6e2e00000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1058. -/
theorem ballot_block_1058 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1060 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1060 : Holds mem 64 (wordBytes m1060))
    (h : RD fork ballotBytecode msg g e0 1058 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_1058_stack (R := R) (m1060 := m1060)) (ballot_block_1058_memory (mem := mem) (m1060 := m1060)) rdata st (C + (83 + growCost mem [(m1060, 32)] + growCost (writeWord mem m1060 (bitwiseShl (229 : U256) (4594637 : U256))) [((m1060 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m1060 (bitwiseShl (229 : U256) (4594637 : U256))) (m1060 + (4 : U256)) (32 : U256)) [((m1060 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m1060 (bitwiseShl (229 : U256) (4594637 : U256))) (m1060 + (4 : U256)) (32 : U256)) (m1060 + (36 : U256)) (25 : U256)) [((m1060 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 972) rfl).drop 66 1058 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1060
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (25 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x466f756e64206c6f6f7020696e2064656c65676174696f6e2e00000000000000 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (100 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (507 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r26 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1058_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1060 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1060 : Holds mem 64 (wordBytes m1060))
    (h : RD fork ballotBytecode msg g e0 1058 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_1058_stack (R := R) (m1060 := m1060)) (ballot_block_1058_memory (mem := mem) (m1060 := m1060)) rdata st C' := by
  exact RD.pack (ballot_block_1058 hF hstack hm1060 h)

/-- Automatically generated RD summary for bytecode block at pc 1129. -/
theorem ballot_block_1129 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1129 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 972 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1129) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (972 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 972) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1129_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1129 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 972 R mem rdata st C' := by
  exact RD.pack (ballot_block_1129 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1134_taken`. -/
abbrev ballot_block_1134_taken_stack {x0 : U256} {x1 : U256} {R : List U256} {kb1160 : ByteArray} : List U256 :=
  ((keccak kb1160) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `ballot_block_1134_taken`. -/
abbrev ballot_block_1134_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1134. -/
theorem ballot_block_1134_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1160 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1160 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1160)
    (hks1160 : kb1160.size = 64)
    (hcond : (isZero (greaterThan (1 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1160))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1174 (ballot_block_1134_taken_stack (x0 := x0) (x1 := x1) (R := R) (kb1160 := kb1160)) (ballot_block_1134_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1134) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1160 hks1160 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap2 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.gt d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.iszero d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (1174 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiT d28.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1174) rfl rfl)
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1134_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1160 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1160 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1160)
    (hks1160 : kb1160.size = 64)
    (hcond : (isZero (greaterThan (1 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1160))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1174 (ballot_block_1134_taken_stack (x0 := x0) (x1 := x1) (R := R) (kb1160 := kb1160)) (ballot_block_1134_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1134_taken hF hstack hk1160 hks1160 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1134_fallthrough`. -/
abbrev ballot_block_1134_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} {kb1160 : ByteArray} : List U256 :=
  ((keccak kb1160) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `ballot_block_1134_fallthrough`. -/
abbrev ballot_block_1134_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1134. -/
theorem ballot_block_1134_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1160 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1160 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1160)
    (hks1160 : kb1160.size = 64)
    (hcond : (isZero (greaterThan (1 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1160))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1171 (ballot_block_1134_fallthrough_stack (x0 := x0) (x1 := x1) (R := R) (kb1160 := kb1160)) (ballot_block_1134_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1134) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1160 hks1160 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.dup1 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap2 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.gt d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.iszero d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (1174 : U256) d27.head d27.data (by rd_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiNT d28.head hcond
  exact ⟨_, by omega, r29⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1134_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1160 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1160 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x1 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1160)
    (hks1160 : kb1160.size = 64)
    (hcond : (isZero (greaterThan (1 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1160))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1134 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1171 (ballot_block_1134_fallthrough_stack (x0 := x0) (x1 := x1) (R := R) (kb1160 := kb1160)) (ballot_block_1134_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1134_fallthrough hF hstack hk1160 hks1160 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1171. -/
theorem ballot_block_1171 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1171 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1134) rfl).drop 29 1171 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Automatically generated RD summary for bytecode block at pc 1174. -/
theorem ballot_block_1174_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (isZero (bitwiseAnd (255 : U256) ((sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))).getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1174 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1285 (x0 :: x1 :: x2 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (168 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.not d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (256 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.push1 (1 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (160 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.sub d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.dup8 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.and d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.or d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  obtain ⟨C2, hC2, r28⟩ := r27.sstore d27.head hstatic
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head
  have d30 := d29.next 1 rfl
  obtain ⟨C3, hC3, r31⟩ := r30.sload d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (255 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.and d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.iszero d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (1285 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jumpiT d35.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1285) rfl rfl)
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1174_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (isZero (bitwiseAnd (255 : U256) ((sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))).getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1174 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1285 (x0 :: x1 :: x2 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1174_taken hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1174. -/
theorem ballot_block_1174_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (isZero (bitwiseAnd (255 : U256) ((sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))).getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1174 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: x2 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (168 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.not d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (256 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.push1 (1 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (160 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.sub d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.dup8 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.and d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.or d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  obtain ⟨C2, hC2, r28⟩ := r27.sstore d27.head hstatic
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head
  have d30 := d29.next 1 rfl
  obtain ⟨C3, hC3, r31⟩ := r30.sload d30.head (by rd_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (255 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.and d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.iszero d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (1285 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jumpiNT d35.head hcond
  exact ⟨_, by omega, r36⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1174_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (isZero (bitwiseAnd (255 : U256) ((sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))).getStorage msg.currentTarget (U256.toBeBytes (x0 + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1174 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: x2 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes ((1 : U256) + x1)) (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x1))))))) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1174_fallthrough hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1222_taken`. -/
abbrev ballot_block_1222_taken_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) :: (2 : U256) :: (st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1222. -/
theorem ballot_block_1222_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1245 (ballot_block_1222_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl).drop 36 1222 rfl
  have r1 := r0.dup2 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C2, hC2, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨C3, hC3, r9⟩ := r8.sload d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1245 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1245) rfl rfl)
  exact ⟨_, by omega, r13⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1222_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1245 (ballot_block_1222_taken_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1222_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1222_fallthrough`. -/
abbrev ballot_block_1222_fallthrough_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) :: (2 : U256) :: (st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1222. -/
theorem ballot_block_1222_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1238 (ballot_block_1222_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl).drop 36 1222 rfl
  have r1 := r0.dup2 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C2, hC2, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨C3, hC3, r9⟩ := r8.sload d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.lt d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1245 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond
  exact ⟨_, by omega, r13⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1222_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes ((2 : U256) + x0))) (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1222 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1238 (ballot_block_1222_fallthrough_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1222_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1238`. -/
abbrev ballot_block_1238_stack {R : List U256} : List U256 :=
  ((1245 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1238. -/
theorem ballot_block_1238 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1238 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1815 (ballot_block_1238_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl).drop 49 1238 rfl
  have r1 := r0.push2 (1245 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1815 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1238_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1238 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1815 (ballot_block_1238_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1238 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1245`. -/
abbrev ballot_block_1245_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x2 : U256} {R : List U256} {kb1252 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1252))))) :: x2 :: (1274 : U256) :: (0 : U256) :: ((1 : U256) + (((2 : U256) * x0) + (keccak kb1252))) :: x2 :: R)

/-- Final memory for bytecode block summary `ballot_block_1245`. -/
abbrev ballot_block_1245_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1245. -/
theorem ballot_block_1245 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1252 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1252 : Holds (writeWord mem (0 : U256) x1) 0 kb1252)
    (hks1252 : kb1252.size = 32)
    (h : RD fork ballotBytecode msg g e0 1245 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1835 (ballot_block_1245_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb1252 := kb1252)) (ballot_block_1245_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1245) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk1252 hks1252 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  obtain ⟨C1, hC1, r17⟩ := r16.sload d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (1274 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (1835 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jump d21.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1835) rfl rfl)
  exact ⟨_, by omega, r22⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1245_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1252 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1252 : Holds (writeWord mem (0 : U256) x1) 0 kb1252)
    (hks1252 : kb1252.size = 32)
    (h : RD fork ballotBytecode msg g e0 1245 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1835 (ballot_block_1245_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb1252 := kb1252)) (ballot_block_1245_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1245 hF hstack hk1252 hks1252 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1274`. -/
abbrev ballot_block_1274_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1274. -/
theorem ballot_block_1274 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g e0 1274 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1310 (ballot_block_1274_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1274) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sstore d3.head hstatic
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1310 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1310) rfl rfl)
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1274_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g e0 1274 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1310 (ballot_block_1274_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1274 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1285`. -/
abbrev ballot_block_1285_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes x0)) :: (st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: (1304 : U256) :: (0 : U256) :: x0 :: (st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1285. -/
theorem ballot_block_1285 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1285 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1835 (ballot_block_1285_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1285) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C2, hC2, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (1304 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1835 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jump d14.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1835) rfl rfl)
  exact ⟨_, by omega, r15⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1285_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1285 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1835 (ballot_block_1285_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1285 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1304`. -/
abbrev ballot_block_1304_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1304. -/
theorem ballot_block_1304 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g e0 1304 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1310 (ballot_block_1304_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1304) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sstore d3.head hstatic
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1304_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g e0 1304 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1310 (ballot_block_1304_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1304 hF hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1310`. -/
abbrev ballot_block_1310_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1310. -/
theorem ballot_block_1310 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1310 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1310_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1310) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1310_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1310 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1310_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1310 hF hvalid h)

/-- Final stack for bytecode block summary `ballot_block_1315`. -/
abbrev ballot_block_1315_stack {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: (0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1315. -/
theorem ballot_block_1315 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1315 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1319 (ballot_block_1315_stack (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1315) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1315_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1315 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1319 (ballot_block_1315_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1315 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1319. -/
theorem ballot_block_1319_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1319 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1420 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1319) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1420 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1420) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1319_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1319 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1420 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1319_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1319. -/
theorem ballot_block_1319_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1319 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1330 (x0 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1319) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1420 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1319_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1319 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1330 (x0 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1319_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1330_taken`. -/
abbrev ballot_block_1330_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x1 :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1330. -/
theorem ballot_block_1330_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1330 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1349 (ballot_block_1330_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1319) rfl).drop 8 1330 rfl
  have r1 := r0.dup2 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1349 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1349) rfl rfl)
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1330_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1330 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1349 (ballot_block_1330_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1330_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1330_fallthrough`. -/
abbrev ballot_block_1330_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x1 :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1330. -/
theorem ballot_block_1330_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1330 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1342 (ballot_block_1330_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1319) rfl).drop 8 1330 rfl
  have r1 := r0.dup2 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1349 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1330_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1330 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1342 (ballot_block_1330_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1330_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1342`. -/
abbrev ballot_block_1342_stack {R : List U256} : List U256 :=
  ((1349 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1342. -/
theorem ballot_block_1342 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1342 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1815 (ballot_block_1342_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1319) rfl).drop 17 1342 rfl
  have r1 := r0.push2 (1349 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1815 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1342_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1342 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1815 (ballot_block_1342_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1342 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1349_taken`. -/
abbrev ballot_block_1349_taken_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `ballot_block_1349_taken`. -/
abbrev ballot_block_1349_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1349. -/
theorem ballot_block_1349_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord mem (0 : U256) x1) 0 kb1356)
    (hks1356 : kb1356.size = 32)
    (hcond : (isZero (greaterThan (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1356))))) x2)) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1349 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1412 (ballot_block_1349_taken_stack (R := R)) (ballot_block_1349_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1349) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk1356 hks1356 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (1412 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1412) rfl rfl)
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1349_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord mem (0 : U256) x1) 0 kb1356)
    (hks1356 : kb1356.size = 32)
    (hcond : (isZero (greaterThan (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1356))))) x2)) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1349 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1412 (ballot_block_1349_taken_stack (R := R)) (ballot_block_1349_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1349_taken hF hstack hk1356 hks1356 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1349_fallthrough`. -/
abbrev ballot_block_1349_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `ballot_block_1349_fallthrough`. -/
abbrev ballot_block_1349_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1349. -/
theorem ballot_block_1349_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord mem (0 : U256) x1) 0 kb1356)
    (hks1356 : kb1356.size = 32)
    (hcond : (isZero (greaterThan (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1356))))) x2)) = 0)
    (h : RD fork ballotBytecode msg g e0 1349 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1372 (ballot_block_1349_fallthrough_stack (R := R)) (ballot_block_1349_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1349) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk1356 hks1356 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (1412 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1349_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256} {kb1356 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1356 : Holds (writeWord mem (0 : U256) x1) 0 kb1356)
    (hks1356 : kb1356.size = 32)
    (hcond : (isZero (greaterThan (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1356))))) x2)) = 0)
    (h : RD fork ballotBytecode msg g e0 1349 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1372 (ballot_block_1349_fallthrough_stack (R := R)) (ballot_block_1349_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1349_fallthrough hF hstack hk1356 hks1356 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1372_taken`. -/
abbrev ballot_block_1372_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1372. -/
theorem ballot_block_1372_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1372 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1390 (ballot_block_1372_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1349) rfl).drop 18 1372 rfl
  have r1 := r0.push1 (2 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1390 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1390) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1372_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1372 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1390 (ballot_block_1372_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1372_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1372_fallthrough`. -/
abbrev ballot_block_1372_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (2 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1372. -/
theorem ballot_block_1372_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1372 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1383 (ballot_block_1372_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1349) rfl).drop 18 1372 rfl
  have r1 := r0.push1 (2 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1390 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1372_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1372 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1383 (ballot_block_1372_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1372_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1383`. -/
abbrev ballot_block_1383_stack {R : List U256} : List U256 :=
  ((1390 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1383. -/
theorem ballot_block_1383 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1383 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1815 (ballot_block_1383_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1349) rfl).drop 26 1383 rfl
  have r1 := r0.push2 (1390 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1815 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1383_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1383 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1815 (ballot_block_1383_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1383 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1390`. -/
abbrev ballot_block_1390_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x2 : U256} {R : List U256} {kb1397 : ByteArray} : List U256 :=
  (x2 :: (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + (((2 : U256) * x0) + (keccak kb1397))))) :: x2 :: R)

/-- Final memory for bytecode block summary `ballot_block_1390`. -/
abbrev ballot_block_1390_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1390. -/
theorem ballot_block_1390 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb1397 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1397 : Holds (writeWord mem (0 : U256) x1) 0 kb1397)
    (hks1397 : kb1397.size = 32)
    (h : RD fork ballotBytecode msg g e0 1390 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1412 (ballot_block_1390_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb1397 := kb1397)) (ballot_block_1390_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1390) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk1397 hks1397 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap2 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.dup1 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap3 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1390_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {kb1397 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1397 : Holds (writeWord mem (0 : U256) x1) 0 kb1397)
    (hks1397 : kb1397.size = 32)
    (h : RD fork ballotBytecode msg g e0 1390 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1412 (ballot_block_1390_stack (msg := msg) (st := st) (x0 := x0) (x2 := x2) (R := R) (kb1397 := kb1397)) (ballot_block_1390_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1390 hF hstack hk1397 hks1397 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1412`. -/
abbrev ballot_block_1412_stack {x0 : U256} {R : List U256} : List U256 :=
  (((1 : U256) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1412. -/
theorem ballot_block_1412 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1412 (x0 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1319 (ballot_block_1412_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1412) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1319 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1319) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1412_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1412 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1319 (ballot_block_1412_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1412 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1420`. -/
abbrev ballot_block_1420_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1420. -/
theorem ballot_block_1420 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1420 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1420_stack (x2 := x2) (R := R)) mem rdata st (C + (16)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1420) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1420_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1420 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1420_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1420 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1425. -/
theorem ballot_block_1425_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal msg.caller.toU256 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1425 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1531 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1425) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.caller d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1531 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1531) rfl rfl)
  exact ⟨_, by omega, r13⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1425_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal msg.caller.toU256 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1425 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1531 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1425_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1425. -/
theorem ballot_block_1425_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal msg.caller.toU256 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1425 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1443 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1425) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (160 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.caller d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1531 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond
  exact ⟨_, by omega, r13⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1425_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (equal msg.caller.toU256 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1425 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1443 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1425_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1443`. -/
abbrev ballot_block_1443_stack {R : List U256} {m1445 : U256} : List U256 :=
  (((132 : U256) + m1445) :: R)

/-- Final memory for bytecode block summary `ballot_block_1443`. -/
abbrev ballot_block_1443_memory {mem : ByteArray} {m1445 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord mem m1445 (bitwiseShl (229 : U256) (4594637 : U256))) (m1445 + (4 : U256)) (32 : U256)) (m1445 + (36 : U256)) (40 : U256)) (m1445 + (68 : U256)) (0x4f6e6c79206368616972706572736f6e2063616e206769766520726967687420 : U256)) (m1445 + (100 : U256)) (bitwiseShl (193 : U256) (0x3a37903b37ba3297 : U256)))

/-- Automatically generated RD summary for bytecode block at pc 1443. -/
theorem ballot_block_1443 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1445 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1445 : Holds mem 64 (wordBytes m1445))
    (h : RD fork ballotBytecode msg g e0 1443 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_1443_stack (R := R) (m1445 := m1445)) (ballot_block_1443_memory (mem := mem) (m1445 := m1445)) rdata st (C + (104 + growCost mem [(m1445, 32)] + growCost (writeWord mem m1445 (bitwiseShl (229 : U256) (4594637 : U256))) [((m1445 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m1445 (bitwiseShl (229 : U256) (4594637 : U256))) (m1445 + (4 : U256)) (32 : U256)) [((m1445 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m1445 (bitwiseShl (229 : U256) (4594637 : U256))) (m1445 + (4 : U256)) (32 : U256)) (m1445 + (36 : U256)) (40 : U256)) [((m1445 + (68 : U256)), 32)] + growCost (writeWord (writeWord (writeWord (writeWord mem m1445 (bitwiseShl (229 : U256) (4594637 : U256))) (m1445 + (4 : U256)) (32 : U256)) (m1445 + (36 : U256)) (40 : U256)) (m1445 + (68 : U256)) (0x4f6e6c79206368616972706572736f6e2063616e206769766520726967687420 : U256)) [((m1445 + (100 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1425) rfl).drop 13 1443 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1445
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (40 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x4f6e6c79206368616972706572736f6e2063616e206769766520726967687420 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push8 (0x3a37903b37ba3297 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 9 rfl
  have r24 := r23.push1 (193 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.shl d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (100 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup3 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.add d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (132 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (507 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.jump d32.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r33 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1443_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1445 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1445 : Holds mem 64 (wordBytes m1445))
    (h : RD fork ballotBytecode msg g e0 1443 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_1443_stack (R := R) (m1445 := m1445)) (ballot_block_1443_memory (mem := mem) (m1445 := m1445)) rdata st C' := by
  exact RD.pack (ballot_block_1443 hF hstack hm1445 h)

/-- Final memory for bytecode block summary `ballot_block_1531_taken`. -/
abbrev ballot_block_1531_taken_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1531. -/
theorem ballot_block_1531_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1557 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1557 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1557)
    (hks1557 : kb1557.size = 64)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1557) + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1531 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1639 (x0 :: R) (ballot_block_1531_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1531) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1557 hks1557 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (255 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (1639 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiT d27.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1639) rfl rfl)
  exact ⟨_, by omega, r28⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1531_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1557 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1557 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1557)
    (hks1557 : kb1557.size = 64)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1557) + (1 : U256)))))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1531 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1639 (x0 :: R) (ballot_block_1531_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1531_taken hF hstack hk1557 hks1557 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `ballot_block_1531_fallthrough`. -/
abbrev ballot_block_1531_fallthrough_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1531. -/
theorem ballot_block_1531_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1557 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1557 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1557)
    (hks1557 : kb1557.size = 64)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1557) + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1531 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1568 (x0 :: R) (ballot_block_1531_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1531) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup2 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk1557 hks1557 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (255 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (1639 : U256) d26.head d26.data (by rd_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiNT d27.head hcond
  exact ⟨_, by omega, r28⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1531_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1557 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1557 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1557)
    (hks1557 : kb1557.size = 64)
    (hcond : (isZero (bitwiseAnd (255 : U256) (st.getStorage msg.currentTarget (U256.toBeBytes ((keccak kb1557) + (1 : U256)))))) = 0)
    (h : RD fork ballotBytecode msg g e0 1531 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1568 (x0 :: R) (ballot_block_1531_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1531_fallthrough hF hstack hk1557 hks1557 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1568`. -/
abbrev ballot_block_1568_stack {R : List U256} {m1570 : U256} : List U256 :=
  (((100 : U256) + m1570) :: R)

/-- Final memory for bytecode block summary `ballot_block_1568`. -/
abbrev ballot_block_1568_memory {mem : ByteArray} {m1570 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord mem m1570 (bitwiseShl (229 : U256) (4594637 : U256))) (m1570 + (4 : U256)) (32 : U256)) (m1570 + (36 : U256)) (24 : U256)) (m1570 + (68 : U256)) (0x54686520766f74657220616c726561647920766f7465642e0000000000000000 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1568. -/
theorem ballot_block_1568 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1570 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1570 : Holds mem 64 (wordBytes m1570))
    (h : RD fork ballotBytecode msg g e0 1568 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 507 (ballot_block_1568_stack (R := R) (m1570 := m1570)) (ballot_block_1568_memory (mem := mem) (m1570 := m1570)) rdata st (C + (83 + growCost mem [(m1570, 32)] + growCost (writeWord mem m1570 (bitwiseShl (229 : U256) (4594637 : U256))) [((m1570 + (4 : U256)), 32)] + growCost (writeWord (writeWord mem m1570 (bitwiseShl (229 : U256) (4594637 : U256))) (m1570 + (4 : U256)) (32 : U256)) [((m1570 + (36 : U256)), 32)] + growCost (writeWord (writeWord (writeWord mem m1570 (bitwiseShl (229 : U256) (4594637 : U256))) (m1570 + (4 : U256)) (32 : U256)) (m1570 + (36 : U256)) (24 : U256)) [((m1570 + (68 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1531) rfl).drop 28 1568 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1570
  have d2 := d1.next 1 rfl
  have r3 := r2.push3 (4594637 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 4 rfl
  have r4 := r3.push1 (229 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (4 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (24 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push32 (0x54686520766f74657220616c726561647920766f7465642e0000000000000000 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 33 rfl
  have r19 := r18.push1 (68 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.mstoreW d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (100 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (507 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Examples.Ballot.Bytecode.jumpdest_code (t := 507) rfl rfl)
  exact RD.normalizeCounters r26 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1568_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {m1570 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1570 : Holds mem 64 (wordBytes m1570))
    (h : RD fork ballotBytecode msg g e0 1568 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 507 (ballot_block_1568_stack (R := R) (m1570 := m1570)) (ballot_block_1568_memory (mem := mem) (m1570 := m1570)) rdata st C' := by
  exact RD.pack (ballot_block_1568 hF hstack hm1570 h)

/-- Final memory for bytecode block summary `ballot_block_1639_taken`. -/
abbrev ballot_block_1639_taken_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1639. -/
theorem ballot_block_1639_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1662 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1662 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1662)
    (hks1662 : kb1662.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1662)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1639 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1672 (x0 :: R) (ballot_block_1639_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1639) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (64 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.keccakHolds d17.head hk1662 hks1662 rfl
  have d18 := d17.next 1 rfl
  obtain ⟨C1, hC1, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (1672 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiT d21.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1672) rfl rfl)
  exact ⟨_, by omega, r22⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1639_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1662 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1662 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1662)
    (hks1662 : kb1662.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1662)))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1639 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1672 (x0 :: R) (ballot_block_1639_taken_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1639_taken hF hstack hk1662 hks1662 hcond h
  exact ⟨C, h⟩

/-- Final memory for bytecode block summary `ballot_block_1639_fallthrough`. -/
abbrev ballot_block_1639_fallthrough_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1639. -/
theorem ballot_block_1639_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1662 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1662 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1662)
    (hks1662 : kb1662.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1662)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1639 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1669 (x0 :: R) (ballot_block_1639_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1639) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (1 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (32 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.mstoreW d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (64 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.keccakHolds d17.head hk1662 hks1662 rfl
  have d18 := d17.next 1 rfl
  obtain ⟨C1, hC1, r19⟩ := r18.sload d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (1672 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiNT d21.head hcond
  exact ⟨_, by omega, r22⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1639_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1662 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk1662 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd x0 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) (32 : U256) (1 : U256)) 0 kb1662)
    (hks1662 : kb1662.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1662)))) = 0)
    (h : RD fork ballotBytecode msg g e0 1639 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1669 (x0 :: R) (ballot_block_1639_fallthrough_memory (mem := mem) (x0 := x0)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1639_fallthrough hF hstack hk1662 hks1662 hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1669. -/
theorem ballot_block_1669 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1669 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1639) rfl).drop 22 1669 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `ballot_block_1672`. -/
abbrev ballot_block_1672_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `ballot_block_1672`. -/
abbrev ballot_block_1672_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x0)) (32 : U256) (1 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1672. -/
theorem ballot_block_1672 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1697 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1697 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x0)) (32 : U256) (1 : U256)) 0 kb1697)
    (hks1697 : kb1697.size = 64)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x1.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1672 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 x1.toNat (ballot_block_1672_stack (R := R)) (ballot_block_1672_memory (mem := mem) (x0 := x0)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1697)) (1 : U256)) C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1672) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk1697 hks1697 rfl
  have d20 := d19.next 1 rfl
  obtain ⟨C1, hC1, r21⟩ := r20.sstore d20.head hstatic
  have d21 := d20.next 1 rfl
  have r22 := r21.jump d21.head hvalid
  exact ⟨_, by omega, r22⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1672_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1697 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1697 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) x0)) (32 : U256) (1 : U256)) 0 kb1697)
    (hks1697 : kb1697.size = 64)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x1.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1672 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x1.toNat (ballot_block_1672_stack (R := R)) (ballot_block_1672_memory (mem := mem) (x0 := x0)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1697)) (1 : U256)) C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1672 hF hstack hk1697 hks1697 hstatic hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1700`. -/
abbrev ballot_block_1700_stack {R : List U256} : List U256 :=
  ((1711 : U256) :: (2 : U256) :: (0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1700. -/
theorem ballot_block_1700 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1700 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1315 (ballot_block_1700_stack (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1700) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (1711 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (1315 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1315) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1700_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1700 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1315 (ballot_block_1700_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1700 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1711. -/
theorem ballot_block_1711_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1711 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1727 (x0 :: x1 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1711) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1727 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1727) rfl rfl)
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1711_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1711 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1727 (x0 :: x1 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1711_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1711. -/
theorem ballot_block_1711_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1))) = 0)
    (h : RD fork ballotBytecode msg g e0 1711 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 1720 (x0 :: x1 :: R) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1711) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1727 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact ⟨_, by omega, r7⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1711_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes x1))) = 0)
    (h : RD fork ballotBytecode msg g e0 1711 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1720 (x0 :: x1 :: R) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1711_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1720`. -/
abbrev ballot_block_1720_stack {R : List U256} : List U256 :=
  ((1727 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1720. -/
theorem ballot_block_1720 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1720 R mem rdata st C)
    : RD fork ballotBytecode msg g e0 1815 (ballot_block_1720_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1711) rfl).drop 7 1720 rfl
  have r1 := r0.push2 (1727 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1815 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.Ballot.Bytecode.jumpdest_code (t := 1815) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1720_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1720 R mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1815 (ballot_block_1720_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1720 hF hstack h)

/-- Final stack for bytecode block summary `ballot_block_1727`. -/
abbrev ballot_block_1727_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {R : List U256} {kb1734 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes ((0 : U256) + (((2 : U256) * x0) + (keccak kb1734))))) :: R)

/-- Final memory for bytecode block summary `ballot_block_1727`. -/
abbrev ballot_block_1727_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1727. -/
theorem ballot_block_1727 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb1734 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1734 : Holds (writeWord mem (0 : U256) x1) 0 kb1734)
    (hks1734 : kb1734.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1727 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1727_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1734 := kb1734)) (ballot_block_1727_memory (mem := mem) (x1 := x1)) rdata st C' := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1727) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (32 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push0 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.keccakHolds d6.head hk1734 hks1734 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head
  have d13 := d12.next 1 rfl
  obtain ⟨C1, hC1, r14⟩ := r13.sload d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid
  exact ⟨_, by omega, r18⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1727_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb1734 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1734 : Holds (writeWord mem (0 : U256) x1) 0 kb1734)
    (hks1734 : kb1734.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations ballotBytecode) x3.toNat = true)
    (h : RD fork ballotBytecode msg g e0 1727 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 x3.toNat (ballot_block_1727_stack (msg := msg) (st := st) (x0 := x0) (R := R) (kb1734 := kb1734)) (ballot_block_1727_memory (mem := mem) (x1 := x1)) rdata st C' := by
  obtain ⟨C, -, h⟩ := ballot_block_1727 hF hstack hk1734 hks1734 hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ballot_block_1747_taken`. -/
abbrev ballot_block_1747_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1747. -/
theorem ballot_block_1747_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1747 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1763 (ballot_block_1747_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1747) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1763 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.Ballot.Bytecode.jumpdest_code (t := 1763) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1747_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork ballotBytecode msg g e0 1747 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1763 (ballot_block_1747_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1747_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ballot_block_1747_fallthrough`. -/
abbrev ballot_block_1747_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1747. -/
theorem ballot_block_1747_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork ballotBytecode msg g e0 1747 (x0 :: x1 :: R) mem rdata st C)
    : RD fork ballotBytecode msg g e0 1760 (ballot_block_1747_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1747) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1763 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ballot_block_1747_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork ballotBytecode msg g e0 1747 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork ballotBytecode msg g e0 1760 (ballot_block_1747_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ballot_block_1747_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1760. -/
theorem ballot_block_1760 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork ballotBytecode msg g e0 1760 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.Ballot.Bytecode.decodes_code hF (t := 1747) rfl).drop 10 1760 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

end Examples.Ballot.RuntimeBlocks
