import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.SimpleAuction.Bytecode

namespace SimpleAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `simpleAuction_block_793_fallthrough`. -/
abbrev simpleAuction_block_793_fallthrough_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 793. -/
theorem simpleAuction_block_793_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 793 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 803 (simpleAuction_block_793_fallthrough_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 793) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (806 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_793_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 793 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 803 (simpleAuction_block_793_fallthrough_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_793_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 803. -/
theorem simpleAuction_block_803 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 803 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 793) rfl).drop 8 803 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `simpleAuction_block_806`. -/
abbrev simpleAuction_block_806_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 806. -/
theorem simpleAuction_block_806 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x1.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 806 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 x1.toNat (simpleAuction_block_806_stack (R := R)) mem rdata st (C + (11)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 806) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.jump d2.head hvalid
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_806_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x1.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 806 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 x1.toNat (simpleAuction_block_806_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_806 hF hvalid h)

/-- Final stack for bytecode block summary `simpleAuction_block_809_taken`. -/
abbrev simpleAuction_block_809_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb823 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823))) :: (0 : U256) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_809_taken`. -/
abbrev simpleAuction_block_809_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 809. -/
theorem simpleAuction_block_809_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb823 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk823 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb823)
    (hks823 : kb823.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 809 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 948 (simpleAuction_block_809_taken_stack (msg := msg) (st := st) (R := R) (kb823 := kb823)) (simpleAuction_block_809_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl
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
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk823 hks823 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (948 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 948) rfl rfl)
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_809_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb823 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk823 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb823)
    (hks823 : kb823.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823)))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 809 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 948 (simpleAuction_block_809_taken_stack (msg := msg) (st := st) (R := R) (kb823 := kb823)) (simpleAuction_block_809_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_809_taken hF hstack hk823 hks823 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_809_fallthrough`. -/
abbrev simpleAuction_block_809_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb823 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823))) :: (0 : U256) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_809_fallthrough`. -/
abbrev simpleAuction_block_809_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 809. -/
theorem simpleAuction_block_809_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb823 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk823 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb823)
    (hks823 : kb823.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 809 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 831 (simpleAuction_block_809_fallthrough_stack (msg := msg) (st := st) (R := R) (kb823 := kb823)) (simpleAuction_block_809_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl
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
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk823 hks823 rfl
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (948 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond
  exact ⟨_, by omega, r17⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_809_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb823 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk823 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb823)
    (hks823 : kb823.size = 64)
    (hcond : (isZero (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb823)))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 809 R mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 831 (simpleAuction_block_809_fallthrough_stack (msg := msg) (st := st) (R := R) (kb823 := kb823)) (simpleAuction_block_809_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_809_fallthrough hF hstack hk823 hks823 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_831`. -/
abbrev simpleAuction_block_831_stack {msg : Message fork} {x0 : U256} {R : List U256} {m849 : U256} {gasWord0 : U256} : List U256 :=
  (gasWord0 :: msg.caller.toU256 :: x0 :: m849 :: (0 : U256) :: m849 :: (0 : U256) :: m849 :: x0 :: msg.caller.toU256 :: (0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_831`. -/
abbrev simpleAuction_block_831_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 831. -/
theorem simpleAuction_block_831 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb845 : ByteArray} {m849 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hk845 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb845)
    (hks845 : kb845.size = 64)
    (hstatic : msg.isStatic = false)
    (hm849 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 64 (wordBytes m849))
    (h : RD fork simpleAuctionBytecode msg g e0 831 (x0 :: R) mem rdata st C)
    : ∃ (gasWord0 : U256) (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 862 (simpleAuction_block_831_stack (msg := msg) (x0 := x0) (R := R) (m849 := m849) (gasWord0 := gasWord0)) (simpleAuction_block_831_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb845)) (0 : U256)) C' := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl).drop 17 831 rfl
  have r1 := r0.caller d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk845 hks845 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  obtain ⟨C1, hC1, r15⟩ := r14.sstore d14.head hstatic
  have d15 := d14.next 1 rfl
  have r16 := r15.mloadHolds d15.head hm849
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap2 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup4 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by rd_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup2 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup6 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup8 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.gas d27.head (by rd_ov)
  exact ⟨_, _, by omega, r28⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_831_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb845 : ByteArray} {m849 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hk845 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb845)
    (hks845 : kb845.size = 64)
    (hstatic : msg.isStatic = false)
    (hm849 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 64 (wordBytes m849))
    (h : RD fork simpleAuctionBytecode msg g e0 831 (x0 :: R) mem rdata st C)
    : ∃ (gasWord0 : U256) (C' : Nat), RD fork simpleAuctionBytecode msg g e0 862 (simpleAuction_block_831_stack (msg := msg) (x0 := x0) (R := R) (m849 := m849) (gasWord0 := gasWord0)) (simpleAuction_block_831_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb845)) (0 : U256)) C' := by
  obtain ⟨gasWord0, C, -, h⟩ := simpleAuction_block_831 hF hstack hk845 hks845 hstatic hm849 h
  exact ⟨gasWord0, C, h⟩

/- Unsupported instruction boundary at pc 862: call (0xf1). No RD transition is asserted. Summaries resume at pc 863 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `simpleAuction_block_863_taken`. -/
abbrev simpleAuction_block_863_taken_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 863. -/
theorem simpleAuction_block_863_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 863 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 908 (simpleAuction_block_863_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl).drop 46 863 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (908 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 908) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_863_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 863 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 908 (simpleAuction_block_863_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_863_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_863_fallthrough`. -/
abbrev simpleAuction_block_863_fallthrough_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 863. -/
theorem simpleAuction_block_863_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 863 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 876 (simpleAuction_block_863_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl).drop 46 863 rfl
  have r1 := r0.swap3 d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (908 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_863_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 863 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 876 (simpleAuction_block_863_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_863_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_876`. -/
abbrev simpleAuction_block_876_stack {x0 : U256} {R : List U256} {m878 : U256} : List U256 :=
  (x0 :: m878 :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_876`. -/
abbrev simpleAuction_block_876_memory {mem : ByteArray} {rdata : ByteArray} {m878 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m878 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m878 (BitVec.ofNat 256 rdata.size)) [((m878 + (32 : U256)), (BitVec.ofNat 256 rdata.size))]) (m878 + (32 : U256)).toNat (memoryReadBytes rdata 0 (BitVec.ofNat 256 rdata.size).toNat))

/-- Automatically generated RD summary for bytecode block at pc 876. -/
theorem simpleAuction_block_876 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m878 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm878 : Holds mem 64 (wordBytes m878))
    (hguard903 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork simpleAuctionBytecode msg g e0 876 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 913 (simpleAuction_block_876_stack (x0 := x0) (R := R) (m878 := m878)) (simpleAuction_block_876_memory (mem := mem) (rdata := rdata) (m878 := m878)) rdata st (C + (75 + growCost mem [((64 : U256), 32)] + growCost (writeWord mem (64 : U256) (m878 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) [(m878, 32)] + 3 * wordCount (BitVec.ofNat 256 rdata.size).toNat + growCost (writeWord (writeWord mem (64 : U256) (m878 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m878 (BitVec.ofNat 256 rdata.size)) [((m878 + (32 : U256)), (BitVec.ofNat 256 rdata.size))])) := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl).drop 57 876 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm878
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (63 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.returndatasize d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.returndatasize d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.returndatasize d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (32 : U256) d19.head d19.data (by rd_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup5 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  have r23 := RD.genReturndatacopy r22 d22.head hguard903
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (913 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 913) rfl rfl)
  exact RD.normalizeCounters r25 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_876_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m878 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm878 : Holds mem 64 (wordBytes m878))
    (hguard903 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork simpleAuctionBytecode msg g e0 876 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 913 (simpleAuction_block_876_stack (x0 := x0) (R := R) (m878 := m878)) (simpleAuction_block_876_memory (mem := mem) (rdata := rdata) (m878 := m878)) rdata st C' := by
  exact RD.pack (simpleAuction_block_876 hF hstack hm878 hguard903 h)

/-- Final stack for bytecode block summary `simpleAuction_block_908`. -/
abbrev simpleAuction_block_908_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (96 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 908. -/
theorem simpleAuction_block_908 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 908 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 913 (simpleAuction_block_908_stack (x0 := x0) (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 908) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (96 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_908_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 908 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 913 (simpleAuction_block_908_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_908 hF hstack h)

/-- Final stack for bytecode block summary `simpleAuction_block_913_taken`. -/
abbrev simpleAuction_block_913_taken_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 913. -/
theorem simpleAuction_block_913_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 913 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 946 (simpleAuction_block_913_taken_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 913) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (946 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 946) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_913_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 913 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 946 (simpleAuction_block_913_taken_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_913_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_913_fallthrough`. -/
abbrev simpleAuction_block_913_fallthrough_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 913. -/
theorem simpleAuction_block_913_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 913 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 923 (simpleAuction_block_913_fallthrough_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 913) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (946 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_913_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 913 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 923 (simpleAuction_block_913_fallthrough_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_913_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_923`. -/
abbrev simpleAuction_block_923_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Final memory for bytecode block summary `simpleAuction_block_923`. -/
abbrev simpleAuction_block_923_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 923. -/
theorem simpleAuction_block_923 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb937 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk937 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb937)
    (hks937 : kb937.size = 64)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x3.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 923 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork simpleAuctionBytecode msg g e0 x3.toNat (simpleAuction_block_923_stack (R := R)) (simpleAuction_block_923_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb937)) x1) C' := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 913) rfl).drop 8 923 rfl
  have r1 := r0.pop d0.head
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
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (32 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (64 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk937 hks937 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap2 d14.head
  have d15 := d14.next 1 rfl
  obtain ⟨C1, hC1, r16⟩ := r15.sstore d15.head hstatic
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.pop d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.jump d19.head hvalid
  exact ⟨_, by omega, r20⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_923_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256} {kb937 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk937 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb937)
    (hks937 : kb937.size = 64)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x3.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 923 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 x3.toNat (simpleAuction_block_923_stack (R := R)) (simpleAuction_block_923_memory (msg := msg) (mem := mem)) rdata (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb937)) x1) C' := by
  obtain ⟨C, -, h⟩ := simpleAuction_block_923 hF hstack hk937 hks937 hstatic hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `simpleAuction_block_946`. -/
abbrev simpleAuction_block_946_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 946. -/
theorem simpleAuction_block_946 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (h : RD fork simpleAuctionBytecode msg g e0 946 (x0 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 948 (simpleAuction_block_946_stack (R := R)) mem rdata st (C + (3)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 946) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  exact RD.normalizeCounters r2 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_946_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (h : RD fork simpleAuctionBytecode msg g e0 946 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 948 (simpleAuction_block_946_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_946 hF h)

/-- Final stack for bytecode block summary `simpleAuction_block_948`. -/
abbrev simpleAuction_block_948_stack {R : List U256} : List U256 :=
  ((1 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 948. -/
theorem simpleAuction_block_948 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x2.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 948 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 x2.toNat (simpleAuction_block_948_stack (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 948) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_948_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x2.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 948 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 x2.toNat (simpleAuction_block_948_stack (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_948 hF hstack hvalid h)

/-- Final stack for bytecode block summary `simpleAuction_block_956_taken`. -/
abbrev simpleAuction_block_956_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 956. -/
theorem simpleAuction_block_956_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 956 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 987 (simpleAuction_block_956_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 956) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (987 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 987) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_956_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) ≠ 0)
    (h : RD fork simpleAuctionBytecode msg g e0 956 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 987 (simpleAuction_block_956_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_956_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `simpleAuction_block_956_fallthrough`. -/
abbrev simpleAuction_block_956_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 956. -/
theorem simpleAuction_block_956_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 956 (x0 :: x1 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 968 (simpleAuction_block_956_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 956) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (987 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_956_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (x1 + x0))) = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 956 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 968 (simpleAuction_block_956_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_956_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 968. -/
theorem simpleAuction_block_968 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork simpleAuctionBytecode msg g e0 968 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 956) rfl).drop 10 968 rfl
  have r1 := r0.push4 (1313373041 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 5 rfl
  have r2 := r1.push1 (224 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.shl d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (17 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (4 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (36 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  exact RD.genRev r10 d10.head

/-- Final stack for bytecode block summary `simpleAuction_block_987`. -/
abbrev simpleAuction_block_987_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 987. -/
theorem simpleAuction_block_987 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x3.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 987 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork simpleAuctionBytecode msg g e0 x3.toNat (simpleAuction_block_987_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 987) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem simpleAuction_block_987_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations simpleAuctionBytecode) x3.toNat = true)
    (h : RD fork simpleAuctionBytecode msg g e0 987 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork simpleAuctionBytecode msg g e0 x3.toNat (simpleAuction_block_987_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (simpleAuction_block_987 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 993. -/
theorem simpleAuction_block_993 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork simpleAuctionBytecode msg g e0 993 R mem rdata st C)
    : RDinvalid fork msg e0 := by
  have r0 := h
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 987) rfl).drop 6 993 rfl
  exact RD.invalid r0 d0.data.fst d0.data.snd

end SimpleAuction.RuntimeBlocks
