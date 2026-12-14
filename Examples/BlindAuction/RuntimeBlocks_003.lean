import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.BlindAuction.Bytecode

namespace BlindAuction.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 1014. -/
theorem blindAuction_block_1014_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1014 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1023 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1014) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1331 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1014_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1014 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1023 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1014_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1023_taken`. -/
abbrev blindAuction_block_1023_taken_stack {x0 : U256} {R : List U256} {kb1036 : ByteArray} : List U256 :=
  (x0 :: (keccak kb1036) :: (0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1023_taken`. -/
abbrev blindAuction_block_1023_taken_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1023. -/
theorem blindAuction_block_1023_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1036 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1036 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1036)
    (hks1036 : kb1036.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1036)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1023 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1054 (blindAuction_block_1023_taken_stack (x0 := x0) (R := R) (kb1036 := kb1036)) (blindAuction_block_1023_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1014) rfl).drop 7 1023 rfl
  have r1 := r0.caller d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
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
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.keccakHolds d10.head hk1036 hks1036 rfl
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup4 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (1054 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1054) rfl rfl)
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1023_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1036 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1036 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1036)
    (hks1036 : kb1036.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1036)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1023 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1054 (blindAuction_block_1023_taken_stack (x0 := x0) (R := R) (kb1036 := kb1036)) (blindAuction_block_1023_taken_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1023_taken hF hstack hk1036 hks1036 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1023_fallthrough`. -/
abbrev blindAuction_block_1023_fallthrough_stack {x0 : U256} {R : List U256} {kb1036 : ByteArray} : List U256 :=
  (x0 :: (keccak kb1036) :: (0 : U256) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1023_fallthrough`. -/
abbrev blindAuction_block_1023_fallthrough_memory {msg : Message fork} {mem : ByteArray} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1023. -/
theorem blindAuction_block_1023_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1036 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1036 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1036)
    (hks1036 : kb1036.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1036)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1023 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1047 (blindAuction_block_1023_fallthrough_stack (x0 := x0) (R := R) (kb1036 := kb1036)) (blindAuction_block_1023_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1014) rfl).drop 7 1023 rfl
  have r1 := r0.caller d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head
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
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.keccakHolds d10.head hk1036 hks1036 rfl
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨C1, hC1, r13⟩ := r12.sload d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup4 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (1054 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond
  exact ⟨_, by omega, r19⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1023_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {kb1036 : ByteArray}
    (hstack : R.length + 6 ≤ 1024)
    (hk1036 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1036)
    (hks1036 : kb1036.size = 64)
    (hcond : (lessThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1036)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1023 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1047 (blindAuction_block_1023_fallthrough_stack (x0 := x0) (R := R) (kb1036 := kb1036)) (blindAuction_block_1023_fallthrough_memory (msg := msg) (mem := mem)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1023_fallthrough hF hstack hk1036 hks1036 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1047`. -/
abbrev blindAuction_block_1047_stack {R : List U256} : List U256 :=
  ((1054 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1047. -/
theorem blindAuction_block_1047 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1047 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1047_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1014) rfl).drop 26 1047 rfl
  have r1 := r0.push2 (1054 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1967 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1967) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1047_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1047 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1047_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1047 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1054_taken`. -/
abbrev blindAuction_block_1054_taken_stack {x0 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {x13 : U256} {R : List U256} {kb1061 : ByteArray} : List U256 :=
  (x3 :: x12 :: x13 :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (((2 : U256) * x0) + (keccak kb1061)) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1054_taken`. -/
abbrev blindAuction_block_1054_taken_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1054. -/
theorem blindAuction_block_1054_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {R : List U256} {kb1061 : ByteArray}
    (hstack : R.length + 20 ≤ 1024)
    (hk1061 : Holds (writeWord mem (0 : U256) x1) 0 kb1061)
    (hks1061 : kb1061.size = 32)
    (hcond : (lessThan x3 x12) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1054 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1089 (blindAuction_block_1054_taken_stack (x0 := x0) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R) (kb1061 := kb1061)) (blindAuction_block_1054_taken_memory (mem := mem) (x1 := x1)) rdata st (C + (70 + growCost mem [((0 : U256), 32)] + keccak256Cost (32 : U256))) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1054) rfl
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
  have r7 := r6.keccakHolds d6.head hk1061 hks1061 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push0 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup15 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup15 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup7 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (1089 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.jumpiT d23.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1089) rfl rfl)
  exact RD.normalizeCounters r24 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1054_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {R : List U256} {kb1061 : ByteArray}
    (hstack : R.length + 20 ≤ 1024)
    (hk1061 : Holds (writeWord mem (0 : U256) x1) 0 kb1061)
    (hks1061 : kb1061.size = 32)
    (hcond : (lessThan x3 x12) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1054 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1089 (blindAuction_block_1054_taken_stack (x0 := x0) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R) (kb1061 := kb1061)) (blindAuction_block_1054_taken_memory (mem := mem) (x1 := x1)) rdata st C' := by
  exact RD.pack (blindAuction_block_1054_taken hF hstack hk1061 hks1061 hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1054_fallthrough`. -/
abbrev blindAuction_block_1054_fallthrough_stack {x0 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {x13 : U256} {R : List U256} {kb1061 : ByteArray} : List U256 :=
  (x3 :: x12 :: x13 :: (0 : U256) :: (0 : U256) :: (0 : U256) :: (((2 : U256) * x0) + (keccak kb1061)) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1054_fallthrough`. -/
abbrev blindAuction_block_1054_fallthrough_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 1054. -/
theorem blindAuction_block_1054_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {R : List U256} {kb1061 : ByteArray}
    (hstack : R.length + 20 ≤ 1024)
    (hk1061 : Holds (writeWord mem (0 : U256) x1) 0 kb1061)
    (hks1061 : kb1061.size = 32)
    (hcond : (lessThan x3 x12) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1054 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1082 (blindAuction_block_1054_fallthrough_stack (x0 := x0) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R) (kb1061 := kb1061)) (blindAuction_block_1054_fallthrough_memory (mem := mem) (x1 := x1)) rdata st (C + (70 + growCost mem [((0 : U256), 32)] + keccak256Cost (32 : U256))) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1054) rfl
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
  have r7 := r6.keccakHolds d6.head hk1061 hks1061 rfl
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (2 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push0 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push0 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup15 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup15 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup7 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.lt d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (1089 : U256) d22.head d22.data (by rd_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.jumpiNT d23.head hcond
  exact RD.normalizeCounters r24 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1054_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {R : List U256} {kb1061 : ByteArray}
    (hstack : R.length + 20 ≤ 1024)
    (hk1061 : Holds (writeWord mem (0 : U256) x1) 0 kb1061)
    (hks1061 : kb1061.size = 32)
    (hcond : (lessThan x3 x12) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1054 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1082 (blindAuction_block_1054_fallthrough_stack (x0 := x0) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (R := R) (kb1061 := kb1061)) (blindAuction_block_1054_fallthrough_memory (mem := mem) (x1 := x1)) rdata st C' := by
  exact RD.pack (blindAuction_block_1054_fallthrough hF hstack hk1061 hks1061 hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1082`. -/
abbrev blindAuction_block_1082_stack {R : List U256} : List U256 :=
  ((1089 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1082. -/
theorem blindAuction_block_1082 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1082 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1082_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1054) rfl).drop 24 1082 rfl
  have r1 := r0.push2 (1089 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1967 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1967) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1082_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1082 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1082_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1082 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1089_taken`. -/
abbrev blindAuction_block_1089_taken_stack {msg : Message fork} {x0 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {x13 : U256} {x14 : U256} {x15 : U256} {R : List U256} : List U256 :=
  (x7 :: x14 :: x15 :: (loadWord msg.data (((32 : U256) * x0) + x2).toNat 32) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1089. -/
theorem blindAuction_block_1089_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {R : List U256}
    (hstack : R.length + 19 ≤ 1024)
    (hcond : (lessThan x7 x14) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1089 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1114 (blindAuction_block_1089_taken_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) mem rdata st (C + (51)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1089) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.calldataload d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup14 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup14 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup8 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.lt d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1114 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiT d14.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1114) rfl rfl)
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1089_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {R : List U256}
    (hstack : R.length + 19 ≤ 1024)
    (hcond : (lessThan x7 x14) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1089 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1114 (blindAuction_block_1089_taken_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1089_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1089_fallthrough`. -/
abbrev blindAuction_block_1089_fallthrough_stack {msg : Message fork} {x0 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {x13 : U256} {x14 : U256} {x15 : U256} {R : List U256} : List U256 :=
  (x7 :: x14 :: x15 :: (loadWord msg.data (((32 : U256) * x0) + x2).toNat 32) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1089. -/
theorem blindAuction_block_1089_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {R : List U256}
    (hstack : R.length + 19 ≤ 1024)
    (hcond : (lessThan x7 x14) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1089 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1107 (blindAuction_block_1089_fallthrough_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) mem rdata st (C + (51)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1089) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.calldataload d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup14 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup14 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup8 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.lt d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1114 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1089_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {R : List U256}
    (hstack : R.length + 19 ≤ 1024)
    (hcond : (lessThan x7 x14) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1089 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1107 (blindAuction_block_1089_fallthrough_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1089_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1107`. -/
abbrev blindAuction_block_1107_stack {R : List U256} : List U256 :=
  ((1114 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1107. -/
theorem blindAuction_block_1107 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1107 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1107_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1089) rfl).drop 15 1107 rfl
  have r1 := r0.push2 (1114 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1967 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1967) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1107_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1107 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1107_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1107 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1114`. -/
abbrev blindAuction_block_1114_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((((32 : U256) * x0) + x2) :: ((((32 : U256) * x0) + x2) + (32 : U256)) :: (1135 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1114. -/
theorem blindAuction_block_1114 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1114 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1987 (blindAuction_block_1114_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (49)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1114) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1135 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (1987 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jump d14.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1987) rfl rfl)
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1114_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1114 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1987 (blindAuction_block_1114_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1114 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1135_taken`. -/
abbrev blindAuction_block_1135_taken_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {R : List U256} : List U256 :=
  (x6 :: x11 :: x12 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1135. -/
theorem blindAuction_block_1135_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {R : List U256}
    (hstack : R.length + 18 ≤ 1024)
    (hcond : (lessThan x6 x11) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1135 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1153 (blindAuction_block_1135_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (R := R)) mem rdata st (C + (32)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1135) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup13 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup13 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup9 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1153 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1153) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1135_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {R : List U256}
    (hstack : R.length + 18 ≤ 1024)
    (hcond : (lessThan x6 x11) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1135 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1153 (blindAuction_block_1135_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1135_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1135_fallthrough`. -/
abbrev blindAuction_block_1135_fallthrough_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {x9 : U256} {x10 : U256} {x11 : U256} {x12 : U256} {R : List U256} : List U256 :=
  (x6 :: x11 :: x12 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1135. -/
theorem blindAuction_block_1135_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {R : List U256}
    (hstack : R.length + 18 ≤ 1024)
    (hcond : (lessThan x6 x11) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1135 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1146 (blindAuction_block_1135_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (R := R)) mem rdata st (C + (32)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1135) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup13 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup13 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup9 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1153 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1135_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {R : List U256}
    (hstack : R.length + 18 ≤ 1024)
    (hcond : (lessThan x6 x11) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1135 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1146 (blindAuction_block_1135_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1135_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1146`. -/
abbrev blindAuction_block_1146_stack {R : List U256} : List U256 :=
  ((1153 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1146. -/
theorem blindAuction_block_1146 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1146 R mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1146_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1135) rfl).drop 9 1146 rfl
  have r1 := r0.push2 (1153 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (1967 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1967) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1146_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1146 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1967 (blindAuction_block_1146_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1146 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1153`. -/
abbrev blindAuction_block_1153_stack {msg : Message fork} {x0 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} {m1172 : U256} : List U256 :=
  (((65 : U256) + ((32 : U256) + m1172)) :: (loadWord msg.data (((32 : U256) * x0) + x2).toNat 32) :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1153`. -/
abbrev blindAuction_block_1153_memory {msg : Message fork} {mem : ByteArray} {x0 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {m1172 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord mem ((32 : U256) + m1172) x4) (((32 : U256) + m1172) + (32 : U256)) (bitwiseShl (248 : U256) (isZero (isZero x3)))) (((32 : U256) + m1172) + (33 : U256)) (loadWord msg.data (((32 : U256) * x0) + x2).toNat 32))

/-- Automatically generated RD summary for bytecode block at pc 1153. -/
theorem blindAuction_block_1153 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m1172 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hm1172 : Holds mem 64 (wordBytes m1172))
    (h : RD fork blindAuctionBytecode msg g e0 1153 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1207 (blindAuction_block_1153_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (R := R) (m1172 := m1172)) (blindAuction_block_1153_memory (msg := msg) (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (m1172 := m1172)) rdata st (C + (136 + growCost mem [(((32 : U256) + m1172), 32)] + growCost (writeWord mem ((32 : U256) + m1172) x4) [((((32 : U256) + m1172) + (32 : U256)), 32)] + growCost (writeWord (writeWord mem ((32 : U256) + m1172) x4) (((32 : U256) + m1172) + (32 : U256)) (bitwiseShl (248 : U256) (isZero (isZero x3)))) [((((32 : U256) + m1172) + (33 : U256)), 32)])) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1153) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.calldataload d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup3 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mloadHolds d17.head hm1172
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (32 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.add d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (1207 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.swap4 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap3 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.swap3 d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.dup4 d26.head (by rd_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.mstoreW d27.head
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.iszero d29.head
  have d30 := d29.next 1 rfl
  have r31 := r30.iszero d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (248 : U256) d31.head d31.data (by rd_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.shl d32.head
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (32 : U256) d33.head d33.data (by rd_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.dup4 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.mstoreW d36.head
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (33 : U256) d37.head d37.data (by rd_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup3 d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.mstoreW d40.head
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (65 : U256) d41.head d41.data (by rd_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.add d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.swap1 d43.head
  have d44 := d43.next 1 rfl
  have r45 := r44.jump d44.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1207) rfl rfl)
  exact RD.normalizeCounters r45 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1153_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256} {m1172 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hm1172 : Holds mem 64 (wordBytes m1172))
    (h : RD fork blindAuctionBytecode msg g e0 1153 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1207 (blindAuction_block_1153_stack (msg := msg) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (R := R) (m1172 := m1172)) (blindAuction_block_1153_memory (msg := msg) (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (m1172 := m1172)) rdata st C' := by
  exact RD.pack (blindAuction_block_1153 hF hstack hm1172 h)

/-- Final stack for bytecode block summary `blindAuction_block_1207_taken`. -/
abbrev blindAuction_block_1207_taken_stack {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1207_taken`. -/
abbrev blindAuction_block_1207_taken_memory {mem : ByteArray} {x0 : U256} {m1210 : U256} : ByteArray :=
  (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 1207. -/
theorem blindAuction_block_1207_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m1210 m1224 : U256} {kb1229 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hm1210 : Holds mem 64 (wordBytes m1210))
    (hm1224 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) m1210.toNat (wordBytes m1224))
    (hk1229 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) ((32 : U256) + m1210).toNat kb1229)
    (hks1229 : kb1229.size = m1224.toNat)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes ((0 : U256) + x4))) (keccak kb1229)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1207 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1247 (blindAuction_block_1207_taken_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (blindAuction_block_1207_taken_memory (mem := mem) (x0 := x0) (m1210 := m1210)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1207) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm1210
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mloadHolds d14.head hm1224
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.keccakHolds d18.head hk1229 hks1229 rfl
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.eq d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (1247 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiT d25.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1247) rfl rfl)
  exact ⟨_, by omega, r26⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1207_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m1210 m1224 : U256} {kb1229 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hm1210 : Holds mem 64 (wordBytes m1210))
    (hm1224 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) m1210.toNat (wordBytes m1224))
    (hk1229 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) ((32 : U256) + m1210).toNat kb1229)
    (hks1229 : kb1229.size = m1224.toNat)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes ((0 : U256) + x4))) (keccak kb1229)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1207 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1247 (blindAuction_block_1207_taken_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (blindAuction_block_1207_taken_memory (mem := mem) (x0 := x0) (m1210 := m1210)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1207_taken hF hstack hm1210 hm1224 hk1229 hks1229 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1207_fallthrough`. -/
abbrev blindAuction_block_1207_fallthrough_stack {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1207_fallthrough`. -/
abbrev blindAuction_block_1207_fallthrough_memory {mem : ByteArray} {x0 : U256} {m1210 : U256} : ByteArray :=
  (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 1207. -/
theorem blindAuction_block_1207_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m1210 m1224 : U256} {kb1229 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hm1210 : Holds mem 64 (wordBytes m1210))
    (hm1224 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) m1210.toNat (wordBytes m1224))
    (hk1229 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) ((32 : U256) + m1210).toNat kb1229)
    (hks1229 : kb1229.size = m1224.toNat)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes ((0 : U256) + x4))) (keccak kb1229)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1207 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1239 (blindAuction_block_1207_fallthrough_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (blindAuction_block_1207_fallthrough_memory (mem := mem) (x0 := x0) (m1210 := m1210)) rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1207) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (64 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.mloadHolds d2.head hm1210
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (64 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mloadHolds d14.head hm1224
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.keccakHolds d18.head hk1229 hks1229 rfl
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push0 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head
  have d22 := d21.next 1 rfl
  obtain ⟨C1, hC1, r23⟩ := r22.sload d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.eq d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (1247 : U256) d24.head d24.data (by rd_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiNT d25.head hcond
  exact ⟨_, by omega, r26⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1207_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256} {m1210 m1224 : U256} {kb1229 : ByteArray}
    (hstack : R.length + 9 ≤ 1024)
    (hm1210 : Holds mem 64 (wordBytes m1210))
    (hm1224 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) m1210.toNat (wordBytes m1224))
    (hk1229 : Holds (writeWord (writeWord mem m1210 ((x0 - m1210) - (32 : U256))) (64 : U256) x0) ((32 : U256) + m1210).toNat kb1229)
    (hks1229 : kb1229.size = m1224.toNat)
    (hcond : (equal (st.getStorage msg.currentTarget (U256.toBeBytes ((0 : U256) + x4))) (keccak kb1229)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1207 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1239 (blindAuction_block_1207_fallthrough_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (blindAuction_block_1207_fallthrough_memory (mem := mem) (x0 := x0) (m1210 := m1210)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1207_fallthrough hF hstack hm1210 hm1224 hk1229 hks1229 hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1239`. -/
abbrev blindAuction_block_1239_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1239. -/
theorem blindAuction_block_1239 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1239 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1323 (blindAuction_block_1239_stack (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1207) rfl).drop 26 1239 rfl
  have r1 := r0.pop d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1323 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1323) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1239_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1239 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1323 (blindAuction_block_1239_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1239 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1247`. -/
abbrev blindAuction_block_1247_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  (x5 :: (st.getStorage msg.currentTarget (U256.toBeBytes (x3 + (1 : U256)))) :: (1262 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1247. -/
theorem blindAuction_block_1247 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1247 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 2045 (blindAuction_block_1247_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1247) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup5 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  obtain ⟨C1, hC1, r5⟩ := r4.sload d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1262 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.dup8 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (2045 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2045) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1247_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1247 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2045 (blindAuction_block_1247_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1247 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1262_taken`. -/
abbrev blindAuction_block_1262_taken_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((isZero x2) :: x1 :: x2 :: x3 :: x4 :: x5 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1262. -/
theorem blindAuction_block_1262_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (isZero x2)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1262 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1282 (blindAuction_block_1262_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1262) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap6 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1282 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1282) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1262_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (isZero x2)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1262 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1282 (blindAuction_block_1262_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1262_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1262_fallthrough`. -/
abbrev blindAuction_block_1262_fallthrough_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  ((isZero x2) :: x1 :: x2 :: x3 :: x4 :: x5 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1262. -/
theorem blindAuction_block_1262_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (isZero x2)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1262 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1273 (blindAuction_block_1262_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1262) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap6 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (1282 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1262_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (isZero (isZero x2)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1262 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1273 (blindAuction_block_1262_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1262_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1273`. -/
abbrev blindAuction_block_1273_stack {msg : Message fork} {st : TransactionState} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  ((isZero (lessThan (st.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) + x4))) x3)) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1273. -/
theorem blindAuction_block_1273 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1273 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1282 (blindAuction_block_1273_stack (msg := msg) (st := st) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1262) rfl).drop 9 1273 rfl
  have r1 := r0.pop d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sload d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1273_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1273 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1282 (blindAuction_block_1273_stack (msg := msg) (st := st) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1273 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1282_taken`. -/
abbrev blindAuction_block_1282_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1282. -/
theorem blindAuction_block_1282_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1282 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1282_taken_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1282) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1315 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1315) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1282_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1282 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1282_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1282_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1282_fallthrough`. -/
abbrev blindAuction_block_1282_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1282. -/
theorem blindAuction_block_1282_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1282 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1288 (blindAuction_block_1282_fallthrough_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1282) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1315 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1282_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1282 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1288 (blindAuction_block_1282_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1282_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1288`. -/
abbrev blindAuction_block_1288_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: msg.caller.toU256 :: (1297 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1288. -/
theorem blindAuction_block_1288 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1288 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1534 (blindAuction_block_1288_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1282) rfl).drop 4 1288 rfl
  have r1 := r0.push2 (1297 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.caller d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1534 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1534) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1288_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1288 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1534 (blindAuction_block_1288_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1288 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1297_taken`. -/
abbrev blindAuction_block_1297_taken_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1297. -/
theorem blindAuction_block_1297_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1297 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1297_taken_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1297) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1315 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1315) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1297_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1297 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1297_taken_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1297_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1297_fallthrough`. -/
abbrev blindAuction_block_1297_fallthrough_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1297. -/
theorem blindAuction_block_1297_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1297 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1303 (blindAuction_block_1297_fallthrough_stack (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1297) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1315 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1297_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (isZero x0) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1297 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1303 (blindAuction_block_1297_fallthrough_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1297_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1303`. -/
abbrev blindAuction_block_1303_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  (x5 :: x2 :: (1312 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1303. -/
theorem blindAuction_block_1303 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1303 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 2064 (blindAuction_block_1303_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (20)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1297) rfl).drop 4 1303 rfl
  have r1 := r0.push2 (1312 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup4 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup8 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (2064 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2064) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1303_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1303 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2064 (blindAuction_block_1303_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1303 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1312`. -/
abbrev blindAuction_block_1312_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  (x1 :: x2 :: x3 :: x4 :: x5 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1312. -/
theorem blindAuction_block_1312 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (h : RD fork blindAuctionBytecode msg g e0 1312 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1312_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (6)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1312) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap6 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1312_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (h : RD fork blindAuctionBytecode msg g e0 1312 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1315 (blindAuction_block_1312_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1312 hF h)

/-- Final stack for bytecode block summary `blindAuction_block_1315`. -/
abbrev blindAuction_block_1315_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1315. -/
theorem blindAuction_block_1315 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1315 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1323 (blindAuction_block_1315_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) (0 : U256)) C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1315) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sstore d6.head hstatic
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1315_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1315 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1323 (blindAuction_block_1315_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x3) (0 : U256)) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1315 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1323`. -/
abbrev blindAuction_block_1323_stack {x0 : U256} {R : List U256} : List U256 :=
  (((1 : U256) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1323. -/
theorem blindAuction_block_1323 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1323 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1014 (blindAuction_block_1323_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1323) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1014 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1014) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1323_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1323 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1014 (blindAuction_block_1323_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1323 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1331`. -/
abbrev blindAuction_block_1331_stack {msg : Message fork} {g : Nat} {C : Nat} {x1 : U256} {R : List U256} {m1335 : U256} : List U256 :=
  ((BitVec.ofNat 256 (g - (C + (43) + 2))) :: msg.caller.toU256 :: x1 :: m1335 :: (0 : U256) :: m1335 :: (0 : U256) :: m1335 :: x1 :: msg.caller.toU256 :: (0 : U256) :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1331. -/
theorem blindAuction_block_1331 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m1335 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hm1335 : Holds mem 64 (wordBytes m1335))
    (h : RD fork blindAuctionBytecode msg g e0 1331 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1349 (blindAuction_block_1331_stack (msg := msg) (g := g) (C := C) (x1 := x1) (R := R) (m1335 := m1335)) mem rdata st (C + (45)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1331) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (64 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.mloadHolds d3.head hm1335
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.caller d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup4 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup6 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup8 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := (RD.normalizeCounters (C' := C + (43)) r16 (by omega)).gas d16.head (by rd_ov)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1331_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m1335 : U256}
    (hstack : R.length + 12 ≤ 1024)
    (hm1335 : Holds mem 64 (wordBytes m1335))
    (h : RD fork blindAuctionBytecode msg g e0 1331 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1349 (blindAuction_block_1331_stack (msg := msg) (g := g) (C := C) (x1 := x1) (R := R) (m1335 := m1335)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1331 hF hstack hm1335 h)

/- Unsupported instruction boundary at pc 1349: call (0xf1). No RD transition is asserted. Summaries resume at pc 1350 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `blindAuction_block_1350_taken`. -/
abbrev blindAuction_block_1350_taken_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1350. -/
theorem blindAuction_block_1350_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1350 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1395 (blindAuction_block_1350_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1331) rfl).drop 18 1350 rfl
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
  have r10 := r9.push2 (1395 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1395) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1350_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1350 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1395 (blindAuction_block_1350_taken_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1350_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1350_fallthrough`. -/
abbrev blindAuction_block_1350_fallthrough_stack {rdata : ByteArray} {x0 : U256} {R : List U256} : List U256 :=
  ((BitVec.ofNat 256 rdata.size) :: (BitVec.ofNat 256 rdata.size) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1350. -/
theorem blindAuction_block_1350_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1350 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1363 (blindAuction_block_1350_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1331) rfl).drop 18 1350 rfl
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
  have r10 := r9.push2 (1395 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1350_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (equal (BitVec.ofNat 256 rdata.size) (0 : U256)) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1350 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1363 (blindAuction_block_1350_fallthrough_stack (rdata := rdata) (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1350_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1363`. -/
abbrev blindAuction_block_1363_stack {x0 : U256} {R : List U256} {m1365 : U256} : List U256 :=
  (x0 :: m1365 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1363`. -/
abbrev blindAuction_block_1363_memory {mem : ByteArray} {rdata : ByteArray} {m1365 : U256} : ByteArray :=
  (memoryWrite (grow (writeWord (writeWord mem (64 : U256) (m1365 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m1365 (BitVec.ofNat 256 rdata.size)) [((m1365 + (32 : U256)), (BitVec.ofNat 256 rdata.size))]) (m1365 + (32 : U256)).toNat (memoryReadBytes rdata 0 (BitVec.ofNat 256 rdata.size).toNat))

/-- Automatically generated RD summary for bytecode block at pc 1363. -/
theorem blindAuction_block_1363 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m1365 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm1365 : Holds mem 64 (wordBytes m1365))
    (hguard1390 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork blindAuctionBytecode msg g e0 1363 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1400 (blindAuction_block_1363_stack (x0 := x0) (R := R) (m1365 := m1365)) (blindAuction_block_1363_memory (mem := mem) (rdata := rdata) (m1365 := m1365)) rdata st (C + (75 + growCost mem [((64 : U256), 32)] + growCost (writeWord mem (64 : U256) (m1365 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) [(m1365, 32)] + 3 * wordCount (BitVec.ofNat 256 rdata.size).toNat + growCost (writeWord (writeWord mem (64 : U256) (m1365 + (bitwiseAnd ((BitVec.ofNat 256 rdata.size) + (63 : U256)) (bitwiseNot (31 : U256))))) m1365 (BitVec.ofNat 256 rdata.size)) [((m1365 + (32 : U256)), (BitVec.ofNat 256 rdata.size))])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1331) rfl).drop 29 1363 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1365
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
  have r23 := RD.genReturndatacopy r22 d22.head hguard1390
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (1400 : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1400) rfl rfl)
  exact RD.normalizeCounters r25 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1363_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m1365 : U256}
    (hstack : R.length + 6 ≤ 1024)
    (hm1365 : Holds mem 64 (wordBytes m1365))
    (hguard1390 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)
    (h : RD fork blindAuctionBytecode msg g e0 1363 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1400 (blindAuction_block_1363_stack (x0 := x0) (R := R) (m1365 := m1365)) (blindAuction_block_1363_memory (mem := mem) (rdata := rdata) (m1365 := m1365)) rdata st C' := by
  exact RD.pack (blindAuction_block_1363 hF hstack hm1365 hguard1390 h)

/-- Final stack for bytecode block summary `blindAuction_block_1395`. -/
abbrev blindAuction_block_1395_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (96 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1395. -/
theorem blindAuction_block_1395 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1395 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1400 (blindAuction_block_1395_stack (x0 := x0) (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1395) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (96 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1395_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1395 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1400 (blindAuction_block_1395_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1395 hF hstack h)

/-- Final stack for bytecode block summary `blindAuction_block_1400_taken`. -/
abbrev blindAuction_block_1400_taken_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1400. -/
theorem blindAuction_block_1400_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1400 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1413 (blindAuction_block_1400_taken_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1400) rfl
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
  have r7 := r6.push2 (1413 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1413) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1400_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1400 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1413 (blindAuction_block_1400_taken_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1400_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1400_fallthrough`. -/
abbrev blindAuction_block_1400_fallthrough_stack {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1400. -/
theorem blindAuction_block_1400_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1400 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1410 (blindAuction_block_1400_fallthrough_stack (x2 := x2) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1400) rfl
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
  have r7 := r6.push2 (1413 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1400_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x2 = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1400 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1410 (blindAuction_block_1400_fallthrough_stack (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1400_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1410. -/
theorem blindAuction_block_1410 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1410 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1400) rfl).drop 8 1410 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1413`. -/
abbrev blindAuction_block_1413_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1413. -/
theorem blindAuction_block_1413 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x11.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1413 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x11.toNat (blindAuction_block_1413_stack (R := R)) mem rdata st (C + (31)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1413) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head hvalid
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1413_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x11.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1413 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x11.toNat (blindAuction_block_1413_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1413 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1426_taken`. -/
abbrev blindAuction_block_1426_taken_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1426. -/
theorem blindAuction_block_1426_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1464 (blindAuction_block_1426_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1426) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1464 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1464) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1426_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1464 (blindAuction_block_1426_taken_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1426_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1426_fallthrough`. -/
abbrev blindAuction_block_1426_fallthrough_stack {msg : Message fork} {st : TransactionState} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1426. -/
theorem blindAuction_block_1426_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1437 (blindAuction_block_1426_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1426) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sload d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.timestamp d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.lt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1464 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1426_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (lessThan msg.blockEnv.timestamp (st.getStorage msg.currentTarget (U256.toBeBytes (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1426 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1437 (blindAuction_block_1426_fallthrough_stack (msg := msg) (st := st) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1426_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1437`. -/
abbrev blindAuction_block_1437_stack {x0 : U256} {R : List U256} {m1439 : U256} : List U256 :=
  (((36 : U256) + m1439) :: x0 :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1437`. -/
abbrev blindAuction_block_1437_memory {mem : ByteArray} {x0 : U256} {m1439 : U256} : ByteArray :=
  (writeWord (writeWord mem m1439 (bitwiseShl (225 : U256) (881797953 : U256))) (m1439 + (4 : U256)) x0)

/-- Automatically generated RD summary for bytecode block at pc 1437. -/
theorem blindAuction_block_1437 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m1439 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1439 : Holds mem 64 (wordBytes m1439))
    (h : RD fork blindAuctionBytecode msg g e0 1437 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_1437_stack (x0 := x0) (R := R) (m1439 := m1439)) (blindAuction_block_1437_memory (mem := mem) (x0 := x0) (m1439 := m1439)) rdata st (C + (56 + growCost mem [(m1439, 32)] + growCost (writeWord mem m1439 (bitwiseShl (225 : U256) (881797953 : U256))) [((m1439 + (4 : U256)), 32)])) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1426) rfl).drop 8 1437 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mloadHolds d1.head hm1439
  have d2 := d1.next 1 rfl
  have r3 := r2.push4 (881797953 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 5 rfl
  have r4 := r3.push1 (225 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.mstoreW d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (36 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (600 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 600) rfl rfl)
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1437_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256} {m1439 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm1439 : Holds mem 64 (wordBytes m1439))
    (h : RD fork blindAuctionBytecode msg g e0 1437 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 600 (blindAuction_block_1437_stack (x0 := x0) (R := R) (m1439 := m1439)) (blindAuction_block_1437_memory (mem := mem) (x0 := x0) (m1439 := m1439)) rdata st C' := by
  exact RD.pack (blindAuction_block_1437 hF hstack hm1439 h)

/-- Final stack for bytecode block summary `blindAuction_block_1464`. -/
abbrev blindAuction_block_1464_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `blindAuction_block_1464`. -/
abbrev blindAuction_block_1464_memory {msg : Message fork} {mem : ByteArray} {x1 : U256} {kb1482 : ByteArray} {m1484 : U256} : ByteArray :=
  (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482))

/-- Automatically generated RD summary for bytecode block at pc 1464. -/
theorem blindAuction_block_1464 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1482 : ByteArray} {m1484 : U256} {kb1516 : ByteArray} {m1518 m1529 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hk1482 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1482)
    (hks1482 : kb1482.size = 64)
    (hm1484 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 64 (wordBytes m1484))
    (hstatic : msg.isStatic = false)
    (hk1516 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) 0 kb1516)
    (hks1516 : kb1516.size = 32)
    (hm1518 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) m1484.toNat (wordBytes m1518))
    (hm1529 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) ((32 : U256) + m1484).toNat (wordBytes m1529))
    (h : RD fork blindAuctionBytecode msg g e0 1464 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1533 (blindAuction_block_1464_stack (R := R)) (blindAuction_block_1464_memory (msg := msg) (mem := mem) (x1 := x1) (kb1482 := kb1482) (m1484 := m1484)) rdata (sstoreState (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1482)) ((1 : U256) + (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))))) msg.currentTarget (U256.toBeBytes (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))) * (2 : U256)) + (keccak kb1516))) m1518) msg.currentTarget (U256.toBeBytes ((1 : U256) + (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))) * (2 : U256)) + (keccak kb1516)))) m1529) C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1464) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.caller d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (4 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (32 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (64 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup4 d14.head (by rd_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.keccakHolds d15.head hk1482 hks1482 rfl
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by rd_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.mloadHolds d17.head hm1484
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup4 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.swap3 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.mstoreW d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap4 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by rd_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.mstoreW d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.callvalue d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup2 d28.head (by rd_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup4 d29.head (by rd_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by rd_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.dup5 d34.head (by rd_ov)
  have d35 := d34.next 1 rfl
  obtain ⟨C1, hC1, r36⟩ := r35.sload d35.head (by rd_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (1 : U256) d36.head d36.data (by rd_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.dup2 d37.head (by rd_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head
  have d40 := d39.next 1 rfl
  have r41 := r40.dup8 d40.head (by rd_ov)
  have d41 := d40.next 1 rfl
  obtain ⟨C2, hC2, r42⟩ := r41.sstore d41.head hstatic
  have d42 := d41.next 1 rfl
  have r43 := r42.swap6 d42.head
  have d43 := d42.next 1 rfl
  have r44 := r43.dup6 d43.head (by rd_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.mstoreW d44.head
  have d45 := d44.next 1 rfl
  have r46 := r45.swap3 d45.head
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head
  have d47 := d46.next 1 rfl
  have r48 := r47.swap4 d47.head
  have d48 := d47.next 1 rfl
  have r49 := r48.keccakHolds d48.head hk1516 hks1516 rfl
  have d49 := d48.next 1 rfl
  have r50 := r49.swap1 d49.head
  have d50 := d49.next 1 rfl
  have r51 := r50.mloadHolds d50.head hm1518
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (2 : U256) d51.head d51.data (by rd_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.swap1 d52.head
  have d53 := d52.next 1 rfl
  have r54 := r53.swap3 d53.head
  have d54 := d53.next 1 rfl
  have r55 := r54.mul d54.head
  have d55 := d54.next 1 rfl
  have r56 := r55.add d55.head
  have d56 := d55.next 1 rfl
  have r57 := r56.swap1 d56.head
  have d57 := d56.next 1 rfl
  have r58 := r57.dup2 d57.head (by rd_ov)
  have d58 := d57.next 1 rfl
  obtain ⟨C3, hC3, r59⟩ := r58.sstore d58.head hstatic
  have d59 := d58.next 1 rfl
  have r60 := r59.swap1 d59.head
  have d60 := d59.next 1 rfl
  have r61 := r60.mloadHolds d60.head hm1529
  have d61 := d60.next 1 rfl
  have r62 := r61.swap2 d61.head
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head
  have d63 := d62.next 1 rfl
  obtain ⟨C4, hC4, r64⟩ := r63.sstore d63.head hstatic
  exact ⟨_, by omega, r64⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1464_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb1482 : ByteArray} {m1484 : U256} {kb1516 : ByteArray} {m1518 m1529 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hk1482 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 0 kb1482)
    (hks1482 : kb1482.size = 64)
    (hm1484 : Holds (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) 64 (wordBytes m1484))
    (hstatic : msg.isStatic = false)
    (hk1516 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) 0 kb1516)
    (hks1516 : kb1516.size = 32)
    (hm1518 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) m1484.toNat (wordBytes m1518))
    (hm1529 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord (writeWord mem (0 : U256) msg.caller.toU256) (32 : U256) (4 : U256)) (64 : U256) ((64 : U256) + m1484)) m1484 x1) ((32 : U256) + m1484) msg.value) (0 : U256) (keccak kb1482)) ((32 : U256) + m1484).toNat (wordBytes m1529))
    (h : RD fork blindAuctionBytecode msg g e0 1464 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1533 (blindAuction_block_1464_stack (R := R)) (blindAuction_block_1464_memory (msg := msg) (mem := mem) (x1 := x1) (kb1482 := kb1482) (m1484 := m1484)) rdata (sstoreState (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (keccak kb1482)) ((1 : U256) + (st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))))) msg.currentTarget (U256.toBeBytes (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))) * (2 : U256)) + (keccak kb1516))) m1518) msg.currentTarget (U256.toBeBytes ((1 : U256) + (((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1482))) * (2 : U256)) + (keccak kb1516)))) m1529) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1464 hF hstack hk1482 hks1482 hm1484 hstatic hk1516 hks1516 hm1518 hm1529 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1533`. -/
abbrev blindAuction_block_1533_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1533. -/
theorem blindAuction_block_1533 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x0.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1533 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x0.toNat (blindAuction_block_1533_stack (R := R)) mem rdata st (C + (8)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1464) rfl).drop 64 1533 rfl
  have r1 := r0.jump d0.head hvalid
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1533_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x0.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1533 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x0.toNat (blindAuction_block_1533_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1533 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1534_taken`. -/
abbrev blindAuction_block_1534_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1534. -/
theorem blindAuction_block_1534_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (greaterThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1534 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1551 (blindAuction_block_1534_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1534) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (6 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1551 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1551) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1534_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (greaterThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1534 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1551 (blindAuction_block_1534_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1534_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1534_fallthrough`. -/
abbrev blindAuction_block_1534_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1534. -/
theorem blindAuction_block_1534_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (greaterThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1534 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1545 (blindAuction_block_1534_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1534) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (6 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.gt d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1551 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1534_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (greaterThan x0 (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1534 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1545 (blindAuction_block_1534_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1534_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1545`. -/
abbrev blindAuction_block_1545_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1545. -/
theorem blindAuction_block_1545 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1545 (x0 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_1545_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1534) rfl).drop 8 1545 rfl
  have r1 := r0.pop d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1654 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1654) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1545_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1545 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_1545_stack (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1545 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1551. -/
theorem blindAuction_block_1551_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1551 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1618 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1551) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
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
  have r10 := r9.iszero d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1618 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1618) rfl rfl)
  exact ⟨_, by omega, r12⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1551_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1551 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1618 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1551_taken hF hstack hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 1551. -/
theorem blindAuction_block_1551_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1551 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1569 R mem rdata st C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1551) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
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
  have r10 := r9.iszero d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (1618 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond
  exact ⟨_, by omega, r12⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1551_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1551 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1569 R mem rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1551_fallthrough hF hstack hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1569`. -/
abbrev blindAuction_block_1569_stack {msg : Message fork} {st : TransactionState} {R : List U256} {kb1596 : ByteArray} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes (keccak kb1596))) :: (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256))) :: (1612 : U256) :: (0 : U256) :: (keccak kb1596) :: (st.getStorage msg.currentTarget (U256.toBeBytes (6 : U256))) :: R)

/-- Final memory for bytecode block summary `blindAuction_block_1569`. -/
abbrev blindAuction_block_1569_memory {msg : Message fork} {mem : ByteArray} {st : TransactionState} : ByteArray :=
  (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) (32 : U256) (7 : U256))

/-- Automatically generated RD summary for bytecode block at pc 1569. -/
theorem blindAuction_block_1569 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb1596 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1596 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) (32 : U256) (7 : U256)) 0 kb1596)
    (hks1596 : kb1596.size = 64)
    (h : RD fork blindAuctionBytecode msg g e0 1569 R mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 2045 (blindAuction_block_1569_stack (msg := msg) (st := st) (R := R) (kb1596 := kb1596)) (blindAuction_block_1569_memory (msg := msg) (mem := mem) (st := st)) rdata st C' := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1551) rfl).drop 12 1569 rfl
  have r1 := r0.push1 (6 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨C1, hC1, r2⟩ := r1.sload d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (5 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨C2, hC2, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (160 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.mstoreW d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (7 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (32 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (64 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup2 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk1596 hks1596 rfl
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨C3, hC3, r22⟩ := r21.sload d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (1612 : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup5 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (2045 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.jump d30.head (Examples.BlindAuction.Bytecode.jumpdest_code (t := 2045) rfl rfl)
  exact ⟨_, by omega, r31⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1569_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256} {kb1596 : ByteArray}
    (hstack : R.length + 7 ≤ 1024)
    (hk1596 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) (st.getStorage msg.currentTarget (U256.toBeBytes (5 : U256))))) (32 : U256) (7 : U256)) 0 kb1596)
    (hks1596 : kb1596.size = 64)
    (h : RD fork blindAuctionBytecode msg g e0 1569 R mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 2045 (blindAuction_block_1569_stack (msg := msg) (st := st) (R := R) (kb1596 := kb1596)) (blindAuction_block_1569_memory (msg := msg) (mem := mem) (st := st)) rdata st C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1569 hF hstack hk1596 hks1596 h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1612`. -/
abbrev blindAuction_block_1612_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1612. -/
theorem blindAuction_block_1612 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1612 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1618 (blindAuction_block_1612_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1612) rfl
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
theorem blindAuction_block_1612_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1612 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1618 (blindAuction_block_1612_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1612 hF hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1618`. -/
abbrev blindAuction_block_1618_stack {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((1 : U256) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1618. -/
theorem blindAuction_block_1618 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1618 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_1618_stack (x1 := x1) (x2 := x2) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (6 : U256)) x1) msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) (bitwiseAnd (bitwiseNot ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) ((sstoreState st msg.currentTarget (U256.toBeBytes (6 : U256)) x1).getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))) C' := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1618) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (6 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (5 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup1 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨C2, hC2, r9⟩ := r8.sload d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (1 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push1 (1 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (160 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.sub d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.not d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (1 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (160 : U256) d18.head d18.data (by rd_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.dup5 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head
  have d25 := d24.next 1 rfl
  obtain ⟨C3, hC3, r26⟩ := r25.sstore d25.head hstatic
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (1 : U256) d26.head d26.data (by rd_ov)
  exact ⟨_, by omega, r27⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1618_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork blindAuctionBytecode msg g e0 1618 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1654 (blindAuction_block_1618_stack (x1 := x1) (x2 := x2) (R := R)) mem rdata (sstoreState (sstoreState st msg.currentTarget (U256.toBeBytes (6 : U256)) x1) msg.currentTarget (U256.toBeBytes (5 : U256)) (bitwiseOr (bitwiseAnd x2 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) (bitwiseAnd (bitwiseNot ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) ((sstoreState st msg.currentTarget (U256.toBeBytes (6 : U256)) x1).getStorage msg.currentTarget (U256.toBeBytes (5 : U256)))))) C' := by
  obtain ⟨C, -, h⟩ := blindAuction_block_1618 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `blindAuction_block_1654`. -/
abbrev blindAuction_block_1654_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1654. -/
theorem blindAuction_block_1654 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x3.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1654 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 x3.toNat (blindAuction_block_1654_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1654) rfl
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
theorem blindAuction_block_1654_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations blindAuctionBytecode) x3.toNat = true)
    (h : RD fork blindAuctionBytecode msg g e0 1654 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 x3.toNat (blindAuction_block_1654_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1654 hF hvalid h)

/-- Final stack for bytecode block summary `blindAuction_block_1660_taken`. -/
abbrev blindAuction_block_1660_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1660. -/
theorem blindAuction_block_1660_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1660 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1677 (blindAuction_block_1660_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1660) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (1677 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1677) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1660_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1660 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1677 (blindAuction_block_1660_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1660_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1660_fallthrough`. -/
abbrev blindAuction_block_1660_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1660. -/
theorem blindAuction_block_1660_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1660 (x0 :: x1 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1674 (blindAuction_block_1660_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1660) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (64 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (1677 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1660_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (64 : U256))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1660 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1674 (blindAuction_block_1660_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1660_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1674. -/
theorem blindAuction_block_1674 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1674 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1660) rfl).drop 11 1674 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

/-- Final stack for bytecode block summary `blindAuction_block_1677_taken`. -/
abbrev blindAuction_block_1677_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1677. -/
theorem blindAuction_block_1677_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (equal (loadWord msg.data x2.toNat 32) (bitwiseAnd (loadWord msg.data x2.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1677 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1699 (blindAuction_block_1677_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1677) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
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
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.eq d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1699 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiT d13.head hcond (Examples.BlindAuction.Bytecode.jumpdest_code (t := 1699) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1677_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (equal (loadWord msg.data x2.toNat 32) (bitwiseAnd (loadWord msg.data x2.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) ≠ 0)
    (h : RD fork blindAuctionBytecode msg g e0 1677 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1699 (blindAuction_block_1677_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1677_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `blindAuction_block_1677_fallthrough`. -/
abbrev blindAuction_block_1677_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1677. -/
theorem blindAuction_block_1677_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (equal (loadWord msg.data x2.toNat 32) (bitwiseAnd (loadWord msg.data x2.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1677 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork blindAuctionBytecode msg g e0 1696 (blindAuction_block_1677_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (47)) := by
  have r0 := h
  have d0 := Examples.BlindAuction.Bytecode.decodes_code hF (t := 1677) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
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
  have r9 := r8.dup2 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.eq d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (1699 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jumpiNT d13.head hcond
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem blindAuction_block_1677_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (equal (loadWord msg.data x2.toNat 32) (bitwiseAnd (loadWord msg.data x2.toNat 32) ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)))) = 0)
    (h : RD fork blindAuctionBytecode msg g e0 1677 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork blindAuctionBytecode msg g e0 1696 (blindAuction_block_1677_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (blindAuction_block_1677_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1696. -/
theorem blindAuction_block_1696 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork blindAuctionBytecode msg g e0 1696 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := (Examples.BlindAuction.Bytecode.decodes_code hF (t := 1677) rfl).drop 14 1696 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head

end BlindAuction.RuntimeBlocks
