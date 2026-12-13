import Reasoning.Reach
import Reasoning.Memory
import Reasoning.JumpDest
import Examples.StringStoreLite.Bytecode

namespace Examples.StringStoreLite.RuntimeBlocks

open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `ssl_block_453`. -/
abbrev ssl_block_453_stack {msg : Message fork} {st : TransactionState} {x1 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: (465 : U256) :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 453. -/
theorem ssl_block_453 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 453 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_453_stack (msg := msg) (st := st) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 453) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (465 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (869 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl)
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_453_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 453 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_453_stack (msg := msg) (st := st) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_453 hF hstack h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 465. -/
theorem ssl_block_465_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan (31 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 465 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 483 (x0 :: x1 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) (0 : U256)) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 465) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sstore d3.head hstatic
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (31 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (483 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 483) rfl rfl)
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_465_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan (31 : U256) x0) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 465 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 483 (x0 :: x1 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) (0 : U256)) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_465_taken hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Automatically generated RD summary for bytecode block at pc 465. -/
theorem ssl_block_465_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan (31 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 465 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 477 (x0 :: x1 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) (0 : U256)) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 465) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sstore d3.head hstatic
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (31 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.lt d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (483 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond
  exact ⟨_, by omega, r9⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_465_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hcond : (lessThan (31 : U256) x0) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 465 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 477 (x0 :: x1 :: R) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) (0 : U256)) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_465_fallthrough hF hstack hstatic hcond h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_477`. -/
abbrev ssl_block_477_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 477. -/
theorem ssl_block_477 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 477 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 509 (ssl_block_477_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 465) rfl).drop 9 477 rfl
  have r1 := r0.pop d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (509 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 509) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_477_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 477 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 509 (ssl_block_477_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_477 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_483`. -/
abbrev ssl_block_483_stack {x0 : U256} {R : List U256} {kb497 : ByteArray} : List U256 :=
  ((div ((31 : U256) + x0) (32 : U256)) :: (keccak kb497) :: (508 : U256) :: R)

/-- Final memory for bytecode block summary `ssl_block_483`. -/
abbrev ssl_block_483_memory {mem : ByteArray} {x1 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x1)

/-- Automatically generated RD summary for bytecode block at pc 483. -/
theorem ssl_block_483 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb497 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk497 : Holds (writeWord mem (0 : U256) x1) 0 kb497)
    (hks497 : kb497.size = 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 483 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 511 (ssl_block_483_stack (x0 := x0) (R := R) (kb497 := kb497)) (ssl_block_483_memory (mem := mem) (x1 := x1)) rdata st (C + (54 + growCost mem [((0 : U256), 32)] + keccak256Cost (32 : U256))) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 483) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.div d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mstoreW d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (32 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head hk497 hks497 rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (508 : U256) d13.head d13.data (by rd_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.swap2 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (511 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 511) rfl rfl)
  exact RD.normalizeCounters r18 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_483_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb497 : ByteArray}
    (hstack : R.length + 4 ≤ 1024)
    (hk497 : Holds (writeWord mem (0 : U256) x1) 0 kb497)
    (hks497 : kb497.size = 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 483 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 511 (ssl_block_483_stack (x0 := x0) (R := R) (kb497 := kb497)) (ssl_block_483_memory (mem := mem) (x1 := x1)) rdata st C' := by
  exact RD.pack (ssl_block_483 hF hstack hk497 hks497 h)

/-- Automatically generated RD summary for bytecode block at pc 508. -/
theorem ssl_block_508 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 508 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 509 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 508) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_508_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 508 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 509 R mem rdata st C' := by
  exact RD.pack (ssl_block_508 hF h)

/-- Final stack for bytecode block summary `ssl_block_509`. -/
abbrev ssl_block_509_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 509. -/
theorem ssl_block_509 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x0.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 509 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x0.toNat (ssl_block_509_stack (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 509) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head hvalid
  exact RD.normalizeCounters r2 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_509_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x0.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 509 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x0.toNat (ssl_block_509_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_509 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_511`. -/
abbrev ssl_block_511_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 511. -/
theorem ssl_block_511 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 511 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 513 (ssl_block_511_stack (R := R)) mem rdata st (C + (3)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 511) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  exact RD.normalizeCounters r2 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_511_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 511 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 513 (ssl_block_511_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_511 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 513. -/
theorem ssl_block_513_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x0)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 513 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 535 (x0 :: x1 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 513) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (535 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 535) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_513_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x0)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 513 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 535 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_513_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 513. -/
theorem ssl_block_513_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x0)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 513 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 522 (x0 :: x1 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 513) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (535 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_513_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x0)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 513 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 522 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_513_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_522`. -/
abbrev ssl_block_522_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (((1 : U256) + x0) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 522. -/
theorem ssl_block_522 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 522 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 513 (ssl_block_522_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (x0 + x2)) (0 : U256)) C' := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 513) rfl).drop 7 522 rfl
  have r1 := r0.dup3 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (513 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 513) rfl rfl)
  exact ⟨_, by omega, r10⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_522_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 522 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 513 (ssl_block_522_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes (x0 + x2)) (0 : U256)) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_522 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_535`. -/
abbrev ssl_block_535_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 535. -/
theorem ssl_block_535 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 535 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_535_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 535) rfl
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
theorem ssl_block_535_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 535 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_535_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_535 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 540. -/
theorem ssl_block_540 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 540 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 540) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 544. -/
theorem ssl_block_544 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 544 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 544) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 548. -/
theorem ssl_block_548 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 548 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 548) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 552. -/
theorem ssl_block_552 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 552 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 552) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Automatically generated RD summary for bytecode block at pc 556. -/
theorem ssl_block_556 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 556 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 556) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head

/-- Final stack for bytecode block summary `ssl_block_560_taken`. -/
abbrev ssl_block_560_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 560. -/
theorem ssl_block_560_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 560 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 581 (ssl_block_560_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 560) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (581 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 581) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_560_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 560 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 581 (ssl_block_560_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_560_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_560_fallthrough`. -/
abbrev ssl_block_560_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 560. -/
theorem ssl_block_560_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 560 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 573 (ssl_block_560_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 560) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (31 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.slt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (581 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_560_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (signedLessThan (x0 + (31 : U256)) x1) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 560 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 573 (ssl_block_560_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_560_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_573`. -/
abbrev ssl_block_573_stack {R : List U256} : List U256 :=
  ((580 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 573. -/
theorem ssl_block_573 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 573 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 548 (ssl_block_573_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 560) rfl).drop 10 573 rfl
  have r1 := r0.push2 (580 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (548 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 548) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_573_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 573 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 548 (ssl_block_573_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_573 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 580. -/
theorem ssl_block_580 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 580 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 581 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 580) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_580_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 580 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 581 R mem rdata st C' := by
  exact RD.pack (ssl_block_580 hF h)

/-- Final stack for bytecode block summary `ssl_block_581_taken`. -/
abbrev ssl_block_581_taken_stack {msg : Message fork} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 581. -/
theorem ssl_block_581_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 581 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 610 (ssl_block_581_taken_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 581) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push8 (0xffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 9 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (610 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 610) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_581_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 581 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 610 (ssl_block_581_taken_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_581_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_581_fallthrough`. -/
abbrev ssl_block_581_fallthrough_stack {msg : Message fork} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data x2.toNat 32) :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 581. -/
theorem ssl_block_581_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 581 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 602 (ssl_block_581_fallthrough_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 581) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push8 (0xffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 9 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (610 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_581_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data x2.toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 581 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 602 (ssl_block_581_fallthrough_stack (msg := msg) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_581_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_602`. -/
abbrev ssl_block_602_stack {R : List U256} : List U256 :=
  ((609 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 602. -/
theorem ssl_block_602 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 602 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 552 (ssl_block_602_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 581) rfl).drop 11 602 rfl
  have r1 := r0.push2 (609 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (552 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 552) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_602_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 602 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 552 (ssl_block_602_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_602 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 609. -/
theorem ssl_block_609 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 609 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 610 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 609) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_609_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 609 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 610 R mem rdata st C' := by
  exact RD.pack (ssl_block_609 hF h)

/-- Final stack for bytecode block summary `ssl_block_610_taken`. -/
abbrev ssl_block_610_taken_stack {x0 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: (x2 + (32 : U256)) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 610. -/
theorem ssl_block_610_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (32 : U256)) + (x0 * (1 : U256))) x3)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 610 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 638 (ssl_block_610_taken_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (54)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 610) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup4 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.iszero d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (638 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 638) rfl rfl)
  exact RD.normalizeCounters r16 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_610_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (32 : U256)) + (x0 * (1 : U256))) x3)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 610 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 638 (ssl_block_610_taken_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_610_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_610_fallthrough`. -/
abbrev ssl_block_610_fallthrough_stack {x0 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  (x0 :: (x2 + (32 : U256)) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 610. -/
theorem ssl_block_610_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (32 : U256)) + (x0 * (1 : U256))) x3)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 610 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 630 (ssl_block_610_fallthrough_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (54)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 610) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup4 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.iszero d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (638 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond
  exact RD.normalizeCounters r16 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_610_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (greaterThan ((x2 + (32 : U256)) + (x0 * (1 : U256))) x3)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 610 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 630 (ssl_block_610_fallthrough_stack (x0 := x0) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_610_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_630`. -/
abbrev ssl_block_630_stack {R : List U256} : List U256 :=
  ((637 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 630. -/
theorem ssl_block_630 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 630 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 556 (ssl_block_630_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 610) rfl).drop 16 630 rfl
  have r1 := r0.push2 (637 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (556 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 556) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_630_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 630 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 556 (ssl_block_630_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_630 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 637. -/
theorem ssl_block_637 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 637 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 638 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 637) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_637_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 637 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 638 R mem rdata st C' := by
  exact RD.pack (ssl_block_637 hF h)

/-- Final stack for bytecode block summary `ssl_block_638`. -/
abbrev ssl_block_638_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 638. -/
theorem ssl_block_638 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 638 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_638_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 638) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_638_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 638 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_638_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_638 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_645_taken`. -/
abbrev ssl_block_645_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem ssl_block_645_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 645 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 667 (ssl_block_645_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 645) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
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
  have r10 := r9.push2 (667 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 667) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_645_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 645 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 667 (ssl_block_645_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_645_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_645_fallthrough`. -/
abbrev ssl_block_645_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 645. -/
theorem ssl_block_645_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 645 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 659 (ssl_block_645_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 645) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (32 : U256) d3.head d3.data (by rd_ov)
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
  have r10 := r9.push2 (667 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_645_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero (signedLessThan (x1 - x0) (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 645 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 659 (ssl_block_645_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_645_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_659`. -/
abbrev ssl_block_659_stack {R : List U256} : List U256 :=
  ((666 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 659. -/
theorem ssl_block_659 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 659 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 540 (ssl_block_659_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 645) rfl).drop 11 659 rfl
  have r1 := r0.push2 (666 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (540 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 540) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_659_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 659 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 540 (ssl_block_659_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_659 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 666. -/
theorem ssl_block_666 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 666 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 667 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 666) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_666_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 666 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 667 R mem rdata st C' := by
  exact RD.pack (ssl_block_666 hF h)

/-- Final stack for bytecode block summary `ssl_block_667_taken`. -/
abbrev ssl_block_667_taken_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x2 + (0 : U256)).toNat 32) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 667. -/
theorem ssl_block_667_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x2 + (0 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 667 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 696 (ssl_block_667_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 667) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.calldataload d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push8 (0xffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 9 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (696 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 696) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_667_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x2 + (0 : U256)).toNat 32) (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 667 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 696 (ssl_block_667_taken_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_667_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_667_fallthrough`. -/
abbrev ssl_block_667_fallthrough_stack {msg : Message fork} {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((loadWord msg.data (x2 + (0 : U256)).toNat 32) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 667. -/
theorem ssl_block_667_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x2 + (0 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 667 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 688 (ssl_block_667_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (37)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 667) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.calldataload d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push8 (0xffffffffffffffff : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 9 rfl
  have r7 := r6.dup2 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (696 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_667_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (isZero (greaterThan (loadWord msg.data (x2 + (0 : U256)).toNat 32) (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 667 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 688 (ssl_block_667_fallthrough_stack (msg := msg) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_667_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_688`. -/
abbrev ssl_block_688_stack {R : List U256} : List U256 :=
  ((695 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 688. -/
theorem ssl_block_688 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 688 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 544 (ssl_block_688_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 667) rfl).drop 11 688 rfl
  have r1 := r0.push2 (695 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (544 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 544) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_688_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 688 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 544 (ssl_block_688_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_688 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 695. -/
theorem ssl_block_695 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 695 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 696 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 695) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_695_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 695 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 696 R mem rdata st C' := by
  exact RD.pack (ssl_block_695 hF h)

/-- Final stack for bytecode block summary `ssl_block_696`. -/
abbrev ssl_block_696_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  ((x3 + x0) :: x4 :: (708 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 696. -/
theorem ssl_block_696 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 696 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 560 (ssl_block_696_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 696) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (708 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup7 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (560 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 560) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_696_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 696 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 560 (ssl_block_696_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_696 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_708`. -/
abbrev ssl_block_708_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 708. -/
theorem ssl_block_708 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x7.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 708 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x7.toNat (ssl_block_708_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 708) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap3 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.jump d11.head hvalid
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_708_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x7.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 708 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x7.toNat (ssl_block_708_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_708 hF hvalid h)

end Examples.StringStoreLite.RuntimeBlocks
