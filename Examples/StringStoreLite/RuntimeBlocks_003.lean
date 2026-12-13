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

/-- Final stack for bytecode block summary `ssl_block_720`. -/
abbrev ssl_block_720_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 720. -/
theorem ssl_block_720 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 720 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_720_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 720) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_720_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 720 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_720_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_720 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_729`. -/
abbrev ssl_block_729_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (738 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 729. -/
theorem ssl_block_729 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 729 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 720 (ssl_block_729_stack (x0 := x0) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 729) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (738 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (720 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 720) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_729_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 729 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 720 (ssl_block_729_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_729 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_738`. -/
abbrev ssl_block_738_stack {R : List U256} : List U256 :=
  R

/-- Final memory for bytecode block summary `ssl_block_738`. -/
abbrev ssl_block_738_memory {mem : ByteArray} {x0 : U256} {x2 : U256} : ByteArray :=
  (writeWord mem x2 x0)

/-- Automatically generated RD summary for bytecode block at pc 738. -/
theorem ssl_block_738 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 738 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_738_stack (R := R)) (ssl_block_738_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st (C + (19 + growCost mem [(x2, 32)])) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 738) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mstoreW d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_738_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 738 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_738_stack (R := R)) (ssl_block_738_memory (mem := mem) (x0 := x0) (x2 := x2)) rdata st C' := by
  exact RD.pack (ssl_block_738 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_744`. -/
abbrev ssl_block_744_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (x0 + (0 : U256)) :: (763 : U256) :: (x0 + (32 : U256)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 744. -/
theorem ssl_block_744 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 744 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 729 (ssl_block_744_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 744) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (763 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (729 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 729) rfl rfl)
  exact RD.normalizeCounters r14 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_744_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 744 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 729 (ssl_block_744_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_744 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_763`. -/
abbrev ssl_block_763_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 763. -/
theorem ssl_block_763 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 763 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_763_stack (x0 := x0) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 763) rfl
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
theorem ssl_block_763_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 763 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_763_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_763 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_769`. -/
abbrev ssl_block_769_stack {R : List U256} {m772 : U256} : List U256 :=
  (m772 :: R)

/-- Automatically generated RD summary for bytecode block at pc 769. -/
theorem ssl_block_769 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m772 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm772 : Holds mem x0.toNat (wordBytes m772))
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 769 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_769_stack (R := R) (m772 := m772)) mem rdata st (C + (30)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 769) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm772
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.jump d9.head hvalid
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_769_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {m772 : U256}
    (hstack : R.length + 4 ≤ 1024)
    (hm772 : Holds mem x0.toNat (wordBytes m772))
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 769 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_769_stack (R := R) (m772 := m772)) mem rdata st C' := by
  exact RD.pack (ssl_block_769 hF hstack hm772 hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 779. -/
theorem ssl_block_779 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 779 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 779) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push32 (0x4e487b7100000000000000000000000000000000000000000000000000000000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 33 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (65 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (36 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRev r9 d9.head

/-- Automatically generated RD summary for bytecode block at pc 824. -/
theorem ssl_block_824 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 824 R mem rdata st C)
    : RDrev fork msg e0 := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 824) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push32 (0x4e487b7100000000000000000000000000000000000000000000000000000000 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 33 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mstoreW d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (34 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.mstoreW d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (36 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRev r9 d9.head

/-- Final stack for bytecode block summary `ssl_block_869_taken`. -/
abbrev ssl_block_869_taken_stack {x0 : U256} {R : List U256} : List U256 :=
  ((bitwiseAnd x0 (1 : U256)) :: (div x0 (2 : U256)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 869. -/
theorem ssl_block_869_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (bitwiseAnd x0 (1 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 869 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 892 (ssl_block_869_taken_stack (x0 := x0) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 869) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (892 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 892) rfl rfl)
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_869_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (bitwiseAnd x0 (1 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 869 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 892 (ssl_block_869_taken_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_869_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_869_fallthrough`. -/
abbrev ssl_block_869_fallthrough_stack {x0 : U256} {R : List U256} : List U256 :=
  ((bitwiseAnd x0 (1 : U256)) :: (div x0 (2 : U256)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 869. -/
theorem ssl_block_869_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (bitwiseAnd x0 (1 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 869 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 886 (ssl_block_869_fallthrough_stack (x0 := x0) (R := R)) mem rdata st (C + (44)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 869) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (2 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (892 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_869_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (bitwiseAnd x0 (1 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 869 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 886 (ssl_block_869_fallthrough_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_869_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_886`. -/
abbrev ssl_block_886_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: (bitwiseAnd x1 (127 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 886. -/
theorem ssl_block_886 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 886 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 892 (ssl_block_886_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 869) rfl).drop 13 886 rfl
  have r1 := r0.push1 (127 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.and d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_886_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 886 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 892 (ssl_block_886_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_886 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 892. -/
theorem ssl_block_892_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (x0 - (lessThan x1 (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 892 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 911 (x0 :: x1 :: R) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 892) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (911 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 911) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_892_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (x0 - (lessThan x1 (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 892 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 911 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_892_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 892. -/
theorem ssl_block_892_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (x0 - (lessThan x1 (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 892 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 903 (x0 :: x1 :: R) mem rdata st (C + (29)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 892) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (911 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_892_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (x0 - (lessThan x1 (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 892 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 903 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_892_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_903`. -/
abbrev ssl_block_903_stack {R : List U256} : List U256 :=
  ((910 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 903. -/
theorem ssl_block_903 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 903 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 824 (ssl_block_903_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 892) rfl).drop 8 903 rfl
  have r1 := r0.push2 (910 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (824 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 824) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_903_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 903 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 824 (ssl_block_903_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_903 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 910. -/
theorem ssl_block_910 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 910 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 911 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 910) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_910_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 910 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 911 R mem rdata st C' := by
  exact RD.pack (ssl_block_910 hF h)

/-- Final stack for bytecode block summary `ssl_block_911`. -/
abbrev ssl_block_911_stack {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 911. -/
theorem ssl_block_911 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 911 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_911_stack (x1 := x1) (R := R)) mem rdata st (C + (19)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 911) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_911_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 911 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_911_stack (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_911 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_917`. -/
abbrev ssl_block_917_stack {R : List U256} {kb928 : ByteArray} : List U256 :=
  ((keccak kb928) :: R)

/-- Final memory for bytecode block summary `ssl_block_917`. -/
abbrev ssl_block_917_memory {mem : ByteArray} {x0 : U256} : ByteArray :=
  (writeWord mem (0 : U256) x0)

/-- Automatically generated RD summary for bytecode block at pc 917. -/
theorem ssl_block_917 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb928 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk928 : Holds (writeWord mem (0 : U256) x0) 0 kb928)
    (hks928 : kb928.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 917 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_917_stack (R := R) (kb928 := kb928)) (ssl_block_917_memory (mem := mem) (x0 := x0)) rdata st (C + (45 + growCost mem [((0 : U256), 32)] + keccak256Cost (32 : U256))) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 917) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (32 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push0 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.keccakHolds d10.head hk928 hks928 rfl
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.jump d16.head hvalid
  exact RD.normalizeCounters r17 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_917_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb928 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk928 : Holds (writeWord mem (0 : U256) x0) 0 kb928)
    (hks928 : kb928.size = 32)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 917 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_917_stack (R := R) (kb928 := kb928)) (ssl_block_917_memory (mem := mem) (x0 := x0)) rdata st C' := by
  exact RD.pack (ssl_block_917 hF hstack hk928 hks928 hvalid h)

/-- Final stack for bytecode block summary `ssl_block_935`. -/
abbrev ssl_block_935_stack {x0 : U256} {R : List U256} : List U256 :=
  ((div (x0 + (31 : U256)) (32 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 935. -/
theorem ssl_block_935 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 935 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_935_stack (x0 := x0) (R := R)) mem rdata st (C + (41)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 935) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (31 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.div d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head hvalid
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_935_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 935 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_935_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_935 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_950`. -/
abbrev ssl_block_950_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((bitwiseShl x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 950. -/
theorem ssl_block_950 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 950 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_950_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 950) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.jump d11.head hvalid
  exact RD.normalizeCounters r12 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_950_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 950 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_950_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_950 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_962`. -/
abbrev ssl_block_962_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 * (8 : U256)) :: (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256) :: (1009 : U256) :: (x1 * (8 : U256)) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 962. -/
theorem ssl_block_962 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 962 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 950 (ssl_block_962_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (34)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 962) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (8 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1009 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.push32 (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 33 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (950 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 950) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_962_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 962 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 950 (ssl_block_962_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_962 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1009`. -/
abbrev ssl_block_1009_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {R : List U256} : List U256 :=
  (x1 :: x5 :: (1019 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1009. -/
theorem ssl_block_1009 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1009 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 950 (ssl_block_1009_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1009) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1019 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup7 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (950 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 950) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1009_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1009 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 950 (ssl_block_1009_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1009 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1019`. -/
abbrev ssl_block_1019_stack {x0 : U256} {x1 : U256} {x4 : U256} {R : List U256} : List U256 :=
  ((bitwiseOr (bitwiseAnd x4 (bitwiseNot x1)) (bitwiseAnd x0 x1)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1019. -/
theorem ssl_block_1019 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x7.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1019 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x7.toNat (ssl_block_1019_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R)) mem rdata st (C + (67)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1019) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap6 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.not d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.swap4 d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.pop d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup7 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.dup5 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.or d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap3 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.pop d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.pop d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap4 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap3 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.pop d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.pop d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.pop d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.jump d23.head hvalid
  exact RD.normalizeCounters r24 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1019_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x7.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1019 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x7.toNat (ssl_block_1019_stack (x0 := x0) (x1 := x1) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1019 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1043`. -/
abbrev ssl_block_1043_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1043. -/
theorem ssl_block_1043 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1043 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_1043_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1043) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1043_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1043 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_1043_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1043 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1052`. -/
abbrev ssl_block_1052_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1068 : U256) :: (1073 : U256) :: (1078 : U256) :: (0 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1052. -/
theorem ssl_block_1052 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1052 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 720 (ssl_block_1052_stack (x0 := x0) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1052) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1078 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (1073 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (1068 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (720 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 720) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1052_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1052 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 720 (ssl_block_1052_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1052 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1068. -/
theorem ssl_block_1068 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1068 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1043 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1068) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1043 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1043) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1068_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1068 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1043 R mem rdata st C' := by
  exact RD.pack (ssl_block_1068 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1073. -/
theorem ssl_block_1073 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1073 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 720 R mem rdata st (C + (12)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1073) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (720 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 720) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1073_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1073 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 720 R mem rdata st C' := by
  exact RD.pack (ssl_block_1073 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1078`. -/
abbrev ssl_block_1078_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1078. -/
theorem ssl_block_1078 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1078 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1078_stack (x0 := x0) (R := R)) mem rdata st (C + (22)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1078) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1078_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1078 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1078_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1078 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1085`. -/
abbrev ssl_block_1085_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1085. -/
theorem ssl_block_1085 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1085 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_1085_stack (x0 := x0) (R := R)) mem rdata st (C + (27)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1085) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1085_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x1.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1085 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x1.toNat (ssl_block_1085_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1085 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1094`. -/
abbrev ssl_block_1094_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: (1103 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1094. -/
theorem ssl_block_1094 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1094 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1052 (ssl_block_1094_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1094) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1103 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1052 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1052) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1094_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1094 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1052 (ssl_block_1094_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1094 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1103`. -/
abbrev ssl_block_1103_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1115 : U256) :: (1123 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1103. -/
theorem ssl_block_1103 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1103 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1085 (ssl_block_1103_stack (x0 := x0) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1103) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1123 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (1115 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1085 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1085) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1103_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1103 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1085 (ssl_block_1103_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1103 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1115`. -/
abbrev ssl_block_1115_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes x3)) :: x4 :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1115. -/
theorem ssl_block_1115 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1115 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 962 (ssl_block_1115_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1115) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (962 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 962) rfl rfl)
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1115_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1115 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 962 (ssl_block_1115_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1115 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1123`. -/
abbrev ssl_block_1123_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1123. -/
theorem ssl_block_1123 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x5.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1123 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 x5.toNat (ssl_block_1123_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1123) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sstore d2.head hstatic
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid
  exact ⟨_, by omega, r8⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1123_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x5.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1123 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x5.toNat (ssl_block_1123_stack (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x2) x0) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1123 hF hstack hstatic hvalid h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1131`. -/
abbrev ssl_block_1131_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1131. -/
theorem ssl_block_1131 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x0.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1131 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x0.toNat (ssl_block_1131_stack (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1131) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1131_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x0.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1131 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x0.toNat (ssl_block_1131_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1131 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1138`. -/
abbrev ssl_block_1138_stack {R : List U256} : List U256 :=
  ((1146 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1138. -/
theorem ssl_block_1138 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1138 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1131 (ssl_block_1138_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1138) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1146 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (1131 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1131) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1138_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1138 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1131 (ssl_block_1138_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1138 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1146`. -/
abbrev ssl_block_1146_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x1 :: x2 :: x0 :: (1157 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1146. -/
theorem ssl_block_1146 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1146 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1094 (ssl_block_1146_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1146) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1157 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1094 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1094) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1146_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1146 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1094 (ssl_block_1146_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1146 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1157`. -/
abbrev ssl_block_1157_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1157. -/
theorem ssl_block_1157 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1157 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1157_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1157) rfl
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
theorem ssl_block_1157_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1157 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1157_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1157 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1162`. -/
abbrev ssl_block_1162_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1162. -/
theorem ssl_block_1162 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1162 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1164 (ssl_block_1162_stack (R := R)) mem rdata st (C + (3)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1162) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  exact RD.normalizeCounters r2 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1162_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1162 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1164 (ssl_block_1162_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1162 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1164. -/
theorem ssl_block_1164_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1195 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1164) rfl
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
  have r6 := r5.push2 (1195 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1195) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1164_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1195 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1164_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1164. -/
theorem ssl_block_1164_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1173 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1164) rfl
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
  have r6 := r5.push2 (1195 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1164_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1173 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1164_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1173`. -/
abbrev ssl_block_1173_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((x1 + x0) :: (0 : U256) :: (1184 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1173. -/
theorem ssl_block_1173 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1173 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1138 (ssl_block_1173_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1164) rfl).drop 7 1173 rfl
  have r1 := r0.push2 (1184 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1138 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1138) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1173_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1173 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1138 (ssl_block_1173_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1173 hF hstack h)

end Examples.StringStoreLite.RuntimeBlocks
