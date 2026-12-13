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

/-- Final stack for bytecode block summary `ssl_block_1184`. -/
abbrev ssl_block_1184_stack {x0 : U256} {R : List U256} : List U256 :=
  ((x0 + (1 : U256)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1184. -/
theorem ssl_block_1184 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1184 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1164 (ssl_block_1184_stack (x0 := x0) (R := R)) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1184) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (1164 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1164) rfl rfl)
  exact RD.normalizeCounters r8 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1184_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1184 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1164 (ssl_block_1184_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1184 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1195`. -/
abbrev ssl_block_1195_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1195. -/
theorem ssl_block_1195 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1195 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1195_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1195) rfl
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
theorem ssl_block_1195_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1195 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1195_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1195 hF hvalid h)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem ssl_block_1200_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 (31 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1200 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1278 (x0 :: x1 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1200) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1278 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1278) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1200_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 (31 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1200 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1278 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1200_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem ssl_block_1200_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 (31 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1200 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1200) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1278 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1200_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (isZero (greaterThan x1 (31 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1200 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1200_fallthrough hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1210. -/
theorem ssl_block_1210_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1277 (x0 :: x1 :: x2 :: R) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1200) rfl).drop 7 1210 rfl
  have r1 := r0.dup3 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1277 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1277) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1210_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1277 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1210_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1210. -/
theorem ssl_block_1210_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1218 (x0 :: x1 :: x2 :: R) mem rdata st (C + (25)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1200) rfl).drop 7 1210 rfl
  have r1 := r0.dup3 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1277 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1210_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (greaterThan x1 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1210 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1218 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1210_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1218`. -/
abbrev ssl_block_1218_stack {x0 : U256} {R : List U256} : List U256 :=
  (x0 :: (1226 : U256) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1218. -/
theorem ssl_block_1218 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1218 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 917 (ssl_block_1218_stack (x0 := x0) (R := R)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1200) rfl).drop 13 1218 rfl
  have r1 := r0.push2 (1226 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (917 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 917) rfl rfl)
  exact RD.normalizeCounters r4 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1218_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1218 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 917 (ssl_block_1218_stack (x0 := x0) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1218 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1226`. -/
abbrev ssl_block_1226_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: (1235 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1226. -/
theorem ssl_block_1226 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1226 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 935 (ssl_block_1226_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1226) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1235 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (935 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 935) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1226_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1226 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 935 (ssl_block_1226_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1226 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1235`. -/
abbrev ssl_block_1235_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x4 :: (1244 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1235. -/
theorem ssl_block_1235 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1235 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 935 (ssl_block_1235_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1235) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1244 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (935 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 935) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1235_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1235 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 935 (ssl_block_1235_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1235 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1244. -/
theorem ssl_block_1244_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (lessThan x5 (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1244 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1257 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1244) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1257 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1257) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1244_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (lessThan x5 (32 : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1244 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1257 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1244_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1244. -/
theorem ssl_block_1244_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (lessThan x5 (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1244 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1254 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1244) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (32 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1257 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1244_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (isZero (lessThan x5 (32 : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1244 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1254 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1244_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1254`. -/
abbrev ssl_block_1254_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1254. -/
theorem ssl_block_1254 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1254 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1257 (ssl_block_1254_stack (R := R)) mem rdata st (C + (7)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1244) rfl).drop 7 1254 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1254_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1254 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1257 (ssl_block_1254_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1254 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1257`. -/
abbrev ssl_block_1257_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((x2 + x0) :: (x1 - x0) :: (1272 : U256) :: (x2 + x0) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1257. -/
theorem ssl_block_1257 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1257 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1162 (ssl_block_1257_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (36)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1257) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1272 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup3 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (1162 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1162) rfl rfl)
  exact RD.normalizeCounters r11 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1257_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1257 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1162 (ssl_block_1257_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1257 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1272`. -/
abbrev ssl_block_1272_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1272. -/
theorem ssl_block_1272 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1272 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1277 (ssl_block_1272_stack (R := R)) mem rdata st (C + (9)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1272) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1272_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1272 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1277 (ssl_block_1272_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1272 hF h)

/-- Automatically generated RD summary for bytecode block at pc 1277. -/
theorem ssl_block_1277 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1277 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1278 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1277) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1277_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1277 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1278 R mem rdata st C' := by
  exact RD.pack (ssl_block_1277 hF h)

/-- Final stack for bytecode block summary `ssl_block_1278`. -/
abbrev ssl_block_1278_stack {R : List U256} : List U256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1278. -/
theorem ssl_block_1278 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1278 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1278_stack (R := R)) mem rdata st (C + (15)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1278) rfl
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
theorem ssl_block_1278_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x3.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1278 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x3.toNat (ssl_block_1278_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1278 hF hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1283`. -/
abbrev ssl_block_1283_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((bitwiseShr x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1283. -/
theorem ssl_block_1283 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1283 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_1283_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (35)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1283) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.shr d4.head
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
theorem ssl_block_1283_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x2.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1283 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x2.toNat (ssl_block_1283_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1283 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1295`. -/
abbrev ssl_block_1295_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (((8 : U256) * x1) :: (bitwiseNot (0 : U256)) :: (1310 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1295. -/
theorem ssl_block_1295 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1295 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1283 (ssl_block_1295_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (33)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1295) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1310 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push0 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.not d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup5 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (8 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mul d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (1283 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1283) rfl rfl)
  exact RD.normalizeCounters r10 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1295_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1295 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1283 (ssl_block_1295_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1295 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1310`. -/
abbrev ssl_block_1310_stack {x0 : U256} {x2 : U256} {R : List U256} : List U256 :=
  ((bitwiseAnd x2 (bitwiseNot x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1310. -/
theorem ssl_block_1310 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1310 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_1310_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st (C + (38)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1310) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.not d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head hvalid
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1310_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1310 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_1310_stack (x0 := x0) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1310 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1323`. -/
abbrev ssl_block_1323_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x0 :: x1 :: (1334 : U256) :: (0 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1323. -/
theorem ssl_block_1323 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1323 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1295 (ssl_block_1323_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (23)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1323) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (1334 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup4 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1295 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1295) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1323_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1323 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1295 (ssl_block_1323_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1323 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1334`. -/
abbrev ssl_block_1334_stack {x0 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((bitwiseOr x0 ((2 : U256) * x3)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1334. -/
theorem ssl_block_1334 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1334 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_1334_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st (C + (46)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1334) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (2 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.mul d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.jump d14.head hvalid
  exact RD.normalizeCounters r15 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1334_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) x4.toNat = true)
    (h : RD fork stringStoreLiteBytecode msg g e0 1334 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 x4.toNat (ssl_block_1334_stack (x0 := x0) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1334 hF hstack hvalid h)

/-- Final stack for bytecode block summary `ssl_block_1350`. -/
abbrev ssl_block_1350_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  (x1 :: (1359 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1350. -/
theorem ssl_block_1350 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1350 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 769 (ssl_block_1350_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (18)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1350) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1359 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (769 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 769) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1350_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1350 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 769 (ssl_block_1350_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1350 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1359. -/
theorem ssl_block_1359_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1359 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1384 (x0 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1359) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push8 (0xffffffffffffffff : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 9 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1384 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1384) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1359_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (0xffffffffffffffff : U256))) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1359 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1384 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1359_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1359. -/
theorem ssl_block_1359_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1359 (x0 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1376 (x0 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1359) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push8 (0xffffffffffffffff : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 9 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1384 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1359_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (isZero (greaterThan x0 (0xffffffffffffffff : U256))) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1359 (x0 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1376 (x0 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1359_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1376`. -/
abbrev ssl_block_1376_stack {R : List U256} : List U256 :=
  ((1383 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1376. -/
theorem ssl_block_1376 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1376 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 779 (ssl_block_1376_stack (R := R)) mem rdata st (C + (14)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1359) rfl).drop 7 1376 rfl
  have r1 := r0.push2 (1383 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (779 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 779) rfl rfl)
  exact RD.normalizeCounters r3 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1376_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1376 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 779 (ssl_block_1376_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1376 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1383. -/
theorem ssl_block_1383 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1383 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1384 R mem rdata st (C + (1)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1383) rfl
  have r1 := r0.jumpdest d0.head
  exact RD.normalizeCounters r1 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1383_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (h : RD fork stringStoreLiteBytecode msg g e0 1383 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1384 R mem rdata st C' := by
  exact RD.pack (ssl_block_1383 hF h)

/-- Final stack for bytecode block summary `ssl_block_1384`. -/
abbrev ssl_block_1384_stack {msg : Message fork} {st : TransactionState} {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((st.getStorage msg.currentTarget (U256.toBeBytes x1)) :: (1394 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1384. -/
theorem ssl_block_1384 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1384 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_1384_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1384) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1394 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (869 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl)
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1384_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1384 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 869 (ssl_block_1384_stack (msg := msg) (st := st) (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1384 hF hstack h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1394`. -/
abbrev ssl_block_1394_stack {x0 : U256} {x1 : U256} {x2 : U256} {R : List U256} : List U256 :=
  (x2 :: x0 :: x1 :: (1405 : U256) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1394. -/
theorem ssl_block_1394 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1200 (ssl_block_1394_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st (C + (24)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1394) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1405 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup6 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1200 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1200) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1394_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1200 (ssl_block_1394_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1394 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1405_taken`. -/
abbrev ssl_block_1405_taken_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((greaterThan x1 (31 : U256)) :: (32 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1405. -/
theorem ssl_block_1405_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (greaterThan x1 (31 : U256)) (1 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1454 (ssl_block_1405_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1405) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (31 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1454 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1454) rfl rfl)
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1405_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (greaterThan x1 (31 : U256)) (1 : U256)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1454 (ssl_block_1405_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1405_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1405_fallthrough`. -/
abbrev ssl_block_1405_fallthrough_stack {x0 : U256} {x1 : U256} {R : List U256} : List U256 :=
  ((greaterThan x1 (31 : U256)) :: (32 : U256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1405. -/
theorem ssl_block_1405_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (greaterThan x1 (31 : U256)) (1 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (x0 :: x1 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1423 (ssl_block_1405_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st (C + (42)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1405) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (32 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (31 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup4 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (1454 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond
  exact RD.normalizeCounters r13 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1405_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (equal (greaterThan x1 (31 : U256)) (1 : U256)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (x0 :: x1 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1423 (ssl_block_1405_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1405_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1423_taken`. -/
abbrev ssl_block_1423_taken_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1423. -/
theorem ssl_block_1423_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero x3) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1423 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1436 (ssl_block_1423_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1405) rfl).drop 13 1423 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1436 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1436) rfl rfl)
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1423_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero x3) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1423 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1436 (ssl_block_1423_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1423_taken hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1423_fallthrough`. -/
abbrev ssl_block_1423_fallthrough_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {R : List U256} : List U256 :=
  ((0 : U256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1423. -/
theorem ssl_block_1423_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero x3) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1423 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1430 (ssl_block_1423_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1405) rfl).drop 13 1423 rfl
  have r1 := r0.push0 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (1436 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond
  exact RD.normalizeCounters r5 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1423_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (isZero x3) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1423 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1430 (ssl_block_1423_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1423_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1430`. -/
abbrev ssl_block_1430_stack {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} {m1433 : U256} : List U256 :=
  (m1433 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1430. -/
theorem ssl_block_1430 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {m1433 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hm1433 : Holds mem (x6 + x2).toNat (wordBytes m1433))
    (h : RD fork stringStoreLiteBytecode msg g e0 1430 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1436 (ssl_block_1430_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (m1433 := m1433)) mem rdata st (C + (17)) := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1405) rfl).drop 18 1430 rfl
  have r1 := r0.dup3 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup8 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm1433
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1430_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256} {m1433 : U256}
    (hstack : R.length + 9 ≤ 1024)
    (hm1433 : Holds mem (x6 + x2).toNat (wordBytes m1433))
    (h : RD fork stringStoreLiteBytecode msg g e0 1430 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1436 (ssl_block_1430_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R) (m1433 := m1433)) mem rdata st C' := by
  exact RD.pack (ssl_block_1430 hF hstack hm1433 h)

/-- Final stack for bytecode block summary `ssl_block_1436`. -/
abbrev ssl_block_1436_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x0 :: x4 :: (1446 : U256) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1436. -/
theorem ssl_block_1436 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1436 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1323 (ssl_block_1436_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (21)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1436) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (1446 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1323 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1323) rfl rfl)
  exact RD.normalizeCounters r6 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1436_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1436 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1323 (ssl_block_1436_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1436 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1446`. -/
abbrev ssl_block_1446_stack {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {R : List U256} : List U256 :=
  (x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1446. -/
theorem ssl_block_1446 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1446 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 1549 (ssl_block_1446_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x6) x0) C' := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1446) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨C1, hC1, r3⟩ := r2.sstore d2.head hstatic
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (1549 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1549) rfl rfl)
  exact ⟨_, by omega, r6⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1446_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}
    (hstack : R.length + 8 ≤ 1024)
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1446 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1549 (ssl_block_1446_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x6) x0) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1446 hF hstack hstatic h
  exact ⟨C, h⟩

/-- Final stack for bytecode block summary `ssl_block_1454`. -/
abbrev ssl_block_1454_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {R : List U256} : List U256 :=
  (x4 :: (1468 : U256) :: (bitwiseAnd x3 (bitwiseNot (31 : U256))) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1454. -/
theorem ssl_block_1454 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1454 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 917 (ssl_block_1454_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st (C + (30)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1454) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (31 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.not d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (1468 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup7 d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (917 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 917) rfl rfl)
  exact RD.normalizeCounters r9 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1454_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 : U256} {R : List U256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1454 (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 917 (ssl_block_1454_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1454 hF hstack h)

/-- Final stack for bytecode block summary `ssl_block_1468`. -/
abbrev ssl_block_1468_stack {R : List U256} : List U256 :=
  ((0 : U256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1468. -/
theorem ssl_block_1468 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1468 R mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1470 (ssl_block_1468_stack (R := R)) mem rdata st (C + (3)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1468) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  exact RD.normalizeCounters r2 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1468_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {R : List U256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1468 R mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1470 (ssl_block_1468_stack (R := R)) mem rdata st C' := by
  exact RD.pack (ssl_block_1468 hF hstack h)

/-- Automatically generated RD summary for bytecode block at pc 1470. -/
theorem ssl_block_1470_taken (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1470 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1470) rfl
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
  have r6 := r5.push2 (1507 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1507) rfl rfl)
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1470_taken_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) ≠ 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1470 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1507 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1470_taken hF hstack hcond h)

/-- Automatically generated RD summary for bytecode block at pc 1470. -/
theorem ssl_block_1470_fallthrough (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1470 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : RD fork stringStoreLiteBytecode msg g e0 1479 (x0 :: x1 :: x2 :: R) mem rdata st (C + (26)) := by
  have r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1470) rfl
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
  have r6 := r5.push2 (1507 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond
  exact RD.normalizeCounters r7 (by omega)

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1470_fallthrough_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256} {R : List U256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (isZero (lessThan x0 x2)) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1470 (x0 :: x1 :: x2 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1479 (x0 :: x1 :: x2 :: R) mem rdata st C' := by
  exact RD.pack (ssl_block_1470_fallthrough hF hstack hcond h)

/-- Final stack for bytecode block summary `ssl_block_1479`. -/
abbrev ssl_block_1479_stack {x0 : U256} {x1 : U256} {x2 : U256} {x3 : U256} {x4 : U256} {x5 : U256} {x6 : U256} {x7 : U256} {x8 : U256} {R : List U256} : List U256 :=
  ((x0 + (32 : U256)) :: (x1 + (1 : U256)) :: x2 :: x3 :: (x4 + (32 : U256)) :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1479. -/
theorem ssl_block_1479 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1482 : U256}
    (hstack : R.length + 11 ≤ 1024)
    (hm1482 : Holds mem (x8 + x4).toNat (wordBytes m1482))
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1479 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), C ≤ C' ∧ RD fork stringStoreLiteBytecode msg g e0 1470 (ssl_block_1479_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) m1482) C' := by
  have r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1470) rfl).drop 7 1479 rfl
  have r1 := r0.dup5 d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hm1482
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨C1, hC1, r6⟩ := r5.sstore d5.head hstatic
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (1 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (32 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup6 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap5 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup2 d17.head (by rd_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.pop d20.head
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (1470 : U256) d21.head d21.data (by rd_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1470) rfl rfl)
  exact ⟨_, by omega, r23⟩

/-- Packed RD summary for bytecode block with an abstract final counter. -/
theorem ssl_block_1479_packed (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {R : List U256} {m1482 : U256}
    (hstack : R.length + 11 ≤ 1024)
    (hm1482 : Holds mem (x8 + x4).toNat (wordBytes m1482))
    (hstatic : msg.isStatic = false)
    (h : RD fork stringStoreLiteBytecode msg g e0 1479 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem rdata st C)
    : ∃ (C' : Nat), RD fork stringStoreLiteBytecode msg g e0 1470 (ssl_block_1479_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem rdata (sstoreState st msg.currentTarget (U256.toBeBytes x1) m1482) C' := by
  obtain ⟨C, -, h⟩ := ssl_block_1479 hF hstack hm1482 hstatic h
  exact ⟨C, h⟩

end Examples.StringStoreLite.RuntimeBlocks
