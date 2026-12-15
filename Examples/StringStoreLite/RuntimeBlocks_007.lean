import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.StringStoreLite.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace stringStoreLiteBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `stringStoreLite_block_1184`. -/
@[rd_block] def stringStoreLite_block_1184_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x0 + (UInt256.ofNat 1)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1184. -/
theorem stringStoreLite_block_1184 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1184) (x0 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1164) (stringStoreLite_block_1184_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 8) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1184) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 1164) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1164) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1184_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1184) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1164) (stringStoreLite_block_1184_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1184 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1195`. -/
@[rd_block] def stringStoreLite_block_1195_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1195. -/
theorem stringStoreLite_block_1195 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x3 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1195) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 x3 (stringStoreLite_block_1195_stack (R := R)) mem aw rdata σ (k + 5) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1195) rfl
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
theorem stringStoreLite_block_1195_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x3 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1195) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 x3 (stringStoreLite_block_1195_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1195 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem stringStoreLite_block_1200_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.ofNat 31))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1200) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 31) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1278) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1278) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1200_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.ofNat 31))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1200_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem stringStoreLite_block_1200_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.ofNat 31))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1200) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 31) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1278) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1200_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.ofNat 31))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1200_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1210. -/
theorem stringStoreLite_block_1210_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 6) (C + ((25))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1200) rfl).drop 7 1210 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1277) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1277) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1210_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1210_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1210. -/
theorem stringStoreLite_block_1210_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 x2)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1218) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 6) (C + ((25))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1200) rfl).drop 7 1210 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1277) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1210_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 x2)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1210) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1218) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1210_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1218`. -/
@[rd_block] def stringStoreLite_block_1218_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 1226) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1218. -/
theorem stringStoreLite_block_1218 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1218) (x0 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 917) (stringStoreLite_block_1218_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 4) (C + ((17))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1200) rfl).drop 13 1218 rfl
  have r1 := r0.push2 (UInt256.ofNat 1226) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 917) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 917) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1218_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1218) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 917) (stringStoreLite_block_1218_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1218 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1226`. -/
@[rd_block] def stringStoreLite_block_1226_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (UInt256.ofNat 1235) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1226. -/
theorem stringStoreLite_block_1226 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1226) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 935) (stringStoreLite_block_1226_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1226) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1235) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 935) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 935) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1226_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1226) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 935) (stringStoreLite_block_1226_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1226 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1235`. -/
@[rd_block] def stringStoreLite_block_1235_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: (UInt256.ofNat 1244) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1235. -/
theorem stringStoreLite_block_1235 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1235) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 935) (stringStoreLite_block_1235_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1235) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1244) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 935) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 935) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1235_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1235) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 935) (stringStoreLite_block_1235_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1235 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1244. -/
theorem stringStoreLite_block_1244_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x5 (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1244) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1244) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1257) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1257) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1244_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x5 (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1244) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1244_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1244. -/
theorem stringStoreLite_block_1244_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x5 (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1244) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1254) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1244) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1257) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1244_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x5 (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1244) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1254) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1244_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1254`. -/
@[rd_block] def stringStoreLite_block_1254_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1254. -/
theorem stringStoreLite_block_1254 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1254) (x0 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (stringStoreLite_block_1254_stack (R := R)) mem aw rdata σ (k + 3) (C + ((7))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1244) rfl).drop 7 1254 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1254_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1254) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (stringStoreLite_block_1254_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1254 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1257`. -/
@[rd_block] def stringStoreLite_block_1257_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x2 + x0) :: (UInt256.sub x1 x0) :: (UInt256.ofNat 1272) :: (x2 + x0) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1257. -/
theorem stringStoreLite_block_1257 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1162) (stringStoreLite_block_1257_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 11) (C + ((36))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1257) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1272) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1162) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1162) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1257_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1257) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1162) (stringStoreLite_block_1257_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1257 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1272`. -/
@[rd_block] def stringStoreLite_block_1272_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1272. -/
theorem stringStoreLite_block_1272 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1272) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) (stringStoreLite_block_1272_stack (R := R)) mem aw rdata σ (k + 5) (C + ((9))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1272) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1272_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1272) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) (stringStoreLite_block_1272_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1272 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1277. -/
theorem stringStoreLite_block_1277 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) R mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) R mem aw rdata σ (k + 1) (C + ((1))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1277) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1277_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1277) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1277 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1278`. -/
@[rd_block] def stringStoreLite_block_1278_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1278. -/
theorem stringStoreLite_block_1278 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x3 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 x3 (stringStoreLite_block_1278_stack (R := R)) mem aw rdata σ (k + 5) (C + ((15))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1278) rfl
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
theorem stringStoreLite_block_1278_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x3 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 x3 (stringStoreLite_block_1278_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1278 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1283`. -/
@[rd_block] def stringStoreLite_block_1283_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x1 x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1283. -/
theorem stringStoreLite_block_1283 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x2 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1283) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 x2 (stringStoreLite_block_1283_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 12) (C + ((35))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1283) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.jump d11.head hvalid (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1283_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x2 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1283) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 x2 (stringStoreLite_block_1283_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1283 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1295`. -/
@[rd_block] def stringStoreLite_block_1295_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.ofNat 8) x1) :: (UInt256.lnot (⟨0⟩ : UInt256)) :: (UInt256.ofNat 1310) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1295. -/
theorem stringStoreLite_block_1295 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1295) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1283) (stringStoreLite_block_1295_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((33))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1295) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1310) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.not d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 8) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mul d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 1283) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1283) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1295_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1295) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1283) (stringStoreLite_block_1295_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1295 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1310`. -/
@[rd_block] def stringStoreLite_block_1310_stack {x0 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x2 (UInt256.lnot x0)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1310. -/
theorem stringStoreLite_block_1310 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x4 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1310) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 x4 (stringStoreLite_block_1310_stack (x0 := x0) (x2 := x2) (R := R)) mem aw rdata σ (k + 13) (C + ((38))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1310) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.not d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pop d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head hvalid (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1310_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x4 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1310) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 x4 (stringStoreLite_block_1310_stack (x0 := x0) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1310 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1323`. -/
@[rd_block] def stringStoreLite_block_1323_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: (UInt256.ofNat 1334) :: (⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1323. -/
theorem stringStoreLite_block_1323 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1323) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1295) (stringStoreLite_block_1323_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1323) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1334) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1295) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1295) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1323_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1323) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1295) (stringStoreLite_block_1323_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1323 hstack h)
  exact ⟨_, k', C', h'⟩

end stringStoreLiteBlocks
