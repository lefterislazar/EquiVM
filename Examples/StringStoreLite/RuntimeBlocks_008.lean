import Reasoning.Reach
import Reasoning.BlockDefs
import Examples.StringStoreLite.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace stringStoreLiteBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `stringStoreLite_block_1334`. -/
@[rd_block] def stringStoreLite_block_1334_stack {x0 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor x0 (UInt256.mul (UInt256.ofNat 2) x3)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1334. -/
theorem stringStoreLite_block_1334 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x4 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1334) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 x4 (stringStoreLite_block_1334_stack (x0 := x0) (x3 := x3) (R := R)) mem aw rdata σ (k + 15) (C + ((46))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1334) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.mul d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.jump d14.head hvalid (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1334_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J stringStoreLiteBytecode 0).contains x4 = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1334) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 x4 (stringStoreLite_block_1334_stack (x0 := x0) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1334 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1350`. -/
@[rd_block] def stringStoreLite_block_1350_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (UInt256.ofNat 1359) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1350. -/
theorem stringStoreLite_block_1350 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 769) (stringStoreLite_block_1350_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1350) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1359) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 769) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 769) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1350_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 769) (stringStoreLite_block_1350_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1350 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1359. -/
theorem stringStoreLite_block_1359_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x0 (UInt256.ofNat 18446744073709551615))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1359) (x0 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) (x0 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1359) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 8) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1384) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1384) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1359_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x0 (UInt256.ofNat 18446744073709551615))) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1359) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1359_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1359. -/
theorem stringStoreLite_block_1359_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x0 (UInt256.ofNat 18446744073709551615))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1359) (x0 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1376) (x0 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1359) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 8) rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1384) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1359_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x0 (UInt256.ofNat 18446744073709551615))) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1359) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1376) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1359_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1376`. -/
@[rd_block] def stringStoreLite_block_1376_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1383) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1376. -/
theorem stringStoreLite_block_1376 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1376) R mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 779) (stringStoreLite_block_1376_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1359) rfl).drop 7 1376 rfl
  have r1 := r0.push2 (UInt256.ofNat 1383) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 779) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 779) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1376_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1376) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 779) (stringStoreLite_block_1376_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1376 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1383. -/
theorem stringStoreLite_block_1383 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1383) R mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) R mem aw rdata σ (k + 1) (C + ((1))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1383) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1383_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1383) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1383 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1384`. -/
@[rd_block] def stringStoreLite_block_1384_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256))) :: (UInt256.ofNat 1394) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1384. -/
theorem stringStoreLite_block_1384 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 869) (stringStoreLite_block_1384_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1384) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1394) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 869) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 869) rfl rfl) (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1384_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1384) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 869) (stringStoreLite_block_1384_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := stringStoreLite_block_1384 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1394`. -/
@[rd_block] def stringStoreLite_block_1394_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x1 :: (UInt256.ofNat 1405) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1394. -/
theorem stringStoreLite_block_1394 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (stringStoreLite_block_1394_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1394) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1405) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1200) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1200) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1394_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1200) (stringStoreLite_block_1394_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1394 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1405_taken`. -/
@[rd_block] def stringStoreLite_block_1405_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.gt x1 (UInt256.ofNat 31)) :: (UInt256.ofNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1405. -/
theorem stringStoreLite_block_1405_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.gt x1 (UInt256.ofNat 31)) (UInt256.ofNat 1)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1405) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1454) (stringStoreLite_block_1405_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 13) (C + ((42))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1405) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 31) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1454) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1454) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1405_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.gt x1 (UInt256.ofNat 31)) (UInt256.ofNat 1)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1405) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1454) (stringStoreLite_block_1405_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1405_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1405_fallthrough`. -/
@[rd_block] def stringStoreLite_block_1405_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.gt x1 (UInt256.ofNat 31)) :: (UInt256.ofNat 32) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1405. -/
theorem stringStoreLite_block_1405_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.gt x1 (UInt256.ofNat 31)) (UInt256.ofNat 1)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1405) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (stringStoreLite_block_1405_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 13) (C + ((42))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1405) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 31) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.eq d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1454) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1405_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.gt x1 (UInt256.ofNat 31)) (UInt256.ofNat 1)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1405) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (stringStoreLite_block_1405_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1405_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1423_taken`. -/
@[rd_block] def stringStoreLite_block_1423_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1423. -/
theorem stringStoreLite_block_1423_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero x3) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (stringStoreLite_block_1423_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1405) rfl).drop 13 1423 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1436) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1436) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1423_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero x3) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (stringStoreLite_block_1423_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1423_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1423_fallthrough`. -/
@[rd_block] def stringStoreLite_block_1423_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1423. -/
theorem stringStoreLite_block_1423_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero x3) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1430) (stringStoreLite_block_1423_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 5) (C + ((21))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1405) rfl).drop 13 1423 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1436) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1423_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.isZero x3) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1423) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1430) (stringStoreLite_block_1423_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1423_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1430`. -/
@[rd_block] def stringStoreLite_block_1430_stack {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (x6 + x2) mem) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1430. -/
theorem stringStoreLite_block_1430 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1430) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (stringStoreLite_block_1430_stack (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem (M aw (x6 + x2) (⟨32⟩ : UInt256)) rdata σ (k + 6) (C + ((17) + (memExpansionCost aw (x6 + x2) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1405) rfl).drop 18 1430 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup8 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1430_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1430) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (stringStoreLite_block_1430_stack (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1430 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1436`. -/
@[rd_block] def stringStoreLite_block_1436_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x4 :: (UInt256.ofNat 1446) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1436. -/
theorem stringStoreLite_block_1436 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1323) (stringStoreLite_block_1436_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 6) (C + ((21))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1436) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1446) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1323) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1323) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1436_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1436) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1323) (stringStoreLite_block_1436_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1436 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1446`. -/
@[rd_block] def stringStoreLite_block_1446_stack {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1446. -/
theorem stringStoreLite_block_1446 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1446) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1549) (stringStoreLite_block_1446_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ x6 x0) k' C' := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1446) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1549) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1549) rfl rfl) (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1446_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1446) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1549) (stringStoreLite_block_1446_stack (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x6 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := stringStoreLite_block_1446 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1454`. -/
@[rd_block] def stringStoreLite_block_1454_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: (UInt256.ofNat 1468) :: (UInt256.land x3 (UInt256.lnot (UInt256.ofNat 31))) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1454. -/
theorem stringStoreLite_block_1454 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1454) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 917) (stringStoreLite_block_1454_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 9) (C + ((30))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1454) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 31) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.not d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1468) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup7 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 917) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 917) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1454_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1454) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 917) (stringStoreLite_block_1454_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1454 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1468`. -/
@[rd_block] def stringStoreLite_block_1468_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1468. -/
theorem stringStoreLite_block_1468 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1468) R mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (stringStoreLite_block_1468_stack (R := R)) mem aw rdata σ (k + 2) (C + ((3))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1468) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1468_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1468) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (stringStoreLite_block_1468_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1468 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1470. -/
theorem stringStoreLite_block_1470_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1507) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1470) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1507) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1507) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1470_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1507) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1470_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1470. -/
theorem stringStoreLite_block_1470_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 x2)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1479) (x0 :: x1 :: x2 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1470) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1507) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1470_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x0 x2)) = (UInt256.ofNat 0))
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1479) (x0 :: x1 :: x2 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (stringStoreLite_block_1470_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `stringStoreLite_block_1479`. -/
@[rd_block] def stringStoreLite_block_1479_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x0 + (UInt256.ofNat 32)) :: (x1 + (UInt256.ofNat 1)) :: x2 :: x3 :: (x4 + (UInt256.ofNat 32)) :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1479. -/
theorem stringStoreLite_block_1479 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1479) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (stringStoreLite_block_1479_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem (M aw (x8 + x4) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x1 (memLoad (x8 + x4) mem)) k' C' := by
  let r0 := h
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1470) rfl).drop 7 1479 rfl
  have r1 := r0.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup6 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap5 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pop d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.pop d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 1470) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Examples.StringStoreLite.Bytecode.jumpdest_code (t := 1470) rfl rfl) (by evm_ov)
  exact ⟨_, _, r23⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem stringStoreLite_block_1479_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1479) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1470) (stringStoreLite_block_1479_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x1 (memLoad (x8 + x4) mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := stringStoreLite_block_1479 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end stringStoreLiteBlocks
