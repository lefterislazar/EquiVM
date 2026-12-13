import EthLib.Execution.Proofs.Evm.Machine.JumpDest
import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# JumpDest — `JUMPDEST` obligations, and codes that share their jump destinations

Every `jump`/`jumpiT` stepper carries a proof that its destination is a valid jump target,
`isValidJumpDest (validJumpDestinations code) a.toNat = true` (EthLib's scan of the code).

* `jump_dest` discharges such an obligation.  A contract's bytecode file may prove a
  `@[valid_jumps]` theorem that turns the obligation into a lookup in the tree of its sections; the
  tactic rewrites with it and decides the lookup.  Without one, it decides EthLib's scan of the
  literal code in the kernel.
* `validJumpDestinations_eq_of_agree` / `isValidJumpDest_of_agree`: the scan reads only the bytes
  at opcode boundaries (`opcodePositions`), so two codes that agree there have the same jump
  destinations.  This serves appended constructor arguments (`Reasoning.Initcode`) and immutables
  patched into push data (`Reasoning.BytecodePatching`, `Reasoning.Immutables`).
-/

open EthLib.Base EthLib.Execution.Evm

/-- Simp set holding each contract's `…ValidJumps` theorem. -/
register_simp_attr valid_jumps

/-- Discharge an `isValidJumpDest (validJumpDestinations code) pc = true` JUMPDEST obligation.

The tactic rewrites by the contract's `@[valid_jumps]` theorem, then decides the tree lookup.
This handles both literal targets and bytecode-derived targets such as `solcGuardTgt code`.
With no `@[valid_jumps]` theorem for the code, it decides EthLib's scan in the kernel, which is
practical for short code only. -/
macro "jump_dest" : tactic =>
  `(tactic| first
    | (simp only [valid_jumps]; decide +kernel)
    | decide +kernel)

namespace Reasoning.Theory

/-- The next opcode depends only on the byte at `pc`. -/
theorem nextOpcode_congr {a b : ByteArray} {pc : Nat}
    (h : byteAtOrZero a pc = byteAtOrZero b pc) : nextOpcode a pc = nextOpcode b pc := by
  unfold nextOpcode; rw [h]

/-- A boundary of `a` is a boundary of any code at least as long that agrees with `a` at the
    boundaries of `a`. -/
theorem boundaryFrom_of_agree {a b : ByteArray} {s p : Nat} (hsize : a.size ≤ b.size)
    (hagree : ∀ q, BoundaryFrom a s q → byteAtOrZero a q = byteAtOrZero b q)
    (h : BoundaryFrom a s p) : BoundaryFrom b s p := by
  induction h with
  | here hs => exact .here (by omega)
  | @step s p hs _ ih =>
    have he : nextOpcode a s = nextOpcode b s := nextOpcode_congr (hagree s (.here hs))
    refine .step (by omega) ?_
    rw [← he]
    exact ih (fun q hq => hagree q (.step hs hq))

/-- Conversely, for codes of the same size, a boundary of `b` is one of `a`. -/
theorem boundaryFrom_of_agree_rev {a b : ByteArray} {s p : Nat} (hsize : a.size = b.size)
    (hagree : ∀ q, BoundaryFrom a s q → byteAtOrZero a q = byteAtOrZero b q)
    (h : BoundaryFrom b s p) : BoundaryFrom a s p := by
  induction h with
  | here hs => exact .here (by omega)
  | @step s p hs _ ih =>
    have hs' : s < a.size := by omega
    have he : nextOpcode a s = nextOpcode b s := nextOpcode_congr (hagree s (.here hs'))
    refine .step hs' ?_
    rw [he]
    exact ih (fun q hq => hagree q (.step hs' (he ▸ hq)))

/-- A valid jump destination of `a` is one of any code at least as long that agrees with `a` at
    the opcode boundaries of `a`. -/
theorem isValidJumpDest_of_agree {a b : ByteArray} {i : Nat} (hsize : a.size ≤ b.size)
    (hagree : ∀ q ∈ opcodePositions a, byteAtOrZero a q = byteAtOrZero b q)
    (h : isValidJumpDest (validJumpDestinations a) i = true) :
    isValidJumpDest (validJumpDestinations b) i = true := by
  have hagree' : ∀ q, BoundaryFrom a 0 q → byteAtOrZero a q = byteAtOrZero b q :=
    fun q hq => hagree q (mem_opcodePositions_iff.mpr hq)
  rw [isValidJumpDest_iff_boundaryFrom] at h ⊢
  exact ⟨boundaryFrom_of_agree hsize hagree' h.1, (hagree' i h.1).symm.trans h.2⟩

/-- Two codes of the same size that agree at the opcode boundaries of one have the same jump
    destinations. -/
theorem validJumpDestinations_eq_of_agree {a b : ByteArray} (hsize : a.size = b.size)
    (hagree : ∀ q ∈ opcodePositions a, byteAtOrZero a q = byteAtOrZero b q) :
    validJumpDestinations a = validJumpDestinations b := by
  have hagree' : ∀ q, BoundaryFrom a 0 q → byteAtOrZero a q = byteAtOrZero b q :=
    fun q hq => hagree q (mem_opcodePositions_iff.mpr hq)
  have hiff : ∀ i, isValidJumpDest (validJumpDestinations a) i =
      isValidJumpDest (validJumpDestinations b) i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [isValidJumpDest_iff_boundaryFrom, isValidJumpDest_iff_boundaryFrom]
    constructor
    · intro h
      exact ⟨boundaryFrom_of_agree (by omega) hagree' h.1, (hagree' i h.1).symm.trans h.2⟩
    · intro h
      have ha := boundaryFrom_of_agree_rev hsize hagree' h.1
      exact ⟨ha, (hagree' i ha).trans h.2⟩
  apply Array.ext
  · simp [validJumpDestinations, hsize]
  · intro i h1 h2
    have := hiff i
    simp only [isValidJumpDest, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
      Array.getElem?_eq_getElem h2, Option.getD_some] at this
    exact this

end Reasoning.Theory

-- The fallback decides EthLib's scan of short literal code.
example : isValidJumpDest (validJumpDestinations ⟨#[0x60, 0x5b, 0x5b]⟩) 2 = true := by jump_dest
