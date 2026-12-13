import Reasoning.Disassembly.Facts

/-! `ctorTruthRuntime`'s runtime bytecode and its disassembly, see
`Reasoning/Disassembly/Facts.lean`. The bytes are those of `runtime.hex`. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def Examples.CtorTruth.ctorTruthRuntimeBytecode : ByteArray := ⟨#[
  0x60, 0x80, 0x60, 0x40, 0x52, 0x34, 0x80, 0x15, 0x60, 0x0e, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50,
  0x60, 0x04, 0x36, 0x10, 0x60, 0x26, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x9e, 0x9f,
  0x51, 0xd2, 0x14, 0x60, 0x2a, 0x57, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 0x30, 0x60, 0x44, 0x56,
  0x5b, 0x60, 0x40, 0x51, 0x60, 0x3b, 0x91, 0x90, 0x60, 0x64, 0x56, 0x5b, 0x60, 0x40, 0x51, 0x80,
  0x91, 0x03, 0x90, 0xf3, 0x5b, 0x5f, 0x60, 0x01, 0x90, 0x50, 0x90, 0x56, 0x5b, 0x5f, 0x81, 0x15,
  0x15, 0x90, 0x50, 0x91, 0x90, 0x50, 0x56, 0x5b, 0x60, 0x5e, 0x81, 0x60, 0x4c, 0x56, 0x5b, 0x82,
  0x52, 0x50, 0x50, 0x56, 0x5b, 0x5f, 0x60, 0x20, 0x82, 0x01, 0x90, 0x50, 0x60, 0x75, 0x5f, 0x83,
  0x01, 0x84, 0x60, 0x57, 0x56, 0x5b, 0x92, 0x91, 0x50, 0x50, 0x56]⟩

namespace Examples.CtorTruth.Bytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf ctorTruthRuntimeBytecode [])

def bytes : List UInt8 := ctorTruthRuntimeBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : ctorTruthRuntimeBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- A section found in the tree decodes at its offset, at every fork from `F` on if its
instructions exist at `F`. -/
theorem decodes_code {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (hs : sinceLe F s = true := by decide) :
    Decodes fork ctorTruthRuntimeBytecode (fun _ => 0) t s :=
  decodes_tree check code_eq hF h hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination. -/
theorem jumpdest_code {t : Nat} {s : List Instr}
    (h : tree.get? t = some s) (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations ctorTruthRuntimeBytecode) t = true :=
  jumpdest_tree check code_eq h hjd

end Examples.CtorTruth.Bytecode
