import Reasoning.Disassembly.Facts

/-! `ctorStoreRuntime`'s runtime bytecode and its disassembly, see
`Reasoning/Disassembly/Facts.lean`. The bytes are those of `runtime.hex`.

Notes from the previous, hand-written `Bytecode.lean`:

## Creation and runtime bytecode

This example uses intentionally minimal straight-line creation bytecode rather than solc's full ABI
decoder.  The pure initcode copies the one appended ABI word, stores it in slot 0, copies the runtime
from its embedded suffix, and returns it. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def ctorStoreRuntimeBytecode : ByteArray := ⟨#[
  0x60, 0x80, 0x60, 0x40, 0x52, 0x5f, 0x5f, 0xfd]⟩

namespace Examples.CtorStore.Bytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf ctorStoreRuntimeBytecode [])

def bytes : List UInt8 := ctorStoreRuntimeBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The valid jump destinations as a lookup in `tree`, for the `jump_dest` tactic. -/
@[valid_jumps] theorem _root_.ctorStoreRuntimeValidJumps (t : Nat) :
    isValidJumpDest (validJumpDestinations ctorStoreRuntimeBytecode) t =
      ((tree.get? t).map startsJD).getD false :=
  isValidJumpDest_tree check t

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : ctorStoreRuntimeBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- A section found in the tree decodes at its offset, at every fork from `F` on if its
instructions exist at `F`. -/
theorem decodes_code {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (hs : sinceLe F s = true := by decide) :
    Decodes fork ctorStoreRuntimeBytecode (fun _ => 0) t s :=
  decodes_tree check code_eq hF h hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination. -/
theorem jumpdest_code {t : Nat} {s : List Instr}
    (h : tree.get? t = some s) (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations ctorStoreRuntimeBytecode) t = true :=
  jumpdest_tree check code_eq h hjd

end Examples.CtorStore.Bytecode
