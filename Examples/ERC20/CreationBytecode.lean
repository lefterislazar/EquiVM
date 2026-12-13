import Reasoning.Disassembly.Facts

/-! `ERC20`'s creation bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`. The
bytes are those of `creation.hex`. The theorems hold for the code followed by any `tail`, i.e.
the constructor arguments. -/

set_option maxRecDepth 100000 in
/-- The creation bytecode. -/
def erc20CreationBytecode : ByteArray := ⟨#[
  0x34, 0x80, 0x15, 0x60, 0x09, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x60, 0x80, 0x60, 0x40, 0x52,
  0x60, 0x20, 0x61, 0x0a, 0xcb, 0x60, 0x40, 0x39, 0x60, 0x40, 0x51, 0x80, 0x33, 0x5f, 0x52, 0x5f,
  0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x55, 0x60, 0x02, 0x55, 0x61, 0x0a, 0x94, 0x60, 0x37,
  0x5f, 0x39, 0x61, 0x0a, 0x94, 0x5f, 0xf3]⟩

namespace Examples.ERC20.CreationBytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf erc20CreationBytecode [])

def bytes : List UInt8 := erc20CreationBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : erc20CreationBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat := eval% limOf (sectionsOf erc20CreationBytecode []) erc20CreationBytecode.size

theorem inside : insideCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `tail`, at every fork
from `F` on if its instructions exist at `F`. -/
theorem decodes_code (tail : ByteArray) {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (ht : t < lim := by decide)
    (hs : sinceLe F s = true := by decide) :
    Decodes fork (erc20CreationBytecode ++ tail) (fun _ => 0) t s :=
  decodes_appended_tree check code_eq inside tail hF h ht hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `tail`. -/
theorem jumpdest_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations (erc20CreationBytecode ++ tail)) t = true :=
  jumpdest_appended_tree check code_eq tail h hjd

end Examples.ERC20.CreationBytecode
