import Reasoning.Disassembly.Facts

/-! `VyperERC20`'s creation bytecode and its disassembly, see
`Reasoning/Disassembly/Facts.lean`. The bytes are those of `creation.hex`. The theorems hold for
the code followed by any `tail`, i.e. the constructor arguments. -/

set_option maxRecDepth 100000 in
/-- The creation bytecode. -/
def vyperERC20CreationBytecode : ByteArray := ⟨#[
  0x34, 0x61, 0x00, 0x67, 0x57, 0x60, 0x20, 0x61, 0x03, 0x9e, 0x5f, 0x39, 0x5f, 0x51, 0x5f, 0x33,
  0x60, 0x20, 0x52, 0x5f, 0x52, 0x60, 0x40, 0x5f, 0x20, 0x55, 0x60, 0x20, 0x61, 0x03, 0x9e, 0x5f,
  0x39, 0x5f, 0x51, 0x60, 0x02, 0x55, 0x33, 0x5f, 0x7f, 0xdd, 0xf2, 0x52, 0xad, 0x1b, 0xe2, 0xc8,
  0x9b, 0x69, 0xc2, 0xb0, 0x68, 0xfc, 0x37, 0x8d, 0xaa, 0x95, 0x2b, 0xa7, 0xf1, 0x63, 0xc4, 0xa1,
  0x16, 0x28, 0xf5, 0x5a, 0x4d, 0xf5, 0x23, 0xb3, 0xef, 0x60, 0x20, 0x61, 0x03, 0x9e, 0x60, 0x40,
  0x39, 0x60, 0x20, 0x60, 0x40, 0xa3, 0x61, 0x03, 0x33, 0x61, 0x00, 0x6b, 0x61, 0x00, 0x00, 0x39,
  0x61, 0x03, 0x33, 0x61, 0x00, 0x00, 0xf3, 0x5b, 0x5f, 0x80, 0xfd]⟩

namespace Examples.VyperERC20.CreationBytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf vyperERC20CreationBytecode [])

def bytes : List UInt8 := vyperERC20CreationBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : vyperERC20CreationBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat :=
  eval% limOf (sectionsOf vyperERC20CreationBytecode []) vyperERC20CreationBytecode.size

theorem inside : insideCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `tail`, at every fork
from `F` on if its instructions exist at `F`. -/
theorem decodes_code (tail : ByteArray) {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (ht : t < lim := by decide)
    (hs : sinceLe F s = true := by decide) :
    Decodes fork (vyperERC20CreationBytecode ++ tail) (fun _ => 0) t s :=
  decodes_appended_tree check code_eq inside tail hF h ht hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `tail`. -/
theorem jumpdest_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations (vyperERC20CreationBytecode ++ tail)) t = true :=
  jumpdest_appended_tree check code_eq tail h hjd

end Examples.VyperERC20.CreationBytecode
