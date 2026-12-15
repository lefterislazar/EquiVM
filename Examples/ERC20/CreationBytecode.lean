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

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf erc20CreationBytecode [])

def bytes : List UInt8 := erc20CreationBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

set_option maxRecDepth 1000000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : erc20CreationBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat := eval% limOf (sectionsOf erc20CreationBytecode []) erc20CreationBytecode.size

theorem inside : tailCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `tail`. -/
theorem decodes_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (ht : t < lim := by decide) :
    Decodes (erc20CreationBytecode ++ tail) (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_appended_tree check code_eq inside tail h ht

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `tail`. -/
theorem jumpdest_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J (erc20CreationBytecode ++ tail) 0).contains (UInt256.ofNat t) = true :=
  jumpdest_appended_tree check code_eq tail h hjd ht

end Examples.ERC20.CreationBytecode
