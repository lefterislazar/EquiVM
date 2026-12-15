import Reasoning.Disassembly.Facts

/-! `CtorTruth`'s creation bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`.
The bytes are those of `creation.hex`. The theorems hold for the code followed by any `tail`,
i.e. the constructor arguments. -/

set_option maxRecDepth 100000 in
/-- The creation bytecode. -/
def ctorTruthCreationBytecode : ByteArray := ⟨#[
  0x60, 0x80, 0x60, 0x40, 0x52, 0x60, 0x7b, 0x80, 0x60, 0x0f, 0x5f, 0x39, 0x5f, 0xf3, 0xfe, 0x60,
  0x80, 0x60, 0x40, 0x52, 0x34, 0x80, 0x15, 0x60, 0x0e, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x60,
  0x04, 0x36, 0x10, 0x60, 0x26, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x9e, 0x9f, 0x51,
  0xd2, 0x14, 0x60, 0x2a, 0x57, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 0x30, 0x60, 0x44, 0x56, 0x5b,
  0x60, 0x40, 0x51, 0x60, 0x3b, 0x91, 0x90, 0x60, 0x64, 0x56, 0x5b, 0x60, 0x40, 0x51, 0x80, 0x91,
  0x03, 0x90, 0xf3, 0x5b, 0x5f, 0x60, 0x01, 0x90, 0x50, 0x90, 0x56, 0x5b, 0x5f, 0x81, 0x15, 0x15,
  0x90, 0x50, 0x91, 0x90, 0x50, 0x56, 0x5b, 0x60, 0x5e, 0x81, 0x60, 0x4c, 0x56, 0x5b, 0x82, 0x52,
  0x50, 0x50, 0x56, 0x5b, 0x5f, 0x60, 0x20, 0x82, 0x01, 0x90, 0x50, 0x60, 0x75, 0x5f, 0x83, 0x01,
  0x84, 0x60, 0x57, 0x56, 0x5b, 0x92, 0x91, 0x50, 0x50, 0x56]⟩

namespace Examples.CtorTruth.CreationBytecode

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf ctorTruthCreationBytecode [])

def bytes : List UInt8 := ctorTruthCreationBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

set_option maxRecDepth 1000000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : ctorTruthCreationBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat :=
  eval% limOf (sectionsOf ctorTruthCreationBytecode []) ctorTruthCreationBytecode.size

theorem inside : tailCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `tail`. -/
theorem decodes_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (ht : t < lim := by decide) :
    Decodes (ctorTruthCreationBytecode ++ tail) (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_appended_tree check code_eq inside tail h ht

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `tail`. -/
theorem jumpdest_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J (ctorTruthCreationBytecode ++ tail) 0).contains (UInt256.ofNat t) = true :=
  jumpdest_appended_tree check code_eq tail h hjd ht

end Examples.CtorTruth.CreationBytecode
