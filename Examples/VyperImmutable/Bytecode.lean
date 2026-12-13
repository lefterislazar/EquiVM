import Reasoning.Disassembly.Facts

/-! `Immutable`'s runtime bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`.
The bytes are those of `runtime.hex`. The theorems hold for the code followed by any `suffix`,
i.e. its immutables. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def Examples.VyperImmutable.immutableBytecode : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x60, 0x02, 0x60, 0x03, 0x82, 0x16, 0x60, 0x01, 0x1b, 0x61, 0x00,
  0x87, 0x01, 0x60, 0x1e, 0x39, 0x5f, 0x51, 0x56, 0x5b, 0x63, 0x57, 0xde, 0x26, 0xa4, 0x81, 0x18,
  0x61, 0x00, 0x7f, 0x57, 0x34, 0x61, 0x00, 0x83, 0x57, 0x60, 0x60, 0x61, 0x00, 0x8f, 0x60, 0x40,
  0x39, 0x60, 0x60, 0x60, 0x40, 0xf3, 0x5b, 0x63, 0x8d, 0xa5, 0xcb, 0x5b, 0x81, 0x18, 0x61, 0x00,
  0x7f, 0x57, 0x34, 0x61, 0x00, 0x83, 0x57, 0x60, 0x20, 0x61, 0x00, 0x8f, 0x60, 0x40, 0x39, 0x60,
  0x20, 0x60, 0x40, 0xf3, 0x5b, 0x63, 0x5f, 0x33, 0x64, 0xc9, 0x81, 0x18, 0x61, 0x00, 0x7f, 0x57,
  0x60, 0x24, 0x36, 0x10, 0x34, 0x17, 0x61, 0x00, 0x83, 0x57, 0x60, 0x20, 0x61, 0x00, 0xaf, 0x5f,
  0x39, 0x5f, 0x51, 0x60, 0x04, 0x35, 0x14, 0x60, 0x40, 0x52, 0x60, 0x20, 0x60, 0x40, 0xf3, 0x5b,
  0x5f, 0x5f, 0xfd, 0x5b, 0x5f, 0x80, 0xfd, 0x00, 0x18, 0x00, 0x54, 0x00, 0x7f, 0x00, 0x36]⟩

namespace Examples.VyperImmutable.Bytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf immutableBytecode [])

def bytes : List UInt8 := immutableBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : immutableBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat := eval% limOf (sectionsOf immutableBytecode []) immutableBytecode.size

theorem inside : insideCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `suffix`, at every fork
from `F` on if its instructions exist at `F`. -/
theorem decodes_code (suffix : ByteArray) {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (ht : t < lim := by decide)
    (hs : sinceLe F s = true := by decide) :
    Decodes fork (immutableBytecode ++ suffix) (fun _ => 0) t s :=
  decodes_appended_tree check code_eq inside suffix hF h ht hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `suffix`. -/
theorem jumpdest_code (suffix : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations (immutableBytecode ++ suffix)) t = true :=
  jumpdest_appended_tree check code_eq suffix h hjd

/-- The number of instructions of the section at `lim` before its truncated push. -/
def lastTake : Nat := eval% lastCount (sectionsOf immutableBytecode []) lim

/-- The section at `lim` ends in a truncated push. The instructions before it decode in the
code followed by any `suffix`. -/
theorem decodes_last (suffix : ByteArray) {F fork : Fork} (hF : F ≤ fork)
    (hs : sinceLe F (((tree.get? lim).getD []).take lastTake) = true := by decide) :
    Decodes fork (immutableBytecode ++ suffix) (fun _ => 0) lim
      (((tree.get? lim).getD []).take lastTake) :=
  decodes_last_tree check code_eq (by decide +kernel) suffix hF hs

end Examples.VyperImmutable.Bytecode
