import Reasoning.Disassembly.Facts

/-! `SimpleAuction`'s creation bytecode and its disassembly, see
`Reasoning/Disassembly/Facts.lean`. The bytes are those of `creation.hex`. The theorems hold for
the code followed by any `tail`, i.e. the constructor arguments.

The creation code is a hand-assembled (not solc) 115-byte straight-line prefix; the initcode is
this prefix followed by the 1047-byte runtime (`simpleAuctionInitcode`, `Initcode.lean`) and
the two ABI-encoded constructor arguments.  It rejects call value, copies `beneficiaryAddress`
(byte 1194) and `biddingTime` (byte 1162), stores the address in slot 0 with solc's packed
layout, stores the checked `block.timestamp + biddingTime` in slot 1 (reverting at 0x6f on
overflow), and returns the runtime (offset 115). -/

set_option maxRecDepth 100000 in
/-- The creation bytecode. -/
def simpleAuctionCreationBytecode : ByteArray := ⟨#[
  0x34, 0x80, 0x15, 0x60, 0x09, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x60, 0x20, 0x61, 0x04, 0xaa,
  0x5f, 0x39, 0x5f, 0x51, 0x80, 0x73, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x16, 0x5f, 0x54, 0x73, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0x19, 0x16, 0x17, 0x90, 0x50, 0x5f, 0x55, 0x60, 0x20, 0x61, 0x04, 0x8a, 0x5f, 0x39,
  0x5f, 0x51, 0x42, 0x80, 0x82, 0x01, 0x10, 0x90, 0x50, 0x60, 0x6f, 0x57, 0x5f, 0x51, 0x42, 0x01,
  0x60, 0x01, 0x55, 0x61, 0x04, 0x17, 0x60, 0x73, 0x5f, 0x39, 0x61, 0x04, 0x17, 0x5f, 0xf3, 0x5b,
  0x5f, 0x5f, 0xfd]⟩

namespace Examples.SimpleAuction.CreationBytecode

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf simpleAuctionCreationBytecode [])

def bytes : List UInt8 := simpleAuctionCreationBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- `cut` recurses once per instruction, which the kernel counts against `maxRecDepth`.
set_option maxRecDepth 100000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : simpleAuctionCreationBytecode = filled bytes (fun _ => 0) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat :=
  eval% limOf (sectionsOf simpleAuctionCreationBytecode []) simpleAuctionCreationBytecode.size

theorem inside : insideCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `tail`, at every fork
from `F` on if its instructions exist at `F`. -/
theorem decodes_code (tail : ByteArray) {F fork : Fork} (hF : F ≤ fork) {t : Nat}
    {s : List Instr} (h : tree.get? t = some s) (ht : t < lim := by decide)
    (hs : sinceLe F s = true := by decide) :
    Decodes fork (simpleAuctionCreationBytecode ++ tail) (fun _ => 0) t s :=
  decodes_appended_tree check code_eq inside tail hF h ht hs

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `tail`. -/
theorem jumpdest_code (tail : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations (simpleAuctionCreationBytecode ++ tail)) t = true :=
  jumpdest_appended_tree check code_eq tail h hjd

end Examples.SimpleAuction.CreationBytecode
