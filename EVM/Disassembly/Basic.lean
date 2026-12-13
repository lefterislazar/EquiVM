import EthLib.Execution.Evm.Op
import EthLib.Base.ByteOrder

/-!
# Disassembly

`disassemble` decodes a contract's bytecode into instructions and splits them into sections, one
per `JUMPDEST`. It reads the code the way EthLib's jump-destination scan does (`nextOpcode`): a
byte is decoded by `Op.decode`, the same at every fork, and only PUSH1 to PUSH32 have an
immediate, padded with zeros past the end of the code. A byte that `Op.decode` maps to no opcode
(`0xfe` among them) is an `invalid` instruction.

Whether an instruction executes at a fork is `Instr.since`. A bytecode file checks it per
section (`sinceLe`), so that bytes the code never executes (metadata, data) do not restrict the
forks its theorems hold at.

A bytecode file computes its sections once and proves `Checked bytes sections` by
`decide +kernel`, which says that they are the disassembly of its bytes.
-/

open EthLib.Base EthLib.Execution.Evm

set_option autoImplicit false

namespace EVM.Disassembly

/-- A decoded instruction. -/
inductive Instr where
  /-- An opcode without an immediate. -/
  | op (o : Op)
  /-- PUSHn and its immediate, as a big-endian number. `push 0 0` is PUSH0. -/
  | push (n : Fin 33) (v : Nat)
  /-- A PUSH32 whose immediate is the `i`-th immutable. -/
  | immutable (i : Nat)
  /-- A byte that is no opcode at any fork. -/
  | invalid (b : UInt8)
  deriving DecidableEq, Repr

namespace Instr

/-- The size of the instruction in bytes, including its immediate. -/
def width : Instr → Nat
  | push n _ => 1 + n.val
  | immutable _ => 33
  | _ => 1

/-- The opcode of the instruction, or none for a byte that is no opcode. -/
def toOp? : Instr → Option Op
  | op o => some o
  | push n _ => some (.push n)
  | immutable _ => some (.push 32)
  | invalid _ => none

/-- The fork that adds the opcode of the instruction. An invalid byte is invalid at every fork. -/
def since (i : Instr) : Fork :=
  match i.toOp? with
  | some o => o.since
  | none => .frontier

def isJumpdest : Instr → Bool
  | op .jumpdest => true
  | _ => false

/-- Replaces an immutable by `PUSH32 0`, which is what the template has at that site. -/
def erase : Instr → Instr
  | immutable _ => push 32 0
  | i => i

/-- An immutable needs 33 bytes, where `n` is the number of bytes left in the code. -/
def fitsIn : Instr → Nat → Bool
  | immutable _, n => decide (33 ≤ n)
  | _, _ => true

end Instr

/-- The total size in bytes of a list of instructions. -/
def sectionWidth : List Instr → Nat
  | [] => 0
  | i :: rest => i.width + sectionWidth rest

/-- Whether the section starts with a `JUMPDEST`. -/
def startsJD : List Instr → Bool
  | i :: _ => i.isJumpdest
  | [] => false

/-- Every instruction of the section executes at fork `F`, and so at every later fork. -/
def sinceLe (F : Fork) (s : List Instr) : Bool :=
  s.all fun i => decide (i.since ≤ F)

/-- The number of immediate bytes after the opcode byte `b`: `n` for PUSHn, 0 otherwise. This is
the skip of EthLib's `nextOpcode`. -/
def immLen (b : UInt8) : Nat :=
  match Op.decode b with
  | some (.push n) => n.val
  | _ => 0

/-- The `n` immediate bytes of a push, where `rest` is the code after its opcode. Padded with zeros
if the code ends early, like `pushData`. -/
def immediate (n : Nat) (rest : List UInt8) : List UInt8 :=
  rest.take n ++ List.replicate (n - rest.length) 0

/-- The instruction with opcode byte `b`, where `rest` is the code after it. -/
def instrOf (b : UInt8) (rest : List UInt8) : Instr :=
  match Op.decode b with
  | some (.push n) => .push n (ByteOrder.ofBE (immediate n.val rest))
  | some o => .op o
  | none => .invalid b

/-- Decodes a list of bytes. `skip` is the number of immediate bytes left to skip. -/
def scan (skip : Nat) : List UInt8 → List Instr
  | [] => []
  | b :: rest =>
    match skip with
    | k + 1 => scan k rest
    | 0 => instrOf b rest :: scan (immLen b) rest

/-- Splits the instructions into sections, starting a new one at every `JUMPDEST`. `pc` is the
offset of the first instruction. -/
def cut (pc : Nat) : List Instr → List (Nat × List Instr)
  | [] => []
  | i :: rest =>
    match cut (pc + i.width) rest with
    | [] => [(pc, [i])]
    | (q, s) :: more => if startsJD s then (pc, [i]) :: (q, s) :: more else (pc, i :: s) :: more

/-- The sections of a contract's bytecode, with their offsets. -/
def disassemble (bytes : List UInt8) : List (Nat × List Instr) := cut 0 (scan 0 bytes)

/-- All the instructions of the sections, in order. -/
def join (t : List (Nat × List Instr)) : List Instr := t.flatMap (·.2)

/-- Applies `Instr.erase` to every instruction. -/
def eraseImmutables (t : List (Nat × List Instr)) : List (Nat × List Instr) :=
  t.map fun p => (p.1, p.2.map Instr.erase)

/-- Every immutable has its 32 bytes inside the code, where `n` is the number of bytes left. Without
this a truncated `PUSH32` could pass for an immutable. -/
def fits : List Instr → Nat → Bool
  | [], _ => true
  | i :: rest, n =>
    i.fitsIn n && fits rest (n - i.width)

/-- The sections are the disassembly of `bytes` up to immutables, and every immutable is a full
`PUSH32`. -/
structure Checked (bytes : List UInt8) (table : List (Nat × List Instr)) : Prop where
  disassemble_eq : disassemble bytes = eraseImmutables table
  fits_eq : fits (join table) bytes.length = true

instance (bytes : List UInt8) (table : List (Nat × List Instr)) : Decidable (Checked bytes table) :=
  decidable_of_iff
    (disassemble bytes = eraseImmutables table ∧ fits (join table) bytes.length = true)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end EVM.Disassembly
