import Examples.StringStoreLite.Spec
import Stele.Semantics
import Ethereum.Semantics
import Reasoning.Initcode
import Examples.StringStoreLite.Bytecode

/-! The hand-assembled initcode. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal pure creation/initcode for `StringStoreLite`.

It returns the runtime bytes appended after this 10-byte prefix:
`PUSH2 1611; DUP1; PUSH1 10; PUSH0; CODECOPY; PUSH0; RETURN`.
-/
def stringStoreLiteInitcodePrefix : ByteArray :=
  ⟨#[0x61, 0x06, 0x4b, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3]⟩

/-- Creation bytecode for `StringStoreLite`, without constructor ABI arguments. -/
def stringStoreLiteInitcode : ByteArray :=
  stringStoreLiteInitcodePrefix ++ stringStoreLiteBytecode
