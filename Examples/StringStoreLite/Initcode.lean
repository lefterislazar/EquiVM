import Examples.StringStoreLite.Bytecode

/-! The hand-assembled initcode of `StringStoreLite`, used by the differential tests. It is a
10-byte prefix that copies the runtime code to memory and returns it, followed by the runtime code:
`PUSH2 1611; DUP1; PUSH1 10; PUSH0; CODECOPY; PUSH0; RETURN`. There is no constructor theorem, so
this file holds only the bytes. -/

/-- The prefix of `stringStoreLiteInitcode`. -/
def stringStoreLiteInitcodePrefix : ByteArray :=
  ⟨#[0x61, 0x06, 0x4b, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3]⟩

/-- Creation bytecode for `StringStoreLite`, without constructor ABI arguments. -/
def stringStoreLiteInitcode : ByteArray :=
  stringStoreLiteInitcodePrefix ++ stringStoreLiteBytecode
