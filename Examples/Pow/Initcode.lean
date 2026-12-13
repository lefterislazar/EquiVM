import Examples.Pow.Bytecode

/-! The hand-assembled initcode of `Pow`: a 12-byte prefix that copies the runtime code to memory and
returns it, followed by the runtime code.  Its decode facts are evaluated where they are used
(`op_at`), so this file holds only the bytes. -/

/-- Minimal empty-constructor initcode that copies and returns `powBytecode`. -/
def powInitcode : ByteArray :=
  ⟨#[0x61, 0x01, 0x22, 0x60, 0x0c, 0x5f, 0x39, 0x61, 0x01, 0x22, 0x5f, 0xf3]⟩
    ++ powBytecode
