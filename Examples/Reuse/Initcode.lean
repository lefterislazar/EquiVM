import Examples.Reuse.Spec
import Stele.Semantics
import Examples.Reuse.Bytecode
import Examples.Reuse.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `cBytecode`: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`, followed by the
    runtime. -/
def cInitcode : ByteArray :=
  cCreationBytecode ++ cBytecode
